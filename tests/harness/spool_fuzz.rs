//! The spool file under damage: any records, written, then cut, flipped, zeroed, shuffled.
//!
//! Replay must never panic, never yield a record that was not written (or yield one at the wrong
//! sequence number), and never skip a record that lies wholly before the first damaged byte. In
//! strict mode it yields exactly the undamaged prefix; in salvage mode a superset of it, still in
//! order. Replaying twice into an idempotent sink changes nothing the second time.

use sn46_types::routing::SpeedStep;
use std::collections::BTreeMap;

use sn46_types::ids::{AttemptNo, CustomerId, Payee, RequestId, RouterInstance, Uid, UnixMillis};
use sn46_types::money::Funding;
use sn46_wallet::record::{
    Body, HedgeRole, LeasePart, LeaseReturn, LeaseReturnFields, RECORD_BYTES, RecordError, Seq,
    SettlementFields, SettlementRecord, SpoolRecord,
};
use sn46_wallet::spool::{
    Applied, HEADER_BYTES, HeaderError, Mode, SegmentHeader, Sink, Verdict, replay, scan,
};
use xxhash_rust::xxh3::xxh3_64;

use super::{Bytes, caller, card, charge, provider, request, served, slot};

/// A valid settlement body from fuzz bytes: the amounts obey the rules by construction.
pub fn settle_body(b: &mut Bytes<'_>) -> Body {
    let served = served(b);
    let (held, mut priced) = (b.amount(), b.amount());
    if !served.charges_customer() {
        priced = 0;
    }
    let charged = priced.min(held);
    // One in five is served by the house: no slot, and the house is owed nothing.
    let house = b.u8() % 5 == 0;
    let owed = match (served.pays_miner(), served.charges_customer()) {
        _ if house => 0,
        (false, _) => 0,
        (true, true) => b.amount().min(priced),
        (true, false) => b.amount(),
    };
    let (payee, slot) = if house {
        (Payee::House, None)
    } else {
        (Payee::Uid(Uid::new(b.u8().into())), Some(slot()))
    };
    let parts = match b.u8() % 4 {
        _ if charged == 0 => [LeasePart::NONE; 2],
        0 => [LeasePart::NONE; 2],
        1 if charged >= 2 => {
            let first = 1 + b.u64() % (charged - 1);
            let token = 1 + b.u64() % (u64::MAX - 1);
            [
                LeasePart { token, amount: charge(first) },
                LeasePart {
                    token: token + 1 + b.u64() % (u64::MAX - token),
                    amount: charge(charged - first),
                },
            ]
        }
        _ => [LeasePart { token: b.u64().max(1), amount: charge(charged) }, LeasePart::NONE],
    };
    let fields = SettlementFields {
        expected_cached: 0,
        request: request(u128::from(b.u64()) << 64 | u128::from(b.u8() % 6)),
        caller: caller(b.u64() % (u64::MAX - 100)),
        held: charge(held),
        priced: charge(priced),
        charged: charge(charged),
        shortfall: charge(priced - charged),
        owed: sn46_types::units::Amount::new(sn46_types::units::Units::new(owed)),
        parts,
        served,
        funding: match b.u8() % 3 {
            0 => Funding::Cash,
            1 => Funding::Promo,
            _ => Funding::Canary,
        },
        attempt: AttemptNo::from_wire(1 + b.u8() % 4).unwrap(),
        router: RouterInstance::new(u16::from(b.u8())),
        payee,
        slot,
        group: u16::from(b.u8()),
        provider: provider(b.u8()),
        model: sn46_types::ids::Model::DeepSeekV41Flash,
        rate_version: card(b.u8()).version(),
        ttft_ms: u32::from(b.u8()) * 100,
        tokens_per_sec: u32::from(b.u8()),
        // A lost hedge and a rebuilt record never charge the customer.
        hedge: if priced == 0 {
            [HedgeRole::None, HedgeRole::Winner, HedgeRole::Loser][usize::from(b.u8() % 3)]
        } else {
            [HedgeRole::None, HedgeRole::Winner][usize::from(b.u8() % 2)]
        },
        speed: [
            None,
            Some(SpeedStep::Half),
            Some(SpeedStep::ThreeQuarters),
            Some(SpeedStep::One),
            Some(SpeedStep::OneAndAQuarter),
            Some(SpeedStep::OneAndAHalf),
        ][usize::from(b.u8() % 6)],
        recovered: priced == 0 && b.flag(),
        at: UnixMillis::new(b.u64()),
    };
    Body::Settle(SettlementRecord::new(fields).expect("built to obey the rules"))
}

/// A settlement's identity in the ledger.
pub fn identity(record: &SettlementRecord) -> (RequestId, AttemptNo) {
    (record.request(), record.fields().attempt)
}

pub fn return_body(b: &mut Bytes<'_>) -> Body {
    let fields = LeaseReturnFields {
        customer: CustomerId::new(b.u64()),
        router: RouterInstance::new(u16::from(b.u8())),
        token: b.u64().max(1),
        amount: charge(b.amount()),
        last: b.flag(),
        at: UnixMillis::new(b.u64()),
    };
    Body::Return(LeaseReturn::new(fields).expect("token is not zero"))
}

/// Keyed like the ledger: settlements by (request id, attempt), so both attempts of a hedge are
/// kept (P0 §5); returns by (epoch, sequence number).
#[derive(Default)]
pub struct MemorySink {
    pub settles: BTreeMap<(RequestId, AttemptNo), SettlementRecord>,
    pub returns: BTreeMap<(u64, u64), LeaseReturn>,
    pub order: Vec<Seq>,
}

impl Sink for MemorySink {
    fn apply(&mut self, epoch: u64, record: &SpoolRecord) -> Applied {
        self.order.push(record.seq);
        match record.body {
            Body::Settle(settle) => match self.settles.get(&identity(&settle)) {
                Some(stored) => Applied::Duplicate { identical: *stored == settle },
                None => {
                    self.settles.insert(identity(&settle), settle);
                    Applied::Fresh
                }
            },
            Body::Return(ret) => match self.returns.get(&(epoch, record.seq.get())) {
                Some(stored) => Applied::Duplicate { identical: *stored == ret },
                None => {
                    self.returns.insert((epoch, record.seq.get()), ret);
                    Applied::Fresh
                }
            },
        }
    }
}

struct File {
    header: SegmentHeader,
    written: Vec<SpoolRecord>,
    bytes: Vec<u8>,
    /// No byte before this offset was touched.
    intact_below: usize,
    damaged: bool,
}

fn write(b: &mut Bytes<'_>) -> File {
    let first = match b.u8() % 4 {
        0 => 1,
        1 => u64::MAX - b.below(6),
        _ => b.u64().max(1),
    };
    let header = SegmentHeader { epoch: b.u64(), first_seq: Seq::new(first) };
    let mut bytes = header.to_bytes().to_vec();
    let mut written = Vec::new();
    for index in 0..b.below(10) {
        let Some(seq) = first.checked_add(index) else { break };
        let body = if b.flag() { settle_body(b) } else { return_body(b) };
        let record = SpoolRecord { seq: Seq::new(seq), body };
        bytes.extend_from_slice(&record.to_bytes());
        written.push(record);
    }
    let intact_below = bytes.len();
    File { header, written, bytes, intact_below, damaged: false }
}

fn damage(b: &mut Bytes<'_>, file: &mut File) {
    for _ in 0..b.below(5) {
        let len = file.bytes.len();
        let at = if len == 0 { 0 } else { usize::from(b.u16()) % len };
        let touched = match b.u8() % 8 {
            0 => {
                file.bytes.truncate(at);
                at
            }
            1 | 2 if len > 0 => {
                file.bytes[at] ^= 1 << (b.u8() % 8);
                at
            }
            3 => {
                file.bytes[at..].fill(0);
                at
            }
            4 if len > 0 => {
                let end = (at + 1 + usize::from(b.u8())).min(len);
                file.bytes[at..end].fill(0);
                at
            }
            5 if file.written.len() >= 2 => {
                // one record's bytes over another's: a duplicate, or records out of order
                let n = file.written.len() as u64;
                let (from, to) = (b.below(n) as usize, b.below(n) as usize);
                let (from, to) =
                    (HEADER_BYTES + from * RECORD_BYTES, HEADER_BYTES + to * RECORD_BYTES);
                if to + RECORD_BYTES <= len && from + RECORD_BYTES <= len && from != to {
                    file.bytes.copy_within(from..from + RECORD_BYTES, to);
                    to
                } else {
                    len
                }
            }
            6 => {
                let extra = usize::from(b.u8());
                let fill = b.u8();
                file.bytes.extend(std::iter::repeat_n(fill, extra));
                len
            }
            _ => len,
        };
        file.intact_below = file.intact_below.min(touched);
        file.damaged = true;
    }
}

fn check(file: &File) {
    let mut strict = Vec::new();
    let strict_scan = scan(&file.bytes, Mode::Strict, |r| strict.push(*r));
    let mut salvage = Vec::new();
    let salvage_scan = scan(&file.bytes, Mode::Salvage, |r| salvage.push(*r));

    // Never a record that was not written, never at another number.
    let first = file.header.first_seq.get();
    for record in strict.iter().chain(&salvage) {
        let index = usize::try_from(record.seq.get() - first).unwrap();
        assert_eq!(file.written.get(index), Some(record), "replay invented a record");
    }
    // Strict is the undamaged prefix; salvage starts with it and stays in order.
    assert_eq!(strict.as_slice(), &file.written[..strict.len()]);
    assert!(salvage.starts_with(&strict));
    assert!(salvage.windows(2).all(|w| w[0].seq < w[1].seq));
    assert_eq!(strict_scan.prefix as usize, strict.len());
    assert_eq!(strict_scan.yielded as usize, strict.len());
    assert_eq!(salvage_scan.yielded as usize, salvage.len());
    assert_eq!(salvage_scan.prefix + salvage_scan.after_damage, salvage_scan.yielded);
    assert_eq!(
        (strict_scan.prefix, strict_scan.after_damage, strict_scan.bad, strict_scan.first_bad),
        (salvage_scan.prefix, salvage_scan.after_damage, salvage_scan.bad, salvage_scan.first_bad),
        "the two modes see the same file"
    );
    // Never skip a record that lies wholly before the first damaged byte.
    let whole = file.intact_below.saturating_sub(HEADER_BYTES) / RECORD_BYTES;
    if file.intact_below >= HEADER_BYTES {
        assert!(strict.len() >= whole.min(file.written.len()), "skipped an intact record");
        assert_eq!(strict_scan.header, Ok(file.header));
    }
    // A new segment never reuses a number that may have been used.
    if let Some(last) = salvage_scan.last_seq {
        assert!(salvage_scan.next_seq > last || last.get() == u64::MAX);
    }
    if let Some(bad) = salvage_scan.first_bad {
        assert!(bad.offset as usize >= HEADER_BYTES);
        assert!(bad.offset as usize >= file.intact_below.saturating_sub(RECORD_BYTES - 1));
        assert!(salvage_scan.next_seq >= bad.seq);
        assert_ne!(salvage_scan.verdict(), Verdict::Clean);
    } else if salvage_scan.header.is_ok() {
        assert_eq!(salvage_scan.verdict(), Verdict::Clean);
    }
    if !file.damaged {
        assert_eq!(salvage.len(), file.written.len(), "an untouched file replays whole");
        assert_eq!(salvage_scan.verdict(), Verdict::Clean);
        if let Some(next) = first.checked_add(file.written.len() as u64) {
            assert_eq!(salvage_scan.next_seq, Seq::new(next));
        }
    }
    replay_twice(file, &salvage);
}

fn replay_twice(file: &File, salvage: &[SpoolRecord]) {
    let mut sink = MemorySink::default();
    let once = replay(&file.bytes, Mode::Salvage, Seq::NONE, &mut sink);
    assert_eq!(once.fresh + once.duplicates, salvage.len() as u64);
    assert_eq!(once.skipped, 0);
    let (settles, returns) = (sink.settles.len(), sink.returns.len());
    assert_eq!(once.fresh as usize, settles + returns);
    let twice = replay(&file.bytes, Mode::Salvage, Seq::NONE, &mut sink);
    assert_eq!(twice.fresh, 0, "the second replay writes nothing");
    assert_eq!(twice.duplicates, once.fresh + once.duplicates);
    assert_eq!((sink.settles.len(), sink.returns.len()), (settles, returns));
    // With a watermark in the middle, exactly the records above it are offered.
    if let Some(middle) = salvage.get(salvage.len() / 2) {
        let mut later = MemorySink::default();
        let part = replay(&file.bytes, Mode::Salvage, middle.seq, &mut later);
        let above = salvage.iter().filter(|r| r.seq > middle.seq).count() as u64;
        assert_eq!(part.fresh + part.duplicates, above);
        assert_eq!(part.skipped, salvage.len() as u64 - above);
        assert!(later.order.iter().all(|seq| *seq > middle.seq));
    }
}

/// Any bytes at all as a segment and as a record; and a valid record with fuzzed fields under
/// a correct checksum, which gets past the checksum to the field rules behind it.
fn raw(b: &mut Bytes<'_>) {
    let mut record = SpoolRecord { seq: Seq::new(b.u64().max(1)), body: settle_body(b) }.to_bytes();
    if b.flag() {
        record = SpoolRecord { seq: Seq::new(b.u64().max(1)), body: return_body(b) }.to_bytes();
    }
    for _ in 0..b.below(6) {
        let at = usize::from(b.u8()) % (RECORD_BYTES - 8);
        record[at] = b.u8();
    }
    let sum = xxh3_64(&record[..RECORD_BYTES - 8]);
    record[RECORD_BYTES - 8..].copy_from_slice(&sum.to_le_bytes());
    match SpoolRecord::from_bytes(&record) {
        Ok(decoded) => assert_eq!(decoded.to_bytes(), record, "one spelling per record"),
        Err(error) => assert_ne!(error, RecordError::Checksum, "the checksum was correct"),
    }
    let rest = b.rest();
    for mode in [Mode::Strict, Mode::Salvage] {
        let mut seen = 0u64;
        let scanned = scan(rest, mode, |_| seen += 1);
        assert_eq!(seen, scanned.yielded);
        let _ = scanned.verdict();
    }
    if let Ok(record) = SpoolRecord::from_bytes(rest.get(..RECORD_BYTES).unwrap_or(rest)) {
        assert_eq!(&record.to_bytes()[..], &rest[..RECORD_BYTES]);
    }
    match SegmentHeader::from_bytes(rest) {
        Ok(header) => assert_eq!(&header.to_bytes()[..], &rest[..HEADER_BYTES]),
        Err(HeaderError::Empty) => assert!(rest.is_empty()),
        Err(_) => {}
    }
}

pub fn run(data: &[u8]) {
    let mut b = Bytes::new(data);
    if b.u8() % 4 == 0 {
        raw(&mut b);
        return;
    }
    let mut file = write(&mut b);
    check(&file);
    damage(&mut b, &mut file);
    check(&file);
}

/// Every truncation and every single-bit flip of one small file. Exhaustive, not sampled.
pub fn every_offset(seed: &[u8]) {
    let mut b = Bytes::new(seed);
    let clean = write(&mut b);
    for cut in 0..=clean.bytes.len() {
        let mut bytes = clean.bytes.clone();
        bytes.truncate(cut);
        let file = File {
            header: clean.header,
            written: clean.written.clone(),
            bytes,
            intact_below: cut,
            damaged: true,
        };
        check(&file);
        let scanned = scan(&file.bytes, Mode::Strict, |_| {});
        if cut >= HEADER_BYTES {
            let whole = (cut - HEADER_BYTES) / RECORD_BYTES;
            assert_eq!(scanned.prefix as usize, whole, "cut at {cut}");
            let torn = (cut - HEADER_BYTES) % RECORD_BYTES != 0;
            let want = if torn { Verdict::TornTail } else { Verdict::Clean };
            assert_eq!(scanned.verdict(), want, "cut at {cut}");
        } else {
            assert!(matches!(scanned.verdict(), Verdict::Unreadable(_)), "cut at {cut}");
        }
    }
    for at in 0..clean.bytes.len() {
        for bit in 0..8 {
            let mut bytes = clean.bytes.clone();
            bytes[at] ^= 1 << bit;
            let file = File {
                header: clean.header,
                written: clean.written.clone(),
                bytes,
                intact_below: at,
                damaged: true,
            };
            check(&file);
            let scanned = scan(&file.bytes, Mode::Salvage, |_| {});
            if at >= HEADER_BYTES {
                // exactly the one record that holds the flipped bit is lost
                assert_eq!(scanned.bad, 1, "flip at {at}.{bit}");
                assert_eq!(scanned.yielded as usize, clean.written.len() - 1);
            } else {
                assert_eq!(scanned.yielded, 0, "a damaged header replays nothing");
            }
        }
    }
}
