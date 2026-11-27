//! The spool record: one settlement, or one return of unused lease money, in a fixed layout.
//!
//! Fixed size (240 bytes) and not length-prefixed, on purpose: a reader always knows where the
//! next record starts, so one damaged record never hides the ones after it, and a record's
//! sequence number is fixed by its position in the file, so a stale or misplaced record cannot be
//! mistaken for a real one.
//!
//! ```text
//!   0  magic "S46R"        4     88  part 0: lease token  8     192  miner hotkey     32
//!   4  version             1     96  part 0: units        8     224  slot number       2
//!   5  kind                1    104  part 1: lease token  8     226  provider code     1
//!   6  outcome code        1    112  part 1: units        8     227  model code        1
//!   7  flags               1    120  time, unix millis    8     228  rate version      4
//!   8  sequence number     8    128  billed tokens       32     232  xxh3-64 of 0..232 8
//!  16  request id         16    160  our token count     32
//!  32  customer            8
//!  40  api key id          8
//!  48  held                8
//!  56  priced              8
//!  64  charged             8
//!  72  shortfall           8
//!  80  owed to the miner   8
//! ```
//! All integers little-endian. One spelling per record: decoding re-encodes and compares, so a
//! record with a stray bit in an unused field is refused, not silently accepted.

use sn46_types::ids::{
    CustomerId, Hotkey, KeyId, Model, Provider, RateVersion, RequestId, SlotId, SlotNo, UnixMillis,
};
use sn46_types::money::{Funding, Settled};
use sn46_types::outcome::{FaultSide, Served};
use sn46_types::request::Caller;
use sn46_types::units::{Amount, Charge, Owed, TokenCounts, Tokens, Units};
use xxhash_rust::xxh3::xxh3_64;

use crate::{charge_of, units_of};

/// Every record is exactly this long.
pub const RECORD_BYTES: usize = 240;
/// Where the checksum starts: it covers everything before it.
const CHECKSUM_AT: usize = 232;
/// Marks the start of a record. A zero-filled tail can never look like one.
pub const RECORD_MAGIC: [u8; 4] = *b"S46R";
/// The layout version this code writes, and the newest it reads.
pub const RECORD_VERSION: u8 = 1;
/// How many leases one hold may draw from: the two a customer can have active during a renewal.
pub const PARTS_MAX: usize = 2;

const KIND_SETTLE: u8 = 1;
const KIND_RETURN: u8 = 2;
const FLAG_HAS_OURS: u8 = 0b001;
const FLAG_PROMO: u8 = 0b010;
const FLAG_LAST: u8 = 0b100;
const FLAGS_KNOWN: u8 = FLAG_HAS_OURS | FLAG_PROMO | FLAG_LAST;

sn46_types::static_check!(CHECKSUM_AT + 8 == RECORD_BYTES, "the checksum is the last 8 bytes");
sn46_types::static_check!(RECORD_BYTES.is_multiple_of(8), "records stay aligned to 8 bytes");

/// A position in one router's spool. Starts at 1 and goes up by one per record; 0 means "nothing
/// yet" in a watermark.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Seq(u64);

impl Seq {
    /// The watermark value before anything was acknowledged. Never the number of a record.
    pub const NONE: Self = Self(0);
    pub const FIRST: Self = Self(1);
    pub const fn new(seq: u64) -> Self {
        Self(seq)
    }
    pub const fn get(self) -> u64 {
        self.0
    }
    /// The next number, or `None` when the counter is spent (never, at any real rate).
    pub fn next(self) -> Option<Self> {
        self.0.checked_add(1).map(Self)
    }
}

/// How much of a charge came out of one lease. Token 0 means "no lease" and carries no money.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeasePart {
    pub token: u64,
    pub amount: Charge,
}

impl LeasePart {
    pub const NONE: Self = Self { token: 0, amount: Charge::ZERO };
}

/// Everything the ledger writes for one served request: the charge, the usage row and the miner's
/// claim (experiment D: one transaction, keyed by the request id).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SettleFields {
    pub request: RequestId,
    pub caller: Caller,
    pub held: Charge,
    pub priced: Charge,
    pub charged: Charge,
    pub shortfall: Charge,
    pub owed: Owed,
    /// Which leases the charge came out of, oldest first. Their sum is `charged`, or zero when no
    /// lease on this router covered it: the ledger then collects from the free balance.
    pub parts: [LeasePart; PARTS_MAX],
    pub served: Served,
    pub funding: Funding,
    pub slot: SlotId,
    pub provider: Provider,
    pub model: Model,
    pub rate_version: RateVersion,
    pub at: UnixMillis,
}

/// A settlement that passed [`SettleFields::check`]. The only way to get one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SettleRecord(SettleFields);

/// Unused lease money going back to the ledger.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReturnFields {
    pub customer: CustomerId,
    /// The lease it comes from. Never 0.
    pub token: u64,
    pub amount: Charge,
    /// The router is done with this lease: no hold against it remains. The ledger may close the
    /// lease and free whatever is left of it (rule R7).
    pub last: bool,
    pub at: UnixMillis,
}

/// A return that passed [`ReturnFields::check`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReturnRecord(ReturnFields);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Body {
    Settle(SettleRecord),
    Return(ReturnRecord),
}

/// One record as it sits in the spool.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SpoolRecord {
    pub seq: Seq,
    pub body: Body,
}

/// Why bytes are not a record. Only `Version` and `Kind` can mean "written by newer code"; the
/// rest mean damage or a bug.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum RecordError {
    #[error("not {RECORD_BYTES} bytes")]
    Length,
    #[error("no record marker")]
    Magic,
    #[error("checksum mismatch")]
    Checksum,
    #[error("record version {found} is newer than this code")]
    Version { found: u8 },
    #[error("record kind {found} is unknown to this code")]
    Kind { found: u8 },
    #[error("unknown outcome, provider or model code")]
    Code,
    #[error("a bit is set where this version writes zero")]
    Reserved,
    #[error("impossible token counts")]
    Tokens,
    #[error("the amounts break the settlement rules")]
    Money,
    #[error("the lease parts are not in canonical form")]
    Parts,
    #[error("sequence number 0 is not a record")]
    Sequence,
}

impl SettleFields {
    /// The rules every settlement record obeys, whoever built it. Split so each failure names
    /// one rule.
    pub fn check(&self) -> Result<(), RecordError> {
        let (held, priced) = (units_of(self.held), units_of(self.priced));
        let (charged, shortfall) = (units_of(self.charged), units_of(self.shortfall));
        if charged != priced.min(held) {
            return Err(RecordError::Money);
        }
        if charged.checked_add(shortfall) != Some(priced) {
            return Err(RecordError::Money);
        }
        if !self.served.charges_customer() && priced != 0 {
            return Err(RecordError::Money);
        }
        if !self.served.pays_miner() && self.owed.units().get() != 0 {
            return Err(RecordError::Money);
        }
        if self.served.charges_customer() && self.owed.units().get() > priced {
            return Err(RecordError::Money);
        }
        self.check_parts()
    }

    fn check_parts(&self) -> Result<(), RecordError> {
        let [first, second] = self.parts;
        for part in [first, second] {
            if (part.token == 0) != (units_of(part.amount) == 0) {
                return Err(RecordError::Parts);
            }
        }
        if second.token != 0 && first.token >= second.token {
            return Err(RecordError::Parts);
        }
        let Some(sum) = units_of(first.amount).checked_add(units_of(second.amount)) else {
            return Err(RecordError::Parts);
        };
        let charged = units_of(self.charged);
        if sum != charged && sum != 0 {
            return Err(RecordError::Parts);
        }
        debug_assert!(sum <= charged, "a lease is never charged more than the customer");
        Ok(())
    }
}

impl SettleRecord {
    pub fn new(fields: SettleFields) -> Result<Self, RecordError> {
        fields.check()?;
        let record = Self(fields);
        record.settled().debug_check(fields.held);
        Ok(record)
    }
    pub const fn fields(&self) -> &SettleFields {
        &self.0
    }
    pub const fn request(&self) -> RequestId {
        self.0.request
    }
    /// The settlement as `sn46-types` states it.
    pub const fn settled(&self) -> Settled {
        Settled {
            priced: self.0.priced,
            charged: self.0.charged,
            shortfall: self.0.shortfall,
            owed: self.0.owed,
            fresh: true,
        }
    }
    /// What the leases on this router covered. Zero for an unleased record.
    pub fn leased(&self) -> Charge {
        let [first, second] = self.0.parts;
        let sum = units_of(first.amount).saturating_add(units_of(second.amount));
        debug_assert!(sum == 0 || sum == units_of(self.0.charged));
        charge_of(sum)
    }
}

impl ReturnFields {
    pub fn check(&self) -> Result<(), RecordError> {
        if self.token == 0 {
            return Err(RecordError::Parts);
        }
        Ok(())
    }
}

impl ReturnRecord {
    pub fn new(fields: ReturnFields) -> Result<Self, RecordError> {
        fields.check()?;
        Ok(Self(fields))
    }
    pub const fn fields(&self) -> &ReturnFields {
        &self.0
    }
}

// ------------------------------------------------------------------ codes on the wire

// `sn46-types` gives its closed sets no stable number, so the wire codes live here. A code is
// never reused: a new variant takes the next number.
const fn provider_code(provider: Provider) -> u8 {
    match provider {
        Provider::DeepInfra => 1,
        Provider::CheaperInference => 2,
        Provider::Surplus => 3,
    }
}

const fn provider_from(code: u8) -> Option<Provider> {
    match code {
        1 => Some(Provider::DeepInfra),
        2 => Some(Provider::CheaperInference),
        3 => Some(Provider::Surplus),
        _ => None,
    }
}

const fn model_code(model: Model) -> u8 {
    match model {
        Model::DeepSeekV41Flash => 1,
    }
}

const fn model_from(code: u8) -> Option<Model> {
    match code {
        1 => Some(Model::DeepSeekV41Flash),
        _ => None,
    }
}

/// The outcome as (code, billed tokens, our own count when a second one exists).
const fn served_parts(served: &Served) -> (u8, Tokens, Option<Tokens>) {
    match *served {
        Served::Completed { provider, ours } => (0, provider, ours),
        Served::CompletedUncounted { ours } => (1, ours, None),
        Served::Cancelled { delivered } => (2, delivered, None),
        Served::Interrupted { side: FaultSide::Miner, delivered } => (3, delivered, None),
        Served::Interrupted { side: FaultSide::Router, delivered } => (4, delivered, None),
    }
}

fn served_from(code: u8, billed: Tokens, ours: Option<Tokens>) -> Result<Served, RecordError> {
    if ours.is_some() && code != 0 {
        return Err(RecordError::Reserved);
    }
    match code {
        0 => Ok(Served::Completed { provider: billed, ours }),
        1 => Ok(Served::CompletedUncounted { ours: billed }),
        2 => Ok(Served::Cancelled { delivered: billed }),
        3 => Ok(Served::Interrupted { side: FaultSide::Miner, delivered: billed }),
        4 => Ok(Served::Interrupted { side: FaultSide::Router, delivered: billed }),
        _ => Err(RecordError::Code),
    }
}

// ------------------------------------------------------------------ bytes

/// Writes fields one after another into a record-sized buffer.
struct Put {
    buf: [u8; RECORD_BYTES],
    at: usize,
}

impl Put {
    fn bytes(&mut self, src: &[u8]) {
        let end = self.at.saturating_add(src.len());
        debug_assert!(end <= CHECKSUM_AT, "a field ran into the checksum");
        if let Some(dst) = self.buf.get_mut(self.at..end) {
            dst.copy_from_slice(src);
        }
        self.at = end;
    }
    fn u8(&mut self, v: u8) {
        self.bytes(&[v]);
    }
    fn u64(&mut self, v: u64) {
        self.bytes(&v.to_le_bytes());
    }
    fn tokens(&mut self, tokens: Tokens) {
        let counts = TokenCounts::from(tokens);
        for count in [counts.prompt, counts.cached, counts.completion, counts.reasoning] {
            self.u64(count);
        }
    }
    /// Skips to a fixed offset; the bytes in between stay zero.
    fn seek(&mut self, at: usize) {
        debug_assert!(self.at <= at, "fields are written in layout order");
        self.at = at;
    }
}

/// Reads fields one after another from a record-sized buffer.
struct Take<'a> {
    buf: &'a [u8; RECORD_BYTES],
    at: usize,
}

impl Take<'_> {
    fn array<const N: usize>(&mut self) -> [u8; N] {
        let end = self.at.saturating_add(N);
        debug_assert!(end <= RECORD_BYTES, "a field ran off the record");
        let mut out = [0u8; N];
        if let Some(src) = self.buf.get(self.at..end) {
            out.copy_from_slice(src);
        }
        self.at = end;
        out
    }
    fn u8(&mut self) -> u8 {
        u8::from_le_bytes(self.array())
    }
    fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.array())
    }
    fn charge(&mut self) -> Charge {
        charge_of(self.u64())
    }
    fn tokens(&mut self) -> Result<Tokens, RecordError> {
        let (prompt, cached) = (self.u64(), self.u64());
        let (completion, reasoning) = (self.u64(), self.u64());
        Tokens::new(TokenCounts { prompt, cached, completion, reasoning })
            .map_err(|_| RecordError::Tokens)
    }
    fn part(&mut self) -> LeasePart {
        LeasePart { token: self.u64(), amount: self.charge() }
    }
}

impl SpoolRecord {
    /// The record as it is appended to the spool.
    pub fn to_bytes(&self) -> [u8; RECORD_BYTES] {
        debug_assert!(self.seq != Seq::NONE, "sequence number 0 is not a record");
        let mut put = Put { buf: [0u8; RECORD_BYTES], at: 0 };
        put.bytes(&RECORD_MAGIC);
        put.u8(RECORD_VERSION);
        match &self.body {
            Body::Settle(settle) => put_settle(&mut put, self.seq, settle.fields()),
            Body::Return(ret) => put_return(&mut put, self.seq, ret.fields()),
        }
        let sum = xxh3_64(put.buf.get(..CHECKSUM_AT).unwrap_or(&[]));
        put.seek(CHECKSUM_AT);
        if let Some(dst) = put.buf.get_mut(CHECKSUM_AT..) {
            dst.copy_from_slice(&sum.to_le_bytes());
        }
        debug_assert_eq!(Self::decode(&put.buf), Ok(*self), "what is written reads back");
        put.buf
    }

    /// A record from exactly [`RECORD_BYTES`] bytes. Never panics on any input.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, RecordError> {
        let buf: &[u8; RECORD_BYTES] = bytes.try_into().map_err(|_| RecordError::Length)?;
        let record = Self::decode(buf)?;
        // One spelling per record: a stray bit in a field this version leaves zero is refused.
        if record.to_bytes() != *buf {
            return Err(RecordError::Reserved);
        }
        Ok(record)
    }

    fn decode(buf: &[u8; RECORD_BYTES]) -> Result<Self, RecordError> {
        let mut take = Take { buf, at: 0 };
        if take.array::<4>() != RECORD_MAGIC {
            return Err(RecordError::Magic);
        }
        let sum = xxh3_64(buf.get(..CHECKSUM_AT).unwrap_or(&[]));
        let stored = u64::from_le_bytes(Take { buf, at: CHECKSUM_AT }.array());
        if sum != stored {
            return Err(RecordError::Checksum);
        }
        let version = take.u8();
        if version != RECORD_VERSION {
            return Err(RecordError::Version { found: version });
        }
        let kind = take.u8();
        let (code, flags) = (take.u8(), take.u8());
        if flags & !FLAGS_KNOWN != 0 {
            return Err(RecordError::Reserved);
        }
        let seq = Seq::new(take.u64());
        if seq == Seq::NONE {
            return Err(RecordError::Sequence);
        }
        debug_assert_eq!(take.at, 16, "the common prefix is 16 bytes");
        let body = match kind {
            KIND_SETTLE => Body::Settle(take_settle(&mut take, code, flags)?),
            KIND_RETURN => Body::Return(take_return(&mut take, code, flags)?),
            found => return Err(RecordError::Kind { found }),
        };
        Ok(Self { seq, body })
    }
}

fn put_settle(put: &mut Put, seq: Seq, f: &SettleFields) {
    debug_assert_eq!(f.check(), Ok(()), "only a checked settlement is written");
    let (code, billed, ours) = served_parts(&f.served);
    let mut flags = 0u8;
    if ours.is_some() {
        flags |= FLAG_HAS_OURS;
    }
    if f.funding == Funding::Promo {
        flags |= FLAG_PROMO;
    }
    put.u8(KIND_SETTLE);
    put.u8(code);
    put.u8(flags);
    put.u64(seq.get());
    put.bytes(&f.request.to_bytes());
    put.u64(f.caller.customer.get());
    put.u64(f.caller.key.get());
    for amount in [f.held, f.priced, f.charged, f.shortfall] {
        put.u64(units_of(amount));
    }
    put.u64(f.owed.units().get());
    for part in f.parts {
        put.u64(part.token);
        put.u64(units_of(part.amount));
    }
    put.u64(f.at.get());
    put.tokens(billed);
    put.tokens(ours.unwrap_or(Tokens::ZERO));
    put.bytes(f.slot.hotkey.public_key());
    put.bytes(&f.slot.no.get().to_le_bytes());
    put.u8(provider_code(f.provider));
    put.u8(model_code(f.model));
    put.bytes(&f.rate_version.get().to_le_bytes());
    debug_assert_eq!(put.at, CHECKSUM_AT, "the fields fill the record exactly");
}

fn take_settle(take: &mut Take<'_>, code: u8, flags: u8) -> Result<SettleRecord, RecordError> {
    if flags & FLAG_LAST != 0 {
        return Err(RecordError::Reserved);
    }
    let request = RequestId::from_bytes(take.array());
    let caller = Caller { customer: CustomerId::new(take.u64()), key: KeyId::new(take.u64()) };
    let (held, priced) = (take.charge(), take.charge());
    let (charged, shortfall) = (take.charge(), take.charge());
    let owed: Owed = Amount::new(Units::new(take.u64()));
    let parts = [take.part(), take.part()];
    let at = UnixMillis::new(take.u64());
    let billed = take.tokens()?;
    let ours_counts = take.tokens()?;
    let ours = if flags & FLAG_HAS_OURS != 0 { Some(ours_counts) } else { None };
    let served = served_from(code, billed, ours)?;
    let hotkey = Hotkey::from_public_key(take.array());
    let no = SlotNo::new(u16::from_le_bytes(take.array())).ok_or(RecordError::Code)?;
    let provider = provider_from(take.u8()).ok_or(RecordError::Code)?;
    let model = model_from(take.u8()).ok_or(RecordError::Code)?;
    let rate_version = RateVersion::new(u32::from_le_bytes(take.array()));
    debug_assert_eq!(take.at, CHECKSUM_AT, "the fields fill the record exactly");
    let funding = if flags & FLAG_PROMO != 0 { Funding::Promo } else { Funding::Cash };
    SettleRecord::new(SettleFields {
        request,
        caller,
        held,
        priced,
        charged,
        shortfall,
        owed,
        parts,
        served,
        funding,
        slot: SlotId { hotkey, no },
        provider,
        model,
        rate_version,
        at,
    })
}

fn put_return(put: &mut Put, seq: Seq, f: &ReturnFields) {
    debug_assert_eq!(f.check(), Ok(()), "only a checked return is written");
    put.u8(KIND_RETURN);
    put.u8(0);
    put.u8(if f.last { FLAG_LAST } else { 0 });
    put.u64(seq.get());
    put.seek(32);
    put.u64(f.customer.get());
    put.seek(88);
    put.u64(f.token);
    put.u64(units_of(f.amount));
    put.seek(120);
    put.u64(f.at.get());
    debug_assert_eq!(put.at, 128, "a return uses the settlement's offsets");
}

fn take_return(take: &mut Take<'_>, code: u8, flags: u8) -> Result<ReturnRecord, RecordError> {
    if code != 0 || flags & !FLAG_LAST != 0 {
        return Err(RecordError::Reserved);
    }
    take.at = 32;
    let customer = CustomerId::new(take.u64());
    take.at = 88;
    let part = take.part();
    take.at = 120;
    let at = UnixMillis::new(take.u64());
    debug_assert_eq!(take.at, 128, "a return uses the settlement's offsets");
    // Bytes this kind leaves zero are checked by the re-encode in `from_bytes`.
    ReturnRecord::new(ReturnFields {
        customer,
        token: part.token,
        amount: part.amount,
        last: flags & FLAG_LAST != 0,
        at,
    })
}
