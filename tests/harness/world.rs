//! Three routers, one ledger, crashes anywhere: is every unit of money still accounted for?
//!
//! The ledger here is the reference: a few maps and checked arithmetic, playing the part the
//! durable database plays. Each router is the real thing: a `LeaseBook`, a `Batcher`, `Segments`
//! and spool files held as bytes. The fuzzer drives deposits, leases, holds, settlements,
//! releases, returns, clock steps, failed and half-heard batches, torn appends, and kills a
//! router at any point; a killed router loses its book and its queue and is rebuilt from the
//! ledger plus a replay of its spool.
//!
//! Checked all the way through:
//! - conservation, per customer: `free balance + open leases + charged == deposits`;
//! - the ledger never goes below zero, and no lease is charged or returned beyond its amount (the
//!   book's promise, checked by the ledger on every record);
//! - no record names a lease the ledger has closed;
//! and at the end, once everything is flushed and every router has recovered:
//! - no lease is open (nothing stranded, no hold leaked);
//! - every settlement that reached the spool is in the ledger exactly once, keyed by request id,
//!   and the ledger holds no charge that no router made.

use std::collections::{BTreeMap, BTreeSet};

use sn46_types::ids::{AttemptNo, CustomerId, RequestId, RouterInstance, UnixMillis};
use sn46_types::money::{Funding, Lease};
use sn46_wallet::batch::{Action, BatchConfig, Batcher, Range};
use sn46_wallet::book::Hold;
use sn46_wallet::book::{
    Admission, BookConfig, Granted, HoldRequest, LeaseBook, Pot, Released, SettlePath,
};
use sn46_wallet::record::{Body, RECORD_BYTES, Seq, SettlementRecord, SpoolRecord};
use sn46_wallet::sizing::{GrantAsk, GrantRule, Sizing, grant_amount};
use sn46_wallet::spool::{
    Applied, Mode, SegmentHeader, Segments, SegmentsConfig, Sink, Verdict, replay, scan,
};

use super::{Bytes, HoldMeta, caller, card, charge, facts, provider, request, served, slot};

const ROUTERS: usize = 3;
const CUSTOMERS: u64 = 2;
const LEASE_MILLIS: u64 = 30;

#[derive(Debug, Clone, Copy)]
struct Row {
    amount: u64,
    open: bool,
}

/// The reference ledger.
#[derive(Default)]
struct Ledger {
    deposits: BTreeMap<u64, u128>,
    free: BTreeMap<u64, u64>,
    /// (router, customer, token)
    rows: BTreeMap<(usize, u64, u64), Row>,
    tokens: BTreeMap<(usize, u64), u64>,
    /// (request id, attempt) -> (the first record under that identity, what was collected)
    charges: BTreeMap<(RequestId, AttemptNo), (SettlementRecord, u64)>,
    collected: BTreeMap<u64, u128>,
    /// Charges no lease covered and the free balance could not pay: on us.
    uncollected: u128,
    /// (router, epoch) -> highest sequence number applied
    applied: BTreeMap<(usize, u64), u64>,
    duplicates: u64,
    conflicts: u64,
}

impl Ledger {
    fn deposit(&mut self, customer: u64, units: u64) {
        let free = self.free.entry(customer).or_default();
        // A balance is a u64 in the real ledger: a deposit that would overflow it is refused.
        if let Some(sum) = free.checked_add(units)
            && self.deposits.get(&customer).copied().unwrap_or(0) + u128::from(units)
                <= u128::from(u64::MAX)
        {
            *free = sum;
            *self.deposits.entry(customer).or_default() += u128::from(units);
        }
    }

    fn lease(&mut self, router: usize, customer: u64, want: u64, live: u32) -> Lease {
        let free = self.free.entry(customer).or_default();
        let ask = GrantAsk { want_units: want, free_units: *free, routers: live };
        let granted = grant_amount(&GrantRule { share_divisor: 2, whole_below_units: 8 }, ask);
        *free = free.checked_sub(granted).expect("a grant is never more than is free");
        let token = self.tokens.entry((router, customer)).or_default();
        *token += 1;
        if granted > 0 {
            self.rows.insert((router, customer, *token), Row { amount: granted, open: true });
        }
        Lease {
            customer: CustomerId::new(customer),
            funding: Funding::Cash,
            amount: charge(granted),
            lifetime_millis: u32::try_from(LEASE_MILLIS).unwrap(),
            token: *token,
            // One book per router: customer and token name the call within it.
            call_id: customer << 32 | *token,
        }
    }

    fn row(&mut self, router: usize, customer: u64, token: u64) -> &mut Row {
        let row = self.rows.get_mut(&(router, customer, token)).expect("the lease exists");
        assert!(row.open, "a record names lease {token} of router {router} after it was closed");
        row
    }

    fn settle(&mut self, router: usize, record: &SettlementRecord) -> Applied {
        let fields = record.fields();
        let customer = fields.caller.customer.get();
        if let Some((stored, _)) = self.charges.get(&(fields.request, fields.attempt)) {
            // Same request id again: nothing moves. What the second router took from its own
            // lease stays in that lease and comes back when the lease is closed.
            let identical = stored == record;
            self.duplicates += 1;
            self.conflicts += u64::from(!identical);
            return Applied::Duplicate { identical };
        }
        let charged = fields.charged.units().get();
        let mut collected = 0u64;
        for part in fields.parts.iter().filter(|p| p.token != 0) {
            let units = part.amount.units().get();
            let row = self.row(router, customer, part.token);
            row.amount = row.amount.checked_sub(units).expect("a lease is never overcharged");
            collected += units;
        }
        if collected == 0 && charged > 0 {
            // An unleased record: collect from the free balance, as far as it goes.
            let free = self.free.entry(customer).or_default();
            collected = charged.min(*free);
            *free -= collected;
            self.uncollected += u128::from(charged - collected);
        } else {
            assert_eq!(collected, charged, "the leases cover the whole charge or none of it");
        }
        *self.collected.entry(customer).or_default() += u128::from(collected);
        self.charges.insert((fields.request, fields.attempt), (*record, collected));
        Applied::Fresh
    }

    fn give_back(&mut self, router: usize, customer: u64, token: u64, units: u64, last: bool) {
        let row = self.row(router, customer, token);
        row.amount = row.amount.checked_sub(units).expect("never return more than is left");
        let mut back = units;
        if last {
            // Rule R7: what is left belongs to settlements the ledger already had under
            // another router's record. It is free again.
            back += row.amount;
            row.amount = 0;
            row.open = false;
        }
        *self.free.entry(customer).or_default() += back;
    }

    /// A router came back (or was declared dead) and its spool has been replayed: its leases
    /// are closed and what is left of them is free again.
    fn close_router(&mut self, router: usize) {
        for ((owner, customer, _), row) in &mut self.rows {
            if *owner == router && row.open {
                *self.free.entry(*customer).or_default() += row.amount;
                row.amount = 0;
                row.open = false;
            }
        }
    }

    fn check(&self) {
        for customer in 0..CUSTOMERS {
            let free = u128::from(self.free.get(&customer).copied().unwrap_or(0));
            let leased: u128 = self
                .rows
                .iter()
                .filter(|((_, c, _), _)| *c == customer)
                .map(|(_, row)| u128::from(row.amount))
                .sum();
            let charged = self.collected.get(&customer).copied().unwrap_or(0);
            let deposits = self.deposits.get(&customer).copied().unwrap_or(0);
            assert_eq!(free + leased + charged, deposits, "conservation, customer {customer}");
        }
    }
}

struct LedgerFor<'a> {
    ledger: &'a mut Ledger,
    router: usize,
}

impl Sink for LedgerFor<'_> {
    fn apply(&mut self, epoch: u64, record: &SpoolRecord) -> Applied {
        let mark = self.ledger.applied.entry((self.router, epoch)).or_default();
        if record.seq.get() <= *mark {
            return Applied::Duplicate { identical: true };
        }
        *mark = record.seq.get();
        match record.body {
            Body::Settle(settle) => self.ledger.settle(self.router, &settle),
            Body::Return(ret) => {
                let f = ret.fields();
                self.ledger.give_back(
                    self.router,
                    f.customer.get(),
                    f.token,
                    f.amount.units().get(),
                    f.last,
                );
                Applied::Fresh
            }
        }
    }
}

struct Router {
    id: usize,
    alive: bool,
    book: LeaseBook,
    batcher: Batcher,
    segments: Segments,
    /// The spool directory: segment files, oldest first, exactly as on disk.
    files: Vec<Vec<u8>>,
    open: Vec<(Hold, HoldMeta)>,
    /// Orphan settlements waiting for room in the queue.
    waiting: std::collections::VecDeque<Body>,
    appending: Option<Range>,
    sending: Option<Range>,
}

struct World {
    ledger: Ledger,
    routers: Vec<Router>,
    book_config: BookConfig,
    batch_config: BatchConfig,
    segments_config: SegmentsConfig,
    now: u64,
    now_high: u64,
    next_request: u128,
    /// Every settlement any router produced, by request id.
    produced: BTreeMap<(RequestId, AttemptNo), Vec<SettlementRecord>>,
    /// Requests with a settlement that reached a spool file in full.
    spooled: BTreeSet<(RequestId, AttemptNo)>,
    stats: Stats,
}

const EPOCH: u64 = 0xE0;

/// How much of the interesting ground a run covered. Summed over the corpus by
/// `corpus_reaches_the_hard_cases` to show the fuzzer is not only walking the easy paths.
#[derive(Debug, Default, Clone, Copy)]
pub struct Stats {
    pub steps: u64,
    pub holds: u64,
    pub settles: u64,
    pub spanning: u64,
    pub orphans: u64,
    pub repeats: u64,
    pub crashes: u64,
    pub torn_appends: u64,
    pub recoveries: u64,
    pub replayed_fresh: u64,
    pub ledger_duplicates: u64,
    pub ledger_conflicts: u64,
    pub unleased_uncollected: u64,
    pub grants_refused: u64,
    pub reaped: u64,
    pub leases_expired: u64,
    pub send_failures: u64,
    pub append_failures: u64,
}

impl Stats {
    pub fn add(&mut self, o: &Self) {
        let pairs = [
            (&mut self.steps, o.steps),
            (&mut self.holds, o.holds),
            (&mut self.settles, o.settles),
            (&mut self.spanning, o.spanning),
            (&mut self.orphans, o.orphans),
            (&mut self.repeats, o.repeats),
            (&mut self.crashes, o.crashes),
            (&mut self.torn_appends, o.torn_appends),
            (&mut self.recoveries, o.recoveries),
            (&mut self.replayed_fresh, o.replayed_fresh),
            (&mut self.ledger_duplicates, o.ledger_duplicates),
            (&mut self.ledger_conflicts, o.ledger_conflicts),
            (&mut self.unleased_uncollected, o.unleased_uncollected),
            (&mut self.grants_refused, o.grants_refused),
            (&mut self.reaped, o.reaped),
            (&mut self.leases_expired, o.leases_expired),
            (&mut self.send_failures, o.send_failures),
            (&mut self.append_failures, o.append_failures),
        ];
        for (mine, theirs) in pairs {
            *mine += theirs;
        }
    }
}

impl World {
    fn new_router(&self, id: usize, next: Seq) -> Router {
        Router {
            id,
            alive: true,
            // Call ids start past any earlier boot's, as the router derives them from its boot
            // time: a restarted router never reuses an id the ledger has already answered.
            book: LeaseBook::new(
                self.book_config,
                RouterInstance::new(1),
                self.now.saturating_add(1).saturating_mul(1 << 20),
            ),
            batcher: Batcher::new(self.batch_config, next),
            segments: Segments::new(self.segments_config, next),
            files: Vec::new(),
            open: Vec::new(),
            waiting: std::collections::VecDeque::new(),
            appending: None,
            sending: None,
        }
    }

    fn live(&self) -> u32 {
        self.routers.iter().filter(|r| r.alive).count() as u32
    }

    fn now(&self) -> UnixMillis {
        UnixMillis::new(self.now)
    }

    fn lease(&mut self, r: usize, customer: u64, forced: Option<u64>) {
        // A router hands its returns to the spool promptly; leases that only wait for that
        // would otherwise fill the customer's sixteen places.
        self.feed(r);
        let now = self.now();
        let book = &mut self.routers[r].book;
        let ask = match forced {
            Some(units) => {
                book.ask(Pot::cash(CustomerId::new(customer)), now).map(|call| (units, call))
            }
            None => book
                .want_more(Pot::cash(CustomerId::new(customer)), now)
                .map(|w| (w.amount.units().get(), w.call_id)),
        };
        let Some((want, call_id)) = ask else { return };
        let live = self.live();
        let lease = Lease { call_id, ..self.ledger.lease(r, customer, want, live) };
        let router = &mut self.routers[r];
        match router.book.grant(lease, now) {
            Granted::Accepted | Granted::Empty => {}
            Granted::Refused { give_back, reason } => {
                self.stats.grants_refused += 1;
                if std::env::var_os("WORLD_TRACE").is_some() {
                    println!(
                        "refused {reason:?} lease {lease:?} now {} high {}",
                        self.now, self.now_high
                    );
                }
                if let Some(record) = give_back {
                    // The lease is not in the book, so its return waits here for the queue.
                    router.waiting.push_back(Body::Return(record));
                }
            }
        }
    }

    /// Hold amounts for this world: mostly small enough to be funded, so runs go deep.
    fn hold_amount(b: &mut Bytes<'_>) -> u64 {
        match b.u8() % 16 {
            0 => 0,
            1 => u64::MAX,
            2 => b.u64(),
            _ => 1 + b.below(30),
        }
    }

    fn hold(&mut self, r: usize, b: &mut Bytes<'_>) {
        let id = if b.u8() % 6 == 0 {
            // a retry storm: an id that another router may be using right now
            1_000 + u128::from(b.below(8))
        } else {
            self.next_request += 1;
            10_000 + self.next_request
        };
        let meta = HoldMeta {
            request: request(id),
            customer: b.below(CUSTOMERS),
            amount: Self::hold_amount(b),
            card: b.u8(),
            promo: b.flag(),
            issue: 0,
        };
        let now = self.now();
        let router = &mut self.routers[r];
        // Rule R10: admission stops while the settlement queue has no place to promise.
        if !router.batcher.can_admit(router.book.holds_open()) {
            if std::env::var_os("WORLD_TRACE").is_some() {
                println!("hold cannot_admit");
            }
            return;
        }
        let ask = HoldRequest {
            request: meta.request,
            caller: caller(meta.customer),
            amount: charge(meta.amount),
            rate: card(meta.card),
            funding: meta.funding(),
            now,
        };
        match router.book.hold(ask) {
            Admission::Held(hold) => {
                self.stats.holds += 1;
                let meta = HoldMeta { issue: hold.terms().issue(), ..meta };
                router.open.push((hold, meta));
            }
            Admission::Insufficient { available } => {
                if std::env::var_os("WORLD_TRACE").is_some() {
                    let free = self.ledger.free.get(&meta.customer).copied().unwrap_or(0);
                    println!(
                        "hold insufficient amount {} avail {available:?} free {free}",
                        meta.amount
                    );
                }
                self.lease(r, meta.customer, None);
            }
            Admission::Refused(why) => {
                if std::env::var_os("WORLD_TRACE").is_some() {
                    println!("hold {why:?}");
                }
            }
        }
    }

    fn settle(&mut self, r: usize, b: &mut Bytes<'_>) {
        let now = self.now();
        let router = &mut self.routers[r];
        if router.open.is_empty() {
            return;
        }
        let index = b.below(router.open.len() as u64) as usize;
        let (hold, meta) = router.open.swap_remove(index);
        if b.u8() % 5 == 0 {
            let released = router.book.release(hold);
            // Unknown: the hold outlived its lease and was reaped (rule R6).
            assert!(matches!(released, Released::Freed | Released::Unknown));
            return;
        }
        let settlement = hold.settle(facts(slot(), provider(b.u8())), served(b));
        let outcome = router.book.settle(settlement, now);
        let Some(record) = outcome.record else {
            assert_eq!(outcome.path, SettlePath::Repeat);
            self.stats.repeats += 1;
            return;
        };
        self.stats.settles += 1;
        self.stats.spanning += u64::from(record.fields().parts[1].token != 0);
        self.stats.orphans += u64::from(outcome.path != SettlePath::Tracked);
        assert_eq!(record.request(), meta.request);
        self.produced.entry((meta.request, record.fields().attempt)).or_default().push(record);
        let body = Body::Settle(record);
        match outcome.path {
            SettlePath::Tracked => {
                let pushed = router.batcher.push_reserved(body, now);
                assert!(pushed.is_ok(), "R10: a settlement of an admitted hold always has a place");
            }
            // No place was reserved for an orphan: it waits for room.
            _ => router.waiting.push_back(body),
        }
    }

    /// Move returns and waiting orphans into the queue while there is spare room.
    fn feed(&mut self, r: usize) {
        let now = self.now();
        let router = &mut self.routers[r];
        // First in, first out, and before any return taken from the book afterwards: a record
        // must never reach the ledger after the final return of a lease it charges.
        while let Some(body) = router.waiting.pop_front() {
            if let Err(full) = router.batcher.push_spare(body, router.book.holds_open(), now) {
                router.waiting.push_front(*full.0);
                return;
            }
        }
        let mut out = Vec::new();
        while router.book.returns_pending() && router.batcher.can_admit(router.book.holds_open()) {
            out.clear();
            router.book.take_returns(1, &mut out);
            for record in &out {
                let pushed =
                    router.batcher.push_spare(Body::Return(*record), router.book.holds_open(), now);
                assert!(pushed.is_ok(), "room was checked");
            }
        }
    }

    fn poll(&mut self, r: usize) {
        let now = self.now();
        let router = &mut self.routers[r];
        match router.batcher.poll(now) {
            Action::Append(range) => router.appending = Some(range),
            Action::Send { range, .. } => router.sending = Some(range),
            Action::Idle { .. } => {}
        }
    }

    /// Write the records of the append in flight. `torn`: stop after that many bytes, as a
    /// crash in the middle of the write would.
    fn append(&mut self, r: usize, ok: bool, torn: Option<usize>) {
        let now = self.now();
        let router = &mut self.routers[r];
        let Some(range) = router.appending.take() else { return };
        Self::delete_acked(router);
        if !ok || router.segments.room() < range.count() {
            router.batcher.append_failed(range, now).unwrap();
            self.stats.append_failures += 1;
            return;
        }
        let records: Vec<SpoolRecord> = router.batcher.records(range).copied().collect();
        let mut budget = torn.unwrap_or(usize::MAX);
        for record in &records {
            let placed = router.segments.place(record.seq).expect("room was checked");
            if placed.opens_segment {
                let header = SegmentHeader { epoch: EPOCH, first_seq: placed.segment_first };
                router.files.push(header.to_bytes().to_vec());
            }
            let file = router.files.last_mut().expect("a segment is open");
            assert_eq!(file.len() as u64, placed.offset, "records are appended back to back");
            let bytes = record.to_bytes();
            let take = budget.min(RECORD_BYTES);
            file.extend_from_slice(&bytes[..take]);
            budget -= take;
            if take == RECORD_BYTES
                && let Body::Settle(settle) = record.body
            {
                self.spooled.insert((settle.request(), settle.fields().attempt));
            }
            if take < RECORD_BYTES {
                break;
            }
        }
        if torn.is_none() {
            router.batcher.append_done(range).unwrap();
        }
    }

    /// Delete the files the bookkeeping says are finished, and check each one really is: every
    /// record in it is at or below the ledger's acknowledgement.
    fn delete_acked(router: &mut Router) {
        while let Some(first) = router.segments.pop_deletable() {
            let file = router.files.remove(0);
            let mut last = None;
            let scanned = scan(&file, Mode::Strict, |record| last = Some(record.seq));
            assert_eq!(scanned.header.map(|h| h.first_seq), Ok(first), "the oldest file goes");
            assert_eq!(scanned.verdict(), Verdict::Clean);
            assert!(last.is_some_and(|seq| seq <= router.batcher.acked()), "unacknowledged file");
        }
    }

    fn send(&mut self, r: usize, arrives: bool, answered: bool) {
        let now = self.now();
        let router = &mut self.routers[r];
        let Some(range) = router.sending.take() else { return };
        if arrives {
            let records: Vec<SpoolRecord> = router.batcher.records(range).copied().collect();
            let mut sink = LedgerFor { ledger: &mut self.ledger, router: r };
            for record in &records {
                sink.apply(EPOCH, record);
            }
        }
        if arrives && answered {
            router.batcher.send_done(range).unwrap();
            router.segments.ack(range.last);
            Self::delete_acked(router);
        } else {
            router.batcher.send_failed(range, now).unwrap();
            self.stats.send_failures += 1;
        }
    }

    fn crash(&mut self, r: usize, b: &mut Bytes<'_>) {
        if !self.routers[r].alive {
            return;
        }
        if self.routers[r].appending.is_some() {
            // the kill lands in the middle of a write
            let torn = usize::from(b.u16()) % (3 * RECORD_BYTES);
            self.append(r, true, Some(torn));
            self.stats.torn_appends += 1;
        }
        let router = &mut self.routers[r];
        router.alive = false;
        self.stats.crashes += 1;
        // Everything in memory is gone: the book, the queue, the open holds, the waiting list.
        router.open.clear();
        router.waiting.clear();
        router.appending = None;
        router.sending = None;
    }

    /// Rebuild a dead router: replay its spool into the ledger, let the ledger close its old
    /// leases, start a fresh book and a fresh segment.
    fn recover(&mut self, r: usize) {
        if self.routers[r].alive {
            return;
        }
        let acked = Seq::new(self.ledger.applied.get(&(r, EPOCH)).copied().unwrap_or(0));
        let mut next = acked.get() + 1;
        let files = std::mem::take(&mut self.routers[r].files);
        for file in &files {
            let mut sink = LedgerFor { ledger: &mut self.ledger, router: r };
            let replayed = replay(file, Mode::Salvage, acked, &mut sink);
            assert!(replayed.scan.header.is_ok(), "a header is written whole or not at all here");
            self.stats.replayed_fresh += replayed.fresh;
            next = next.max(replayed.scan.next_seq.get());
        }
        self.ledger.close_router(r);
        self.ledger.check();
        self.stats.recoveries += 1;
        self.routers[r] = self.new_router(r, Seq::new(next));
    }

    fn step(&mut self, b: &mut Bytes<'_>) {
        let r = b.below(ROUTERS as u64) as usize;
        let op = b.u8() % 32;
        if !self.routers[r].alive {
            if op < 16 {
                self.recover(r);
            }
            return;
        }
        match op {
            0 => self.ledger.deposit(b.below(CUSTOMERS), b.amount()),
            1 => self.lease(r, b.below(CUSTOMERS), Some(b.amount())),
            2 => self.lease(r, b.below(CUSTOMERS), None),
            3..=11 => self.hold(r, b),
            12..=18 => self.settle(r, b),
            19 => {
                let _unused =
                    self.routers[r].book.give_back(Pot::cash(CustomerId::new(b.below(CUSTOMERS))));
            }
            20 => {
                let now = self.now();
                let swept = self.routers[r].book.expire(now);
                self.stats.reaped += u64::from(swept.holds_reaped);
                self.stats.leases_expired += u64::from(swept.leases_expired);
            }
            21 | 22 => self.feed(r),
            23 | 24 => self.poll(r),
            25 => self.append(r, true, None),
            26 => self.append(r, b.flag(), None),
            27 => self.send(r, true, true),
            28 => self.send(r, b.flag(), false),
            29 => self.now = self.now.saturating_add(b.below(20)),
            // the routers' clock steps back; the ledger's (the highest time seen) does not
            30 => self.now = self.now.saturating_sub(b.below(40)),
            _ => self.crash(r, b),
        }
        self.now_high = self.now_high.max(self.now);
    }

    fn check(&self) {
        self.ledger.check();
        for router in self.routers.iter().filter(|r| r.alive) {
            router.book.debug_check();
            router.batcher.debug_check();
            router.segments.debug_check();
            let reserved = u64::from(router.batcher.queued()) + u64::from(router.book.holds_open());
            assert!(reserved <= u64::from(self.batch_config.queue_max), "R10");
        }
    }

    /// Stop the world gently: close or abandon every hold, return every lease, flush every
    /// queue, recover every dead router. Then nothing may be open anywhere.
    fn wind_down(&mut self, abandon: bool) {
        for r in 0..ROUTERS {
            self.recover(r);
            let now = self.now();
            let router = &mut self.routers[r];
            let open = std::mem::take(&mut router.open);
            if !abandon {
                for (hold, _) in open {
                    let _freed_or_reaped = router.book.release(hold);
                }
            }
            for customer in 0..CUSTOMERS {
                let _unused = router.book.give_back(Pot::cash(CustomerId::new(customer)));
            }
            let _swept = router.book.expire(now);
        }
        if abandon {
            // Holds nobody will ever close: rule R6 must return them once their leases are
            // overdue.
            let far = self.now_high + LEASE_MILLIS + self.book_config.drain_millis_max + 1;
            self.now = far;
            for router in &mut self.routers {
                let swept = router.book.expire(UnixMillis::new(far));
                assert_eq!(router.book.holds_open(), 0, "R6: a hold leaked: {swept:?}");
            }
        }
        for r in 0..ROUTERS {
            self.flush(r);
        }
        self.check();
        self.final_checks(abandon);
    }

    fn flush(&mut self, r: usize) {
        self.routers[r].batcher.flush();
        let mut steps = 0;
        loop {
            steps += 1;
            if steps >= 20_000 {
                let router = &self.routers[r];
                panic!(
                    "router {r} never drained: waiting {} returns {} holds {} batcher {:?}",
                    router.waiting.len(),
                    router.book.returns_pending(),
                    router.book.holds_open(),
                    router.batcher,
                );
            }
            self.feed(r);
            let router = &mut self.routers[r];
            let done = router.waiting.is_empty()
                && !router.book.returns_pending()
                && router.batcher.queued() == 0;
            if done {
                break;
            }
            self.append(r, true, None);
            self.send(r, true, true);
            let router = &mut self.routers[r];
            match router.batcher.poll(UnixMillis::new(self.now)) {
                Action::Append(range) => {
                    router.appending = Some(range);
                    self.append(r, true, None);
                }
                Action::Send { range, .. } => {
                    router.sending = Some(range);
                    self.send(r, true, true);
                }
                Action::Idle { wake_at } => {
                    self.now = wake_at.map_or(self.now + 1, |at| at.get().max(self.now + 1));
                }
            }
        }
    }

    fn final_checks(&self, abandon: bool) {
        for ((router, customer, token), row) in &self.ledger.rows {
            assert!(
                !row.open && row.amount == 0,
                "lease {token} of router {router} for customer {customer} is still open: {row:?}"
            );
        }
        for customer in 0..CUSTOMERS {
            let free = u128::from(self.ledger.free.get(&customer).copied().unwrap_or(0));
            let charged = self.ledger.collected.get(&customer).copied().unwrap_or(0);
            let deposits = self.ledger.deposits.get(&customer).copied().unwrap_or(0);
            assert_eq!(free + charged, deposits, "at rest: balance + charged == deposits");
        }
        // No charge lost: everything that reached a spool is in the ledger.
        for request in &self.spooled {
            assert!(self.ledger.charges.contains_key(request), "{request:?} was spooled and lost");
        }
        // None invented, none doubled: one charge per request id, and it is one a router made.
        for (request, (stored, collected)) in &self.ledger.charges {
            let made = self.produced.get(request).expect("the ledger charged what no router did");
            assert!(made.contains(stored));
            assert!(*collected <= stored.fields().charged.units().get());
            if stored.leased().units().get() > 0 {
                assert_eq!(*collected, stored.fields().charged.units().get());
            }
        }
        if !abandon {
            for router in &self.routers {
                assert_eq!(router.book.holds_open(), 0);
            }
        }
    }
}

pub fn run(data: &[u8]) {
    run_inner(data, None);
}

pub fn run_stats(data: &[u8]) -> Stats {
    run_inner(data, None).1
}

/// The same run with one router killed just before step `crash_step`, whatever it was doing
/// (an append in flight is torn). Returns false when the run has fewer steps than that.
pub fn run_crashing_at(data: &[u8], crash_step: usize) -> bool {
    run_inner(data, Some(crash_step)).0 > crash_step
}

fn run_inner(data: &[u8], crash_step: Option<usize>) -> (usize, Stats) {
    let mut b = Bytes::new(data);
    let book_config = BookConfig {
        holds_max: 2 + b.below(12) as u32,
        customers_max: 4,
        settled_recent_max: b.below(6) as u32,
        expiry_margin_millis: b.below(3),
        drain_millis_max: b.below(25),
        // The world's ledger answers every call: nothing is retired here (the book model
        // covers retirement).
        call_timeout_millis: u64::MAX,
        sizing: Sizing {
            window_millis: 1 + b.below(8),
            horizon_windows: 1 + b.below(3) as u32,
            floor_units: b.below(20),
            ceiling_units: 20 + b.below(200),
            refill_divisor: 1 + b.below(3) as u32,
            idle_millis: 1 + b.below(40),
            ask_interval_millis: b.below(4),
        },
    };
    let per_segment = 1 + b.below(6) as u32;
    let batch_config = BatchConfig {
        queue_max: book_config.holds_max + 1 + b.below(8) as u32,
        append_records_max: 1 + b.below(u64::from(per_segment)) as u32,
        batch_records_max: 1 + b.below(5) as u32,
        batch_age_millis_max: b.below(6),
        retry_base_millis: b.below(4),
        retry_max_millis: 4 + b.below(20),
    };
    let segments_config =
        SegmentsConfig { segment_records_max: per_segment, segments_max: 2 + b.below(3) as u32 };
    let abandon = b.flag();
    let mut world = World {
        ledger: Ledger::default(),
        routers: Vec::new(),
        book_config,
        batch_config,
        segments_config,
        now: 0,
        now_high: 0,
        next_request: 0,
        produced: BTreeMap::new(),
        spooled: BTreeSet::new(),
        stats: Stats::default(),
    };
    for id in 0..ROUTERS {
        let router = world.new_router(id, Seq::FIRST);
        world.routers.push(router);
    }
    // Most runs start with money in the wallets, so the steps that follow have something to do.
    for customer in 0..CUSTOMERS {
        world.ledger.deposit(customer, b.below(200));
    }
    let mut steps = 0;
    while !b.done() && steps < 500 {
        if crash_step == Some(steps) {
            let torn = [(steps % 251) as u8, (steps % 7) as u8];
            world.crash(steps % ROUTERS, &mut Bytes::new(&torn));
        }
        steps += 1;
        world.step(&mut b);
        world.check();
    }
    world.wind_down(abandon);
    world.stats.steps = steps as u64;
    world.stats.ledger_duplicates = world.ledger.duplicates;
    world.stats.ledger_conflicts = world.ledger.conflicts;
    world.stats.unleased_uncollected = u64::from(world.ledger.uncollected > 0);
    (steps, world.stats)
}
