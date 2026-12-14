//! [`Wallet`]: a router's local money as one value: its leases and open holds (the
//! [`LeaseBook`]), the queue of records on their way to the spool and the ledger (the
//! [`Batcher`]), and the line of records that wait for a spare place in that queue.
//!
//! Nothing here does I/O, takes a lock or reads a clock. The caller appends the records `poll`
//! names to its spool files, sends the batches to the ledger, and reports back.
//!
//! The rules that tie the book to the queue live here and nowhere else:
//!
//! - **Admission (R10).** A hold is admitted only while the queue can promise its settlement a
//!   place: `queued + open holds` is below the queue's size. A record waits only while no spare
//!   place is free, and then no hold is admitted either: losers' rows and recovered records hold
//!   admission back exactly as queued records do.
//! - **Reserved and spare places.** The settlement of an open hold takes the place its hold
//!   reserved. Every other record took no place when it was made: an orphan settlement (R8), a
//!   hedge loser's row, a recovered settlement and the return of a refused grant go to the waiting
//!   line and enter the queue only through a spare place.
//! - **One order (R7).** The line is first in, first out, and no return is taken from the book
//!   while the line is not empty: a record never reaches the ledger after the final return of a
//!   lease it charges (corner case 63). A return stays in the book until there is room.
//! - **The line is bounded.** A producer that finds it full is told [`NoRoom`] before anything
//!   changed: it keeps its record, waits and calls again. Nothing is ever dropped.
//! - **A place is a sequence number too.** A record enters the line only while a number is left for
//!   it beyond those promised to open holds and to the records already waiting, so whatever the
//!   wallet took can be queued. Once the numbers are spent ([`Wallet::spent`]) `NoRoom` does not
//!   end by waiting: this wallet delivers what it has, and a new boot starts a new spool.
//! - **Fed at once.** Every call that can free a place moves waiting records into the queue before
//!   it comes back, so no record waits for the writer to wake.
//! - **Returns by the sweep.** The book's returns enter the queue on the periodic sweep
//!   ([`Wallet::tick`]), on [`Wallet::give_back`] and on every `poll` once flushing, never on a
//!   settlement: a draining lease then goes back in one return a sweep, however many of its holds
//!   ended meanwhile. Each return is a ledger call of its own; taken at every call they were one a
//!   settlement, and at 3,000 streams the ledger fell tens of seconds behind (issue 05 of `deepen`:
//!   6,765 returns in a run where sweeps make about 200).
//! - **Durable is told by ticket (ADR 0025).** A settlement gets a [`Ticket`] whether it was queued
//!   or waits; [`Wallet::durable`] says which tickets are on disk. A repeated settlement makes no
//!   record, and gets a ticket for the first one's while that is not on disk.
//! - **One clock (R9).** Every time the wallet is shown, the book is shown, whatever the call then
//!   does: a refused hold, a full line or a writer's failed append moves the book's clock as an
//!   admitted hold does.
//! - **Only this router's records.** Every record in the queue names this router: the ledger
//!   refuses a whole spool that holds another's. A recovered record that names another router is
//!   not taken ([`Recovered::NotOurs`]).

use std::collections::{BTreeSet, VecDeque};

use sn46_types::ids::{AttemptNo, RequestId, RouterInstance, UnixMillis};
use sn46_types::money::Lease;
use sn46_types::outcome::Settlement;
use sn46_types::units::Charge;

use crate::batch::{Action, BatchConfig, Batcher, Range, Unexpected};
use crate::book::{
    Admission, BookConfig, Expired, Granted, Hold, HoldRefusal, HoldRequest, LeaseAsk, LeaseBook,
    Pot, Released, SettleOutcome, SettlePath,
};
use crate::record::{Body, Seq, SettlementRecord, SpoolRecord};

/// Returns moved from the book into the queue by one sweep, so no call is long because many
/// leases ended at once. The rest follow on the next sweep.
const RETURNS_PER_FEED_MAX: u32 = 256;

/// The limits of one wallet. Passed explicitly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WalletConfig {
    pub book: BookConfig,
    pub batch: BatchConfig,
    /// Records that may wait for a spare place in the queue at once.
    pub waiting_max: u32,
}

/// The waiting line is full, or no sequence number is left for one more record
/// ([`Wallet::spent`]). Nothing changed: keep the record, wait until a place frees (an append
/// or a batch ended, a hold closed) and call again.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("the waiting line is full")]
pub struct NoRoom;

/// Why a settlement did not go the usual way.
#[derive(Debug, thiserror::Error)]
pub enum SettleError {
    /// As [`NoRoom`]: nothing changed, and the settlement comes back to be offered again.
    #[error("the waiting line is full")]
    NoRoom(Box<Settlement>),
    /// The hold was settled, but the place it reserved in the queue was taken: rule R10 was
    /// broken, which the wallet itself keeps, so this is a fault of this crate. The record is not
    /// lost: it waits like an orphan's, and its ticket is in the result.
    #[error("a reserved place in the queue was taken")]
    PlaceTaken(Box<Settling>),
}

/// A claim on "this record is on disk". It outlives the waiting line: a record that waited gets
/// its sequence number later, and the ticket still names it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ticket(Line);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Line {
    /// Queued at once, under this sequence number.
    Queued(u64),
    /// Went through the waiting line, as its entry of this number.
    Waited(u64),
    /// A repeat's: every record made before it, up to these numbers in the two lines. The
    /// first settlement's record is one of them.
    Before { seq: u64, waited: u64 },
}

/// How far the spool has synced, in both lines. Tickets are judged against it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Durable {
    seq: u64,
    waited: u64,
}

impl Durable {
    /// Whether the ticket's record is synced to the spool.
    pub const fn covers(&self, ticket: Ticket) -> bool {
        match ticket.0 {
            Line::Queued(seq) => seq <= self.seq,
            Line::Waited(number) => number <= self.waited,
            Line::Before { seq, waited } => seq <= self.seq && waited <= self.waited,
        }
    }
}

/// What a settlement did. The record is here so the caller sees what was produced; the wallet
/// has already queued it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Settling {
    pub outcome: SettleOutcome,
    /// `None` only for a repeat (it made no record) whose first settlement's record is on disk.
    pub ticket: Option<Ticket>,
}

/// The waiting line, to read: with `acked` and `queued`, enough for a caller to keep the age of
/// every record the ledger has not acknowledged, waiting or queued.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LineView {
    /// Records waiting for a spare place in the queue now.
    pub waiting: u32,
    /// Records that ever entered the line. They leave it in the order they entered, so the
    /// `entered - waiting` oldest have left.
    pub entered: u64,
    /// The sequence number the record that left the line last was queued under, while the spool
    /// has not synced it. Records that left in one call were queued one after another: they
    /// hold the numbers up to this one.
    pub last_placed: Option<Seq>,
}

/// What `insert_recovered` did.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Recovered {
    Taken,
    /// A record for the same request and attempt is already on its way to the ledger.
    Duplicate,
    /// The record names another router: nothing was queued. A proxy answers a router only with
    /// that router's own attempts, so the proxy that gave this one broke that rule; the attempt
    /// is settled by the router it names.
    NotOurs,
}

#[derive(Debug, Clone, Copy)]
struct Waiting {
    number: u64,
    body: Body,
}

/// A record that waited, now queued under `seq` and not yet synced.
#[derive(Debug, Clone, Copy)]
struct Placed {
    number: u64,
    seq: u64,
}

/// See the module comment.
#[derive(Debug)]
pub struct Wallet {
    /// This router: the only one whose records enter the queue.
    router: RouterInstance,
    book: LeaseBook,
    batcher: Batcher,
    waiting_max: u32,
    queue_max: u32,
    /// Records without a reserved place, oldest first.
    waiting: VecDeque<Waiting>,
    /// The number the next waiting record gets. From 1; they only rise.
    next_number: u64,
    /// By rising number and rising sequence number. At most the queue's size.
    placed: VecDeque<Placed>,
    /// Every waiting record up to this number is synced to the spool.
    durable_waited: u64,
    /// Recovered settlements the ledger has not acknowledged, by request and attempt.
    recovering: BTreeSet<(RequestId, AttemptNo)>,
    /// Shutdown: every poll sends what is durable without waiting for a batch to fill.
    flushing: bool,
}

impl Wallet {
    /// `first_call` as for [`LeaseBook::new`], `next` as for [`Batcher::new`].
    pub fn new(config: WalletConfig, router: RouterInstance, first_call: u64, next: Seq) -> Self {
        debug_assert!(config.waiting_max > 0, "an orphan settlement needs somewhere to wait");
        Self {
            router,
            book: LeaseBook::new(config.book, router, first_call),
            batcher: Batcher::new(config.batch, next),
            waiting_max: config.waiting_max,
            queue_max: config.batch.queue_max,
            waiting: VecDeque::new(),
            next_number: 1,
            placed: VecDeque::new(),
            durable_waited: 0,
            recovering: BTreeSet::new(),
            flushing: false,
        }
    }

    /// Records and open holds a sequence number is promised to.
    fn promised(&self) -> u64 {
        u64::from(self.book.holds_open()).saturating_add(self.waiting.len() as u64)
    }

    /// Whether one more record may enter the waiting line: it has room, and a sequence number
    /// is left for the record beyond those promised.
    fn line_full(&self) -> bool {
        self.waiting.len() >= self.waiting_max as usize || self.spent()
    }

    /// The sequence numbers are spent: every one left is promised to an open hold or a waiting
    /// record, so [`NoRoom`] does not end when a place frees, only if a hold closes without a
    /// record. Returns still in the book stay there, and `idle` is not reached. The caller ends
    /// this wallet (shutdown delivers what is queued) and starts a new one at sequence number 1.
    pub fn spent(&self) -> bool {
        self.batcher.numbers_left() <= self.promised()
    }

    /// Put a record at the end of the waiting line.
    fn wait(&mut self, body: Body) -> Ticket {
        let number = self.next_number;
        debug_assert!(self.waiting.back().is_none_or(|last| last.number < number));
        self.next_number = self.next_number.saturating_add(1);
        self.waiting.push_back(Waiting { number, body });
        Ticket(Line::Waited(number))
    }

    /// The ticket of a repeated settlement. Which record the first one made is not kept: the
    /// repeat waits for every record made before it, and for none when all are on disk.
    fn repeat_ticket(&self) -> Option<Ticket> {
        let seq = self.batcher.acked().get().saturating_add(u64::from(self.batcher.queued()));
        let ticket = Ticket(Line::Before { seq, waited: self.next_number.saturating_sub(1) });
        debug_assert!(
            seq >= self.batcher.durable().get(),
            "nothing is durable that was not queued"
        );
        (!self.durable().covers(ticket)).then_some(ticket)
    }

    /// Move what waits in the line into the queue, in order, while it has spare places.
    fn feed(&mut self, now: UnixMillis) {
        self.book.see(now);
        while !self.waiting.is_empty() {
            if !self.batcher.can_admit(self.book.holds_open()) {
                return;
            }
            let Some(front) = self.waiting.pop_front() else { break };
            match self.batcher.push_spare(front.body, self.book.holds_open(), now) {
                Ok(seq) => self.placed.push_back(Placed { number: front.number, seq: seq.get() }),
                Err(full) => {
                    debug_assert!(false, "a spare place was free, and it has a number");
                    self.waiting.push_front(Waiting { number: front.number, body: *full.0 });
                    return;
                }
            }
        }
    }

    /// [`Wallet::feed`], then the book's returns while places are spare, only once the line is
    /// empty (R7). The sweep's work: see the module comment.
    fn feed_returns(&mut self, now: UnixMillis) {
        self.feed(now);
        if !self.waiting.is_empty() {
            return;
        }
        let mut returns = Vec::new();
        let mut taken = 0u32;
        while taken < RETURNS_PER_FEED_MAX
            && self.book.returns_pending()
            && self.batcher.can_admit(self.book.holds_open())
        {
            let _ = self.book.take_returns(1, &mut returns);
            let Some(back) = returns.pop() else {
                debug_assert!(false, "a pending return was not handed out");
                return;
            };
            let pushed = self.batcher.push_spare(Body::Return(back), self.book.holds_open(), now);
            if let Err(full) = pushed {
                debug_assert!(false, "a spare place was free, and it has a number");
                // The book counts it as returned, so it must not be lost: it waits, and being
                // alone in the line it is still ahead of every later return.
                let _ = self.wait(*full.0);
                return;
            }
            taken = taken.saturating_add(1);
        }
    }

    /// Set money aside for one request, while its settlement can be promised a place (R10).
    pub fn hold(&mut self, ask: HoldRequest) -> Admission {
        self.book.see(ask.now);
        if !self.batcher.can_admit(self.book.holds_open()) {
            return Admission::Refused(HoldRefusal::NoSettlementPlace);
        }
        let now = ask.now;
        let admission = self.book.hold(ask);
        self.feed(now);
        admission
    }

    /// Take a lease the ledger granted, which the caller received at `received` (`now` on the
    /// first offer). The return of a refused one is queued here: the caller has nothing to
    /// append. On [`NoRoom`] the book has not taken the lease, only noted its call as unshown
    /// ([`LeaseBook::hold_call`]): keep it with its `received` and offer it again. Its lifetime
    /// counts from `received` (O3), so one kept past its lifetime is refused and goes back whole.
    pub fn grant(
        &mut self,
        lease: Lease,
        received: UnixMillis,
        now: UnixMillis,
    ) -> Result<Granted, NoRoom> {
        self.book.see(now);
        if self.line_full() {
            // Remembered until it is shown: the book may retire its call meanwhile.
            self.book.hold_call(&lease, now);
            return Err(NoRoom);
        }
        let granted = self.book.grant_received(lease, received, now);
        if let Granted::Refused { give_back: Some(back), .. } = granted {
            let _ = self.wait(Body::Return(back));
        }
        self.feed(now);
        Ok(granted)
    }

    /// Close a request that produced output. The settlement of an open hold always succeeds;
    /// an orphan needs room in the waiting line.
    pub fn settle(
        &mut self,
        settlement: Settlement,
        now: UnixMillis,
    ) -> Result<Settling, SettleError> {
        self.book.see(now);
        if self.line_full() && self.book.is_orphan(&settlement) {
            return Err(SettleError::NoRoom(Box::new(settlement)));
        }
        let outcome = self.book.settle(settlement, now);
        let Some(record) = outcome.record else {
            debug_assert_eq!(outcome.path, SettlePath::Repeat);
            return Ok(Settling { outcome, ticket: self.repeat_ticket() });
        };
        let body = Body::Settle(record);
        let mut taken = false;
        let ticket = if outcome.path == SettlePath::Tracked {
            match self.batcher.push_reserved(body, now) {
                Ok(seq) => Ticket(Line::Queued(seq.get())),
                Err(full) => {
                    taken = true;
                    self.wait(*full.0)
                }
            }
        } else {
            self.wait(body)
        };
        self.feed(now);
        let settling = Settling { outcome, ticket: Some(ticket) };
        if taken {
            return Err(SettleError::PlaceTaken(Box::new(settling)));
        }
        Ok(settling)
    }

    /// The row of a hedge's losing attempt (ADR 0014). It had no hold of its own, so it waits
    /// for a spare place. Never `PlaceTaken`.
    pub fn settle_loser(
        &mut self,
        settlement: Settlement,
        now: UnixMillis,
    ) -> Result<Settling, SettleError> {
        self.book.see(now);
        if self.line_full() {
            return Err(SettleError::NoRoom(Box::new(settlement)));
        }
        let outcome = self.book.settle_loser(settlement, now);
        debug_assert_eq!(outcome.path, SettlePath::HedgeLoser);
        debug_assert!(outcome.record.is_some(), "a loser's row is always a record");
        let ticket = outcome.record.map(|record| self.wait(Body::Settle(record)));
        self.feed(now);
        Ok(Settling { outcome, ticket })
    }

    /// A settlement rebuilt from a proxy's completion memory. Asking the proxies again before
    /// the ledger has the record brings the same one back: it is taken once. One that names
    /// another router is not taken at all.
    pub fn insert_recovered(
        &mut self,
        record: SettlementRecord,
        now: UnixMillis,
    ) -> Result<Recovered, NoRoom> {
        debug_assert!(record.fields().recovered, "only for records rebuilt by recovery");
        self.book.see(now);
        if record.fields().router != self.router {
            return Ok(Recovered::NotOurs);
        }
        let key = (record.request(), record.fields().attempt);
        if self.recovering.contains(&key) {
            return Ok(Recovered::Duplicate);
        }
        if self.line_full() {
            return Err(NoRoom);
        }
        self.recovering.insert(key);
        let _ = self.wait(Body::Settle(record));
        self.feed(now);
        Ok(Recovered::Taken)
    }

    /// Close a request that produced no output: all of its hold is free again.
    pub fn release(&mut self, hold: Hold, now: UnixMillis) -> Released {
        let released = self.book.release(hold);
        self.feed(now);
        released
    }

    /// As [`LeaseBook::abandon`].
    pub fn abandon(&mut self, request: RequestId, now: UnixMillis) -> Released {
        let released = self.book.abandon(request);
        self.feed(now);
        released
    }

    /// As [`LeaseBook::give_back`]; the returns are queued here as places allow.
    pub fn give_back(&mut self, pot: Pot, now: UnixMillis) -> Charge {
        let unused = self.book.give_back(pot);
        self.feed_returns(now);
        unused
    }

    /// As [`LeaseBook::want_more`]; nothing while the waiting line is full: no hold is admitted
    /// then (R10), and a grant could not be shown.
    pub fn want_more(&mut self, pot: Pot, now: UnixMillis) -> Option<LeaseAsk> {
        if self.line_full() {
            self.book.see(now);
            return None;
        }
        self.book.want_more(pot, now)
    }

    /// As [`LeaseBook::ask`]; nothing while the waiting line is full, as `want_more`.
    pub fn ask(&mut self, pot: Pot, now: UnixMillis) -> Option<u64> {
        if self.line_full() {
            self.book.see(now);
            return None;
        }
        self.book.ask(pot, now)
    }

    /// As [`LeaseBook::below_floor`].
    pub fn below_floor(&mut self, pot: Pot, call_id: u64, now: UnixMillis) -> bool {
        self.book.see(now);
        self.book.below_floor(pot, call_id, now)
    }

    /// The periodic sweep ([`LeaseBook::expire`]); what it frees is queued as places allow.
    pub fn tick(&mut self, now: UnixMillis) -> Expired {
        let expired = self.book.expire(now);
        self.feed_returns(now);
        expired
    }

    /// What the writer should do next ([`Batcher::poll`]).
    pub fn poll(&mut self, now: UnixMillis) -> Action {
        if self.flushing {
            self.feed_returns(now);
            self.batcher.flush();
        } else {
            self.feed(now);
        }
        self.batcher.poll(now)
    }

    /// The records of a range `poll` named, to write or send.
    pub fn records(&self, range: Range) -> impl Iterator<Item = &SpoolRecord> {
        self.batcher.records(range)
    }

    /// The append in flight is on disk and synced: its tickets are durable.
    pub fn append_done(&mut self, range: Range) -> Result<(), Unexpected> {
        self.batcher.append_done(range)?;
        let durable = self.batcher.durable().get();
        while let Some(front) = self.placed.front().copied()
            && front.seq <= durable
        {
            debug_assert!(front.number > self.durable_waited, "waiting numbers only rise");
            self.durable_waited = front.number;
            self.placed.pop_front();
        }
        debug_assert!(self.placed.front().is_none_or(|next| next.seq > durable));
        Ok(())
    }

    /// As [`Batcher::append_failed`].
    pub fn append_failed(&mut self, range: Range, now: UnixMillis) -> Result<(), Unexpected> {
        self.book.see(now);
        self.batcher.append_failed(range, now)
    }

    /// The ledger has the batch in flight: its records leave memory and free their places.
    pub fn send_done(&mut self, range: Range, now: UnixMillis) -> Result<(), Unexpected> {
        // Shown first, as by every call: an unexpected report still carries the time (R9).
        self.book.see(now);
        let mut recovered = Vec::new();
        if !self.recovering.is_empty() {
            for record in self.batcher.records(range) {
                if let Body::Settle(settle) = record.body
                    && settle.fields().recovered
                {
                    recovered.push((settle.request(), settle.fields().attempt));
                }
            }
        }
        self.batcher.send_done(range)?;
        for key in recovered {
            let known = self.recovering.remove(&key);
            debug_assert!(known, "a recovered record in the queue was taken here");
        }
        self.feed(now);
        Ok(())
    }

    /// As [`Batcher::send_failed`].
    pub fn send_failed(&mut self, range: Range, now: UnixMillis) -> Result<(), Unexpected> {
        self.book.see(now);
        self.batcher.send_failed(range, now)
    }

    /// Shutdown: from now on what is durable is sent without waiting for a batch to fill.
    pub const fn flush(&mut self) {
        self.flushing = true;
    }

    /// How far the spool has synced. A stream's end may be sent once this covers its ticket.
    pub const fn durable(&self) -> Durable {
        Durable { seq: self.batcher.durable().get(), waited: self.durable_waited }
    }

    /// Everything at or below this is in the ledger.
    pub const fn acked(&self) -> Seq {
        self.batcher.acked()
    }

    /// Records queued that the ledger has not acknowledged.
    pub fn queued(&self) -> u32 {
        self.batcher.queued()
    }

    /// The waiting line, to read.
    pub fn line(&self) -> LineView {
        LineView {
            waiting: u32::try_from(self.waiting.len()).unwrap_or(u32::MAX),
            entered: self.next_number.saturating_sub(1),
            last_placed: self.placed.back().map(|placed| Seq::new(placed.seq)),
        }
    }

    /// Nothing is left to deliver: no record waits, the book has no return to hand out, and the
    /// ledger has acknowledged everything queued.
    pub fn idle(&self) -> bool {
        self.waiting.is_empty() && !self.book.returns_pending() && self.batcher.queued() == 0
    }

    /// The book, to read: what is available, open, leased, counted.
    pub const fn book(&self) -> &LeaseBook {
        &self.book
    }

    /// Every invariant, in full. Linear in customers and open holds: for tests and fuzzers.
    pub fn debug_check(&self) {
        self.book.debug_check();
        self.batcher.debug_check();
        debug_assert!(self.waiting.len() <= self.waiting_max as usize, "the line is bounded");
        let spare = self.batcher.can_admit(self.book.holds_open());
        debug_assert!(self.waiting.is_empty() || !spare, "nothing waits beside a spare place");
        let promised =
            u64::from(self.batcher.queued()).saturating_add(self.book.holds_open().into());
        debug_assert!(promised <= u64::from(self.queue_max), "R10: every open hold has a place");
        let durable = self.batcher.durable().get();
        let mut number = self.durable_waited;
        let mut seq = durable;
        for placed in &self.placed {
            debug_assert!(placed.number > number, "placed in the order they waited");
            debug_assert!(placed.seq > seq, "a synced record is no longer tracked");
            (number, seq) = (placed.number, placed.seq);
        }
        for waiting in &self.waiting {
            debug_assert!(waiting.number > number, "first in, first out");
            number = waiting.number;
        }
        debug_assert!(number < self.next_number);
    }
}
