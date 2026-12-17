//! The batch writer as a state machine: records in, spool appends and ledger batches out.
//!
//! A record goes through three states, and the three counters say where everything is:
//!
//! ```text
//!   acked            durable            next
//!     |  in the ledger  |  in the spool,   |  in memory,
//!     |                 |  not the ledger  |  not yet in the spool
//! ```
//!
//! `poll` says what to do next; the caller does the I/O and reports back. One append and one
//! batch can be in flight at a time, so nothing is ever reordered: an append always starts at
//! `durable + 1`, a batch always at `acked + 1`. A failed batch is sent again with the same first
//! record after a bounded, growing wait. Only durable records are sent, so the ledger never
//! knows a sequence number that a crash could take back.
//!
//! **Backpressure (rule R10).** The queue is bounded, and a stream that already ran cannot be
//! refused its settlement. So the refusal happens earlier, at admission: `can_admit` answers no
//! while `queued + holds in flight` would not fit, which reserves a place for the settlement of
//! every hold already open. `push` then cannot fail for them (fuzzed, targets `batcher` and
//! `crash_recover`). Records that had no hold (a return, an orphan settlement) go through
//! `push_spare`, which never takes a reserved place: a return simply stays in the book until
//! there is room, and an orphan settlement waits in the wallet's first-in-first-out line
//! ([`crate::wallet`]).

use std::collections::VecDeque;

use sn46_types::ids::UnixMillis;

use crate::record::{Body, Seq, SpoolRecord};

/// The highest sequence number a record may carry (see [`Batcher::numbers_left`]): the ledger
/// stores a record's number as a signed 64-bit integer, so none above `i64::MAX` is ever given.
pub const LAST_SEQ: u64 = i64::MAX.unsigned_abs();

/// Limits and timings of the writer. Passed explicitly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BatchConfig {
    /// Records in memory that the ledger has not acknowledged.
    pub queue_max: u32,
    /// Records in one spool append (one fsync).
    pub append_records_max: u32,
    /// Records in one ledger batch.
    pub batch_records_max: u32,
    /// A durable record waits at most this long for a batch to fill.
    pub batch_age_millis_max: u64,
    /// The first wait after a failure; doubles each time.
    pub retry_base_millis: u64,
    /// The longest wait after a failure.
    pub retry_max_millis: u64,
}

impl BatchConfig {
    /// The prototype's batch of 1,000 (experiment G: one writer inserts 12,000 to 31,000 rows a
    /// second), a 20 ms linger, and room for 100,000 unacknowledged records (24 MB).
    pub const RECOMMENDED: Self = Self {
        queue_max: 100_000,
        append_records_max: 1_000,
        batch_records_max: 1_000,
        batch_age_millis_max: 20,
        retry_base_millis: 50,
        retry_max_millis: 5_000,
    };
}

/// A run of consecutive records, both ends included.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Range {
    pub first: Seq,
    pub last: Seq,
}

impl Range {
    pub fn count(&self) -> u64 {
        debug_assert!(self.first <= self.last);
        self.last.get().saturating_sub(self.first.get()).saturating_add(1)
    }
}

/// What the caller should do next.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Action {
    /// Append these records to the spool and sync, then call `append_done` or `append_failed`.
    Append(Range),
    /// Send these records to the ledger as one batch, then call `send_done` or `send_failed`.
    /// `attempt` counts from 1.
    Send { range: Range, attempt: u32 },
    /// Nothing to do until `wake_at` (or until a record is pushed or an operation ends).
    Idle { wake_at: Option<UnixMillis> },
}

/// The queue is full, or the sequence counter is spent. The record comes back (boxed: the error
/// path may allocate, the normal path returns 8 bytes).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QueueFull(pub Box<Body>);

/// A report that does not match the operation in flight. Nothing changed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("that operation is not the one in flight")]
pub struct Unexpected;

#[derive(Debug, Clone, Copy)]
struct Queued {
    record: SpoolRecord,
    pushed_millis: u64,
}

/// See the module comment.
#[derive(Debug)]
pub struct Batcher {
    config: BatchConfig,
    /// Records `acked + 1 ..= acked + len`, in order.
    queue: VecDeque<Queued>,
    acked: u64,
    durable: u64,
    appending: Option<Range>,
    sending: Option<Range>,
    /// The batch that failed and will be sent again unchanged.
    failed: Option<Range>,
    send_failures: u32,
    send_after_millis: u64,
    append_failures: u32,
    append_after_millis: u64,
    flush: bool,
    /// The last operation handed out was an append: fairness between the two kinds.
    appended_last: bool,
    now_millis: u64,
}

impl Batcher {
    /// A writer whose first record will be `next`. After a restart everything already in the
    /// spool is replayed into the ledger first, so the writer starts with nothing queued.
    pub fn new(config: BatchConfig, next: Seq) -> Self {
        debug_assert!(config.queue_max > 0);
        debug_assert!(config.append_records_max > 0);
        debug_assert!(config.batch_records_max > 0);
        debug_assert!(config.retry_base_millis <= config.retry_max_millis);
        debug_assert!(next != Seq::NONE, "sequence number 0 is not a record");
        let acked = next.get().max(1).saturating_sub(1);
        Self {
            config,
            queue: VecDeque::new(),
            acked,
            durable: acked,
            appending: None,
            sending: None,
            failed: None,
            send_failures: 0,
            send_after_millis: 0,
            append_failures: 0,
            append_after_millis: 0,
            flush: false,
            appended_last: false,
            now_millis: 0,
        }
    }

    /// The writer follows the clock it is shown, also backwards. Nothing here is unsafe to do
    /// early, so when the clock steps back every wait that was measured on the old clock is
    /// cut to "now": a batch goes out a little early, a retry comes a little soon. Keeping the
    /// old deadlines instead would stall the writer for as long as the step was (found by the
    /// first version of the clock test: a step of 1,000 s held a batch for 1,000 s).
    fn tick(&mut self, now: UnixMillis) -> u64 {
        let now = now.get();
        if now < self.now_millis {
            self.send_after_millis = self.send_after_millis.min(now);
            self.append_after_millis = self.append_after_millis.min(now);
            for queued in &mut self.queue {
                queued.pushed_millis = queued.pushed_millis.min(now);
            }
        }
        self.now_millis = now;
        now
    }

    /// The sequence number of the newest record queued (`acked` when the queue is empty).
    fn newest(&self) -> u64 {
        self.acked.saturating_add(self.queue.len() as u64)
    }

    /// Everything at or below this is in the ledger.
    pub const fn acked(&self) -> Seq {
        Seq::new(self.acked)
    }

    /// Everything at or below this is synced to the spool. A stream's last chunk may be sent to
    /// the customer once its settlement's number is at or below this.
    pub const fn durable(&self) -> Seq {
        Seq::new(self.durable)
    }

    /// Records not yet acknowledged by the ledger.
    pub fn queued(&self) -> u32 {
        u32::try_from(self.queue.len()).unwrap_or(u32::MAX)
    }

    /// Rule R10: may one more hold be admitted, given the holds already open? Each open hold
    /// owns a place in the queue for its settlement, and a place is a sequence number too: once
    /// the numbers left are all promised, nothing more is admitted.
    pub fn can_admit(&self, holds_open: u32) -> bool {
        let reserved = u64::from(self.queued()).saturating_add(u64::from(holds_open));
        reserved < u64::from(self.config.queue_max) && self.numbers_left() > u64::from(holds_open)
    }

    /// Sequence numbers no record has taken yet. They are never given again: at 0 this queue
    /// takes nothing more, whatever the ledger acknowledges. Past [`LAST_SEQ`] no number is a
    /// record's: the ledger could not store it, and a spool segment's end is the number after its
    /// last record, which must exist.
    pub fn numbers_left(&self) -> u64 {
        LAST_SEQ.saturating_sub(self.newest())
    }

    /// Queue the settlement of a hold that was open: its place was reserved when the hold was
    /// admitted (`can_admit`), so this fails only if that rule was not followed.
    pub fn push_reserved(&mut self, body: Body, now: UnixMillis) -> Result<Seq, QueueFull> {
        self.push(body, now)
    }

    /// Queue a record nobody reserved a place for (a return, an orphan settlement), leaving
    /// the reserved places alone. `holds_open` as for `can_admit`, counted after the settlement
    /// that produced this record. On `Err` keep the record and try again later.
    pub fn push_spare(
        &mut self,
        body: Body,
        holds_open: u32,
        now: UnixMillis,
    ) -> Result<Seq, QueueFull> {
        if !self.can_admit(holds_open) {
            return Err(QueueFull(Box::new(body)));
        }
        self.push(body, now)
    }

    fn push(&mut self, body: Body, now: UnixMillis) -> Result<Seq, QueueFull> {
        let now = self.tick(now);
        if self.queue.len() >= self.config.queue_max as usize {
            return Err(QueueFull(Box::new(body)));
        }
        let Some(seq) = self.newest().checked_add(1) else {
            return Err(QueueFull(Box::new(body)));
        };
        let record = SpoolRecord { seq: Seq::new(seq), body };
        self.queue.push_back(Queued { record, pushed_millis: now });
        debug_assert_eq!(self.newest(), seq, "numbers are consecutive");
        Ok(Seq::new(seq))
    }

    /// Send what is durable without waiting for a batch to fill or age (shutdown).
    pub fn flush(&mut self) {
        self.flush = true;
    }

    fn wait_millis(&self, failures: u32) -> u64 {
        let doubled = 1u64.checked_shl(failures.saturating_sub(1)).unwrap_or(u64::MAX);
        self.config.retry_base_millis.saturating_mul(doubled).min(self.config.retry_max_millis)
    }

    /// What to do now. Call again after every report and whenever `wake_at` passes.
    ///
    /// When both an append and a batch are due, the kind not handed out last goes first. A
    /// caller that runs one operation at a time would otherwise retry a failing append for ever
    /// while the batches that would free the spool never start (found by the fuzzer: a full
    /// spool is only emptied by acknowledgements).
    pub fn poll(&mut self, now: UnixMillis) -> Action {
        let now = self.tick(now);
        let append = self.next_append(now);
        let send = self.next_send(now);
        let append_first = send.is_none() || !self.appended_last;
        if let Some(range) = append
            && append_first
        {
            self.appending = Some(range);
            self.appended_last = true;
            return Action::Append(range);
        }
        if let Some(range) = send {
            self.sending = Some(range);
            self.appended_last = false;
            let attempt = self.send_failures.saturating_add(1);
            return Action::Send { range, attempt };
        }
        self.debug_check();
        Action::Idle { wake_at: self.wake_at(now).map(UnixMillis::new) }
    }

    fn next_append(&self, now: u64) -> Option<Range> {
        if self.appending.is_some() || now < self.append_after_millis {
            return None;
        }
        let newest = self.newest();
        if newest <= self.durable {
            return None;
        }
        let first = self.durable.saturating_add(1);
        let most = u64::from(self.config.append_records_max).saturating_sub(1);
        let last = newest.min(first.saturating_add(most));
        Some(Range { first: Seq::new(first), last: Seq::new(last) })
    }

    /// When the oldest unacknowledged durable record was pushed.
    fn oldest_millis(&self) -> Option<u64> {
        if self.durable <= self.acked {
            return None;
        }
        self.queue.front().map(|q| q.pushed_millis)
    }

    fn next_send(&self, now: u64) -> Option<Range> {
        if self.sending.is_some() || now < self.send_after_millis {
            return None;
        }
        if let Some(again) = self.failed {
            return Some(again);
        }
        let oldest = self.oldest_millis()?;
        let waiting = self.durable.saturating_sub(self.acked);
        let full = waiting >= u64::from(self.config.batch_records_max);
        let aged = now.saturating_sub(oldest) >= self.config.batch_age_millis_max;
        if !(full || aged || self.flush) {
            return None;
        }
        let first = self.acked.saturating_add(1);
        let most = u64::from(self.config.batch_records_max).saturating_sub(1);
        let last = self.durable.min(first.saturating_add(most));
        Some(Range { first: Seq::new(first), last: Seq::new(last) })
    }

    fn wake_at(&self, now: u64) -> Option<u64> {
        let mut wake: Option<u64> = None;
        let mut sooner = |at: u64| wake = Some(wake.map_or(at, |w: u64| w.min(at)));
        if self.appending.is_none() && self.newest() > self.durable {
            sooner(self.append_after_millis.max(now));
        }
        if self.sending.is_none() {
            if self.failed.is_some() {
                sooner(self.send_after_millis.max(now));
            } else if let Some(oldest) = self.oldest_millis() {
                let due = oldest.saturating_add(self.config.batch_age_millis_max);
                sooner(due.max(self.send_after_millis).max(now));
            }
        }
        wake
    }

    /// The records of a range, for the caller to write or send. Empty for a range that is not
    /// (or no longer) queued.
    pub fn records(&self, range: Range) -> impl Iterator<Item = &SpoolRecord> {
        let skip = range.first.get().saturating_sub(self.acked.saturating_add(1));
        let in_queue = range.first.get() > self.acked && range.last.get() <= self.newest();
        let count = if in_queue { range.count() } else { 0 };
        let skip = usize::try_from(skip).unwrap_or(usize::MAX);
        let count = usize::try_from(count).unwrap_or(usize::MAX);
        self.queue.iter().skip(skip).take(count).map(|q| &q.record)
    }

    /// The append in flight is on disk and synced.
    pub fn append_done(&mut self, range: Range) -> Result<(), Unexpected> {
        if self.appending != Some(range) {
            return Err(Unexpected);
        }
        debug_assert_eq!(range.first.get(), self.durable.saturating_add(1));
        self.appending = None;
        self.durable = range.last.get();
        self.append_failures = 0;
        self.debug_check();
        Ok(())
    }

    /// The append in flight failed (disk error, spool full). The same records are appended
    /// again later; the caller must first cut the file back to where the append started.
    pub fn append_failed(&mut self, range: Range, now: UnixMillis) -> Result<(), Unexpected> {
        let now = self.tick(now);
        if self.appending != Some(range) {
            return Err(Unexpected);
        }
        self.appending = None;
        self.append_failures = self.append_failures.saturating_add(1);
        self.append_after_millis = now.saturating_add(self.wait_millis(self.append_failures));
        self.debug_check();
        Ok(())
    }

    /// The ledger has the batch in flight: the watermark moves and the records leave memory.
    pub fn send_done(&mut self, range: Range) -> Result<(), Unexpected> {
        if self.sending != Some(range) {
            return Err(Unexpected);
        }
        debug_assert_eq!(range.first.get(), self.acked.saturating_add(1), "batches go in order");
        debug_assert!(range.last.get() <= self.durable, "only durable records are sent");
        let count = usize::try_from(range.count()).unwrap_or(usize::MAX);
        self.queue.drain(..count.min(self.queue.len()));
        self.acked = range.last.get();
        self.sending = None;
        self.failed = None;
        self.send_failures = 0;
        self.send_after_millis = 0;
        if self.queue.is_empty() {
            self.flush = false;
        }
        self.debug_check();
        Ok(())
    }

    /// The batch in flight failed, or its answer was lost. It will be sent again, unchanged.
    pub fn send_failed(&mut self, range: Range, now: UnixMillis) -> Result<(), Unexpected> {
        let now = self.tick(now);
        if self.sending != Some(range) {
            return Err(Unexpected);
        }
        self.sending = None;
        self.failed = Some(range);
        self.send_failures = self.send_failures.saturating_add(1);
        self.send_after_millis = now.saturating_add(self.wait_millis(self.send_failures));
        self.debug_check();
        Ok(())
    }

    pub fn debug_check(&self) {
        debug_assert!(self.acked <= self.durable, "the ledger never has what the spool lacks");
        debug_assert!(self.durable <= self.newest(), "nothing is durable that was not queued");
        debug_assert!(self.queue.len() <= self.config.queue_max as usize);
        if let Some(front) = self.queue.front() {
            debug_assert_eq!(front.record.seq.get(), self.acked.saturating_add(1));
        }
        if let Some(back) = self.queue.back() {
            debug_assert_eq!(back.record.seq.get(), self.newest());
        }
        if let Some(range) = self.appending {
            debug_assert_eq!(range.first.get(), self.durable.saturating_add(1));
            debug_assert!(range.last.get() <= self.newest());
        }
        for range in [self.sending, self.failed].into_iter().flatten() {
            debug_assert_eq!(range.first.get(), self.acked.saturating_add(1));
            debug_assert!(range.last.get() <= self.durable);
        }
        debug_assert!(
            self.sending.is_none() || self.failed.is_none() || self.sending == self.failed
        );
    }
}
