//! The batch writer and the segment bookkeeping against the simplest possible model: a list of
//! what was pushed, a list of what is in the spool, a list of what the ledger has.
//!
//! Whatever fails and however often: the spool is a prefix of what was pushed, the ledger is a
//! prefix of the spool, a batch always starts right after the watermark, a retry repeats the
//! same batch, a settlement whose hold was admitted through `can_admit` always finds room, and
//! once the failures stop everything pushed reaches the ledger exactly once, in order.

use sn46_types::ids::{CustomerId, RouterInstance, UnixMillis};
use sn46_wallet::batch::{Action, BatchConfig, Batcher, LAST_SEQ, Range};
use sn46_wallet::record::{Body, LeaseReturn, LeaseReturnFields, Seq, SpoolRecord};
use sn46_wallet::spool::{Segments, SegmentsConfig};

use super::{Bytes, charge};

fn body(n: u64) -> Body {
    let fields = LeaseReturnFields {
        customer: CustomerId::new(n),
        router: RouterInstance::new(1),
        token: n + 1,
        amount: charge(n),
        last: false,
        at: UnixMillis::new(0),
    };
    Body::Return(LeaseReturn::new(fields).unwrap())
}

struct Run {
    batcher: Batcher,
    segments: Segments,
    config: BatchConfig,
    base: u64,
    pushed: Vec<SpoolRecord>,
    spool: Vec<SpoolRecord>,
    ledger: Vec<SpoolRecord>,
    deleted_below: u64,
    /// first sequence number of each segment file -> the last one written into it
    segment_last: std::collections::BTreeMap<u64, u64>,
    appending: Option<Range>,
    sending: Option<(Range, u32)>,
    last_failed: Option<Range>,
    holds_open: u32,
    now: u64,
}

impl Run {
    fn push(&mut self, reserved: bool) {
        let n = self.pushed.len() as u64;
        let now = UnixMillis::new(self.now);
        let result = if reserved {
            self.batcher.push_reserved(body(n), now)
        } else {
            self.batcher.push_spare(body(n), self.holds_open, now)
        };
        match result {
            Ok(seq) => {
                assert_eq!(seq.get(), self.base + n, "numbers are consecutive from the start");
                self.pushed.push(SpoolRecord { seq, body: body(n) });
            }
            Err(full) => {
                assert_eq!(*full.0, body(n), "a refused record comes back unchanged");
                assert!(!reserved, "a reserved place was not there");
                assert!(!self.batcher.can_admit(self.holds_open));
            }
        }
    }

    fn poll(&mut self) {
        match self.batcher.poll(UnixMillis::new(self.now)) {
            Action::Append(range) => {
                assert!(self.appending.is_none(), "one append at a time");
                assert_eq!(range.first.get(), self.base + self.spool.len() as u64);
                assert!(range.count() <= u64::from(self.config.append_records_max));
                assert!(range.last.get() < self.base + self.pushed.len() as u64);
                self.appending = Some(range);
            }
            Action::Send { range, attempt } => {
                assert!(self.sending.is_none(), "one batch at a time");
                assert_eq!(range.first.get(), self.batcher.acked().get() + 1, "in order");
                assert!(range.last <= self.batcher.durable(), "only durable records are sent");
                assert!(range.count() <= u64::from(self.config.batch_records_max));
                if let Some(failed) = self.last_failed {
                    assert_eq!(range, failed, "a retry is the same batch");
                    assert!(attempt >= 2);
                } else {
                    assert_eq!(attempt, 1);
                }
                self.sending = Some((range, attempt));
            }
            Action::Idle { wake_at } => {
                if let Some(wake_at) = wake_at {
                    assert!(wake_at.get() >= self.now.min(wake_at.get()));
                }
            }
        }
    }

    fn records(&self, range: Range) -> Vec<SpoolRecord> {
        let records: Vec<SpoolRecord> = self.batcher.records(range).copied().collect();
        assert_eq!(records.len() as u64, range.count());
        assert_eq!(records.first().map(|r| r.seq), Some(range.first));
        assert_eq!(records.last().map(|r| r.seq), Some(range.last));
        records
    }

    fn delete_acked(&mut self) {
        while let Some(first) = self.segments.pop_deletable() {
            assert!(first.get() > self.deleted_below, "segments are deleted oldest first");
            self.deleted_below = first.get();
            let last =
                self.segment_last.remove(&first.get()).expect("a deleted segment was written");
            assert!(
                last <= self.batcher.acked().get(),
                "a file with an unacknowledged record went"
            );
        }
    }

    fn finish_append(&mut self, ok: bool) {
        let Some(range) = self.appending.take() else { return };
        let records = self.records(range);
        // A segment that became deletable since the last acknowledgement makes room now.
        self.delete_acked();
        let fits = self.segments.room() >= range.count();
        if ok && fits {
            for record in &records {
                let placed = self.segments.place(record.seq).expect("room was checked");
                assert!(placed.segment_first <= record.seq);
                assert_eq!(placed.opens_segment, placed.segment_first == record.seq);
                self.segment_last.insert(placed.segment_first.get(), record.seq.get());
                self.spool.push(*record);
            }
            self.batcher.append_done(range).unwrap();
        } else {
            self.batcher.append_failed(range, UnixMillis::new(self.now)).unwrap();
        }
        assert!(self.batcher.append_done(range).is_err(), "a report is taken once");
        self.segments.debug_check();
    }

    /// `arrives`: the ledger got the batch. `answered`: the router heard so.
    fn finish_send(&mut self, arrives: bool, answered: bool) {
        let Some((range, _)) = self.sending.take() else { return };
        let records = self.records(range);
        if arrives {
            for record in records {
                // the ledger's own watermark makes a repeated batch harmless
                if record.seq.get() >= self.base + self.ledger.len() as u64 {
                    self.ledger.push(record);
                }
            }
        }
        if arrives && answered {
            self.batcher.send_done(range).unwrap();
            self.last_failed = None;
            self.segments.ack(range.last);
            self.delete_acked();
        } else {
            self.batcher.send_failed(range, UnixMillis::new(self.now)).unwrap();
            self.last_failed = Some(range);
        }
        assert!(self.batcher.send_done(range).is_err(), "a report is taken once");
        self.segments.debug_check();
    }

    fn check(&self) {
        self.batcher.debug_check();
        assert!(self.pushed.starts_with(&self.spool), "the spool is a prefix of what was pushed");
        assert!(self.spool.starts_with(&self.ledger), "the ledger is a prefix of the spool");
        let acked = self.batcher.acked().get();
        assert!(acked < self.base + self.ledger.len() as u64 + 1, "acked means in the ledger");
        if self.appending.is_none() {
            assert_eq!(self.batcher.durable().get() + 1, self.base + self.spool.len() as u64);
        }
        let queued = u64::from(self.batcher.queued());
        assert_eq!(queued, self.base + self.pushed.len() as u64 - 1 - acked);
        assert!(queued + u64::from(self.holds_open) <= u64::from(self.config.queue_max));
        assert_eq!(self.segments.acked().get(), acked.max(self.base - 1));
    }

    /// No more failures: everything must arrive within a bounded number of steps.
    fn drain(&mut self) {
        while self.holds_open > 0 {
            self.holds_open -= 1;
            self.push(true);
        }
        self.batcher.flush();
        let mut steps = 0;
        while self.ledger.len() < self.pushed.len() || self.batcher.queued() > 0 {
            steps += 1;
            if steps >= 10_000 {
                let text = format!("{:?}", self.batcher);
                let tail = text.find("acked:").map_or("", |at| &text[at..]);
                panic!(
                    "the writer stalled: {tail} config {:?} segments {:?} now {} app {:?} snd {:?}",
                    self.config, self.segments, self.now, self.appending, self.sending
                );
            }
            // whatever was in flight when the failures stopped completes first
            self.finish_append(true);
            self.finish_send(true, true);
            match self.batcher.poll(UnixMillis::new(self.now)) {
                Action::Append(range) => {
                    self.appending = Some(range);
                    self.finish_append(true);
                }
                Action::Send { range, attempt } => {
                    self.sending = Some((range, attempt));
                    self.finish_send(true, true);
                }
                Action::Idle { wake_at } => {
                    if self.batcher.queued() > 0 {
                        let wake = wake_at.expect("idle with work left must name a time").get();
                        assert!(wake >= self.now, "waking in the past is a busy loop");
                        self.now = wake.max(self.now + 1);
                    }
                }
            }
            self.check();
        }
        assert_eq!(self.ledger, self.pushed, "everything, once, in order");
        assert_eq!(self.batcher.queued(), 0);
        assert_eq!(self.batcher.acked().get(), self.base + self.pushed.len() as u64 - 1);
    }
}

pub fn run(data: &[u8]) {
    let mut b = Bytes::new(data);
    let per_segment = 1 + b.below(6) as u32;
    let config = BatchConfig {
        queue_max: 1 + b.below(12) as u32,
        append_records_max: 1 + b.below(u64::from(per_segment)) as u32,
        batch_records_max: 1 + b.below(5) as u32,
        batch_age_millis_max: b.below(6),
        retry_base_millis: b.below(4),
        retry_max_millis: 4 + b.below(20),
    };
    let segments =
        SegmentsConfig { segment_records_max: per_segment, segments_max: 2 + b.below(3) as u32 };
    let base = match b.u8() % 3 {
        0 => 1,
        1 => LAST_SEQ - 1_000 - b.below(200),
        _ => b.u64().clamp(1, LAST_SEQ - 1_000),
    };
    let mut run = Run {
        batcher: Batcher::new(config, Seq::new(base)),
        segments: Segments::new(segments, Seq::new(base)),
        config,
        base,
        pushed: Vec::new(),
        spool: Vec::new(),
        ledger: Vec::new(),
        deleted_below: 0,
        segment_last: std::collections::BTreeMap::new(),
        appending: None,
        sending: None,
        last_failed: None,
        holds_open: 0,
        now: 0,
    };
    let mut steps = 0;
    while !b.done() && steps < 300 {
        steps += 1;
        match b.u8() % 12 {
            0 => {
                // admit a hold: its settlement now owns a place in the queue
                if run.batcher.can_admit(run.holds_open) {
                    run.holds_open += 1;
                }
            }
            1 | 2 => {
                if run.holds_open > 0 {
                    run.holds_open -= 1;
                    run.push(true);
                }
            }
            3 => run.push(false),
            4 | 5 => run.poll(),
            6 => run.finish_append(true),
            7 => run.finish_append(false),
            8 => run.finish_send(true, true),
            9 => run.finish_send(b.flag(), false),
            10 => run.now = run.now.saturating_add(b.below(8)),
            _ => {
                run.now = if b.flag() { b.below(10) } else { run.now.saturating_add(b.u64() >> 20) }
            }
        }
        run.check();
    }
    run.drain();
}
