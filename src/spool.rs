//! The spool on disk, as bytes: segment files, replay, rotation and the watermark.
//!
//! A spool is a row of segment files. A segment is a 40-byte header followed by fixed-size
//! records ([`crate::record`]) appended one after another:
//!
//! ```text
//!   0  magic "SN46SPL1"   8      16  spool epoch           8
//!   8  format version     4      24  first sequence number 8
//!  12  record size        4      32  xxh3-64 of 0..32      8
//! ```
//!
//! The record at position `i` of a segment has sequence number `first + i`, and the reader
//! insists on it. That one rule covers duplicates, records out of order and stale bytes from an
//! earlier life of the file: each is a record in the wrong place, and is not replayed.
//!
//! What replay promises (fuzzed, target `spool_replay`): it never panics; it never yields a
//! record that was not written; it yields every record before the first damage, in order. What
//! it does with records AFTER the first damage is the caller's choice ([`Mode`]): they are real
//! settlements with a valid checksum in the right position, and the sink is idempotent, so
//! `Salvage` replays them too and reports the gap.

use std::collections::VecDeque;

use xxhash_rust::xxh3::xxh3_64;

use crate::record::{Body, RECORD_BYTES, RecordError, Seq, SpoolRecord};

pub const HEADER_BYTES: usize = 40;
pub const SEGMENT_MAGIC: [u8; 8] = *b"SN46SPL1";
/// The segment format this code writes, and the newest it reads.
pub const SEGMENT_VERSION: u32 = 1;
/// A segment larger than this is refused unread: nothing we wrote is that big.
pub const SEGMENT_BYTES_MAX: usize = 1 << 30;
const HEADER_CHECKSUM_AT: usize = 32;

/// Identifies one segment: which spool it belongs to and where its numbering starts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SegmentHeader {
    /// Changes when a router starts with an empty spool directory, so that sequence numbers
    /// from a lost disk are never mistaken for the new ones (the ledger keys its watermark by
    /// router and epoch).
    pub epoch: u64,
    /// The sequence number of the first record. Never 0.
    pub first_seq: Seq,
}

/// Why a file is not a readable segment.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum HeaderError {
    #[error("empty file: created, nothing written")]
    Empty,
    #[error("shorter than a header, or a zero-filled header: a crash while creating the file")]
    Torn,
    #[error("not a spool segment")]
    Magic,
    #[error("header checksum mismatch")]
    Checksum,
    #[error("segment format {version} is newer than this code")]
    NewerVersion { version: u32 },
    #[error("record size {found} is not the one this code reads")]
    RecordSize { found: u32 },
    #[error("first sequence number 0")]
    Sequence,
    #[error("larger than any segment this code writes")]
    TooLarge,
}

fn le_u32(bytes: &[u8], at: usize) -> u32 {
    let mut out = [0u8; 4];
    if let Some(src) = bytes.get(at..at.saturating_add(4)) {
        out.copy_from_slice(src);
    }
    u32::from_le_bytes(out)
}

fn le_u64(bytes: &[u8], at: usize) -> u64 {
    let mut out = [0u8; 8];
    if let Some(src) = bytes.get(at..at.saturating_add(8)) {
        out.copy_from_slice(src);
    }
    u64::from_le_bytes(out)
}

impl SegmentHeader {
    pub fn to_bytes(&self) -> [u8; HEADER_BYTES] {
        debug_assert!(self.first_seq != Seq::NONE, "sequence number 0 is not a record");
        let mut buf = [0u8; HEADER_BYTES];
        let record_bytes = u32::try_from(RECORD_BYTES).unwrap_or(u32::MAX);
        let fields: [(usize, &[u8]); 5] = [
            (0, &SEGMENT_MAGIC),
            (8, &SEGMENT_VERSION.to_le_bytes()),
            (12, &record_bytes.to_le_bytes()),
            (16, &self.epoch.to_le_bytes()),
            (24, &self.first_seq.get().to_le_bytes()),
        ];
        for (at, src) in fields {
            if let Some(dst) = buf.get_mut(at..at.saturating_add(src.len())) {
                dst.copy_from_slice(src);
            }
        }
        let sum = xxh3_64(buf.get(..HEADER_CHECKSUM_AT).unwrap_or(&[]));
        if let Some(dst) = buf.get_mut(HEADER_CHECKSUM_AT..) {
            dst.copy_from_slice(&sum.to_le_bytes());
        }
        debug_assert_eq!(Self::from_bytes(&buf), Ok(*self), "what is written reads back");
        buf
    }

    /// The header of a segment, from the start of its bytes. Never panics on any input.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, HeaderError> {
        if bytes.is_empty() {
            return Err(HeaderError::Empty);
        }
        let Some(head) = bytes.get(..HEADER_BYTES) else {
            return Err(HeaderError::Torn);
        };
        if head.iter().all(|&b| b == 0) {
            return Err(HeaderError::Torn);
        }
        if head.get(..8) != Some(&SEGMENT_MAGIC[..]) {
            return Err(HeaderError::Magic);
        }
        let sum = xxh3_64(head.get(..HEADER_CHECKSUM_AT).unwrap_or(&[]));
        if sum != le_u64(head, HEADER_CHECKSUM_AT) {
            return Err(HeaderError::Checksum);
        }
        let version = le_u32(head, 8);
        if version != SEGMENT_VERSION {
            return Err(HeaderError::NewerVersion { version });
        }
        let record_bytes = le_u32(head, 12);
        if record_bytes as usize != RECORD_BYTES {
            return Err(HeaderError::RecordSize { found: record_bytes });
        }
        let first_seq = Seq::new(le_u64(head, 24));
        if first_seq == Seq::NONE {
            return Err(HeaderError::Sequence);
        }
        Ok(Self { epoch: le_u64(head, 16), first_seq })
    }
}

/// What to do with valid records that come after damaged ones.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// Yield the undamaged prefix only.
    Strict,
    /// Also yield every later record that has a valid checksum in the right position.
    Salvage,
}

/// The first place a segment stopped being readable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Bad {
    /// Byte offset of the record in the file.
    pub offset: u64,
    /// The sequence number that position should hold.
    pub seq: Seq,
    pub reason: BadReason,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BadReason {
    /// Fewer bytes than a record: the write was cut.
    Partial,
    /// Bytes that are not a valid record.
    Record(RecordError),
    /// A valid record, but with the sequence number of another position: a duplicate, a record
    /// out of order, or stale bytes.
    Misplaced { found: Seq },
}

/// What a segment looked like, start to end.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Scan {
    pub header: Result<SegmentHeader, HeaderError>,
    /// Records yielded to the caller.
    pub yielded: u64,
    /// Records in the undamaged prefix.
    pub prefix: u64,
    /// Valid, well-placed records after the first damage. Yielded only in [`Mode::Salvage`].
    pub after_damage: u64,
    /// Record positions that held something unreadable.
    pub bad: u64,
    pub first_bad: Option<Bad>,
    /// Bytes of zero at the end (a preallocated or half-flushed tail). Not damage.
    pub zero_tail_bytes: u64,
    /// The last sequence number yielded.
    pub last_seq: Option<Seq>,
    /// The first sequence number a NEW segment may use: one past every position that held any
    /// data, readable or not. A damaged record's number is never given to another record.
    pub next_seq: Seq,
}

/// What to make of a scan.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// Every byte was a record or trailing zeros.
    Clean,
    /// Damage at the end only: the crash window. Expected after a kill.
    TornTail,
    /// Damage followed by valid records: bit rot, or a batch torn in the middle. Tell a human.
    DamagedMiddle,
    /// Records written by newer code: a newer version or kind, or a code (outcome, provider,
    /// model) this code does not know, in a record whose checksum holds. Tell a human; do not
    /// delete the file, and never read it as a torn tail (its settlements would be skipped).
    NewerFormat,
    /// The header is unreadable: nothing was replayed.
    Unreadable(HeaderError),
}

impl Scan {
    pub fn verdict(&self) -> Verdict {
        let header = match self.header {
            Ok(header) => header,
            Err(error) => return Verdict::Unreadable(error),
        };
        debug_assert!(self.next_seq >= header.first_seq);
        let Some(bad) = self.first_bad else {
            return Verdict::Clean;
        };
        if matches!(
            bad.reason,
            BadReason::Record(
                RecordError::Version { .. } | RecordError::Kind { .. } | RecordError::Code
            )
        ) {
            return Verdict::NewerFormat;
        }
        if self.after_damage > 0 { Verdict::DamagedMiddle } else { Verdict::TornTail }
    }
}

/// Read one segment, calling `each` for every record replayed. Never panics on any input.
pub fn scan(bytes: &[u8], mode: Mode, mut each: impl FnMut(&SpoolRecord)) -> Scan {
    let mut out = Scan {
        header: Err(HeaderError::TooLarge),
        yielded: 0,
        prefix: 0,
        after_damage: 0,
        bad: 0,
        first_bad: None,
        zero_tail_bytes: 0,
        last_seq: None,
        next_seq: Seq::NONE,
    };
    if bytes.len() > SEGMENT_BYTES_MAX {
        return out;
    }
    out.header = SegmentHeader::from_bytes(bytes);
    let Ok(header) = out.header else {
        return out;
    };
    out.next_seq = header.first_seq;
    let body = bytes.get(HEADER_BYTES..).unwrap_or(&[]);
    // Bounded by the file: one step per record position.
    for (index, chunk) in body.chunks(RECORD_BYTES).enumerate() {
        let at = index.saturating_mul(RECORD_BYTES);
        if body.get(at..).is_some_and(|rest| rest.iter().all(|&b| b == 0)) {
            out.zero_tail_bytes = body.len().saturating_sub(at) as u64;
            break;
        }
        let Some(seq) = header.first_seq.get().checked_add(index as u64).map(Seq::new) else {
            // The numbering is spent: nothing further can be a record.
            out.bad = out.bad.saturating_add(1);
            break;
        };
        out.next_seq = seq.next().unwrap_or(seq);
        match read_at(chunk, seq) {
            Ok(record) => {
                let damaged = out.first_bad.is_some();
                if damaged {
                    out.after_damage = out.after_damage.saturating_add(1);
                } else {
                    out.prefix = out.prefix.saturating_add(1);
                }
                if !damaged || mode == Mode::Salvage {
                    each(&record);
                    out.yielded = out.yielded.saturating_add(1);
                    out.last_seq = Some(seq);
                }
            }
            Err(reason) => {
                out.bad = out.bad.saturating_add(1);
                let offset = HEADER_BYTES.saturating_add(at) as u64;
                out.first_bad.get_or_insert(Bad { offset, seq, reason });
            }
        }
    }
    debug_assert!(out.yielded <= out.prefix.saturating_add(out.after_damage));
    out
}

/// The record at one position, which must carry that position's sequence number.
fn read_at(chunk: &[u8], seq: Seq) -> Result<SpoolRecord, BadReason> {
    if chunk.len() < RECORD_BYTES {
        return Err(BadReason::Partial);
    }
    let record = SpoolRecord::from_bytes(chunk).map_err(BadReason::Record)?;
    if record.seq != seq {
        return Err(BadReason::Misplaced { found: record.seq });
    }
    Ok(record)
}

// ------------------------------------------------------------------ replay into the ledger

/// What the ledger did with one record.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Applied {
    /// Written now.
    Fresh,
    /// Already there (same request id, or a sequence number at or below the ledger's own
    /// watermark for this spool). `identical` is false when the stored record differs: two
    /// different settlements under one request id, which a human must look at.
    Duplicate { identical: bool },
}

/// Where replayed records go. The ledger, or a stand-in. It must be idempotent: a settlement is
/// keyed by its request id, a return by (spool epoch, sequence number).
pub trait Sink {
    fn apply(&mut self, epoch: u64, record: &SpoolRecord) -> Applied;
}

/// What one replay did.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Replayed {
    pub scan: Scan,
    /// Records at or below the watermark: not offered to the sink.
    pub skipped: u64,
    pub fresh: u64,
    pub duplicates: u64,
    /// Duplicates that were not identical.
    pub conflicts: u64,
}

/// Replay one segment into `sink`, skipping records at or below `acked` (the watermark).
pub fn replay(bytes: &[u8], mode: Mode, acked: Seq, sink: &mut impl Sink) -> Replayed {
    let (mut skipped, mut fresh, mut duplicates, mut conflicts) = (0u64, 0u64, 0u64, 0u64);
    let epoch = SegmentHeader::from_bytes(bytes).map_or(0, |header| header.epoch);
    let scan = scan(bytes, mode, |record| {
        if record.seq <= acked {
            skipped = skipped.saturating_add(1);
            return;
        }
        match sink.apply(epoch, record) {
            Applied::Fresh => fresh = fresh.saturating_add(1),
            Applied::Duplicate { identical } => {
                duplicates = duplicates.saturating_add(1);
                if !identical {
                    conflicts = conflicts.saturating_add(1);
                }
            }
        }
    });
    let offered = fresh.saturating_add(duplicates);
    debug_assert_eq!(skipped.saturating_add(offered), scan.yielded, "every record is accounted");
    debug_assert!(conflicts <= duplicates);
    Replayed { scan, skipped, fresh, duplicates, conflicts }
}

/// True when the record is a settlement: the kind the sink keys by request id.
pub const fn is_settlement(record: &SpoolRecord) -> bool {
    matches!(record.body, Body::Settle(_))
}

// ------------------------------------------------------------------ rotation and the watermark

/// Limits of the spool on disk. Passed explicitly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SegmentsConfig {
    /// A segment is closed after this many records.
    pub segment_records_max: u32,
    /// Segments kept at once. When all are full of unacknowledged records the spool is full.
    pub segments_max: u32,
}

impl SegmentsConfig {
    /// 16 MB segments, 4 GB of spool: at 750 settlements a second that is six hours of ledger
    /// outage.
    pub const RECOMMENDED: Self = Self { segment_records_max: 69_905, segments_max: 256 };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Segment {
    first: u64,
    records: u32,
}

impl Segment {
    /// The sequence number after its last record.
    fn end(&self) -> u64 {
        self.first.saturating_add(u64::from(self.records))
    }
}

/// Where the next record goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Placement {
    /// The segment, named by its first sequence number.
    pub segment_first: Seq,
    /// Byte offset of the record in that segment.
    pub offset: u64,
    /// True when this record starts a new segment: write and sync the header first.
    pub opens_segment: bool,
}

/// The spool cannot take another record: `segments_max` segments hold unacknowledged records.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("the spool is full of records the ledger has not acknowledged")]
pub struct SpoolFull;

/// Which segments exist, where the next record goes and which files may be deleted. Pure
/// bookkeeping: the caller does the file operations.
#[derive(Debug, Clone)]
pub struct Segments {
    config: SegmentsConfig,
    /// Oldest first. Never empty; the last one is being written.
    list: VecDeque<Segment>,
    /// Everything at or below this is in the ledger.
    acked: u64,
}

impl Segments {
    /// A spool whose next record is `next`: after recovery, [`Scan::next_seq`] of the newest
    /// segment or one past the ledger's watermark, whichever is higher. Recovery never appends
    /// to an old segment: its tail may be torn.
    pub fn new(config: SegmentsConfig, next: Seq) -> Self {
        debug_assert!(config.segment_records_max > 0, "a segment holds at least one record");
        debug_assert!(config.segments_max > 0, "a spool has at least one segment");
        debug_assert!(next != Seq::NONE, "sequence number 0 is not a record");
        let first = next.get().max(1);
        let mut list = VecDeque::new();
        list.push_back(Segment { first, records: 0 });
        Self { config, list, acked: first.saturating_sub(1) }
    }

    /// The sequence number the next record must carry.
    pub fn next_seq(&self) -> Seq {
        Seq::new(self.list.back().map_or(1, Segment::end))
    }

    pub const fn acked(&self) -> Seq {
        Seq::new(self.acked)
    }

    /// Decide where record `seq` goes. Records are placed strictly in order.
    pub fn place(&mut self, seq: Seq) -> Result<Placement, SpoolFull> {
        debug_assert_eq!(seq, self.next_seq(), "records are appended in order, none skipped");
        let full = self.list.back().is_none_or(|s| s.records >= self.config.segment_records_max);
        if full {
            if self.list.len() >= self.config.segments_max as usize {
                return Err(SpoolFull);
            }
            self.list.push_back(Segment { first: seq.get(), records: 0 });
        }
        let Some(current) = self.list.back_mut() else {
            debug_assert!(false, "the list is never empty");
            return Err(SpoolFull);
        };
        let index = u64::from(current.records);
        let opens_segment = current.records == 0;
        current.records = current.records.saturating_add(1);
        let offset =
            (HEADER_BYTES as u64).saturating_add(index.saturating_mul(RECORD_BYTES as u64));
        debug_assert_eq!(current.first.saturating_add(index), seq.get(), "position fixes number");
        Ok(Placement { segment_first: Seq::new(current.first), offset, opens_segment })
    }

    /// The ledger has everything up to `upto`. The watermark only moves forward.
    pub fn ack(&mut self, upto: Seq) {
        debug_assert!(upto < self.next_seq(), "only a record that was written can be acked");
        self.acked = self.acked.max(upto.get().min(self.next_seq().get().saturating_sub(1)));
    }

    /// A segment file that may be deleted now, named by its first sequence number: every record
    /// in it is acknowledged and it is not the one being written. Call until `None`.
    pub fn pop_deletable(&mut self) -> Option<Seq> {
        if self.list.len() <= 1 {
            return None;
        }
        let oldest = *self.list.front()?;
        if oldest.end().saturating_sub(1) > self.acked {
            return None;
        }
        self.list.pop_front();
        debug_assert!(!self.list.is_empty(), "the segment being written is never deleted");
        Some(Seq::new(oldest.first))
    }

    /// How many more records fit before the spool is full. Check it before an append: an
    /// append that does not fit is not started. Call `pop_deletable` first: a segment can
    /// become deletable some time after the acknowledgement that covered it, once it is no
    /// longer the one being written.
    pub fn room(&self) -> u64 {
        let per = u64::from(self.config.segment_records_max);
        let unopened = (self.config.segments_max as usize).saturating_sub(self.list.len());
        let in_current = self.list.back().map_or(0, |s| per.saturating_sub(u64::from(s.records)));
        per.saturating_mul(unopened as u64).saturating_add(in_current)
    }

    pub fn segments(&self) -> u32 {
        u32::try_from(self.list.len()).unwrap_or(u32::MAX)
    }

    pub fn debug_check(&self) {
        debug_assert!(!self.list.is_empty());
        debug_assert!(self.list.len() <= self.config.segments_max as usize);
        let mut end: Option<u64> = None;
        for segment in &self.list {
            debug_assert!(segment.records <= self.config.segment_records_max);
            debug_assert!(segment.first >= 1);
            if let Some(end) = end {
                debug_assert_eq!(segment.first, end, "segments follow one another without a gap");
            }
            end = Some(segment.end());
        }
        debug_assert!(self.acked < self.next_seq().get(), "the watermark is behind the writer");
    }
}
