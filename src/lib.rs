//! Customer money inside one router, as pure logic.
//!
//! The design is the one experiments G and L arrived at: a router LEASES a slice of a customer's
//! balance from the durable ledger and admits requests against it in memory; every settlement is
//! appended to a local durable SPOOL and written to the ledger in batches, idempotent by request
//! id. Nothing here does I/O: the clock is an argument, the spool is a byte slice, the ledger is a
//! caller. That makes every rule below deterministic and fuzzable.
//!
//! - [`book`]: [`book::LeaseBook`], the in-memory state for all customers on one router.
//! - [`sizing`]: when to ask for more, how much, and how much the ledger should grant.
//! - [`record`]: the settlement record and its fixed 256-byte layout, from `sn46-types` (P0 §5).
//! - [`spool`]: segment files, replay that survives torn tails and corruption, rotation and the
//!   watermark.
//! - [`batch`]: the batch writer as a state machine: records in, appends and batches out.
//! - [`wallet`]: [`wallet::Wallet`], the book and the batch writer composed under the rules that
//!   tie them together. A router drives this one value and does the file and network I/O.
//!
//! The one channel from a router to the ledger is the spool. Settlements AND returns of unused
//! lease money travel in it, in one order, so the ledger never sees a return overtake the charges
//! that came before it (see `corner-cases-wallet.md`, rule R7).
#![forbid(unsafe_code)]

pub mod batch;
pub mod book;
pub mod sizing;
pub mod spool;
pub mod wallet;

pub use sn46_types::record;

use sn46_types::units::{Charge, Units};

/// The units of a charge, for arithmetic. Every sum is then checked, saturating or widened.
pub(crate) const fn units_of(charge: Charge) -> u64 {
    charge.units().get()
}

/// A charge of this many units.
pub(crate) const fn charge_of(units: u64) -> Charge {
    Charge::new(Units::new(units))
}
