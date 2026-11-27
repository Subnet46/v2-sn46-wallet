//! Three routers and a ledger with crashes anywhere: balance + open leases + charged == deposits throughout, and
//! once at rest no lease is open, no spooled charge is lost and none is doubled.
#![no_main]
use libfuzzer_sys::fuzz_target;

#[path = "../../tests/harness/mod.rs"]
mod harness;

fuzz_target!(|data: &[u8]| harness::world::run(data));
