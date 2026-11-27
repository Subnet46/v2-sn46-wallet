//! Any sequence of grants, holds, settlements, releases, returns and clock steps: `LeaseBook` agrees with a
//! simple reference model on every answer and every number, and each lease is accounted for to the unit.
#![no_main]
use libfuzzer_sys::fuzz_target;

#[path = "../../tests/harness/mod.rs"]
mod harness;

fuzz_target!(|data: &[u8]| harness::book_model::run(data));
