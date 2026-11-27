//! Any spool file, cut, flipped, zeroed or shuffled anywhere: replay never panics, never yields a record that
//! was not written, never skips a record before the first damage, and is harmless to repeat.
#![no_main]
use libfuzzer_sys::fuzz_target;

#[path = "../../tests/harness/mod.rs"]
mod harness;

fuzz_target!(|data: &[u8]| harness::spool_fuzz::run(data));
