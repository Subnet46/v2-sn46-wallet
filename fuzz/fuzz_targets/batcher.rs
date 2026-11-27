//! The batch writer under failing appends and failing or half-heard batches: nothing reordered, nothing lost,
//! a reserved place always there, and everything delivered once the failures stop.
#![no_main]
use libfuzzer_sys::fuzz_target;

#[path = "../../tests/harness/mod.rs"]
mod harness;

fuzz_target!(|data: &[u8]| harness::batch_model::run(data));
