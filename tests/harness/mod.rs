//! The fuzz harnesses, as plain functions over bytes. The fuzz targets in `fuzz/` call them, and
//! `tests/corner_cases.rs` calls them again with every input that ever failed, so a crash input
//! is a named unit test for ever. Test code: `assert!` is the point here.
#![allow(dead_code, clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#![allow(clippy::arithmetic_side_effects, clippy::indexing_slicing)]
#![allow(clippy::cast_possible_truncation, clippy::too_many_lines)]
#![allow(clippy::cognitive_complexity, clippy::manual_is_multiple_of)]
#![allow(clippy::disallowed_macros, clippy::print_stdout)]
#![allow(clippy::too_many_arguments, clippy::doc_lazy_continuation)]

pub mod batch_model;
pub mod book_model;
pub mod spool_fuzz;
pub mod world;

use sn46_types::ids::{
    AttemptNo, CustomerId, Hotkey, KeyId, Model, Payee, Provider, RateVersion, RequestId, SlotId,
    SlotNo, Uid,
};
use sn46_types::money::{Funding, HeldTerms};
use sn46_types::outcome::{AttemptFacts, FaultSide, Served};
use sn46_types::request::Caller;
use sn46_types::units::{Amount, Charge, PerToken, Rate, RateCard, TokenCounts, Tokens, Units};
use sn46_wallet::book::Hold;

/// The fuzzer's bytes, read front to back. When they run out every read is zero, so any prefix
/// of an input is an input.
pub struct Bytes<'a> {
    data: &'a [u8],
    at: usize,
}

impl<'a> Bytes<'a> {
    pub fn new(data: &'a [u8]) -> Self {
        Self { data, at: 0 }
    }
    pub fn done(&self) -> bool {
        self.at >= self.data.len()
    }
    pub fn u8(&mut self) -> u8 {
        let byte = self.data.get(self.at).copied().unwrap_or(0);
        self.at += 1;
        byte
    }
    pub fn u16(&mut self) -> u16 {
        u16::from_le_bytes([self.u8(), self.u8()])
    }
    pub fn u64(&mut self) -> u64 {
        let mut out = [0u8; 8];
        for byte in &mut out {
            *byte = self.u8();
        }
        u64::from_le_bytes(out)
    }
    /// A number below `n` (0 when `n` is 0).
    pub fn below(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { u64::from(self.u8()) % n }
    }
    pub fn flag(&mut self) -> bool {
        self.u8() & 1 == 1
    }
    pub fn rest(&mut self) -> &'a [u8] {
        let rest = self.data.get(self.at..).unwrap_or(&[]);
        self.at = self.data.len();
        rest
    }
    /// An amount of money: mostly small, so sums meet limits, and sometimes at the edge of u64.
    pub fn amount(&mut self) -> u64 {
        match self.u8() % 12 {
            0 => 0,
            1 => 1,
            2 => u64::MAX,
            3 => u64::MAX - u64::from(self.u8()),
            4 => 1 << 63,
            5 => self.u64(),
            _ => u64::from(self.u8() % 40),
        }
    }
}

pub fn charge(units: u64) -> Charge {
    Amount::new(Units::new(units))
}

pub fn caller(customer: u64) -> Caller {
    Caller { customer: CustomerId::new(customer), key: KeyId::new(customer + 100) }
}

pub fn request(id: u128) -> RequestId {
    RequestId::from_random(id)
}

pub fn slot() -> SlotId {
    SlotId { hotkey: Hotkey::from_public_key([7; 32]), no: SlotNo::new(3).unwrap() }
}

/// The attempt a test settlement came from: a miner's first attempt, nothing measured.
pub fn facts(slot: SlotId, provider: Provider) -> AttemptFacts {
    AttemptFacts {
        expected_cached: 0,
        attempt: AttemptNo::FIRST,
        payee: Payee::Uid(Uid::new(1)),
        slot: Some(slot),
        group: 1,
        provider,
        ttft_ms: 0,
        tokens_per_sec: 0,
        hedge: sn46_types::record::HedgeRole::None,
        speed: None,
    }
}

/// Three rate cards: a cheap one (so prices land near small holds), the dearest allowed, and a
/// free one.
pub fn card(which: u8) -> RateCard {
    let (price, payout) = match which % 3 {
        0 => ((2, 1, 3), (1, 0, 2)),
        1 => ((10_000_000, 10_000_000, 10_000_000), (10_000_000, 10_000_000, 10_000_000)),
        _ => ((0, 0, 0), (0, 0, 0)),
    };
    let rate = |(prompt, cached, completion)| PerToken { prompt, cached, completion };
    let (version, model) = (RateVersion::new(u32::from(which % 3) + 1), Model::DeepSeekV41Flash);
    let (price, payout) = (Rate::new(rate(price)).unwrap(), Rate::new(rate(payout)).unwrap());
    if payout.is_zero() {
        // A posted payout is never zero: the free card is a cost-plus card at zero cost.
        let costs: Vec<_> = Provider::ALL.iter().map(|p| (*p, payout)).collect();
        return RateCard::cost_plus(version, model, price, &costs).unwrap();
    }
    RateCard::new(version, model, price, payout).unwrap()
}

pub fn tokens(b: &mut Bytes<'_>) -> Tokens {
    let count = |b: &mut Bytes<'_>| match b.u8() % 8 {
        0 => 0,
        1 => u64::MAX,
        2 => b.u64(),
        _ => u64::from(b.u8() % 12),
    };
    let (prompt, completion) = (count(b), count(b));
    let cached = if b.flag() { prompt / 2 } else { 0 };
    let reasoning = if b.flag() { completion / 3 } else { 0 };
    Tokens::new(TokenCounts { prompt, cached, completion, reasoning }).unwrap()
}

pub fn served(b: &mut Bytes<'_>) -> Served {
    let which = b.u8() % 6;
    let t = tokens(b);
    match which {
        0 => Served::Completed { provider: t, ours: None },
        1 => Served::Completed { provider: t, ours: Some(tokens(b)) },
        2 => Served::CompletedUncounted { ours: t },
        3 => Served::Cancelled { delivered: t },
        4 => Served::Interrupted { side: FaultSide::Miner, delivered: t },
        _ => Served::Interrupted { side: FaultSide::Router, delivered: t },
    }
}

pub fn provider(which: u8) -> Provider {
    Provider::ALL[usize::from(which) % Provider::ALL.len()]
}

/// What a hold was made from, so the harness can forge a second copy of it (the type forbids
/// `Clone`; `Hold::forge_for_tests` exists only under the `test-support` feature).
#[derive(Debug, Clone, Copy)]
pub struct HoldMeta {
    pub request: RequestId,
    pub customer: u64,
    pub amount: u64,
    pub card: u8,
    pub promo: bool,
    /// The book's issue number for the hold; 0 for one it never issued.
    pub issue: u64,
}

impl HoldMeta {
    pub fn funding(&self) -> Funding {
        if self.promo { Funding::Promo } else { Funding::Cash }
    }
    pub fn forge(&self) -> Hold {
        Hold::forge_for_tests(
            HeldTerms::new(
                self.request,
                caller(self.customer),
                charge(self.amount),
                card(self.card),
                self.funding(),
            )
            .issued(self.issue),
        )
    }
}
