//! The lease-sizing rule, measured: one dominant customer, three routers, a wallet running dry.
//!
//! Run with `cargo test -p sn46-wallet --test sizing_sim -- --nocapture` to see the table that is
//! quoted in `corner-cases-wallet.md`. The assertions hold the recommended rule to its numbers.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#![allow(clippy::arithmetic_side_effects, clippy::indexing_slicing)]
#![allow(clippy::cast_possible_truncation, clippy::cast_precision_loss)]
#![allow(clippy::print_stdout, clippy::disallowed_macros, clippy::too_many_lines)]
#![allow(clippy::manual_is_multiple_of)]

use sn46_types::ids::{
    AttemptNo, CustomerId, Hotkey, KeyId, Model, Payee, Provider, RateVersion, RequestId,
    RouterInstance, SlotId, SlotNo, Uid, UnixMillis,
};
use sn46_types::money::{Funding, Lease};
use sn46_types::outcome::{AttemptFacts, Served};
use sn46_types::request::Caller;
use sn46_types::units::{Amount, PerToken, Rate, RateCard, Tokens, Units};
use sn46_wallet::book::Hold;
use sn46_wallet::book::{Admission, BookConfig, Granted, HoldRequest, LeaseBook, Pot};
use sn46_wallet::sizing::{GrantAsk, GrantRule, Sizing, grant_amount};

/// One hold: the worst case of a 10,000-token prompt with 4,096 output tokens at the launch
/// price, $0.0087.
const HOLD: u64 = 87_000_000;
/// A request ends up costing 30% of its hold (experiment D: the bound over-holds 3 to 4 times).
const CHARGE_TOKENS: u64 = HOLD * 3 / 10;
const STREAM_MILLIS: u64 = 2_000;
const TICK_MILLIS: u64 = 10;
const LEASE_MILLIS: u64 = 60_000;
const CUSTOMER: CustomerId = CustomerId::new(1);

fn card() -> RateCard {
    // One unit per completion token, so a charge is exactly the token count.
    let one = PerToken { prompt: 0, cached: 0, completion: 1 };
    RateCard::new(
        RateVersion::new(1),
        Model::DeepSeekV41Flash,
        Rate::new(one).unwrap(),
        Rate::new(one).unwrap(),
    )
    .unwrap()
}

#[derive(Clone, Copy)]
enum Rule {
    /// Experiment L's baseline: fixed slices, refilled below half, never returned.
    FixedSlices { holds: u64 },
    /// The rule proposed here.
    Recommended { sizing: Sizing, grant: GrantRule },
}

struct Router {
    book: LeaseBook,
    streams: Vec<(u64, Hold)>,
    /// Requests per second.
    rate: u64,
    carry: u64,
    admitted: u64,
    refused: u64,
}

#[derive(Default)]
struct Outcome {
    admitted: u64,
    refused: u64,
    /// Refusals while the customer still had a whole hold's worth somewhere: in the ledger or
    /// on another router. Counted until the first moment that is no longer so.
    early_refusals: u64,
    /// The most money sitting on OTHER routers at such a refusal.
    stranded_max: u64,
    /// What was left everywhere when the first request was refused.
    left_at_first_refusal: Option<u64>,
    lease_calls: u64,
    charged: u64,
    left: u64,
}

struct Sim {
    rule: Rule,
    routers: Vec<Router>,
    free: u64,
    tokens: [u64; 3],
    asked: [Option<u64>; 3],
    next_request: u128,
    now: u64,
    out: Outcome,
    exhausted: bool,
}

impl Sim {
    fn new(rule: Rule, wallet: u64, rates: [u64; 3]) -> Self {
        let sizing = match rule {
            Rule::Recommended { sizing, .. } => sizing,
            // The baseline never returns a lease by itself.
            Rule::FixedSlices { .. } => Sizing { idle_millis: u64::MAX, ..Sizing::RECOMMENDED },
        };
        let config = BookConfig { sizing, ..BookConfig::RECOMMENDED };
        let routers = rates
            .iter()
            .map(|&rate| Router {
                book: LeaseBook::new(config, RouterInstance::new(1), 1),
                streams: Vec::new(),
                rate,
                carry: 0,
                admitted: 0,
                refused: 0,
            })
            .collect();
        Self {
            rule,
            routers,
            free: wallet,
            tokens: [0; 3],
            asked: [None; 3],
            next_request: 0,
            now: 1_000,
            out: Outcome::default(),
            exhausted: false,
        }
    }

    fn available(&self, r: usize) -> u64 {
        u64::try_from(self.routers[r].book.available(Pot::cash(CUSTOMER))).unwrap()
    }

    fn refill(&mut self, r: usize) {
        let now = UnixMillis::new(self.now);
        let available = self.available(r);
        let (want, granted) = match self.rule {
            Rule::FixedSlices { holds } => {
                let slice = holds * HOLD;
                if available >= slice / 2 {
                    return;
                }
                let want = slice - available;
                (want, want.min(self.free))
            }
            Rule::Recommended { grant, .. } => {
                let Some(want) = self.routers[r].book.want_more(Pot::cash(CUSTOMER), now) else {
                    return;
                };
                let want = want.amount.units().get();
                // The ledger divides among the routers that asked for this customer lately.
                self.asked[r] = Some(self.now);
                let lately = |at: &Option<u64>| at.is_some_and(|at| self.now - at < 10_000);
                let routers = self.asked.iter().filter(|at| lately(at)).count() as u32;
                let ask = GrantAsk { want_units: want, free_units: self.free, routers };
                (want, grant_amount(&grant, ask))
            }
        };
        assert!(want > 0);
        self.out.lease_calls += 1;
        self.free -= granted;
        self.tokens[r] += 1;
        // The call the book awaits (opened by `want_more`, or now for the fixed rules).
        let call_id = self.routers[r].book.ask(Pot::cash(CUSTOMER), UnixMillis::new(0)).unwrap();
        let lease = Lease {
            customer: CUSTOMER,
            funding: Funding::Cash,
            amount: Amount::new(Units::new(granted)),
            lifetime_millis: u32::try_from(LEASE_MILLIS).unwrap(),
            token: self.tokens[r],
            call_id,
        };
        match self.routers[r].book.grant(lease, now) {
            Granted::Accepted | Granted::Empty => {}
            Granted::Refused { reason, .. } => {
                panic!("the simulation's grants are good: {reason:?}")
            }
        }
    }

    fn try_hold(&mut self, r: usize) -> bool {
        self.next_request += 1;
        let ask = HoldRequest {
            request: RequestId::from_random(self.next_request),
            caller: Caller { customer: CUSTOMER, key: KeyId::new(1) },
            amount: Amount::new(Units::new(HOLD)),
            rate: card(),
            funding: Funding::Cash,
            now: UnixMillis::new(self.now),
        };
        match self.routers[r].book.hold(ask) {
            Admission::Held(hold) => {
                self.routers[r].streams.push((self.now + STREAM_MILLIS, hold));
                true
            }
            _ => false,
        }
    }

    fn request(&mut self, r: usize) {
        // The background refill, then the request; one more refill if it was refused.
        self.refill(r);
        let admitted = self.try_hold(r) || {
            self.refill(r);
            self.try_hold(r)
        };
        if admitted {
            self.routers[r].admitted += 1;
            self.out.admitted += 1;
            return;
        }
        self.routers[r].refused += 1;
        self.out.refused += 1;
        let elsewhere: u64 = (0..3).filter(|&o| o != r).map(|o| self.available(o)).sum();
        let reachable = self.free + self.available(r);
        self.out.left_at_first_refusal.get_or_insert(reachable + elsewhere);
        if reachable + elsewhere < HOLD {
            self.exhausted = true;
        }
        if !self.exhausted {
            // The customer had the money; this router could not reach it.
            self.out.early_refusals += 1;
            self.out.stranded_max = self.out.stranded_max.max(elsewhere);
        }
    }

    fn tick(&mut self) {
        self.now += TICK_MILLIS;
        let now = UnixMillis::new(self.now);
        for r in 0..3 {
            // finished streams settle at 30% of their hold
            let (done, running): (Vec<_>, Vec<_>) = std::mem::take(&mut self.routers[r].streams)
                .into_iter()
                .partition(|s| s.0 <= self.now);
            self.routers[r].streams = running;
            for (_, hold) in done {
                let slot = SlotId {
                    hotkey: Hotkey::from_public_key([1; 32]),
                    no: SlotNo::new(1).unwrap(),
                };
                let served =
                    Served::Completed { provider: Tokens::uncached(0, CHARGE_TOKENS), ours: None };
                let settlement = hold.settle(facts(slot, Provider::DeepInfra), served);
                let outcome = self.routers[r].book.settle(settlement, now);
                self.out.charged += outcome.settled.charged.units().get();
            }
            // arrivals: `rate` per second, spread evenly
            self.routers[r].carry += self.routers[r].rate * TICK_MILLIS;
            while self.routers[r].carry >= 1_000 {
                self.routers[r].carry -= 1_000;
                self.request(r);
            }
            // the sweep and the returns, once a second
            if self.now % 1_000 == 0 {
                let _swept = self.routers[r].book.expire(now);
                let mut returns = Vec::new();
                self.routers[r].book.take_returns(u32::MAX, &mut returns);
                for ret in returns {
                    self.free += ret.fields().amount.units().get();
                }
            }
        }
    }
}

fn run(rule: Rule, wallet_holds: u64, rates: [u64; 3], seconds: u64) -> Outcome {
    let wallet = wallet_holds * HOLD;
    let mut sim = Sim::new(rule, wallet, rates);
    for _ in 0..seconds * 1_000 / TICK_MILLIS {
        sim.tick();
    }
    let leased: u128 = (0..3)
        .flat_map(|r| sim.routers[r].book.leases(Pot::cash(CUSTOMER)))
        .map(|l| u128::from(l.available) + u128::from(l.held) + u128::from(l.returning))
        .sum();
    sim.out.left = sim.free + u64::try_from(leased).unwrap();
    assert_eq!(sim.out.left + sim.out.charged, wallet, "conservation");
    sim.out
}

fn recommended() -> Rule {
    Rule::Recommended { sizing: Sizing::RECOMMENDED, grant: GrantRule::RECOMMENDED }
}

fn row(name: &str, wallet_holds: u64, out: &Outcome) {
    let holds = |units: u64| units as f64 / HOLD as f64;
    let pct = |units: u64| 100.0 * units as f64 / (wallet_holds * HOLD) as f64;
    let first = out.left_at_first_refusal.unwrap_or(0);
    println!(
        "| {name} | {} | {:.1} holds ({:.1}%) | {:.1} holds ({:.1}%) | {} | {:.1} holds |",
        out.admitted,
        holds(first),
        pct(first),
        holds(out.stranded_max),
        pct(out.stranded_max),
        out.lease_calls,
        holds(out.left),
    );
}

#[test]
fn dominant_customer_three_routers_wallet_running_dry() {
    println!(
        "| rule, traffic (req/s per router) | admitted | wallet left at the first refusal | most on other routers at a refusal | lease calls | left at the end |"
    );
    println!("|---|---|---|---|---|---|");
    let wallet = 3_000;
    let cases: [(&str, [u64; 3]); 3] = [
        ("even 10/10/10", [10, 10, 10]),
        ("skewed 24/5/1", [24, 5, 1]),
        ("one busy 30/0/0", [30, 0, 0]),
    ];
    for (traffic, rates) in cases {
        let fixed = run(Rule::FixedSlices { holds: 500 }, wallet, rates, 600);
        row(&format!("fixed slices of 500 holds, {traffic}"), wallet, &fixed);
        let ours = run(recommended(), wallet, rates, 600);
        row(&format!("recommended, {traffic}"), wallet, &ours);
        // The numbers the rule is held to: the first refusal comes with under 2% of the wallet
        // left (fixed slices: up to 32%), and no router sits on more than 1% while another
        // refuses.
        let one_percent = wallet * HOLD / 100;
        assert!(ours.left_at_first_refusal.unwrap() <= 2 * one_percent, "{traffic}");
        assert!(ours.stranded_max <= one_percent, "{traffic}");
        assert!(ours.admitted + 5 >= fixed.admitted, "{traffic}");
        assert!(ours.left <= 20 * HOLD, "{traffic}");
    }
    // Wallets that start nearly empty.
    for wallet in [100, 30, 5, 1] {
        let ours = run(recommended(), wallet, [10, 10, 10], 120);
        row(&format!("recommended, wallet of {wallet} holds, even 10/10/10"), wallet, &ours);
        let ideal = wallet * 10 / 3;
        println!("  (a single shared balance would admit about {ideal})");
        assert!(ours.left < 3 * HOLD, "wallet {wallet}: {} left", ours.left / HOLD);
    }
}

#[test]
fn a_healthy_balance_costs_few_lease_calls() {
    // $2,610 in the wallet, 250 requests a second on each of three routers, for a minute.
    let out = run(recommended(), 300_000, [250, 250, 250], 60);
    println!(
        "healthy: admitted {} refused {} lease calls {}",
        out.admitted, out.refused, out.lease_calls
    );
    assert_eq!(out.refused, 0, "a healthy balance refuses nothing, cold start included");
    assert!(out.lease_calls <= 3 * 60, "about one lease call a second per router, or fewer");
}

#[test]
fn a_thousand_small_customers_strand_nothing_once_idle() {
    // 1,000 customers each lease a little, use most of it, and stop. One unit is left in each
    // lease. After the idle time every unit is on its way back to the ledger.
    let sizing = Sizing { idle_millis: 5_000, ..Sizing::RECOMMENDED };
    let mut book =
        LeaseBook::new(BookConfig { sizing, ..BookConfig::RECOMMENDED }, RouterInstance::new(1), 1);
    let slot = SlotId { hotkey: Hotkey::from_public_key([1; 32]), no: SlotNo::new(1).unwrap() };
    for c in 0..1_000u64 {
        let customer = CustomerId::new(c);
        let lease = Lease {
            customer,
            funding: Funding::Cash,
            amount: Amount::new(Units::new(101)),
            lifetime_millis: 600_000,
            token: 1,
            call_id: book.ask(Pot::cash(customer), UnixMillis::new(0)).unwrap(),
        };
        assert_eq!(book.grant(lease, UnixMillis::new(0)), Granted::Accepted);
        let ask = HoldRequest {
            request: RequestId::from_random(u128::from(c) + 1),
            caller: Caller { customer, key: KeyId::new(c) },
            amount: Amount::new(Units::new(100)),
            rate: card(),
            funding: Funding::Cash,
            now: UnixMillis::new(1),
        };
        let Admission::Held(hold) = book.hold(ask) else { panic!("101 covers 100") };
        let served = Served::Completed { provider: Tokens::uncached(0, 100), ours: None };
        let settled =
            book.settle(hold.settle(facts(slot, Provider::DeepInfra), served), UnixMillis::new(2));
        assert_eq!(settled.settled.charged.units().get(), 100);
    }
    let stranded: u128 = (0..1_000).map(|c| book.available(Pot::cash(CustomerId::new(c)))).sum();
    assert_eq!(stranded, 1_000, "one unit stranded per customer while the leases live");
    assert_eq!(book.expire(UnixMillis::new(4_999)).customers_idled, 0);
    assert_eq!(book.expire(UnixMillis::new(5_002)).customers_idled, 1_000);
    let mut returns = Vec::new();
    book.take_returns(u32::MAX, &mut returns);
    assert_eq!(returns.len(), 1_000);
    assert!(returns.iter().all(|r| r.fields().amount.units().get() == 1 && r.fields().last));
    assert_eq!((0..1_000).map(|c| book.available(Pot::cash(CustomerId::new(c)))).sum::<u128>(), 0);
    book.debug_check();
}

/// The attempt a test settlement came from: a miner's first attempt, nothing measured.
fn facts(slot: SlotId, provider: Provider) -> AttemptFacts {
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
