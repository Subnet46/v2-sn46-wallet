//! Every corner case found, as a named test. The table in
//! `campaigns/v2-prototype-20261126/corner-cases-wallet.md` lists them by these names.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#![allow(clippy::arithmetic_side_effects, clippy::indexing_slicing)]
#![allow(clippy::disallowed_macros, clippy::print_stdout, clippy::cast_possible_truncation)]
#![allow(clippy::too_many_lines, clippy::manual_is_multiple_of)]

mod harness;

use harness::spool_fuzz::MemorySink;
use harness::{HoldMeta, caller, card, charge, facts, request, slot};
use sn46_types::ids::{CustomerId, Provider, RouterInstance, UnixMillis};
use sn46_types::money::{Funding, Lease};
use sn46_types::outcome::{FaultSide, Served};
use sn46_types::units::Tokens;
use sn46_wallet::batch::{Action, BatchConfig, Batcher, LAST_SEQ, Range};
use sn46_wallet::book::Hold;
use sn46_wallet::book::{
    Admission, BookConfig, GrantRefusal, Granted, HoldRefusal, HoldRequest,
    LEASES_PER_CUSTOMER_MAX, LeaseBook, Phase, Pot, Released, SettleOutcome, SettlePath,
};
use sn46_wallet::record::{
    Body, LeaseReturn, LeaseReturnFields, RECORD_BYTES, RecordError, Seq, SpoolRecord,
};
use sn46_wallet::sizing::Sizing;
use sn46_wallet::spool::{
    BadReason, HEADER_BYTES, HeaderError, Mode, SegmentHeader, Segments, SegmentsConfig, SpoolFull,
    Verdict, replay, scan,
};
use xxhash_rust::xxh3::xxh3_64;

// ------------------------------------------------------------------ helpers

fn config() -> BookConfig {
    BookConfig {
        holds_max: 100,
        customers_max: 10,
        settled_recent_max: 16,
        expiry_margin_millis: 0,
        drain_millis_max: 1_000,
        call_timeout_millis: 60_000,
        sizing: Sizing {
            window_millis: 1_000,
            horizon_windows: 2,
            floor_units: 10,
            ceiling_units: 10_000,
            refill_divisor: 2,
            idle_millis: 5_000,
            ask_interval_millis: 250,
        },
    }
}

fn ms(t: u64) -> UnixMillis {
    UnixMillis::new(t)
}

/// A lease that may be admitted against for `lifetime` ms from its arrival. Its call id is set
/// by `grant`, from the call the book awaits; this one is no call the book ever made.
fn lease(customer: u64, token: u64, amount: u64, lifetime: u32) -> Lease {
    let call_id = u64::MAX;
    Lease {
        customer: CustomerId::new(customer),
        funding: Funding::Cash,
        amount: charge(amount),
        lifetime_millis: lifetime,
        token,
        call_id,
    }
}

/// Grants `lease` as the answer to the call the book awaits for its customer (opening one if
/// none is open): how a router's lease client delivers a grant.
fn grant(book: &mut LeaseBook, mut lease: Lease, now: UnixMillis) -> Granted {
    if let Some(call_id) = book.ask(Pot::of_lease(&lease), UnixMillis::new(0)) {
        lease.call_id = call_id;
    }
    book.grant(lease, now)
}

fn ask(id: u128, customer: u64, amount: u64, now: u64) -> HoldRequest {
    HoldRequest {
        request: request(id),
        caller: caller(customer),
        amount: charge(amount),
        rate: card(0),
        funding: Funding::Cash,
        now: ms(now),
    }
}

fn held(book: &mut LeaseBook, id: u128, customer: u64, amount: u64, now: u64) -> Hold {
    match book.hold(ask(id, customer, amount, now)) {
        Admission::Held(hold) => hold,
        other => panic!("expected a hold, got {other:?}"),
    }
}

fn forged(id: u128, customer: u64, amount: u64) -> Hold {
    HoldMeta { request: request(id), customer, amount, card: 0, promo: false, issue: 0 }.forge()
}

/// A completed answer priced at exactly `price` units on card 0 (2 per prompt token, 3 per
/// completion token).
fn priced(price: u64) -> Served {
    let (prompt, completion) =
        if price % 3 == 0 { (0, price / 3) } else { ((price % 3) * 2 % 3, 0) };
    let completion = if price % 3 == 0 { completion } else { (price - 2 * prompt) / 3 };
    let tokens = Tokens::uncached(prompt, completion);
    assert_eq!(card(0).price().priced(tokens).units().get(), price, "helper: cannot price {price}");
    Served::Completed { provider: tokens, ours: None }
}

fn settle(book: &mut LeaseBook, hold: Hold, price: u64, now: u64) -> SettleOutcome {
    book.settle(hold.settle(facts(slot(), Provider::DeepInfra), priced(price)), ms(now))
}

/// (charged, shortfall, parts as (token, units))
fn money(outcome: &SettleOutcome) -> (u64, u64, Vec<(u64, u64)>) {
    let parts = outcome.record.map_or(Vec::new(), |r| {
        let live = r.fields().parts.into_iter().filter(|p| p.token != 0);
        live.map(|p| (p.token, p.amount.units().get())).collect()
    });
    (outcome.settled.charged.units().get(), outcome.settled.shortfall.units().get(), parts)
}

/// Everything the book wants to return right now: (customer, token, units, last).
fn returns(book: &mut LeaseBook) -> Vec<(u64, u64, u64, bool)> {
    let mut out = Vec::new();
    book.take_returns(u32::MAX, &mut out);
    out.iter()
        .map(|r| r.fields())
        .map(|f| (f.customer.get(), f.token, f.amount.units().get(), f.last))
        .collect()
}

/// A lease granted to every pot in `pots` and given straight back: each owes one return.
fn owe_returns(book: &mut LeaseBook, pots: std::ops::Range<u64>, token: u64) {
    for customer in pots {
        assert_eq!(grant(book, lease(customer, token, 5, 60_000), ms(0)), Granted::Accepted);
        assert_eq!(book.give_back(Pot::cash(CustomerId::new(customer))), charge(5));
    }
}

fn available(book: &LeaseBook, customer: u64) -> u128 {
    book.available(Pot::cash(CustomerId::new(customer)))
}

// ------------------------------------------------------------------ holds

#[test]
fn zero_hold_needs_no_lease_and_is_closed_once() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let hold = held(&mut book, 1, 1, 0, 0);
    assert_eq!(book.holds_open(), 1);
    let out = settle(&mut book, hold, 15, 1);
    // nothing was held, so nothing is charged, and the whole price is on record as shortfall
    assert_eq!(money(&out), (0, 15, vec![]));
    assert_eq!(out.path, SettlePath::Tracked);
    assert_eq!(book.holds_open(), 0);
    book.debug_check();
}

#[test]
fn zero_hold_abandoned_is_reaped_by_age() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _never_closed = held(&mut book, 1, 1, 0, 0);
    assert_eq!(book.expire(ms(999)).holds_reaped, 0);
    assert_eq!(book.expire(ms(1_000)).holds_reaped, 1);
    assert_eq!(book.holds_open(), 0);
}

#[test]
fn hold_larger_than_whole_lease_is_insufficient_and_asks_for_itself() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    assert_eq!(grant(&mut book, lease(1, 1, 100, 60_000), ms(0)), Granted::Accepted);
    let refused = book.hold(ask(1, 1, 101, 0));
    assert!(matches!(refused, Admission::Insufficient { available } if available == charge(100)));
    assert_eq!(available(&book, 1), 100, "a refused hold takes nothing");
    let want =
        book.want_more(Pot::cash(CustomerId::new(1)), ms(0)).expect("the refused hold is demand");
    assert!(want.amount.units().get() >= 1, "at least the missing unit: {want:?}");
    // a hold above the sizing ceiling still gets a lease of its own size
    let mut big = LeaseBook::new(config(), RouterInstance::new(1), 1);
    assert!(matches!(big.hold(ask(1, 2, 1_000_000, 0)), Admission::Insufficient { .. }));
    assert!(
        big.want_more(Pot::cash(CustomerId::new(2)), ms(0)).unwrap().amount.units().get()
            >= 1_000_000
    );
}

#[test]
fn hold_exactly_equal_to_available_succeeds_and_leaves_zero() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let hold = held(&mut book, 1, 1, 100, 0);
    assert_eq!(available(&book, 1), 0);
    assert!(
        matches!(book.hold(ask(2, 1, 1, 0)), Admission::Insufficient { available } if available == charge(0))
    );
    assert_eq!(book.release(hold), Released::Freed);
    assert_eq!(available(&book, 1), 100);
}

#[test]
fn hold_spans_two_leases_when_neither_covers_it() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 6, 60_000), ms(0));
    let _ = grant(&mut book, lease(1, 2, 4, 60_000), ms(0));
    let hold = held(&mut book, 1, 1, 10, 0);
    let views = book.leases(Pot::cash(CustomerId::new(1)));
    assert_eq!((views[0].held, views[1].held), (6, 4));
    // the older lease is spent and steps aside for the newer one
    assert_eq!((views[0].phase, views[1].phase), (Phase::Draining, Phase::Active));
    // charged oldest first: 6 from lease 1, 1 from lease 2; the other 3 go back to lease 2
    let out = settle(&mut book, hold, 7, 1);
    assert_eq!(money(&out), (7, 0, vec![(1, 6), (2, 1)]));
    assert_eq!(available(&book, 1), 3);
    assert_eq!(returns(&mut book), vec![(1, 1, 0, true)], "lease 1 is finished: fully charged");
    book.debug_check();
}

#[test]
fn shortfall_charges_the_hold_and_records_the_rest() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let hold = held(&mut book, 1, 1, 10, 0);
    let out = settle(&mut book, hold, 30, 1);
    assert_eq!(money(&out), (10, 20, vec![(1, 10)]));
    // the lease lost exactly the hold, never the price
    let view = book.leases(Pot::cash(CustomerId::new(1)))[0];
    assert_eq!((view.available, view.held, view.charged), (90, 0, 10));
}

#[test]
fn settle_frees_the_unused_part_of_a_hold() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let hold = held(&mut book, 1, 1, 10, 0);
    assert_eq!(available(&book, 1), 90);
    let out = settle(&mut book, hold, 3, 1);
    assert_eq!(money(&out), (3, 0, vec![(1, 3)]));
    assert_eq!(available(&book, 1), 97);
}

#[test]
fn outcomes_that_charge_nothing_free_the_whole_hold() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    for (id, side) in [(1, FaultSide::Miner), (2, FaultSide::Router)] {
        let hold = held(&mut book, id, 1, 40, 0);
        let served = Served::Interrupted { side, delivered: Tokens::uncached(5, 5) };
        let out = book.settle(hold.settle(facts(slot(), Provider::Surplus), served), ms(1));
        assert_eq!(money(&out), (0, 0, vec![]));
        // the miner is paid when the router broke the stream: that one is on us
        assert_eq!(out.settled.owed.units().get() > 0, side == FaultSide::Router);
        assert_eq!(available(&book, 1), 100);
    }
}

#[test]
fn request_id_collision_is_refused_while_open_and_after_settlement() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let hold = held(&mut book, 7, 1, 10, 0);
    let again = book.hold(ask(7, 1, 10, 0));
    assert!(matches!(again, Admission::Refused(HoldRefusal::DuplicateRequest)));
    // even for another customer: the id is the idempotency key of the whole ledger
    assert!(matches!(
        book.hold(ask(7, 2, 0, 0)),
        Admission::Refused(HoldRefusal::DuplicateRequest)
    ));
    let _ = settle(&mut book, hold, 3, 1);
    assert!(matches!(
        book.hold(ask(7, 1, 10, 2)),
        Admission::Refused(HoldRefusal::DuplicateRequest)
    ));
    assert_eq!(available(&book, 1), 97);
}

#[test]
fn repeated_settlement_returns_the_stored_result_and_moves_nothing() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let hold = held(&mut book, 7, 1, 10, 0);
    let first = settle(&mut book, hold, 3, 1);
    assert!(first.settled.fresh);
    // experiment G's third bug: the retried settle credited the unused 7 a second time
    let second = settle(&mut book, forged(7, 1, 10), 3, 2);
    assert_eq!(second.path, SettlePath::Repeat);
    assert!(!second.settled.fresh);
    assert!(second.record.is_none(), "nothing more goes to the spool");
    assert_eq!(second.settled.charged, first.settled.charged);
    assert_eq!(available(&book, 1), 97);
    assert_eq!(book.counters().settles_repeated, 1);
}

#[test]
fn forged_hold_with_another_amount_is_an_orphan_and_the_real_hold_survives() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let real = held(&mut book, 7, 1, 10, 0);
    let out = settle(&mut book, forged(7, 1, 50), 6, 1);
    assert_eq!(out.path, SettlePath::Orphan { leased: true });
    assert_eq!(book.holds_open(), 1, "the real hold is untouched");
    // the real one still closes normally; the ledger keeps the first record under this id
    let out = settle(&mut book, real, 3, 2);
    assert_eq!(out.path, SettlePath::Tracked);
    assert_eq!(book.holds_open(), 0);
    book.debug_check();
}

#[test]
fn orphan_settlement_is_charged_to_a_lease_when_one_covers_it() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let out = settle(&mut book, forged(9, 1, 10), 6, 1);
    assert_eq!(out.path, SettlePath::Orphan { leased: true });
    assert_eq!(money(&out), (6, 0, vec![(1, 6)]));
    assert_eq!(available(&book, 1), 94);
    // no lease for this customer: the record goes out unleased, the ledger collects
    let out = settle(&mut book, forged(10, 2, 10), 6, 1);
    assert_eq!(out.path, SettlePath::Orphan { leased: false });
    assert_eq!(money(&out), (6, 0, vec![]));
    assert_eq!(out.record.unwrap().leased(), charge(0));
    assert_eq!(book.counters().settles_orphan_unleased, 1);
}

#[test]
fn release_of_an_unknown_hold_moves_nothing() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let real = held(&mut book, 7, 1, 10, 0);
    assert_eq!(book.release(forged(8, 1, 10)), Released::Unknown);
    assert_eq!(book.release(forged(7, 1, 11)), Released::Unknown, "wrong amount: not ours");
    assert_eq!(book.release(forged(7, 2, 10)), Released::Unknown, "wrong customer: not ours");
    assert_eq!(available(&book, 1), 90);
    assert_eq!(book.release(real), Released::Freed);
    assert_eq!(book.release(forged(7, 1, 10)), Released::Unknown, "released twice");
    assert_eq!(available(&book, 1), 100);
    assert_eq!(book.counters().releases_unknown, 4);
}

#[test]
fn holds_max_and_customers_max_refuse_without_losing_money() {
    let mut book = LeaseBook::new(
        BookConfig { holds_max: 2, customers_max: 1, ..config() },
        RouterInstance::new(1),
        1,
    );
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let _a = held(&mut book, 1, 1, 1, 0);
    let _b = held(&mut book, 2, 1, 1, 0);
    assert!(matches!(book.hold(ask(3, 1, 1, 0)), Admission::Refused(HoldRefusal::TooManyHolds)));
    // a second customer does not fit: the book opens no call for it, so no lease can come
    assert_eq!(book.ask(Pot::cash(CustomerId::new(2)), UnixMillis::new(0)), None);
    let unasked = grant(&mut book, lease(2, 1, 50, 60_000), ms(0));
    assert_eq!(unasked, Granted::Refused { reason: GrantRefusal::UnaskedCall, give_back: None });
    assert_eq!(available(&book, 2), 0);
}

#[test]
fn customers_max_counts_customers_not_pots() {
    // One customer with cash, promo and canary money is one customer (M15).
    let mut book =
        LeaseBook::new(BookConfig { customers_max: 2, ..config() }, RouterInstance::new(1), 1);
    let pot = |customer, funding| Pot { customer: CustomerId::new(customer), funding };
    for funding in [Funding::Cash, Funding::Promo, Funding::Canary] {
        assert!(book.ask(pot(1, funding), ms(0)).is_some(), "customer 1's {funding:?} pot");
    }
    assert!(book.ask(pot(2, Funding::Promo), ms(0)).is_some(), "a second customer fits");
    assert_eq!(book.ask(pot(3, Funding::Cash), ms(0)), None, "a third does not");
    assert_eq!((book.customers(), book.accounts()), (2, 4));
    // Forgetting all of a customer's pots makes room again: retire the calls, prune.
    let done = book.expire(ms(1_000_000));
    assert_eq!(done.accounts_pruned, 4);
    assert_eq!(book.customers(), 0);
    assert!(book.ask(pot(3, Funding::Cash), ms(1_000_000)).is_some());
}

// ------------------------------------------------------------------ grants and tokens

#[test]
fn double_grant_with_the_same_token_is_ignored() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    assert_eq!(grant(&mut book, lease(1, 5, 100, 60_000), ms(0)), Granted::Accepted);
    let again = grant(&mut book, lease(1, 5, 100, 60_000), ms(0));
    assert_eq!(again, Granted::Refused { reason: GrantRefusal::StaleToken, give_back: None });
    assert_eq!(available(&book, 1), 100, "the same money is not counted twice");
}

#[test]
fn grant_with_an_older_token_is_ignored() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 5, 100, 60_000), ms(0));
    let older = grant(&mut book, lease(1, 4, 70, 60_000), ms(0));
    assert_eq!(older, Granted::Refused { reason: GrantRefusal::StaleToken, give_back: None });
    // tokens are per customer: another customer's token 4 is fine
    assert_eq!(grant(&mut book, lease(2, 4, 70, 60_000), ms(0)), Granted::Accepted);
    assert_eq!((available(&book, 1), available(&book, 2)), (100, 70));
}

#[test]
fn grant_with_token_zero_is_refused() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let got = grant(&mut book, lease(1, 0, 100, 60_000), ms(0));
    assert_eq!(got, Granted::Refused { reason: GrantRefusal::ZeroToken, give_back: None });
    assert_eq!(available(&book, 1), 0);
}

#[test]
fn grant_of_nothing_is_remembered_but_holds_nothing() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    assert_eq!(grant(&mut book, lease(1, 3, 0, 60_000), ms(0)), Granted::Empty);
    assert!(book.leases(Pot::cash(CustomerId::new(1))).is_empty());
    let stale = grant(&mut book, lease(1, 3, 10, 60_000), ms(0));
    assert_eq!(stale, Granted::Refused { reason: GrantRefusal::StaleToken, give_back: None });
}

#[test]
fn grant_already_expired_comes_back_whole() {
    let mut book = LeaseBook::new(
        BookConfig { expiry_margin_millis: 100, ..config() },
        RouterInstance::new(1),
        1,
    );
    // inside the margin counts as expired: the two clocks are not the same clock
    let got = grant(&mut book, lease(1, 1, 80, 100), ms(1_000));
    let Granted::Refused { reason: GrantRefusal::AlreadyExpired, give_back: Some(back) } = got
    else {
        panic!("{got:?}")
    };
    let f = back.fields();
    assert_eq!((f.token, f.amount, f.last), (1, charge(80), true));
    assert_eq!(grant(&mut book, lease(1, 2, 80, 101), ms(1_000)), Granted::Accepted);
}

/// Codex pass 4: a grant held back was measured from the book's last clock reading, not from
/// when it was held, so one asked at 0, received at 800 and shown at 1,100 counted 1,100 ms of
/// its 1,000 and was refused with 700 ms left.
#[test]
fn a_held_grant_counts_from_when_it_was_held_not_from_the_books_last_time() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let mut lease = lease(1, 1, 80, 1_000);
    lease.call_id = book.ask(Pot::of_lease(&lease), ms(0)).expect("a call is opened");
    book.hold_call(&lease, ms(800));
    assert_eq!(book.grant_received(lease, ms(800), ms(1_100)), Granted::Accepted);
    assert_eq!(available(&book, 1), 80);
}

#[test]
fn third_active_lease_retires_the_oldest() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    for token in 1..=3 {
        assert_eq!(grant(&mut book, lease(1, token, 10, 60_000), ms(0)), Granted::Accepted);
    }
    assert_eq!(available(&book, 1), 20);
    assert_eq!(returns(&mut book), vec![(1, 1, 10, true)]);
}

#[test]
fn exhausted_lease_retires_behind_a_newer_one() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 10, 60_000), ms(0));
    let hold = held(&mut book, 1, 1, 10, 0);
    // alone, an empty lease stays active: its own settlements refill it
    assert_eq!(book.leases(Pot::cash(CustomerId::new(1)))[0].phase, Phase::Active);
    let _ = grant(&mut book, lease(1, 2, 10, 60_000), ms(0));
    assert_eq!(book.leases(Pot::cash(CustomerId::new(1)))[0].phase, Phase::Draining);
    let _ = settle(&mut book, hold, 3, 1);
    assert_eq!(returns(&mut book), vec![(1, 1, 7, true)]);
    assert_eq!(available(&book, 1), 10);
}

#[test]
fn too_many_draining_leases_refuse_the_next_grant() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let mut open = Vec::new();
    for token in 1..=LEASES_PER_CUSTOMER_MAX as u64 {
        assert_eq!(grant(&mut book, lease(1, token, 1, 60_000), ms(0)), Granted::Accepted);
        open.push(held(&mut book, u128::from(token), 1, 1, 0));
    }
    assert!(
        book.want_more(Pot::cash(CustomerId::new(1)), ms(0)).is_none(),
        "asking would be refused"
    );
    let got = grant(&mut book, lease(1, 99, 5, 60_000), ms(0));
    assert!(matches!(
        got,
        Granted::Refused { reason: GrantRefusal::TooManyLeases, give_back: Some(_) }
    ));
    for hold in open {
        assert_eq!(book.release(hold), Released::Freed);
    }
    book.debug_check();
}

// ------------------------------------------------------------------ expiry, give-back, time

#[test]
fn settle_after_the_lease_expired_charges_that_lease_and_returns_the_rest() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 1_000), ms(0));
    let hold = held(&mut book, 1, 1, 40, 0);
    assert_eq!(book.expire(ms(1_000)).leases_expired, 1);
    // what was not held goes back at once; the lease is not finished
    assert_eq!(returns(&mut book), vec![(1, 1, 60, false)]);
    assert!(matches!(book.hold(ask(2, 1, 1, 1_000)), Admission::Insufficient { .. }));
    // the stream ends half a second after expiry: charged to the expired lease, as held
    let out = settle(&mut book, hold, 9, 1_500);
    assert_eq!(money(&out), (9, 0, vec![(1, 9)]));
    assert_eq!(out.path, SettlePath::Tracked);
    // 60 + 31 returned + 9 charged == 100, and only now is the lease closed
    assert_eq!(returns(&mut book), vec![(1, 1, 31, true)]);
    assert!(book.leases(Pot::cash(CustomerId::new(1))).is_empty());
}

#[test]
fn settle_after_give_back_charges_the_returned_lease() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let hold = held(&mut book, 1, 1, 40, 0);
    assert_eq!(book.give_back(Pot::cash(CustomerId::new(1))), charge(60));
    assert_eq!(
        book.give_back(Pot::cash(CustomerId::new(1))),
        charge(0),
        "giving back twice gives nothing"
    );
    assert_eq!(returns(&mut book), vec![(1, 1, 60, false)]);
    let out = settle(&mut book, hold, 9, 5);
    assert_eq!(money(&out), (9, 0, vec![(1, 9)]));
    assert_eq!(returns(&mut book), vec![(1, 1, 31, true)]);
}

#[test]
fn hold_is_checked_against_expiry_without_waiting_for_the_sweep() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 1_000), ms(0));
    let _in_time = held(&mut book, 1, 1, 10, 999);
    // nobody called `expire`, but the hold itself carries the time
    assert!(matches!(book.hold(ask(2, 1, 10, 1_000)), Admission::Insufficient { .. }));
}

#[test]
fn hold_reaped_after_the_drain_time_and_its_late_settlement_is_an_orphan() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 1_000), ms(0));
    let hold = held(&mut book, 1, 1, 40, 0);
    assert_eq!(book.expire(ms(1_999)).holds_reaped, 0);
    assert_eq!(book.expire(ms(2_000)).holds_reaped, 1, "expiry + drain time");
    assert_eq!(returns(&mut book), vec![(1, 1, 100, true)], "nothing leaks past the lease");
    // the stream did run: its settlement is still recorded, for the ledger to collect
    let out = settle(&mut book, hold, 9, 2_001);
    assert_eq!(out.path, SettlePath::Orphan { leased: false });
    assert_eq!(money(&out), (9, 0, vec![]));
    assert_eq!(book.counters().holds_reaped, 1);
    book.debug_check();
}

#[test]
fn give_back_racing_a_hold_in_every_order() {
    // H1: hold 30. G: give back. S1: settle H1 at 9. H2: hold 30. Every order with S1 after H1.
    let orders: [[u8; 4]; 12] = [
        *b"HGSh", *b"HGhS", *b"HSGh", *b"HShG", *b"HhGS", *b"HhSG", *b"GHSh", *b"GHhS", *b"GhHS",
        *b"hHGS", *b"hGHS", *b"hHSG",
    ];
    for order in orders {
        let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
        let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
        let (mut first, mut second, mut gave, mut charged) = (None, None, false, 0u64);
        for step in order {
            match step {
                b'H' | b'h' => {
                    let id = u128::from(step);
                    match book.hold(ask(id, 1, 30, 0)) {
                        Admission::Held(hold) => {
                            assert!(!gave, "{order:?}: nothing is admitted after a give-back");
                            if step == b'H' { first = Some(hold) } else { second = Some(hold) }
                        }
                        Admission::Insufficient { available } => {
                            assert!(gave, "{order:?}");
                            assert_eq!(available, charge(0));
                        }
                        Admission::Refused(why) => panic!("{order:?}: {why:?}"),
                    }
                }
                b'G' => {
                    let _ = book.give_back(Pot::cash(CustomerId::new(1)));
                    gave = true;
                }
                _ => {
                    if let Some(hold) = first.take() {
                        charged += settle(&mut book, hold, 9, 1).settled.charged.units().get();
                    }
                }
            }
            book.debug_check();
        }
        for hold in [first, second].into_iter().flatten() {
            assert_eq!(book.release(hold), Released::Freed);
        }
        let _ = book.give_back(Pot::cash(CustomerId::new(1)));
        let back = returns(&mut book);
        let returned: u64 = back.iter().map(|r| r.2).sum();
        assert_eq!(returned + charged, 100, "{order:?}: every unit is charged or returned");
        assert!(back.last().unwrap().3, "{order:?}: the lease is closed");
    }
}

#[test]
fn clock_going_backwards_never_revives_a_lease() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 1_000), ms(0));
    assert_eq!(book.expire(ms(2_000)).leases_expired, 1);
    // the clock now says 0 again: the lease stays expired
    assert!(matches!(book.hold(ask(1, 1, 10, 0)), Admission::Insufficient { .. }));
    assert_eq!(book.expire(ms(0)), Default::default());
    // a lease arriving now lives its lifetime from the highest time seen (2,000), not from the
    // stepped-back clock: it is still live at 3,499 and expired at 3,500
    assert_eq!(grant(&mut book, lease(1, 2, 50, 1_500), ms(0)), Granted::Accepted);
    assert_eq!(book.expire(ms(3_499)).leases_expired, 0);
    assert_eq!(book.expire(ms(3_500)).leases_expired, 1);
}

#[test]
fn u64_max_amounts_do_not_overflow() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, u64::MAX, u32::MAX), ms(0));
    let _ = grant(&mut book, lease(1, 2, u64::MAX, u32::MAX), ms(0));
    assert_eq!(available(&book, 1), 2 * u128::from(u64::MAX));
    let a = held(&mut book, 1, 1, u64::MAX, 0);
    let b = held(&mut book, 2, 1, u64::MAX, 0);
    assert!(
        matches!(book.hold(ask(3, 1, 1, 0)), Admission::Insufficient { available } if available == charge(0))
    );
    // priced far above u64: saturates, charged is the hold, shortfall is the rest of u64
    let huge = Served::Completed { provider: Tokens::uncached(u64::MAX, u64::MAX), ours: None };
    let out = book.settle(a.settle(facts(slot(), Provider::DeepInfra), huge), ms(1));
    assert_eq!(money(&out), (u64::MAX, 0, vec![(1, u64::MAX)]));
    assert_eq!(book.release(b), Released::Freed);
    assert_eq!(book.give_back(Pot::cash(CustomerId::new(1))), charge(u64::MAX));
    assert_eq!(returns(&mut book), vec![(1, 1, 0, true), (1, 2, u64::MAX, true)]);
    book.debug_check();
}

#[test]
fn a_repeated_call_is_refused_even_after_the_account_is_forgotten() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let call = book.ask(Pot::cash(CustomerId::new(1)), UnixMillis::new(0)).unwrap();
    let first = Lease { call_id: call, ..lease(1, 1, 100, 10_000) };
    assert_eq!(book.grant(first, ms(0)), Granted::Accepted);
    let _ = book.give_back(Pot::cash(CustomerId::new(1)));
    assert_eq!(returns(&mut book), vec![(1, 1, 100, true)]);
    // idle and empty, but the lease's lifetime has not passed: the account is kept
    assert_eq!(book.expire(ms(10_000)).accounts_pruned, 0);
    let replay = book.grant(first, ms(10_000));
    assert_eq!(replay, Granted::Refused { reason: GrantRefusal::RepeatedCall, give_back: None });
    assert_eq!(book.expire(ms(10_001)).accounts_pruned, 1);
    // many calls for other customers come and go: the book keeps no memory of them to roll over
    for customer in 2..200u64 {
        let _ = grant(&mut book, lease(customer % 9 + 2, customer, 1, 60_000), ms(10_001));
    }
    // forgotten now, and the same delivery is still refused: no call awaits it, and its id is
    // below the next one the book gives out
    let replay = book.grant(first, ms(10_001));
    assert_eq!(replay, Granted::Refused { reason: GrantRefusal::RepeatedCall, give_back: None });
    assert_eq!(available(&book, 1), 0, "returned money did not come back");
    // a new call is taken (the ledger never answers a new call with an old token)
    assert_eq!(grant(&mut book, lease(1, 1, 100, 10_000), ms(10_002)), Granted::Accepted);
}

#[test]
fn a_repeated_call_takes_nothing_and_returns_nothing() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let call = book.ask(Pot::cash(CustomerId::new(1)), UnixMillis::new(0)).unwrap();
    let grant = Lease { call_id: call, ..lease(1, 1, 100, 60_000) };
    assert_eq!(book.grant(grant, ms(0)), Granted::Accepted);
    let again = Lease { token: 2, amount: charge(500), ..grant };
    assert_eq!(
        book.grant(again, ms(0)),
        Granted::Refused { reason: GrantRefusal::RepeatedCall, give_back: None }
    );
    let unasked = Lease { call_id: call + 1_000, ..again };
    assert_eq!(
        book.grant(unasked, ms(0)),
        Granted::Refused { reason: GrantRefusal::UnaskedCall, give_back: None }
    );
    assert_eq!(available(&book, 1), 100);
    book.debug_check();
}

#[test]
fn a_below_floor_answer_holds_the_customer_directly_until_a_grant_comes() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 7);
    let pot = Pot::cash(CustomerId::new(1));
    assert!(matches!(book.hold(ask(1, 1, 50, 0)), Admission::Insufficient { .. }));
    let call = book.want_more(pot, ms(0)).unwrap().call_id;
    assert!(!book.below_floor(pot, call + 1, ms(1)), "only the call it waits on");
    assert!(book.below_floor(pot, call, ms(1)));
    assert!(!book.below_floor(pot, call, ms(1)), "the call is done");
    assert!(book.direct(pot, ms(2)));
    assert!(book.want_more(pot, ms(2)).is_none(), "no lease asked for while direct");
    let wait = config().sizing.ask_interval_millis * 4;
    assert!(!book.direct(pot, ms(1 + wait)), "direct ends with the empty-grant wait");
    let again = book.want_more(pot, ms(1 + wait)).unwrap();
    assert_ne!(again.call_id, call, "a new call after the wait");
    let granted = Lease { call_id: again.call_id, ..lease(1, 1, 50, 60_000) };
    assert_eq!(book.grant(granted, ms(2 + wait)), Granted::Accepted);
    assert!(!book.direct(pot, ms(2 + wait)));
    book.debug_check();
}

#[test]
fn a_call_waits_for_its_answer_and_is_asked_again_under_the_same_id() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 7);
    let customer = CustomerId::new(1);
    assert!(matches!(book.hold(ask(1, 1, 50, 0)), Admission::Insufficient { .. }));
    let first = book.want_more(Pot::cash(customer), ms(0)).unwrap();
    assert_eq!(first.call_id, 7, "ids start where the router said");
    let retry = book.want_more(Pot::cash(customer), ms(10)).unwrap();
    assert_eq!(retry, first, "unanswered: the same call again");
    let granted = Lease { call_id: first.call_id, ..lease(1, 1, 50, 60_000) };
    assert_eq!(book.grant(granted, ms(10)), Granted::Accepted);
}

#[test]
fn a_retry_asks_for_what_the_first_ask_did_so_its_full_grant_is_not_short() {
    // More demand while the call is out must not change what the call asked for: the ledger
    // answers the id with the grant it made for the first amount (Codex pass 6).
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 7);
    let customer = CustomerId::new(1);
    assert!(matches!(book.hold(ask(1, 1, 50, 0)), Admission::Insufficient { .. }));
    let first = book.want_more(Pot::cash(customer), ms(0)).unwrap();
    assert!(matches!(book.hold(ask(2, 1, 5_000, 1)), Admission::Insufficient { .. }));
    let retry = book.want_more(Pot::cash(customer), ms(2)).unwrap();
    assert_eq!(retry, first, "the same call, the same amount");
    let granted =
        Lease { call_id: first.call_id, ..lease(1, 1, first.amount.units().get(), 60_000) };
    assert_eq!(book.grant(granted, ms(3)), Granted::Accepted);
    // A full grant: the next need is asked for at once, no wait.
    assert!(matches!(book.hold(ask(3, 1, 1_000_000, 4)), Admission::Insufficient { .. }));
    assert!(book.want_more(Pot::cash(customer), ms(4)).is_some(), "a full grant starts no wait");
    book.debug_check();
}

#[test]
fn want_more_waits_after_a_short_grant_and_longer_after_an_empty_one() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let customer = CustomerId::new(1);
    assert!(book.want_more(Pot::cash(customer), ms(0)).is_none(), "no demand, no ask");
    assert!(matches!(book.hold(ask(1, 1, 50, 0)), Admission::Insufficient { .. }));
    let want = book.want_more(Pot::cash(customer), ms(0)).unwrap().amount.units().get();
    assert!(want >= 50);
    // a full grant: ask again as soon as there is need
    assert_eq!(grant(&mut book, lease(1, 1, want, 60_000), ms(0)), Granted::Accepted);
    assert!(matches!(book.hold(ask(2, 1, want + 1, 1)), Admission::Insufficient { .. }));
    let more = book.want_more(Pot::cash(customer), ms(1)).unwrap().amount.units().get();
    // a short grant: the balance is running out, wait 250 ms
    assert_eq!(grant(&mut book, lease(1, 2, more - 1, 60_000), ms(1)), Granted::Accepted);
    assert!(matches!(book.hold(ask(3, 1, 1_000_000, 2)), Admission::Insufficient { .. }));
    assert!(book.want_more(Pot::cash(customer), ms(250)).is_none());
    let again = book.want_more(Pot::cash(customer), ms(251)).unwrap();
    // an empty grant: wait four times as long
    assert_eq!(grant(&mut book, lease(1, 3, 0, 60_000), ms(251)), Granted::Empty);
    assert!(again.amount.units().get() > 0);
    assert!(matches!(book.hold(ask(4, 1, 1_000_000, 252)), Admission::Insufficient { .. }));
    assert!(book.want_more(Pot::cash(customer), ms(1_250)).is_none());
    assert!(book.want_more(Pot::cash(customer), ms(1_251)).is_some());
}

#[test]
fn idle_customer_gives_its_lease_back() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let hold = held(&mut book, 1, 1, 10, 0);
    assert_eq!(book.expire(ms(4_999)).customers_idled, 0);
    assert_eq!(book.expire(ms(5_000)).customers_idled, 1);
    assert_eq!(returns(&mut book), vec![(1, 1, 90, false)]);
    assert!(
        book.want_more(Pot::cash(CustomerId::new(1)), ms(5_000)).is_none(),
        "idle wants nothing"
    );
    // the stream that is still running is unaffected
    let out = settle(&mut book, hold, 9, 5_001);
    assert_eq!(money(&out), (9, 0, vec![(1, 9)]));
    assert_eq!(returns(&mut book), vec![(1, 1, 1, true)]);
}

#[test]
fn take_returns_respects_its_limit_and_loses_nothing() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    for customer in 1..=3 {
        let _ = grant(&mut book, lease(customer, 1, 10, 60_000), ms(0));
        let _ = book.give_back(Pot::cash(CustomerId::new(customer)));
    }
    let mut out = Vec::new();
    assert_eq!(book.take_returns(0, &mut out), 0);
    assert_eq!(book.take_returns(2, &mut out), 2);
    assert!(book.returns_pending());
    assert_eq!(book.take_returns(2, &mut out), 1);
    assert!(!book.returns_pending());
    assert_eq!(out.iter().map(|r| r.fields().amount.units().get()).sum::<u64>(), 30);
}

// ------------------------------------------------------------------ the record and the spool file

fn ret(n: u64) -> Body {
    let fields = LeaseReturnFields {
        customer: CustomerId::new(n),
        router: RouterInstance::new(1),
        token: n + 1,
        amount: charge(n),
        last: n % 2 == 0,
        at: ms(n),
    };
    Body::Return(LeaseReturn::new(fields).unwrap())
}

fn settle_body(id: u128, charged: u64) -> Body {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 1_000, 60_000), ms(0));
    let hold = held(&mut book, id, 1, 500, 0);
    Body::Settle(settle(&mut book, hold, charged, 1).record.unwrap())
}

/// The settlement of `settle_body` again, as the record of another attempt of the same request.
fn other_attempt(body: Body) -> Body {
    let Body::Settle(record) = body else { panic!("a settlement") };
    let fields = sn46_wallet::record::SettlementFields {
        attempt: sn46_types::ids::AttemptNo::from_wire(2).unwrap(),
        ..*record.fields()
    };
    Body::Settle(sn46_wallet::record::SettlementRecord::new(fields).unwrap())
}

fn file(epoch: u64, first: u64, bodies: &[Body]) -> Vec<u8> {
    let mut bytes = SegmentHeader { epoch, first_seq: Seq::new(first) }.to_bytes().to_vec();
    for (i, body) in bodies.iter().enumerate() {
        bytes.extend_from_slice(
            &SpoolRecord { seq: Seq::new(first + i as u64), body: *body }.to_bytes(),
        );
    }
    bytes
}

fn at(index: usize) -> usize {
    HEADER_BYTES + index * RECORD_BYTES
}

/// Recompute a record's checksum after editing it: damage that a checksum cannot catch.
fn reseal(record: &mut [u8]) {
    let sum = xxh3_64(&record[..RECORD_BYTES - 8]);
    record[RECORD_BYTES - 8..RECORD_BYTES].copy_from_slice(&sum.to_le_bytes());
}

fn seqs(bytes: &[u8], mode: Mode) -> Vec<u64> {
    let mut out = Vec::new();
    scan(bytes, mode, |r| out.push(r.seq.get()));
    out
}

#[test]
fn record_round_trips_in_256_bytes() {
    for body in [settle_body(1, 9), settle_body(2, 900), ret(4), ret(5)] {
        let record = SpoolRecord { seq: Seq::new(77), body };
        let bytes = record.to_bytes();
        assert_eq!(bytes.len(), 256);
        assert_eq!(SpoolRecord::from_bytes(&bytes), Ok(record));
        assert_eq!(SpoolRecord::from_bytes(&bytes[..255]), Err(RecordError::Length));
    }
    assert_eq!(SpoolRecord::from_bytes(&[0u8; RECORD_BYTES]), Err(RecordError::Magic));
}

#[test]
fn spool_truncated_at_every_byte_and_flipped_at_every_bit() {
    // 5 records: every one of the 1,321 cuts and 10,560 single-bit flips is checked
    let seed: Vec<u8> = [1, 0, 0, 0, 0, 0, 0, 0, 0, 5]
        .iter()
        .copied()
        .chain((0..200u32).map(|i| (i * 37 % 251) as u8))
        .collect();
    harness::spool_fuzz::every_offset(&seed);
}

#[test]
fn zero_filled_tail_is_clean_and_a_torn_record_is_a_torn_tail() {
    let clean = file(1, 10, &[ret(1), ret(2), ret(3)]);
    let mut padded = clean.clone();
    padded.extend_from_slice(&[0u8; 1_000]);
    let scanned = scan(&padded, Mode::Strict, |_| {});
    assert_eq!(
        (scanned.verdict(), scanned.prefix, scanned.zero_tail_bytes),
        (Verdict::Clean, 3, 1_000)
    );
    assert_eq!(scanned.next_seq, Seq::new(13), "zeros use up no sequence numbers");
    // a partial last record
    let torn = &clean[..clean.len() - 1];
    let scanned = scan(torn, Mode::Strict, |_| {});
    assert_eq!((scanned.verdict(), scanned.prefix), (Verdict::TornTail, 2));
    assert_eq!(scanned.first_bad.unwrap().reason, BadReason::Partial);
    assert_eq!(scanned.next_seq, Seq::new(13), "the torn record's number is not reused");
    // a last record half flushed: right length, zeros where the second half should be
    let mut half = clean.clone();
    half[at(2) + 100..].fill(0);
    let scanned = scan(&half, Mode::Strict, |_| {});
    assert_eq!((scanned.verdict(), scanned.prefix), (Verdict::TornTail, 2));
    assert_eq!(scanned.first_bad.unwrap().reason, BadReason::Record(RecordError::Checksum));
}

#[test]
fn zeroed_tail_that_swallowed_records_looks_clean_and_only_the_watermark_tells() {
    // Records 12 and 13 were durable; the disk gave back zeros. Nothing in the file says so.
    let mut bytes = file(1, 10, &[ret(1), ret(2), ret(3), ret(4)]);
    bytes[at(2)..].fill(0);
    let scanned = scan(&bytes, Mode::Salvage, |_| {});
    assert_eq!((scanned.verdict(), scanned.prefix), (Verdict::Clean, 2));
    // The ledger's watermark for this spool (say 13) is above `next_seq - 1`: that comparison
    // is the only detector, and recovery must make it (rule R12).
    assert_eq!(scanned.next_seq, Seq::new(12));
}

#[test]
fn duplicate_and_out_of_order_records_are_not_replayed() {
    let clean = file(1, 10, &[ret(1), ret(2), ret(3), ret(4)]);
    // record 10 written again where 11 belongs
    let mut dup = clean.clone();
    dup.copy_within(at(0)..at(1), at(1));
    let scanned = scan(&dup, Mode::Salvage, |_| {});
    let bad = scanned.first_bad.unwrap();
    assert_eq!((bad.seq, bad.reason), (Seq::new(11), BadReason::Misplaced { found: Seq::new(10) }));
    assert_eq!(seqs(&dup, Mode::Salvage), vec![10, 12, 13]);
    assert_eq!(seqs(&dup, Mode::Strict), vec![10]);
    assert_eq!(scanned.verdict(), Verdict::DamagedMiddle);
    // records 11 and 12 swapped
    let mut swapped = clean.clone();
    swapped[at(1)..at(2)].copy_from_slice(&clean[at(2)..at(3)]);
    swapped[at(2)..at(3)].copy_from_slice(&clean[at(1)..at(2)]);
    assert_eq!(seqs(&swapped, Mode::Salvage), vec![10, 13]);
    assert_eq!(scan(&swapped, Mode::Salvage, |_| {}).bad, 2);
}

#[test]
fn corrupted_checksum_in_the_middle_stops_strict_and_is_stepped_over_by_salvage() {
    let mut bytes = file(1, 1, &[settle_body(1, 9), settle_body(2, 9), settle_body(3, 9)]);
    bytes[at(1) + 60] ^= 0x10;
    assert_eq!(seqs(&bytes, Mode::Strict), vec![1]);
    assert_eq!(seqs(&bytes, Mode::Salvage), vec![1, 3]);
    let scanned = scan(&bytes, Mode::Salvage, |_| {});
    assert_eq!(
        (scanned.verdict(), scanned.bad, scanned.after_damage),
        (Verdict::DamagedMiddle, 1, 1)
    );
    assert_eq!(scanned.first_bad.unwrap().offset, at(1) as u64);
}

#[test]
fn record_from_a_newer_format_is_reported_not_guessed() {
    let clean = file(1, 1, &[ret(1), ret(2), ret(3)]);
    // a newer record version, correctly checksummed
    let mut newer = clean.clone();
    let next = sn46_types::record::RECORD_VERSION + 1;
    newer[at(1) + 4] = next;
    reseal(&mut newer[at(1)..at(2)]);
    let scanned = scan(&newer, Mode::Salvage, |_| {});
    assert_eq!(
        scanned.first_bad.unwrap().reason,
        BadReason::Record(RecordError::Version { found: next })
    );
    assert_eq!(scanned.verdict(), Verdict::NewerFormat);
    assert_eq!(seqs(&newer, Mode::Strict), vec![1]);
    // a record kind this code does not know
    let mut kind = clean.clone();
    kind[at(0) + 5] = 9;
    reseal(&mut kind[at(0)..at(1)]);
    let scanned = scan(&kind, Mode::Strict, |_| {});
    assert_eq!(
        scanned.first_bad.unwrap().reason,
        BadReason::Record(RecordError::Kind { found: 9 })
    );
    assert_eq!((scanned.verdict(), scanned.yielded), (Verdict::NewerFormat, 0));
    // a newer segment format: nothing is read at all
    let mut segment = clean.clone();
    segment[8] = 2;
    let sum = xxh3_64(&segment[..32]);
    segment[32..40].copy_from_slice(&sum.to_le_bytes());
    let scanned = scan(&segment, Mode::Salvage, |_| {});
    assert_eq!(scanned.verdict(), Verdict::Unreadable(HeaderError::NewerVersion { version: 2 }));
    assert_eq!(scanned.yielded, 0);
}

#[test]
fn record_with_a_stray_bit_or_broken_rule_under_a_good_checksum_is_refused() {
    let good = SpoolRecord { seq: Seq::new(5), body: ret(3) }.to_bytes();
    let edit = |offset: usize, value: u8| {
        let mut bytes = good;
        bytes[offset] = value;
        reseal(&mut bytes);
        SpoolRecord::from_bytes(&bytes)
    };
    assert_eq!(edit(40, 1), Err(RecordError::Reserved), "a return has no api key field");
    assert_eq!(edit(7, 0x80), Err(RecordError::Reserved), "unknown flag");
    assert_eq!(edit(6, 1), Err(RecordError::Reserved), "a return has no outcome");
    let mut zero_seq = good;
    zero_seq[8..16].fill(0);
    reseal(&mut zero_seq);
    assert_eq!(SpoolRecord::from_bytes(&zero_seq), Err(RecordError::Sequence));
    // a settlement whose amounts do not add up
    let settle = SpoolRecord { seq: Seq::new(5), body: settle_body(1, 9) }.to_bytes();
    let mut wrong = settle;
    wrong[64] ^= 1;
    reseal(&mut wrong);
    assert_eq!(SpoolRecord::from_bytes(&wrong), Err(RecordError::Money));
    let mut model = settle;
    model[227] = 200;
    reseal(&mut model);
    assert_eq!(SpoolRecord::from_bytes(&model), Err(RecordError::Code));
}

#[test]
fn empty_and_headerless_files_replay_nothing() {
    assert_eq!(scan(&[], Mode::Salvage, |_| {}).verdict(), Verdict::Unreadable(HeaderError::Empty));
    let header = SegmentHeader { epoch: 3, first_seq: Seq::new(9) }.to_bytes();
    for cut in 1..HEADER_BYTES {
        let verdict = scan(&header[..cut], Mode::Salvage, |_| {}).verdict();
        assert_eq!(verdict, Verdict::Unreadable(HeaderError::Torn), "cut at {cut}");
    }
    assert_eq!(
        scan(&[0u8; 500], Mode::Salvage, |_| {}).verdict(),
        Verdict::Unreadable(HeaderError::Torn)
    );
    let only = scan(&header, Mode::Salvage, |_| {});
    assert_eq!((only.verdict(), only.next_seq), (Verdict::Clean, Seq::new(9)));
    assert_eq!(
        scan(&[7u8; 500], Mode::Salvage, |_| {}).verdict(),
        Verdict::Unreadable(HeaderError::Magic)
    );
}

#[test]
fn sequence_numbers_at_the_end_of_u64() {
    let bytes = file(1, u64::MAX - 1, &[ret(1), ret(2)]);
    let mut longer = bytes.clone();
    longer.extend_from_slice(&[9u8; RECORD_BYTES]);
    let scanned = scan(&longer, Mode::Salvage, |_| {});
    assert_eq!((scanned.yielded, scanned.bad), (2, 1));
    assert_eq!(scanned.next_seq, Seq::new(u64::MAX), "saturates, never wraps to a used number");
}

#[test]
fn replay_is_exactly_once_into_an_idempotent_sink() {
    let bytes = file(7, 1, &[settle_body(1, 9), ret(2), settle_body(3, 30), ret(4)]);
    let mut sink = MemorySink::default();
    let first = replay(&bytes, Mode::Salvage, Seq::NONE, &mut sink);
    assert_eq!((first.fresh, first.duplicates, first.skipped), (4, 0, 0));
    let second = replay(&bytes, Mode::Salvage, Seq::NONE, &mut sink);
    assert_eq!((second.fresh, second.duplicates, second.conflicts), (0, 4, 0));
    assert_eq!((sink.settles.len(), sink.returns.len()), (2, 2));
    // with the watermark at 2, only 3 and 4 are offered at all
    let mut later = MemorySink::default();
    let part = replay(&bytes, Mode::Salvage, Seq::new(2), &mut later);
    assert_eq!((part.skipped, part.fresh), (2, 2));
}

#[test]
fn same_request_settled_on_two_routers_first_wins_and_the_conflict_is_counted() {
    // A retry storm: request 5 ran on router A (charged 9) and on router B (charged 30).
    let a = file(0xA, 1, &[settle_body(5, 9)]);
    let b = file(0xB, 1, &[settle_body(5, 30)]);
    let mut sink = MemorySink::default();
    assert_eq!(replay(&a, Mode::Salvage, Seq::NONE, &mut sink).fresh, 1);
    let second = replay(&b, Mode::Salvage, Seq::NONE, &mut sink);
    assert_eq!((second.fresh, second.duplicates, second.conflicts), (0, 1, 1));
    let kept = sink.settles[&(request(5), sn46_types::ids::AttemptNo::FIRST)];
    assert_eq!(kept.fields().charged, charge(9), "one charge per request id: the first");
}

#[test]
fn both_attempts_of_one_request_are_kept() {
    // A hedge writes one row per attempt: the ledger's identity is (request, attempt), so the
    // loser's row is not mistaken for a duplicate of the winner's.
    let first = settle_body(6, 9);
    let a = file(0xA, 1, &[first, other_attempt(first)]);
    let mut sink = MemorySink::default();
    let got = replay(&a, Mode::Salvage, Seq::NONE, &mut sink);
    assert_eq!((got.fresh, got.duplicates, got.conflicts), (2, 0, 0));
    assert_eq!(sink.settles.len(), 2);
}

#[test]
fn a_call_opened_after_a_quiet_spell_lives_its_whole_timeout() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    assert_eq!(book.expire(ms(0)), Default::default());
    // Nothing happens for longer than the call timeout; then a call is opened.
    let call = book.ask(Pot::cash(CustomerId::new(1)), ms(100_000)).unwrap();
    assert_eq!(book.expire(ms(100_001)).calls_retired, 0, "stamped now, not at the last tick");
    let granted = book.grant(Lease { call_id: call, ..lease(1, 1, 100, 60_000) }, ms(100_002));
    assert_eq!(granted, Granted::Accepted);
}

#[test]
fn segments_rotate_and_only_acknowledged_files_are_deleted() {
    let config = SegmentsConfig { segment_records_max: 2, segments_max: 3 };
    let mut segments = Segments::new(config, Seq::new(100));
    assert_eq!(segments.room(), 6);
    let mut placed = Vec::new();
    for seq in 100..106 {
        placed.push(segments.place(Seq::new(seq)).unwrap());
    }
    let firsts: Vec<u64> = placed.iter().map(|p| p.segment_first.get()).collect();
    assert_eq!(firsts, vec![100, 100, 102, 102, 104, 104]);
    assert_eq!(placed.iter().filter(|p| p.opens_segment).count(), 3);
    assert_eq!(placed[1].offset, (HEADER_BYTES + RECORD_BYTES) as u64);
    assert_eq!((segments.room(), segments.place(Seq::new(106))), (0, Err(SpoolFull)));
    // nothing acknowledged: nothing may be deleted
    assert_eq!(segments.pop_deletable(), None);
    segments.ack(Seq::new(100));
    assert_eq!(segments.pop_deletable(), None, "101 is not acknowledged yet");
    segments.ack(Seq::new(103));
    segments.ack(Seq::new(101));
    assert_eq!(segments.acked(), Seq::new(103), "the watermark never goes back");
    assert_eq!(segments.pop_deletable(), Some(Seq::new(100)));
    assert_eq!(segments.pop_deletable(), Some(Seq::new(102)));
    assert_eq!(segments.pop_deletable(), None);
    segments.ack(Seq::new(105));
    assert_eq!(segments.pop_deletable(), None, "the segment being written is never deleted");
    assert_eq!(segments.place(Seq::new(106)).unwrap().segment_first, Seq::new(106));
    assert_eq!(segments.pop_deletable(), Some(Seq::new(104)));
    segments.debug_check();
}

// ------------------------------------------------------------------ the batch writer

fn batch_config() -> BatchConfig {
    BatchConfig {
        queue_max: 8,
        append_records_max: 4,
        batch_records_max: 3,
        batch_age_millis_max: 20,
        retry_base_millis: 50,
        retry_max_millis: 150,
    }
}

fn range(first: u64, last: u64) -> Range {
    Range { first: Seq::new(first), last: Seq::new(last) }
}

/// A writer with `n` records pushed and synced to the spool.
fn durable(n: u64) -> Batcher {
    let mut batcher = Batcher::new(batch_config(), Seq::FIRST);
    for i in 0..n {
        assert_eq!(batcher.push_reserved(ret(i), ms(0)), Ok(Seq::new(i + 1)));
    }
    let mut done = 0;
    while done < n {
        let Action::Append(appended) = batcher.poll(ms(0)) else { panic!("an append is due") };
        batcher.append_done(appended).unwrap();
        done = appended.last.get();
    }
    batcher
}

#[test]
fn batch_goes_out_by_size_or_by_age_and_never_before_the_spool_has_it() {
    let mut batcher = Batcher::new(batch_config(), Seq::FIRST);
    let _ = batcher.push_reserved(ret(1), ms(0)).unwrap();
    assert_eq!(batcher.poll(ms(0)), Action::Append(range(1, 1)));
    // not durable yet: even an old record is not sent
    assert_eq!(batcher.poll(ms(500)), Action::Idle { wake_at: None });
    batcher.append_done(range(1, 1)).unwrap();
    assert_eq!(batcher.durable(), Seq::new(1));
    // durable, pushed at 0, so due since 20
    assert_eq!(batcher.poll(ms(500)), Action::Send { range: range(1, 1), attempt: 1 });
    batcher.send_done(range(1, 1)).unwrap();
    assert_eq!((batcher.acked(), batcher.queued()), (Seq::new(1), 0));
    // by size: three durable records go at once, without waiting for the age
    let mut full = durable(4);
    assert_eq!(full.poll(ms(0)), Action::Send { range: range(1, 3), attempt: 1 });
    // by age: one record waits until it is 20 ms old
    let mut one = durable(1);
    assert_eq!(one.poll(ms(19)), Action::Idle { wake_at: Some(ms(20)) });
    assert_eq!(one.poll(ms(20)), Action::Send { range: range(1, 1), attempt: 1 });
}

#[test]
fn failed_batch_is_retried_unchanged_with_a_growing_bounded_wait() {
    let mut batcher = durable(2);
    assert_eq!(batcher.poll(ms(100)), Action::Send { range: range(1, 2), attempt: 1 });
    // more records arrive and become durable while the batch is out
    let _ = batcher.push_reserved(ret(9), ms(100)).unwrap();
    assert_eq!(batcher.poll(ms(100)), Action::Append(range(3, 3)));
    batcher.append_done(range(3, 3)).unwrap();
    let mut now = 100;
    for (attempt, wait) in [(2, 50), (3, 100), (4, 150), (5, 150)] {
        batcher.send_failed(range(1, 2), ms(now)).unwrap();
        assert_eq!(
            batcher.poll(ms(now + wait - 1)),
            Action::Idle { wake_at: Some(ms(now + wait)) }
        );
        now += wait;
        // the same two records, although a third is ready: nothing is reordered or regrouped
        assert_eq!(batcher.poll(ms(now)), Action::Send { range: range(1, 2), attempt });
    }
    batcher.send_done(range(1, 2)).unwrap();
    assert_eq!(batcher.acked(), Seq::new(2));
    assert_eq!(batcher.poll(ms(now)), Action::Send { range: range(3, 3), attempt: 1 });
}

#[test]
fn batch_whose_acknowledgement_was_lost_is_sent_again() {
    // The ledger applied 1..=2 but the router never heard. It must resend the same records;
    // the ledger skips them by request id and by its own watermark for this spool.
    let mut batcher = durable(2);
    let Action::Send { range: sent, .. } = batcher.poll(ms(100)) else { panic!() };
    let first: Vec<SpoolRecord> = batcher.records(sent).copied().collect();
    batcher.send_failed(sent, ms(100)).unwrap();
    let Action::Send { range: again, attempt: 2 } = batcher.poll(ms(150)) else { panic!() };
    assert_eq!(again, sent);
    assert_eq!(batcher.records(again).copied().collect::<Vec<_>>(), first);
}

#[test]
fn full_spool_does_not_starve_the_batches_that_would_empty_it() {
    // Found by the fuzzer. The spool is full, so every append fails; with no wait between
    // retries, a writer that always preferred the append never sent the batch whose
    // acknowledgement is the only thing that frees spool space.
    let config = BatchConfig { retry_base_millis: 0, batch_age_millis_max: 0, ..batch_config() };
    let mut batcher = Batcher::new(config, Seq::FIRST);
    let _ = batcher.push_reserved(ret(1), ms(0)).unwrap();
    let Action::Append(first) = batcher.poll(ms(0)) else { panic!() };
    batcher.append_done(first).unwrap();
    let _ = batcher.push_reserved(ret(2), ms(0)).unwrap();
    let mut sent = false;
    for _ in 0..4 {
        match batcher.poll(ms(0)) {
            Action::Append(appending) => batcher.append_failed(appending, ms(0)).unwrap(),
            Action::Send { range, .. } => {
                batcher.send_done(range).unwrap();
                sent = true;
            }
            Action::Idle { .. } => {}
        }
    }
    assert!(sent, "the batch got its turn between failing appends");
}

#[test]
fn settlement_of_an_admitted_hold_always_has_a_place_and_spare_records_wait() {
    let mut batcher = Batcher::new(batch_config(), Seq::FIRST);
    // 8 places: admit while places remain, counting open holds
    let mut holds_open = 0;
    while batcher.can_admit(holds_open) {
        holds_open += 1;
    }
    assert_eq!(holds_open, 8);
    // a return or an orphan settlement may not take a reserved place
    let refused = batcher.push_spare(ret(1), holds_open, ms(0)).unwrap_err();
    assert_eq!(*refused.0, ret(1), "the record comes back to wait");
    // every admitted hold settles, with the ledger and the disk both stalled
    for i in 0..8 {
        assert!(batcher.push_reserved(ret(i), ms(0)).is_ok());
    }
    assert!(!batcher.can_admit(0), "the queue is full: admission stops, settlement never did");
    assert!(batcher.push_spare(ret(1), 0, ms(0)).is_err());
}

#[test]
fn a_capped_take_of_returns_does_not_starve_the_higher_pots() {
    // Codex pass 3: every take began at the lowest pot. With 256 lower pots owing again before
    // each take of at most 256, pot 257's return never left the book.
    let mut book =
        LeaseBook::new(BookConfig { customers_max: 300, ..config() }, RouterInstance::new(1), 1);
    owe_returns(&mut book, 0..257, 1);
    let mut out = Vec::new();
    for token in 2..4 {
        out.clear();
        assert_eq!(book.take_returns(256, &mut out), 256);
        if out.iter().any(|r| r.fields().customer == CustomerId::new(256)) {
            return;
        }
        // The lower pots owe again before the next take.
        owe_returns(&mut book, 0..256, token);
    }
    panic!("pot 256's return was never taken");
}

#[test]
fn no_place_is_promised_once_the_sequence_numbers_are_spent() {
    // One number is left. It was promised to no hold yet, so one hold may be admitted, and then
    // none: a second settlement would have found the queue with room and no number to give.
    let mut batcher = Batcher::new(batch_config(), Seq::new(LAST_SEQ));
    assert!(batcher.can_admit(0));
    assert!(!batcher.can_admit(1), "the last number is the open hold's");
    assert!(batcher.push_spare(ret(1), 1, ms(0)).is_err(), "nor is it a spare one");
    assert_eq!(batcher.push_reserved(ret(1), ms(0)), Ok(Seq::new(LAST_SEQ)));
    assert!(!batcher.can_admit(0), "the numbers are spent");
    assert!(batcher.push_spare(ret(2), 0, ms(0)).is_err());
    batcher.debug_check();
}

/// Codex pass 3: `u64::MAX` was a usable number, but the spool cannot acknowledge a record
/// carrying it (a segment's end saturates there); pass 4: nor can the ledger store one past
/// `i64::MAX`. The last number goes through the spool's
/// bookkeeping like any other: placed, acknowledged, its segment deleted once it is not the open
/// one.
#[test]
fn the_last_sequence_number_is_placed_acknowledged_and_deleted_through_the_spool() {
    let mut batcher = Batcher::new(batch_config(), Seq::new(LAST_SEQ));
    let config = SegmentsConfig { segment_records_max: 1, segments_max: 2 };
    let mut segments = Segments::new(config, Seq::new(LAST_SEQ));
    let seq = batcher.push_reserved(ret(1), ms(0)).unwrap();
    assert_eq!(batcher.numbers_left(), 0);
    // Codex pass 4: the ledger stores a record's number as a signed 64-bit integer, so a return
    // given the last number must convert, or its delivery and replay would fail for ever.
    assert!(i64::try_from(seq.get()).is_ok(), "the ledger can store the last number");
    assert_eq!(segments.next_seq(), seq, "the spool expects the number the batcher gave");
    let placed = segments.place(seq).unwrap();
    assert!(placed.opens_segment);
    assert_eq!(segments.next_seq(), Seq::new(LAST_SEQ + 1), "the number after the last one");
    segments.ack(seq);
    assert_eq!(segments.acked(), seq, "the last record is acknowledged");
    assert_eq!(segments.pop_deletable(), None, "the open segment is kept");
    // Nothing past it is a record's number: a queue that would give one next takes nothing.
    let mut past = Batcher::new(batch_config(), Seq::new(LAST_SEQ + 1));
    assert_eq!(past.numbers_left(), 0);
    assert!(!past.can_admit(0));
    assert!(past.push_spare(ret(2), 0, ms(0)).is_err());
}

#[test]
fn reports_that_match_nothing_in_flight_change_nothing() {
    let mut batcher = durable(2);
    assert!(batcher.send_done(range(1, 2)).is_err(), "nothing was sent");
    assert!(batcher.append_done(range(1, 2)).is_err());
    let Action::Send { range: sent, .. } = batcher.poll(ms(100)) else { panic!() };
    assert!(batcher.send_done(range(1, 1)).is_err(), "not the batch in flight");
    assert!(batcher.send_failed(range(2, 2), ms(100)).is_err());
    batcher.send_done(sent).unwrap();
    assert!(batcher.send_done(sent).is_err(), "a report is taken once");
    assert_eq!(batcher.records(sent).count(), 0, "acknowledged records have left memory");
    batcher.debug_check();
}

#[test]
fn clock_going_backwards_does_not_stall_the_writer() {
    let mut batcher = durable(1);
    let Action::Send { range: sent, .. } = batcher.poll(ms(1_000_000)) else { panic!() };
    batcher.send_failed(sent, ms(1_000_000)).unwrap();
    // The clock drops by 1,000 s. A wait measured on the old clock would last that long.
    let _ = batcher.push_reserved(ret(2), ms(0)).unwrap();
    assert_eq!(batcher.poll(ms(0)), Action::Append(range(2, 2)));
    batcher.append_done(range(2, 2)).unwrap();
    assert_eq!(batcher.poll(ms(0)), Action::Send { range: sent, attempt: 2 }, "the retry is due");
    batcher.send_done(sent).unwrap();
    assert_eq!(batcher.poll(ms(19)), Action::Idle { wake_at: Some(ms(20)) });
    assert_eq!(batcher.poll(ms(20)), Action::Send { range: range(2, 2), attempt: 1 });
}

#[test]
fn clock_going_backwards_does_not_stop_the_router_asking() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let customer = CustomerId::new(1);
    assert!(matches!(book.hold(ask(1, 1, 50, 1_000_000)), Admission::Insufficient { .. }));
    let want = book.want_more(Pot::cash(customer), ms(1_000_000)).unwrap().amount.units().get();
    // a short grant starts the 250 ms wait, on a clock that then steps back by 1,000 s
    assert_eq!(
        grant(&mut book, lease(1, 1, want - 1, 1_000_000), ms(1_000_000)),
        Granted::Accepted
    );
    assert!(matches!(book.hold(ask(2, 1, 1_000_000, 1_000_001)), Admission::Insufficient { .. }));
    assert!(book.want_more(Pot::cash(customer), ms(1_000_100)).is_none(), "inside the wait");
    assert!(book.want_more(Pot::cash(customer), ms(5)).is_some(), "the wait does not last 1,000 s");
    // and the lease taken at the high time is still good: time stood still, it did not run back
    assert_eq!(available(&book, 1), u128::from(want - 1));
}

// ------------------------------------------------------------------ whole-system cases

#[test]
fn crash_at_every_step_of_a_busy_run_keeps_every_unit_accounted_for() {
    // Three fixed runs of the three-router world; each is repeated with a router killed just
    // before step 0, 1, 2, ... to the end. Conservation and exactly-once are checked inside.
    for seed in [3u8, 11, 29] {
        let data: Vec<u8> =
            (0..900u32).map(|i| (i.wrapping_mul(u32::from(seed)) % 251) as u8 ^ seed).collect();
        let mut step = 0;
        while harness::world::run_crashing_at(&data, step) {
            step += 1;
        }
        assert!(step > 50, "seed {seed}: the run has {step} steps");
    }
}

#[test]
fn harness_smoke() {
    for seed in 0u8..=255 {
        let data: Vec<u8> = (0..600u32)
            .map(|i| (i as u8).wrapping_mul(seed).wrapping_add(seed ^ (i >> 3) as u8))
            .collect();
        harness::book_model::run(&data);
        harness::spool_fuzz::run(&data);
        harness::batch_model::run(&data);
        harness::world::run(&data);
    }
}

// ------------------------------------------------------------------ inputs the fuzzers found

/// `book_model`, first run. A harness bug, kept because the input is a good one: the clock
/// jumps to the far future, a settlement arrives, the clock falls back, and a lease that
/// "expires" after the fallen clock but before the highest time seen is offered. The book
/// refuses it (rule R9); the first version of the reference model accepted it, because its
/// settle did not move its clock.
#[test]
fn fuzz_book_model_clock_jump_seen_only_by_a_settlement() {
    harness::book_model::run(&[
        0, 17, 15, 65, 0, 0, 0, 255, 255, 255, 78, 78, 78, 78, 78, 78, 56, 2, 92, 100, 255, 255,
        255, 47, 255, 255, 56, 2, 92, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78,
        78, 78, 78, 78, 78, 255, 255, 212, 255, 255, 1, 255, 38, 3, 253, 221, 0, 255, 56, 91, 36,
        37,
    ]);
}

/// `crash_recover`, found by review of the harness. Router 0 holds four queued records, two of
/// them in a spool of two one-record segments and too young to send, one record in the waiting
/// line and one orphan settlement it had no room for; an append then fails at once, for ever.
/// The wind-down drained before it flushed and its clock moves only while the writer is idle,
/// so the run never ended.
#[test]
fn fuzz_crash_recover_a_full_spool_of_young_records_still_winds_down() {
    let hold = [0, 3, 1, 0, 0, 0, 0];
    let settle = [0, 12, 0, 1, 0, 0, 0, 0, 0, 0];
    let (sweep, poll, append) = ([0, 20], [0, 23], [0, 25]);
    // Three holds at once, a queue of four, one record a segment, two segments, one waiting.
    let mut data = vec![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0];
    // Six holds of nothing, each reaped by the sweep: their settlements are orphans.
    for _ in 0..2 {
        data.extend([hold, hold, hold].concat());
        data.extend(sweep);
    }
    data.extend([settle; 4].concat());
    data.extend([poll, append, poll, append].concat());
    data.extend([settle; 2].concat());
    harness::world::run(&data);
}

#[test]
#[should_panic(expected = "in no spool file of this router")]
fn the_harness_takes_no_other_router_s_record_for_a_durable_ticket() {
    harness::world::judge_a_router_by_another_s_durable_mark();
}

/// What the `crash_recover` corpus reaches, summed. Ignored by default (it needs a corpus):
/// `cargo test -p sn46-wallet corpus_reaches -- --ignored --nocapture`.
#[test]
#[ignore = "needs fuzz/corpus/crash_recover"]
fn corpus_reaches_the_hard_cases() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fuzz/corpus/crash_recover");
    let mut total = harness::world::Stats::default();
    let mut inputs = 0;
    for entry in std::fs::read_dir(dir).expect("run the crash_recover target first").flatten() {
        total.add(&harness::world::run_stats(&std::fs::read(entry.path()).unwrap()));
        inputs += 1;
    }
    println!("{inputs} inputs: {total:#?}");
    assert!(total.crashes > 0 && total.torn_appends > 0 && total.recoveries > 0);
    assert!(total.orphans > 0 && total.spanning > 0 && total.reaped > 0);
    assert!(total.ledger_duplicates > 0 && total.ledger_conflicts > 0);
    assert!(total.no_room > 0, "the wallet's waiting line was met full");
    assert!(total.grants_parked > 0, "a grant came while the line was full");
    assert!(total.parked_grants_shown > 0, "a parked grant was shown in the end");
}

/// Debugging aid: `ARTIFACT=book_model:path cargo test -p sn46-wallet replay_artifact`.
#[test]
fn replay_artifact() {
    let Ok(spec) = std::env::var("ARTIFACT") else { return };
    let (target, path) = spec.split_once(':').expect("target:path");
    let data = std::fs::read(path).expect("readable artifact");
    println!("{}", data.iter().map(|b| format!("{b}")).collect::<Vec<_>>().join(", "));
    match target {
        "book_model" => harness::book_model::run(&data),
        "spool_replay" => harness::spool_fuzz::run(&data),
        "crash_recover" => harness::world::run(&data),
        "batcher" => harness::batch_model::run(&data),
        other => panic!("unknown target {other}"),
    }
}

#[test]
fn an_unanswered_call_is_retired_and_its_late_grant_goes_back_whole() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let customer = CustomerId::new(1);
    let call = book.ask(Pot::cash(customer), UnixMillis::new(0)).unwrap();
    // Not answered: the account cannot be forgotten while the call is open.
    assert_eq!(book.expire(ms(59_999)).calls_retired, 0);
    let done = book.expire(ms(1_000_000));
    assert_eq!(done.calls_retired, 1, "retired after the call timeout");
    assert_eq!(done.accounts_pruned, 1, "and the account can go");
    // The ledger made the lease after all: it takes nothing here and its money goes back whole,
    // or it would sit at the ledger, leased to this router, until its lifetime ran out.
    let late = Lease { call_id: call, ..lease(1, 1, 100, 60_000) };
    let Granted::Refused { reason: GrantRefusal::RetiredCall, give_back: Some(back) } =
        book.grant(late, ms(1_000_001))
    else {
        panic!("the first answer to a retired call goes back")
    };
    let f = back.fields();
    assert_eq!((f.customer, f.token, f.amount.units().get(), f.last), (customer, 1, 100, true));
    assert_eq!(available(&book, 1), 0, "the late grant took nothing");
    // A second delivery of the same answer is a repeat: given back once, never twice.
    assert_eq!(
        book.grant(late, ms(1_000_002)),
        Granted::Refused { reason: GrantRefusal::RepeatedCall, give_back: None }
    );
}

#[test]
fn give_back_retires_the_open_call_so_its_lease_goes_straight_back() {
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let pot = Pot::cash(CustomerId::new(1));
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let call = book.ask(pot, ms(0)).unwrap();
    assert_eq!(book.give_back(pot).units().get(), 100);
    // The grant the open call brings must not start admitting again for a customer given back.
    let late = Lease { call_id: call, ..lease(1, 2, 50, 60_000) };
    let got = book.grant(late, ms(1));
    let Granted::Refused { reason: GrantRefusal::RetiredCall, give_back: Some(back) } = got else {
        panic!("a lease for a given-back customer goes straight back, got {got:?}")
    };
    assert_eq!((back.fields().token, back.fields().amount.units().get()), (2, 50));
    assert_eq!(available(&book, 1), 0);
    book.debug_check();
}

#[test]
fn an_abandoned_hold_call_frees_the_money_and_its_late_hold_cannot_free_the_next_one() {
    // G3, G4: the hold answer never reached the request (its call timed out), so the router
    // abandons the request's hold by id; the request is held again; then the first hold value
    // turns up after all. It is a stray: it must not free the second hold.
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let late = held(&mut book, 7, 1, 10, 0);
    assert_eq!(book.abandon(request(7)), Released::Freed);
    assert_eq!(book.holds_open(), 0);
    assert_eq!(book.abandon(request(7)), Released::Unknown, "abandoned once");
    let again = held(&mut book, 7, 1, 10, 0);
    assert_ne!(late.terms().issue(), again.terms().issue());
    assert_eq!(book.release(late), Released::Unknown, "the stray is not the open hold");
    assert_eq!(book.holds_open(), 1);
    assert_eq!(book.release(again), Released::Freed);
    assert_eq!(available(&book, 1), 100);
    book.debug_check();
}

#[test]
fn cash_and_promo_never_mix() {
    // A promo hold cannot spend a cash lease, and settles only against its own pot (M15).
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 100, 60_000), ms(0));
    let promo_ask = HoldRequest { funding: Funding::Promo, ..ask(1, 1, 10, 0) };
    assert!(matches!(book.hold(promo_ask), Admission::Insufficient { .. }), "no promo lease yet");
    let promo_lease = Lease { funding: Funding::Promo, ..lease(1, 5, 50, 60_000) };
    assert_eq!(grant(&mut book, promo_lease, ms(0)), Granted::Accepted);
    let Admission::Held(hold) =
        book.hold(HoldRequest { funding: Funding::Promo, ..ask(2, 1, 10, 0) })
    else {
        panic!("the promo lease covers it")
    };
    let promo = Pot { customer: CustomerId::new(1), funding: Funding::Promo };
    assert_eq!((available(&book, 1), book.available(promo)), (100, 40));
    let out = settle(&mut book, hold, 10, 1);
    assert_eq!(money(&out), (10, 0, vec![(5, 10)]), "charged to the promo lease only");
    assert_eq!(out.record.unwrap().fields().funding, Funding::Promo);
    assert_eq!(available(&book, 1), 100, "the cash lease is untouched");
    book.debug_check();
}

#[test]
fn a_lost_hedge_gets_its_own_row_on_us_and_leaves_the_hold_to_the_winner() {
    // ADR 0014: the loser is paid for its prompt from our pot; the winner settles the hold.
    let mut book = LeaseBook::new(config(), RouterInstance::new(1), 1);
    let _ = grant(&mut book, lease(1, 1, 1_000, 60_000), ms(0));
    let hold = held(&mut book, 1, 1, 100, 0);
    let loser_facts = sn46_types::outcome::AttemptFacts {
        attempt: sn46_types::ids::AttemptNo::FIRST,
        hedge: sn46_wallet::record::HedgeRole::Loser,
        ..facts(slot(), Provider::Surplus)
    };
    let prompt = sn46_types::units::Tokens::uncached(10, 0);
    let served = Served::Interrupted { side: FaultSide::Router, delivered: prompt };
    let lost = book.settle_loser(hold.loser(loser_facts, served), ms(1));
    assert_eq!(lost.path, SettlePath::HedgeLoser);
    assert_eq!(lost.settled.charged.units().get(), 0, "nobody is charged");
    assert!(lost.settled.owed.units().get() > 0, "the miner is paid for its prompt");
    let record = lost.record.unwrap();
    assert_eq!(record.fields().hedge, sn46_wallet::record::HedgeRole::Loser);
    assert_eq!(book.holds_open(), 1, "the hold is still the winner's");
    assert_eq!(available(&book, 1), 900, "no lease moved");
    // The winner, attempt 2, settles the hold as usual.
    let winner_facts = sn46_types::outcome::AttemptFacts {
        attempt: sn46_types::ids::AttemptNo::from_wire(2).unwrap(),
        hedge: sn46_wallet::record::HedgeRole::Winner,
        ..facts(slot(), Provider::DeepInfra)
    };
    let won = book.settle(hold.settle(winner_facts, priced(60)), ms(2));
    assert_eq!(won.path, SettlePath::Tracked);
    assert_eq!(book.holds_open(), 0);
    let won_record = won.record.unwrap();
    let (a, b) = (record.fields(), won_record.fields());
    assert_ne!((a.request, a.attempt), (b.request, b.attempt), "two rows, unique on both");
    book.debug_check();
}

#[test]
fn a_last_record_with_an_unknown_model_is_a_newer_format_not_a_torn_tail() {
    // Codex plan review, finding 1: a router that serves a model this code does not know writes a
    // well-sealed record with a model code it cannot read. As the last record it once read as a
    // torn tail, so replay called the file complete and its settlement was never swept.
    let mut bytes = file(1, 1, &[ret(1), settle_body(7, 100)]);
    assert_eq!(bytes[at(1) + 227], 1, "the launch model's code, at byte 227");
    bytes[at(1) + 227] = 200;
    reseal(&mut bytes[at(1)..at(2)]);
    let scanned = scan(&bytes, Mode::Strict, |_| {});
    assert_eq!(scanned.first_bad.unwrap().reason, BadReason::Record(RecordError::Code));
    assert_eq!((scanned.verdict(), scanned.yielded), (Verdict::NewerFormat, 1));
}
