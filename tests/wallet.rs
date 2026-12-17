//! The wallet's own rules, as named tests: what ties the lease book to the settlement queue.
//! The whole composition under crashes is fuzzed by `harness::world` (target `crash_recover`).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#![allow(clippy::arithmetic_side_effects, clippy::indexing_slicing)]

mod harness;

use harness::spool_fuzz::MemorySink;
use harness::{HoldMeta, caller, card, charge, facts, request, slot};
use sn46_types::ids::{AttemptNo, CustomerId, Provider, RouterInstance, UnixMillis};
use sn46_types::money::{Funding, Lease};
use sn46_types::outcome::{AttemptFacts, FaultSide, Served, Settlement};
use sn46_types::units::Tokens;
use sn46_wallet::batch::{Action, BatchConfig, Range};
use sn46_wallet::book::{
    Admission, BookConfig, GrantRefusal, Granted, Hold, HoldRefusal, HoldRequest, Pot, Released,
    SettlePath,
};
use sn46_wallet::record::{Body, HedgeRole, Seq, SettlementFields, SettlementRecord, SpoolRecord};
use sn46_wallet::sizing::Sizing;
use sn46_wallet::spool::{Applied, Sink};
use sn46_wallet::wallet::{
    LineView, NoRoom, Recovered, SettleError, Settling, Wallet, WalletConfig,
};

// ------------------------------------------------------------------ helpers

fn ms(t: u64) -> UnixMillis {
    UnixMillis::new(t)
}

fn config(queue_max: u32, waiting_max: u32) -> WalletConfig {
    WalletConfig {
        book: BookConfig {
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
        },
        batch: BatchConfig {
            queue_max,
            append_records_max: 4,
            batch_records_max: 4,
            batch_age_millis_max: 0,
            retry_base_millis: 1,
            retry_max_millis: 10,
        },
        waiting_max,
    }
}

fn wallet(queue_max: u32, waiting_max: u32) -> Wallet {
    Wallet::new(config(queue_max, waiting_max), RouterInstance::new(1), 1, Seq::FIRST)
}

fn pot(customer: u64) -> Pot {
    Pot::cash(CustomerId::new(customer))
}

/// The ledger's answer to the call the wallet opens for `customer`: `amount` under `token`.
fn lease(wallet: &mut Wallet, customer: u64, token: u64, amount: u64) -> Lease {
    Lease {
        customer: CustomerId::new(customer),
        funding: Funding::Cash,
        amount: charge(amount),
        lifetime_millis: 60_000,
        token,
        call_id: wallet.ask(pot(customer), ms(0)).unwrap(),
    }
}

fn leased(wallet: &mut Wallet, customer: u64, token: u64, amount: u64) {
    let lease = lease(wallet, customer, token, amount);
    assert_eq!(wallet.grant(lease, ms(0), ms(0)), Ok(Granted::Accepted));
}

fn ask(id: u128, customer: u64, amount: u64) -> HoldRequest {
    HoldRequest {
        request: request(id),
        caller: caller(customer),
        amount: charge(amount),
        rate: card(0),
        funding: Funding::Cash,
        now: ms(0),
    }
}

/// A hold of 10 for `customer`, asked at `now`.
fn held_at(wallet: &mut Wallet, id: u128, customer: u64, now: u64) -> Hold {
    match wallet.hold(HoldRequest { now: ms(now), ..ask(id, customer, 10) }) {
        Admission::Held(hold) => hold,
        other => panic!("expected a hold, got {other:?}"),
    }
}

/// A lease of `amount` for `customer`, asked for and received at `now`.
fn leased_at(wallet: &mut Wallet, customer: u64, token: u64, amount: u64, now: u64) {
    let lease = Lease {
        call_id: wallet.ask(pot(customer), ms(now)).unwrap(),
        ..lease(wallet, customer, token, amount)
    };
    assert_eq!(wallet.grant(lease, ms(now), ms(now)), Ok(Granted::Accepted));
}

/// A wallet with one orphan's record queued and nothing else.
fn wallet_with_orphan() -> Wallet {
    let mut wallet = wallet(8, 8);
    let _queued = wallet.settle(orphan(90, 9), ms(0)).unwrap();
    wallet
}

fn held(wallet: &mut Wallet, id: u128, customer: u64, amount: u64) -> Hold {
    match wallet.hold(ask(id, customer, amount)) {
        Admission::Held(hold) => hold,
        other => panic!("expected a hold, got {other:?}"),
    }
}

/// A completed answer priced at 5 units on card 0 (one prompt token, one completion token).
fn five() -> Served {
    Served::Completed { provider: Tokens::uncached(1, 1), ours: None }
}

/// Attempt 2, as the winner of a hedge or the attempt after a loser.
fn winner() -> AttemptFacts {
    AttemptFacts {
        attempt: AttemptNo::from_wire(2).unwrap(),
        hedge: HedgeRole::Winner,
        ..facts(slot(), Provider::DeepInfra)
    }
}

/// The settlement of a hold the wallet never issued: an orphan (R8).
fn orphan(id: u128, customer: u64) -> Settlement {
    let meta =
        HoldMeta { request: request(id), customer, amount: 5, card: 0, promo: false, issue: 0 };
    meta.forge().settle(facts(slot(), Provider::DeepInfra), five())
}

/// The row of a hedge's losing first attempt on `hold`.
fn loser(hold: &Hold) -> Settlement {
    let lost = AttemptFacts { hedge: HedgeRole::Loser, ..facts(slot(), Provider::Surplus) };
    let served =
        Served::Interrupted { side: FaultSide::Router, delivered: Tokens::uncached(10, 0) };
    hold.loser(lost, served)
}

/// A settlement `router` rebuilt from a proxy's completion memory.
fn recovered(id: u128, router: u16) -> SettlementRecord {
    let mut scratch = wallet(8, 8);
    let hold = held(&mut scratch, id, 1, 0);
    let served =
        Served::Interrupted { side: FaultSide::Router, delivered: Tokens::uncached(10, 0) };
    let settlement = hold.settle(facts(slot(), Provider::DeepInfra), served);
    let record = scratch.settle(settlement, ms(0)).unwrap().outcome.record.unwrap();
    let fields = SettlementFields {
        recovered: true,
        router: RouterInstance::new(router),
        ..*record.fields()
    };
    SettlementRecord::new(fields).unwrap()
}

fn request_of(record: &SpoolRecord) -> Option<u128> {
    match record.body {
        Body::Settle(settle) => (1..100).find(|id| request(*id) == settle.request()),
        Body::Return(_) => None,
    }
}

/// One turn of a writer whose disk and ledger both work, with the periodic sweep when it has
/// nothing to do (returns enter the queue on the sweep). The records the ledger took.
fn turn(wallet: &mut Wallet, now: &mut u64) -> Vec<SpoolRecord> {
    match wallet.poll(ms(*now)) {
        Action::Append(range) => wallet.append_done(range).unwrap(),
        Action::Send { range, .. } => {
            let sent: Vec<SpoolRecord> = wallet.records(range).copied().collect();
            wallet.send_done(range, ms(*now)).unwrap();
            return sent;
        }
        Action::Idle { wake_at } => {
            let _swept = wallet.tick(ms(*now));
            *now = wake_at.map_or(*now + 1, |at| at.get().max(*now + 1));
        }
    }
    Vec::new()
}

/// Runs the writer until nothing is left to deliver. The records, in the ledger's order.
fn deliver(wallet: &mut Wallet) -> Vec<SpoolRecord> {
    let (mut out, mut now) = (Vec::new(), 0);
    for _ in 0..1_000 {
        if wallet.idle() {
            wallet.debug_check();
            return out;
        }
        out.extend(turn(wallet, &mut now));
        wallet.debug_check();
    }
    panic!("the wallet never went idle: {wallet:?}");
}

// ------------------------------------------------------------------ the rules

#[test]
fn an_orphan_settlement_never_takes_a_reserved_place() {
    // Issue 01 of the 10 Dec review: an orphan pushed as reserved took the place of an admitted
    // hold, whose settlement was then parked with no sequence number and no durable wait.
    let mut wallet = wallet(4, 8);
    leased(&mut wallet, 1, 1, 1_000);
    let holds: Vec<Hold> = (1..=4).map(|id| held(&mut wallet, id, 1, 10)).collect();
    let full = wallet.hold(ask(9, 1, 10));
    assert!(matches!(full, Admission::Refused(HoldRefusal::NoSettlementPlace)), "{full:?}");
    // Disk and ledger are stalled. The orphan is settled and waits: every place is promised.
    let late = wallet.settle(orphan(50, 1), ms(1)).unwrap();
    assert_eq!(late.outcome.path, SettlePath::Orphan { leased: true });
    assert_eq!(wallet.queued(), 0, "it took no place");
    // So every admitted hold still settles into its own.
    let mut tickets = Vec::new();
    for hold in holds {
        let settlement = hold.settle(facts(slot(), Provider::DeepInfra), five());
        let settled = wallet.settle(settlement, ms(2)).expect("R10: its place was reserved");
        assert_eq!(settled.outcome.path, SettlePath::Tracked);
        tickets.push(settled.ticket.unwrap());
    }
    assert_eq!(wallet.queued(), 4);
    wallet.debug_check();
    let Action::Append(range) = wallet.poll(ms(2)) else { panic!("an append is due") };
    wallet.append_done(range).unwrap();
    assert!(tickets.iter().all(|t| wallet.durable().covers(*t)), "the four are on disk");
    assert!(!wallet.durable().covers(late.ticket.unwrap()), "the orphan is not, and says so");
    let order: Vec<_> = deliver(&mut wallet).iter().filter_map(request_of).collect();
    assert_eq!(order, [1, 2, 3, 4, 50], "the orphan follows once a place is spare");
    assert!(wallet.durable().covers(late.ticket.unwrap()));
}

#[test]
fn the_line_view_counts_what_waits_and_names_the_place_a_waiting_record_took() {
    let mut wallet = wallet(2, 8);
    leased(&mut wallet, 1, 1, 100);
    assert_eq!(wallet.line(), LineView { waiting: 0, entered: 0, last_placed: None });
    let (first, second) = (held(&mut wallet, 1, 1, 10), held(&mut wallet, 2, 1, 10));
    // Both places are promised: two orphans wait, and the queue holds nothing.
    wallet.settle(orphan(50, 1), ms(1)).unwrap();
    wallet.settle(orphan(51, 1), ms(1)).unwrap();
    assert_eq!(wallet.line(), LineView { waiting: 2, entered: 2, last_placed: None });
    assert_eq!(wallet.queued(), 0);
    // A hold settles into its own place: queued under 1, and the line is as it was.
    let settlement = first.settle(facts(slot(), Provider::DeepInfra), five());
    wallet.settle(settlement, ms(2)).unwrap();
    assert_eq!((wallet.queued(), wallet.line().waiting), (1, 2));
    // The other hold closes: one place is spare, and the oldest waiting record takes it as 2.
    assert_eq!(wallet.release(second, ms(3)), Released::Freed);
    let placed = Some(Seq::new(2));
    assert_eq!(wallet.line(), LineView { waiting: 1, entered: 2, last_placed: placed });
    assert_eq!(wallet.queued(), 2);
    // Once the spool has it, the place is no longer named; what entered is never forgotten.
    let Action::Append(range) = wallet.poll(ms(3)) else { panic!("an append is due") };
    wallet.append_done(range).unwrap();
    assert_eq!(wallet.line().entered, 2);
    assert_ne!(wallet.line().last_placed, placed);
    let order: Vec<_> = deliver(&mut wallet).iter().filter_map(request_of).collect();
    assert_eq!(order, [1, 50, 51]);
    assert_eq!(wallet.line(), LineView { waiting: 0, entered: 2, last_placed: None });
}

#[test]
fn a_lease_return_never_passes_a_waiting_settlement() {
    // R7, corner case 63: the orphan charged lease 1 and waits; the lease is given back. When
    // one place frees, the settlement takes it, and the final return follows.
    let mut wallet = wallet(2, 8);
    leased(&mut wallet, 1, 1, 100);
    let (first, second) = (held(&mut wallet, 1, 1, 10), held(&mut wallet, 2, 1, 10));
    let late = wallet.settle(orphan(50, 1), ms(1)).unwrap();
    assert_eq!(late.outcome.record.unwrap().fields().parts[0].token, 1, "it charges lease 1");
    assert_eq!(wallet.give_back(pot(1), ms(1)), charge(75));
    assert_eq!(wallet.queued(), 0, "nothing is spare: both wait");
    assert_eq!(wallet.release(first, ms(1)), Released::Freed);
    assert_eq!(wallet.queued(), 1, "one place freed, one record entered");
    assert!(wallet.book().returns_pending(), "and it was not the return");
    assert_eq!(wallet.release(second, ms(1)), Released::Freed);
    assert_eq!(wallet.queued(), 1, "a place is spare: the return waits for the sweep");
    let _swept = wallet.tick(ms(1));
    assert_eq!(wallet.queued(), 2);
    let sent = deliver(&mut wallet);
    let Body::Settle(settle) = sent[0].body else { panic!("the settlement goes first") };
    assert_eq!(settle.request(), request(50));
    let Body::Return(back) = sent[1].body else { panic!("then the return") };
    let back = back.fields();
    assert_eq!((back.token, back.amount, back.last), (1, charge(95), true));
    assert_eq!(sent.len(), 2);
}

#[test]
fn a_draining_lease_goes_back_in_one_return_a_sweep_however_many_of_its_holds_end() {
    // Issue 05 of `deepen`: every settlement against a draining lease queued a return of its
    // own, each a ledger call, and at 3,000 streams the ledger fell tens of seconds behind.
    const HOLDS: u64 = 50;
    let mut wallet = wallet(128, 8);
    leased(&mut wallet, 1, 1, 1_000);
    let holds: Vec<Hold> = (1..=HOLDS).map(|id| held(&mut wallet, id.into(), 1, 10)).collect();
    // The lease's time ends: the sweep retires it, and what no hold took goes back at once.
    let _swept = wallet.tick(ms(60_001));
    assert_eq!(wallet.queued(), 1, "the unheld 500, in one return");
    // Every hold ends, each freeing 5 of its 10 into the draining lease.
    for hold in holds {
        let settlement = hold.settle(facts(slot(), Provider::DeepInfra), five());
        assert_eq!(
            wallet.settle(settlement, ms(60_002)).unwrap().outcome.path,
            SettlePath::Tracked
        );
    }
    assert_eq!(wallet.queued(), 1 + 50, "fifty settlements, and no return of their own");
    let _swept = wallet.tick(ms(60_250));
    assert_eq!(wallet.queued(), 1 + 50 + 1, "the next sweep: one final return for all of them");
    let returns: Vec<_> = deliver(&mut wallet)
        .iter()
        .filter_map(|record| match record.body {
            Body::Return(back) => Some((back.fields().amount, back.fields().last)),
            Body::Settle(_) => None,
        })
        .collect();
    assert_eq!(returns.len(), 2);
    assert_eq!(returns, [(charge(500), false), (charge(HOLDS * 5), true)]);
}

#[test]
fn a_release_frees_a_place_for_a_waiting_record_without_a_writer_wake_up() {
    let mut wallet = wallet(2, 8);
    leased(&mut wallet, 1, 1, 100);
    let (first, _second) = (held(&mut wallet, 1, 1, 10), held(&mut wallet, 2, 1, 10));
    let late = wallet.settle(orphan(50, 1), ms(1)).unwrap();
    assert_eq!(wallet.queued(), 0);
    // No poll, no tick: the release itself moves the record into the queue.
    assert_eq!(wallet.release(first, ms(1)), Released::Freed);
    assert_eq!(wallet.queued(), 1);
    // The ticket outlived the wait: it is durable when the record's append is.
    let ticket = late.ticket.unwrap();
    assert!(!wallet.durable().covers(ticket));
    let Action::Append(range) = wallet.poll(ms(1)) else { panic!("an append is due") };
    assert!(!wallet.durable().covers(ticket), "handed out is not written");
    wallet.append_done(range).unwrap();
    assert!(wallet.durable().covers(ticket));
    wallet.debug_check();
}

/// What a producer keeps while a tiny waiting line is full.
struct Kept {
    lease: Option<Lease>,
    settlements: Vec<Settlement>,
    losers: Vec<Settlement>,
    recovered: Option<SettlementRecord>,
}

impl Kept {
    /// Offers everything again; what still finds no room is kept.
    fn offer(&mut self, wallet: &mut Wallet, tickets: &mut Vec<Settling>) {
        if let Some(lease) = self.lease
            && wallet.grant(lease, ms(5), ms(5)).is_ok()
        {
            self.lease = None;
            // Shutdown: what was just leased goes straight back.
            let _unused = wallet.give_back(Pot::of_lease(&lease), ms(5));
        }
        for settlement in std::mem::take(&mut self.settlements) {
            match wallet.settle(settlement, ms(5)) {
                Ok(settling) => tickets.push(settling),
                Err(SettleError::NoRoom(back)) => self.settlements.push(*back),
                Err(other) => panic!("{other:?}"),
            }
        }
        for settlement in std::mem::take(&mut self.losers) {
            match wallet.settle_loser(settlement, ms(5)) {
                Ok(settling) => tickets.push(settling),
                Err(SettleError::NoRoom(back)) => self.losers.push(*back),
                Err(other) => panic!("{other:?}"),
            }
        }
        if let Some(record) = self.recovered
            && wallet.insert_recovered(record, ms(5)).is_ok()
        {
            self.recovered = None;
        }
    }

    fn is_empty(&self) -> bool {
        self.lease.is_none()
            && self.settlements.is_empty()
            && self.losers.is_empty()
            && self.recovered.is_none()
    }
}

#[test]
fn a_tiny_waiting_line_refuses_before_anything_changes_and_loses_nothing_through_shutdown() {
    let mut wallet = wallet(2, 1);
    leased(&mut wallet, 1, 1, 100);
    // A lease call in flight when the line fills: no call is opened once it is full.
    let other = lease(&mut wallet, 2, 1, 40);
    let (first, second) = (held(&mut wallet, 1, 1, 10), held(&mut wallet, 2, 1, 10));
    // Disk and ledger are stalled and every place is promised. One record may wait.
    let mut done = vec![wallet.settle_loser(loser(&first), ms(1)).unwrap()];
    // The line is full: every other producer is told so, and nothing has changed.
    let Err(SettleError::NoRoom(lost)) = wallet.settle_loser(loser(&second), ms(1)) else {
        panic!("a second loser's row has no room")
    };
    let Err(SettleError::NoRoom(late)) = wallet.settle(orphan(50, 1), ms(1)) else {
        panic!("an orphan has no room")
    };
    let rebuilt = recovered(60, 1);
    assert_eq!(wallet.insert_recovered(rebuilt, ms(1)), Err(NoRoom));
    assert_eq!(wallet.grant(other, ms(1), ms(1)), Err(NoRoom));
    let counters = wallet.book().counters();
    assert_eq!((counters.hedge_losers, counters.settles_orphan_leased), (1, 0));
    assert_eq!((wallet.book().available(pot(1)), wallet.book().available(pot(2))), (80, 0));
    wallet.debug_check();
    // Shutdown: the streams end (their places were reserved), the leases go back, and the
    // producers offer again whenever the writer has made room.
    for hold in [first, second] {
        done.push(wallet.settle(hold.settle(winner(), five()), ms(2)).unwrap());
    }
    assert_eq!(wallet.give_back(pot(1), ms(2)), charge(90));
    wallet.flush();
    let mut kept = Kept {
        lease: Some(other),
        settlements: vec![*late],
        losers: vec![*lost],
        recovered: Some(rebuilt),
    };
    let (mut sent, mut now) = (Vec::new(), 5);
    for _ in 0..1_000 {
        kept.offer(&mut wallet, &mut done);
        if kept.is_empty() && wallet.idle() {
            break;
        }
        sent.extend(turn(&mut wallet, &mut now));
        wallet.debug_check();
    }
    assert!(kept.is_empty() && wallet.idle(), "everything was taken and delivered");
    assert!(done.iter().all(|s| wallet.durable().covers(s.ticket.unwrap())));
    let mut settled: Vec<_> = sent.iter().filter_map(request_of).collect();
    settled.sort_unstable();
    assert_eq!(settled, [1, 1, 2, 2, 50, 60], "two winners, two losers, the orphan, the rebuilt");
    let last_charge = sent.iter().rposition(|r| match r.body {
        Body::Settle(settle) => settle.fields().parts[0].token == 1,
        Body::Return(_) => false,
    });
    let finals: Vec<_> = sent
        .iter()
        .enumerate()
        .filter_map(|(at, record)| match record.body {
            Body::Return(back) if back.fields().last => Some((at, *back.fields())),
            _ => None,
        })
        .collect();
    assert_eq!(finals.len(), 2, "each lease is closed once: {finals:?}");
    for (at, back) in finals {
        let whole = if back.customer == CustomerId::new(2) { 40 } else { 90 };
        assert_eq!(back.amount, charge(whole), "what was not charged comes back");
        assert!(back.customer != CustomerId::new(1) || Some(at) > last_charge, "R7");
    }
}

#[test]
fn duplicate_recoveries_from_two_routers_are_deduplicated_by_request_and_attempt() {
    // Two routers each rebuild the settlement of request 7, attempt 1, and each asks its
    // proxies again before the ledger has answered.
    let mut ledger = MemorySink::default();
    let mut applied = Vec::new();
    for router in [1, 2] {
        let mut wallet = Wallet::new(config(4, 2), RouterInstance::new(router), 1, Seq::FIRST);
        let rebuilt = recovered(7, router);
        assert_eq!(wallet.insert_recovered(rebuilt, ms(0)), Ok(Recovered::Taken));
        assert_eq!(wallet.insert_recovered(rebuilt, ms(0)), Ok(Recovered::Duplicate), "queued");
        let Action::Append(range) = wallet.poll(ms(0)) else { panic!("an append is due") };
        wallet.append_done(range).unwrap();
        assert_eq!(wallet.insert_recovered(rebuilt, ms(0)), Ok(Recovered::Duplicate), "on disk");
        assert_eq!(wallet.queued(), 1, "one record, however often it was found");
        for record in deliver(&mut wallet) {
            applied.push(ledger.apply(u64::from(router), &record));
        }
        // Once the ledger has it, the ledger is asked first (`settled`); a record that still
        // comes is taken, and the ledger keeps the first under that identity.
        assert_eq!(wallet.insert_recovered(rebuilt, ms(9)), Ok(Recovered::Taken));
        for record in deliver(&mut wallet) {
            assert_eq!(
                ledger.apply(u64::from(router), &record),
                Applied::Duplicate { identical: router == 1 }
            );
        }
    }
    assert_eq!(applied, [Applied::Fresh, Applied::Duplicate { identical: false }]);
    assert_eq!(ledger.settles.len(), 1, "one row for (request 7, attempt 1)");
    assert_eq!(ledger.settles[&(request(7), AttemptNo::FIRST)].fields().router.get(), 1);
}

#[test]
fn no_hold_is_admitted_once_the_sequence_numbers_are_spent() {
    // One number is left: one hold is promised it, and no second hold is admitted. So no
    // settlement finds its place taken, and nothing is taken that could never be queued.
    let last = Seq::new(sn46_wallet::batch::LAST_SEQ);
    let mut wallet = Wallet::new(config(4, 2), RouterInstance::new(1), 1, last);
    leased(&mut wallet, 1, 1, 100);
    let first = held(&mut wallet, 1, 1, 10);
    let second = wallet.hold(ask(2, 1, 10));
    assert!(matches!(second, Admission::Refused(HoldRefusal::NoSettlementPlace)), "{second:?}");
    // An orphan does not take the number from the hold, and does not wait for one that will
    // never come: its producer keeps it, as do those of a loser's row and a recovered record.
    assert!(wallet.spent());
    let late = wallet.settle(orphan(50, 1), ms(1));
    assert!(matches!(late, Err(SettleError::NoRoom(_))), "{late:?}");
    let lost = wallet.settle_loser(loser(&first), ms(1));
    assert!(matches!(lost, Err(SettleError::NoRoom(_))), "{lost:?}");
    assert_eq!(wallet.insert_recovered(recovered(60, 1), ms(1)), Err(NoRoom));
    assert_eq!((wallet.queued(), wallet.line().waiting), (0, 0));
    let settlement = first.settle(facts(slot(), Provider::DeepInfra), five());
    let settled = wallet.settle(settlement, ms(1)).expect("its place and its number were kept");
    assert_eq!(settled.outcome.path, SettlePath::Tracked);
    assert_eq!((wallet.queued(), wallet.line().waiting), (1, 0));
    let third = wallet.hold(ask(3, 1, 10));
    assert!(matches!(third, Admission::Refused(HoldRefusal::NoSettlementPlace)), "{third:?}");
    wallet.debug_check();
    let Action::Append(range) = wallet.poll(ms(1)) else { panic!("an append is due") };
    wallet.append_done(range).unwrap();
    assert!(wallet.durable().covers(settled.ticket.unwrap()));
    // The last record is delivered and the wallet comes to rest: nothing it took is stuck.
    let _sent = deliver(&mut wallet);
    assert!(wallet.idle() && wallet.spent(), "spent for good, and nothing left behind");
    assert_eq!(wallet.insert_recovered(recovered(61, 1), ms(2)), Err(NoRoom));
    wallet.debug_check();
}

#[test]
fn a_recovered_record_that_names_another_router_is_not_taken() {
    // The ledger refuses a whole spool that holds another router's record: none gets in.
    let mut wallet = wallet(4, 2);
    assert_eq!(wallet.insert_recovered(recovered(7, 2), ms(0)), Ok(Recovered::NotOurs));
    assert_eq!((wallet.queued(), wallet.line().entered), (0, 0));
    assert!(wallet.idle());
    // Our own record for the same request and attempt is still taken.
    assert_eq!(wallet.insert_recovered(recovered(7, 1), ms(0)), Ok(Recovered::Taken));
    let sent = deliver(&mut wallet);
    assert_eq!(sent.len(), 1);
    for record in sent {
        let Body::Settle(settle) = record.body else { panic!("a settlement") };
        assert_eq!(settle.fields().router, RouterInstance::new(1));
    }
}

#[test]
fn a_refused_call_moves_the_book_s_clock_too() {
    // R9: the only place is promised, so a hold at 60,001 is refused before the book is asked.
    // It still saw the time: after the clock steps back, the lease that ended at 60,000 stays
    // ended.
    let mut wallet = wallet(1, 1);
    leased(&mut wallet, 1, 1, 100);
    let first = held(&mut wallet, 1, 1, 10);
    let late = wallet.hold(HoldRequest { now: ms(60_001), ..ask(2, 1, 10) });
    assert!(matches!(late, Admission::Refused(HoldRefusal::NoSettlementPlace)), "{late:?}");
    assert_eq!(wallet.release(first, ms(59_999)), Released::Freed);
    let back_in_time = wallet.hold(HoldRequest { now: ms(59_999), ..ask(3, 1, 10) });
    assert!(matches!(back_in_time, Admission::Insufficient { .. }), "{back_in_time:?}");
    // The same for a writer's failed append: the lease of customer 2 ends at 160,000.
    let mut wallet = wallet_with_orphan();
    let Action::Append(range) = wallet.poll(ms(100_000)) else { panic!("an append is due") };
    leased_at(&mut wallet, 2, 1, 100, 100_000);
    wallet.append_failed(range, ms(160_001)).unwrap();
    let after = wallet.hold(HoldRequest { now: ms(100_000), ..ask(4, 2, 10) });
    assert!(matches!(after, Admission::Insufficient { .. }), "{after:?}");
}

#[test]
fn a_lease_kept_for_want_of_room_keeps_the_lifetime_it_came_with() {
    // O3: the lifetime counts from the moment the router received the lease. This one waited
    // 30 s for room in the line: it admits for the 30 s that are left, not for 60 s more.
    let mut wallet = wallet(8, 8);
    let kept = lease(&mut wallet, 1, 1, 100);
    assert_eq!(wallet.grant(kept, ms(0), ms(30_000)), Ok(Granted::Accepted));
    let _in_time = held_at(&mut wallet, 1, 1, 59_999);
    let late = wallet.hold(HoldRequest { now: ms(60_000), ..ask(2, 1, 10) });
    assert!(matches!(late, Admission::Insufficient { .. }), "{late:?}");
    // One kept for its whole lifetime admits nothing: it goes back whole.
    let stale = lease(&mut wallet, 2, 1, 40);
    let refused = wallet.grant(stale, ms(0), ms(60_000)).unwrap();
    let Granted::Refused { reason: GrantRefusal::AlreadyExpired, give_back: Some(back) } = refused
    else {
        panic!("a lease past its lifetime is refused and returned: {refused:?}")
    };
    assert_eq!((back.fields().amount, back.fields().last), (charge(40), true));
    let returned = deliver(&mut wallet).iter().any(|record| match record.body {
        Body::Return(back) => back.fields().customer == CustomerId::new(2),
        Body::Settle(_) => false,
    });
    assert!(returned, "the wallet queued the return itself");
}

#[test]
fn a_grant_kept_for_want_of_room_does_not_live_longer_when_the_clock_steps_back() {
    // Codex pass 3 (R9, O3): a lease of 1,000 ms came at 0 and the line was full. The book saw
    // 1,100, then the clock stepped back and the lease was shown at 100: counted on the caller's
    // clock it had 900 ms left, from the book's 1,100. On the book's clock it ended at 1,000.
    let mut wallet = wallet(2, 1);
    leased(&mut wallet, 9, 1, 100);
    let kept = Lease { lifetime_millis: 1_000, ..lease(&mut wallet, 1, 1, 40) };
    let (first, second) = (held(&mut wallet, 1, 9, 10), held(&mut wallet, 2, 9, 10));
    let _waits = wallet.settle_loser(loser(&first), ms(0)).unwrap();
    assert_eq!(wallet.grant(kept, ms(0), ms(0)), Err(NoRoom));
    for hold in [first, second] {
        let _ = wallet.settle(hold.settle(winner(), five()), ms(1_100)).unwrap();
    }
    let _ = deliver(&mut wallet);
    let shown = wallet.grant(kept, ms(0), ms(100)).unwrap();
    let Granted::Refused { reason: GrantRefusal::AlreadyExpired, give_back: Some(back) } = shown
    else {
        panic!("the lease ended at 1,000 on the book's clock: {shown:?}")
    };
    assert_eq!((back.fields().amount, back.fields().last), (charge(40), true));
    wallet.debug_check();
}

#[test]
fn a_grant_kept_for_want_of_room_keeps_its_fate_when_more_calls_retire_than_are_remembered() {
    // Codex pass 2b: the retired-call memory forgets the oldest beyond RETIRED_CALLS_MAX. A
    // grant its caller kept while the line was full, whose call retired and was forgotten
    // meanwhile, was a "repeat" when shown at last: taken by nobody and never given back.
    let others = u64::try_from(sn46_wallet::book::RETIRED_CALLS_MAX).unwrap();
    let mut config = config(2, 1);
    config.book.customers_max = 10_000;
    let mut wallet = Wallet::new(config, RouterInstance::new(1), 1, Seq::FIRST);
    leased(&mut wallet, 9_999, 1, 100);
    // The call whose grant will wait, then as many again as the memory holds, all open.
    let kept = Lease { lifetime_millis: 600_000, ..lease(&mut wallet, 1, 1, 40) };
    for customer in 2..2 + others {
        assert!(wallet.ask(pot(customer), ms(0)).is_some());
    }
    // Every place is promised and one record waits: the line is full.
    let (first, second) = (held(&mut wallet, 1, 9_999, 10), held(&mut wallet, 2, 9_999, 10));
    let _waits = wallet.settle_loser(loser(&first), ms(1)).unwrap();
    assert_eq!(wallet.grant(kept, ms(1), ms(1)), Err(NoRoom));
    // No call is opened while the line is full, nor while the grant waits to be shown.
    assert_eq!(wallet.ask(pot(others + 2), ms(1)), None);
    // Every open call retires; the kept one's is the oldest, and the memory forgets it.
    assert_eq!(wallet.tick(ms(60_001)).calls_retired, u32::try_from(others + 1).unwrap());
    for hold in [first, second] {
        let _ = wallet.settle(hold.settle(winner(), five()), ms(60_001)).unwrap();
    }
    let _ = deliver(&mut wallet);
    assert_eq!(wallet.ask(pot(others + 2), ms(60_002)), None, "the grant is still unshown");
    // Shown at last, it is the first answer to a retired call: it goes back whole, once.
    let shown = wallet.grant(kept, ms(1), ms(60_002)).unwrap();
    let Granted::Refused { reason: GrantRefusal::RetiredCall, give_back: Some(back) } = shown
    else {
        panic!("the kept grant goes back whole: {shown:?}")
    };
    assert_eq!((back.fields().amount, back.fields().last), (charge(40), true));
    let again = wallet.grant(kept, ms(1), ms(60_002)).unwrap();
    assert_eq!(again, Granted::Refused { reason: GrantRefusal::RepeatedCall, give_back: None });
    assert!(wallet.ask(pot(others + 2), ms(60_002)).is_some(), "calls open again");
    wallet.debug_check();
}

#[test]
fn a_repeated_settlement_waits_for_the_first_one_s_record() {
    // ADR 0025: the repeat makes no record, and its answer must not go out before the record
    // of the first settlement is on disk.
    let mut wallet = wallet(4, 8);
    leased(&mut wallet, 1, 1, 100);
    let hold = held(&mut wallet, 7, 1, 10);
    let meta = HoldMeta {
        request: request(7),
        customer: 1,
        amount: 10,
        card: 0,
        promo: false,
        issue: hold.terms().issue(),
    };
    let again = || meta.forge().settle(facts(slot(), Provider::DeepInfra), five());
    let first = wallet.settle(hold.settle(facts(slot(), Provider::DeepInfra), five()), ms(1));
    let first = first.unwrap().ticket.unwrap();
    let repeat = wallet.settle(again(), ms(1)).unwrap();
    assert_eq!(repeat.outcome.path, SettlePath::Repeat);
    assert!(repeat.outcome.record.is_none(), "nothing more goes to the spool");
    let waits = repeat.ticket.expect("the first record is not on disk yet");
    assert!(!wallet.durable().covers(waits));
    let Action::Append(range) = wallet.poll(ms(1)) else { panic!("an append is due") };
    assert!(!wallet.durable().covers(waits), "handed out is not written");
    wallet.append_done(range).unwrap();
    assert!(wallet.durable().covers(first) && wallet.durable().covers(waits));
    assert_eq!(wallet.settle(again(), ms(2)).unwrap().ticket, None, "on disk: nothing to wait for");
}

#[test]
fn the_repeat_of_a_waiting_orphan_waits_with_it() {
    let mut wallet = wallet(2, 8);
    leased(&mut wallet, 1, 1, 100);
    let (first, second) = (held(&mut wallet, 1, 1, 10), held(&mut wallet, 2, 1, 10));
    // Both places are promised: the orphan waits in the line, with no sequence number.
    let late = wallet.settle(orphan(50, 1), ms(1)).unwrap().ticket.unwrap();
    let repeat = wallet.settle(orphan(50, 1), ms(1)).unwrap();
    assert_eq!(repeat.outcome.path, SettlePath::Repeat);
    let waits = repeat.ticket.expect("the orphan's record is not on disk yet");
    for hold in [first, second] {
        assert_eq!(wallet.release(hold, ms(1)), Released::Freed);
    }
    assert_eq!(wallet.queued(), 1, "the orphan took a spare place");
    assert!(!wallet.durable().covers(late) && !wallet.durable().covers(waits));
    let Action::Append(range) = wallet.poll(ms(1)) else { panic!("an append is due") };
    wallet.append_done(range).unwrap();
    assert!(wallet.durable().covers(late) && wallet.durable().covers(waits));
}

#[test]
fn the_book_is_shown_every_time_the_wallet_is() {
    // R9: the lease's time ends at 60,000. Only a release saw the clock pass it; the clock then
    // steps back, and the lease must stay expired.
    let mut wallet = wallet(8, 8);
    leased(&mut wallet, 1, 1, 100);
    let hold = held(&mut wallet, 1, 1, 10);
    assert_eq!(wallet.release(hold, ms(60_001)), Released::Freed);
    let back_in_time = HoldRequest { now: ms(59_999), ..ask(2, 1, 10) };
    let refused = wallet.hold(back_in_time);
    assert!(matches!(refused, Admission::Insufficient { .. }), "{refused:?}");
    // The sweep queues the expired lease's return, though its clock is behind the book's.
    let _swept = wallet.tick(ms(59_999));
    // And a return says when it was made, not when the book last took a hold.
    leased(&mut wallet, 2, 1, 40);
    assert_eq!(wallet.give_back(pot(2), ms(70_000)), charge(40));
    let stamps: Vec<_> = deliver(&mut wallet)
        .iter()
        .filter_map(|record| match record.body {
            Body::Return(back) => Some((back.fields().customer.get(), back.fields().at)),
            Body::Settle(_) => None,
        })
        .collect();
    assert_eq!(stamps, [(1, ms(60_001)), (2, ms(70_000))]);
}

#[test]
fn an_unexpected_send_report_still_shows_the_book_the_time() {
    // Codex pass 3: `send_done` showed the book its time only after the batcher took the
    // report, so a stale one lost the time it carried, and a hold after a clock step back was
    // admitted against a lease that had ended.
    let mut wallet = wallet(8, 8);
    leased(&mut wallet, 1, 1, 100);
    let never_sent = Range { first: Seq::new(5), last: Seq::new(6) };
    assert!(wallet.send_done(never_sent, ms(60_001)).is_err());
    let back_in_time = wallet.hold(HoldRequest { now: ms(59_999), ..ask(2, 1, 10) });
    assert!(matches!(back_in_time, Admission::Insufficient { .. }), "{back_in_time:?}");
}
