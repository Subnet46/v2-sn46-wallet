//! [`LeaseBook`]: every customer's leased money on one router, in memory.
//!
//! The rules, each with the corner case that forced it (numbers refer to
//! `corner-cases-wallet.md`):
//!
//! - **R1. One lease, one account of five numbers.** `available + held + charged + returning +
//!   returned == amount`, always. Money only moves between these five, so a lease can never be
//!   charged for more than it holds.
//! - **R2. A hold is all or nothing, and may span the two active leases**, oldest first. Without
//!   spanning, 6 units left on the old lease and 4 on the new one refuse a hold of 10 although 10
//!   are available.
//! - **R3. A hold is closed exactly once.** The book keeps every open hold by request id; a
//!   settlement or release that does not match an open hold never touches lease money twice. A
//!   repeated settlement returns the stored result (`fresh == false`). Experiment G's third bug was
//!   exactly this: a retried settle credited the unused part twice.
//! - **R4. Tokens only go up.** A grant with a token at or below the newest seen is ignored: it is
//!   a duplicate delivery, and accepting it would spend the same money twice.
//! - **R5. An expired or returned lease drains.** It admits nothing new, its unheld money goes back
//!   at once, and the holds in flight stay reserved in it until they are settled or released; what
//!   they free goes back too. Their charges are still charges against that lease. Only when the
//!   last hold is closed does the router send the final return that lets the ledger close the
//!   lease.
//! - **R6. No hold outlives its lease by more than `drain_millis_max`.** After that a hold nobody
//!   closed is reaped and its money returned. If its settlement still arrives it is an orphan. A
//!   hold of nothing has no lease, so it is reaped `drain_millis_max` after it was taken.
//! - **R8. A settlement is never refused.** A stream that ran is recorded even when no hold matches
//!   (reaped, forged, or the hold was lost): the charge is taken from an active lease when one
//!   covers it, else the record goes out unleased and the ledger collects from the free balance.
//! - **R9. Time never goes backwards.** The book keeps the highest clock value it was shown, so a
//!   clock that steps back can never revive an expired lease. While the clock is behind that mark
//!   the book's timers stand still: nothing expires, nothing is reaped, nobody goes idle.
//!   Admission, settlement, returns and asking for more all carry on.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ops::Bound;

use sn46_types::ids::{CustomerId, RequestId, RouterInstance, UnixMillis};
use sn46_types::money::{Funding, HeldTerms, Lease, Settled};
use sn46_types::outcome::{AttemptFacts, Served, Settlement};
use sn46_types::request::Caller;
use sn46_types::units::{Charge, RateCard};

use crate::record::{
    HedgeRole, LeasePart, LeaseReturn, LeaseReturnFields, PARTS_MAX, SettlementFields,
    SettlementRecord,
};
use crate::sizing::{self, Demand, Sizing};
use crate::{charge_of, units_of};

/// Leases one customer may have that still admit holds: the old one and its renewal.
pub const ACTIVE_LEASES_MAX: usize = PARTS_MAX;
/// Leases one customer may have in the book at all, draining ones included.
pub const LEASES_PER_CUSTOMER_MAX: usize = 16;

/// Lease calls retired unanswered that the book remembers, so a grant that still turns up for
/// one is given back whole instead of stranding its money at the ledger. Beyond this many the
/// oldest is forgotten: a grant for it is refused as a repeat, and the ledger's sweeper takes the
/// lease back when its lifetime ends. A grant the caller could not show yet is remembered apart
/// (`LeaseBook::hold_call`), so this limit never decides its fate.
pub const RETIRED_CALLS_MAX: usize = 4_096;

/// After the ledger granted nothing at all, the ask interval is this many times longer.
const EMPTY_WAIT_FACTOR: u64 = 4;

sn46_types::static_check!(
    ACTIVE_LEASES_MAX <= LEASES_PER_CUSTOMER_MAX,
    "the active leases are some of the leases"
);

/// The limits and timings of one book. Passed explicitly: nothing here has a default.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BookConfig {
    /// Holds open at once, over all customers.
    pub holds_max: u32,
    /// Customers known at once. One customer may have an account in each pot (cash, promo,
    /// canary), so the book keeps at most three times as many accounts.
    pub customers_max: u32,
    /// Settled request ids remembered, to answer a repeated settlement from memory.
    pub settled_recent_max: u32,
    /// A lease stops admitting this long before its lifetime ends: the lease left the ledger
    /// before it arrived here.
    pub expiry_margin_millis: u64,
    /// How long after its lease expires a hold may stay open before it is reaped (rule R6). Set it
    /// above the longest stream the router allows.
    pub drain_millis_max: u64,
    /// A lease call with no answer this long after it was opened is retired, so its customer can
    /// be forgotten. Well above the lease client's retries.
    pub call_timeout_millis: u64,
    pub sizing: Sizing,
}

impl BookConfig {
    /// The numbers recommended in `corner-cases-wallet.md`.
    pub const RECOMMENDED: Self = Self {
        holds_max: 65_536,
        customers_max: 100_000,
        settled_recent_max: 65_536,
        expiry_margin_millis: 2_000,
        drain_millis_max: 900_000,
        call_timeout_millis: 10_000,
        sizing: Sizing::RECOMMENDED,
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    /// Admits holds.
    Active,
    /// Expired, returned or superseded: admits nothing, waits for its holds (rule R5).
    Draining,
}

#[derive(Debug, Clone, Copy)]
struct LeaseState {
    lease: Lease,
    /// When it stops admitting, on the router's monotonic clock: arrival plus its lifetime (O3).
    expires_at_millis: u64,
    phase: Phase,
    available: u64,
    held: u64,
    charged: u64,
    /// Freed, and not yet handed out by `take_returns`.
    returning: u64,
    /// Handed out by `take_returns`.
    returned: u64,
}

impl LeaseState {
    fn debug_check(&self) {
        let parts = [self.available, self.held, self.charged, self.returning, self.returned];
        let sum: u128 = parts.iter().map(|&p| u128::from(p)).sum();
        debug_assert_eq!(sum, u128::from(units_of(self.lease.amount)), "R1: the five add up");
        debug_assert!(self.lease.token != 0, "token 0 means no lease");
        if self.phase == Phase::Draining {
            debug_assert_eq!(self.available, 0, "R5: a draining lease admits nothing");
        }
        if self.phase == Phase::Active {
            debug_assert_eq!(self.returning, 0, "an active lease keeps what its holds free");
        }
    }

    /// R5: stop admitting; what is not held goes back.
    fn retire(&mut self) {
        self.phase = Phase::Draining;
        // Cannot overflow: both are parts of `amount` (R1).
        self.returning = self.returning.saturating_add(self.available);
        self.available = 0;
        self.debug_check();
    }

    /// Money a hold no longer needs.
    fn give(&mut self, units: u64) {
        match self.phase {
            Phase::Active => self.available = self.available.saturating_add(units),
            Phase::Draining => self.returning = self.returning.saturating_add(units),
        }
    }

    const fn closable(&self) -> bool {
        matches!(self.phase, Phase::Draining) && self.held == 0
    }

    const fn pending(&self) -> bool {
        self.returning > 0 || self.closable()
    }
}

/// One lease's share of one hold. Token 0: no share.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Part {
    token: u64,
    units: u64,
}

const NO_PART: Part = Part { token: 0, units: 0 };

/// One customer's pot: cash, promo and canary money never mix (M15), so a router keeps one
/// account, and its leases, per customer and pot.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Pot {
    pub customer: CustomerId,
    pub funding: Funding,
}

impl Pot {
    pub const fn cash(customer: CustomerId) -> Self {
        Self { customer, funding: Funding::Cash }
    }
    /// The pot a lease was cut from.
    pub const fn of_lease(lease: &Lease) -> Self {
        Self { customer: lease.customer, funding: lease.funding }
    }
    /// The pot a hold draws from.
    pub const fn of_terms(terms: &HeldTerms) -> Self {
        Self { customer: terms.caller().customer, funding: terms.funding() }
    }
}

#[derive(Debug, Clone, Copy)]
struct HoldEntry {
    /// The hold's issue number: a second hold for the same request id has another (G4).
    issue: u64,
    pot: Pot,
    units: u64,
    /// When it was taken. A hold of nothing has no lease whose expiry could reap it (R6), so
    /// its own age does.
    opened_millis: u64,
    parts: [Part; ACTIVE_LEASES_MAX],
}

#[derive(Debug, Default)]
struct Account {
    /// By rising token.
    leases: Vec<LeaseState>,
    /// R4: the newest token seen, accepted or not.
    token_high: u64,
    /// The latest `expires_at` seen: the account may be forgotten only after it.
    expires_high: u64,
    demand: Demand,
    /// What `want_more` last asked for, to tell a short grant from a full one.
    wanted: u64,
    /// After a short grant: no asking before this time.
    quiet_until_millis: u64,
    /// The lease call this book is waiting on, by its id. A grant is taken only for it (O4).
    pending_call: Option<u64>,
    /// When the pending call was opened, on the book's clock.
    pending_since_millis: u64,
    /// After the ledger answered `BelowFloor`: until this time (on the clock as shown) the
    /// customer is held directly against the ledger, and no lease is asked for (GRILL Q2).
    direct_until_millis: u64,
}

impl Account {
    fn available(&self) -> u128 {
        self.leases.iter().map(|l| u128::from(l.available)).sum()
    }

    fn lease_mut(&mut self, token: u64) -> Option<&mut LeaseState> {
        self.leases.iter_mut().find(|l| l.lease.token == token)
    }

    fn active(&self) -> usize {
        self.leases.iter().filter(|l| l.phase == Phase::Active).count()
    }

    fn pending(&self) -> bool {
        self.leases.iter().any(LeaseState::pending)
    }

    /// R2: take `units` from the active leases, oldest first, or nothing at all.
    fn take(&mut self, units: u64) -> Option<[Part; ACTIVE_LEASES_MAX]> {
        if self.available() < u128::from(units) {
            return None;
        }
        let mut parts = [NO_PART; ACTIVE_LEASES_MAX];
        let mut slots = parts.iter_mut();
        let mut remaining = units;
        for lease in self.leases.iter_mut().filter(|l| l.phase == Phase::Active) {
            let share = lease.available.min(remaining);
            if share == 0 {
                continue;
            }
            let Some(slot) = slots.next() else { break };
            lease.available = lease.available.saturating_sub(share);
            lease.held = lease.held.saturating_add(share);
            remaining = remaining.saturating_sub(share);
            *slot = Part { token: lease.lease.token, units: share };
            lease.debug_check();
        }
        debug_assert_eq!(remaining, 0, "the active leases covered it, and there are at most two");
        self.retire_exhausted();
        Some(parts)
    }

    /// An active lease with nothing left, behind a newer active one, has done its work: let it
    /// drain so the ledger can close it. A lone empty lease stays: settlements refill it.
    fn retire_exhausted(&mut self) {
        let mut newer_active = false;
        for lease in self.leases.iter_mut().rev() {
            if lease.phase != Phase::Active {
                continue;
            }
            if newer_active && lease.available == 0 {
                lease.retire();
            }
            newer_active = true;
        }
    }

    /// Close a hold: charge `charged` to its leases, oldest first, and free the rest.
    fn close(&mut self, entry: &HoldEntry, charged: u64) -> [LeasePart; PARTS_MAX] {
        self.close_parts(&entry.parts, entry.units, charged)
    }

    /// Close the shares `parts` (of `units` in all) of a hold.
    fn close_parts(
        &mut self,
        parts: &[Part; ACTIVE_LEASES_MAX],
        units: u64,
        charged: u64,
    ) -> [LeasePart; PARTS_MAX] {
        debug_assert!(charged <= units, "never charge more than was held");
        let mut out = [LeasePart::NONE; PARTS_MAX];
        let mut remaining = charged;
        for (part, slot) in parts.iter().zip(out.iter_mut()) {
            if part.token == 0 {
                continue;
            }
            let Some(lease) = self.lease_mut(part.token) else {
                debug_assert!(false, "R5: a lease with a hold against it is never removed");
                continue;
            };
            let take = part.units.min(remaining);
            debug_assert!(lease.held >= part.units, "the lease holds what the hold says");
            lease.held = lease.held.saturating_sub(part.units);
            lease.charged = lease.charged.saturating_add(take);
            lease.give(part.units.saturating_sub(take));
            remaining = remaining.saturating_sub(take);
            if take > 0 {
                *slot = LeasePart { token: part.token, amount: charge_of(take) };
            }
            lease.debug_check();
        }
        debug_assert!(remaining == 0 || *parts == [NO_PART; ACTIVE_LEASES_MAX]);
        out
    }

    /// Take a lease that answers this account's call: R4, the short-grant wait, R5's margin and
    /// the lease limits. `kept_millis` of its lifetime ran before it was shown. A refusal says
    /// whether the lease must go back whole.
    fn admit(
        &mut self,
        lease: Lease,
        kept_millis: u64,
        now: u64,
        config: &BookConfig,
    ) -> Result<Granted, (GrantRefusal, bool)> {
        if lease.token <= self.token_high {
            return Err((GrantRefusal::StaleToken, false));
        }
        let left_millis = u64::from(lease.lifetime_millis).saturating_sub(kept_millis);
        let expires_at_millis = now.saturating_add(left_millis);
        // A grant means the balance recovered: back to leases.
        self.direct_until_millis = 0;
        self.token_high = lease.token;
        self.expires_high = self.expires_high.max(expires_at_millis);
        let amount = units_of(lease.amount);
        if amount < self.wanted {
            // The ledger gave less than was asked: the balance is running out. Do not ask
            // again at once; after a grant of nothing, wait four times as long.
            let interval = config.sizing.ask_interval_millis;
            let wait =
                if amount == 0 { interval.saturating_mul(EMPTY_WAIT_FACTOR) } else { interval };
            self.quiet_until_millis = now.saturating_add(wait);
        }
        self.wanted = 0;
        if amount == 0 {
            return Ok(Granted::Empty);
        }
        if expires_at_millis <= now.saturating_add(config.expiry_margin_millis) {
            return Err((GrantRefusal::AlreadyExpired, true));
        }
        if self.leases.len() >= LEASES_PER_CUSTOMER_MAX {
            return Err((GrantRefusal::TooManyLeases, true));
        }
        if self.active() >= ACTIVE_LEASES_MAX {
            // A third active lease: the oldest gives up its remainder (a hold spans two).
            if let Some(oldest) = self.leases.iter_mut().find(|l| l.phase == Phase::Active) {
                oldest.retire();
            }
        }
        debug_assert!(self.leases.last().is_none_or(|l| l.lease.token < lease.token));
        self.leases.push(LeaseState {
            lease,
            expires_at_millis,
            phase: Phase::Active,
            available: amount,
            held: 0,
            charged: 0,
            returning: 0,
            returned: 0,
        });
        self.retire_exhausted();
        Ok(Granted::Accepted)
    }

    /// The call a grant must answer: the open one, or a new one with the next id.
    fn open_call(&mut self, next_call: &mut u64, now: u64) -> u64 {
        if let Some(pending) = self.pending_call {
            return pending;
        }
        let call_id = *next_call;
        *next_call = next_call.saturating_add(1);
        self.pending_call = Some(call_id);
        self.pending_since_millis = now;
        call_id
    }

    /// R5 for this account: active leases past their time stop admitting. How many did.
    fn expire_leases(&mut self, now: u64, margin: u64) -> u32 {
        let mut expired = 0u32;
        for lease in self.leases.iter_mut().filter(|l| l.phase == Phase::Active) {
            if lease.expires_at_millis <= now.saturating_add(margin) {
                lease.retire();
                expired = expired.saturating_add(1);
            }
        }
        expired
    }

    /// One account's part of `LeaseBook::expire`. True when the account can be forgotten.
    fn sweep(
        &mut self,
        at: &Sweep<'_>,
        retired: &mut BTreeMap<u64, Pot>,
        overdue: &mut BTreeSet<(Pot, u64)>,
        done: &mut Expired,
    ) -> bool {
        let (now, config) = (at.now, at.config);
        let expired = self.expire_leases(now, config.expiry_margin_millis);
        done.leases_expired = done.leases_expired.saturating_add(expired);
        // A call that was never answered is retired. A grant that turns up later for it takes
        // nothing and goes back whole (`GrantRefusal::RetiredCall`): never doubled, never
        // stranded.
        let deadline = self.pending_since_millis.saturating_add(config.call_timeout_millis);
        if now >= deadline
            && let Some(call) = self.pending_call.take()
        {
            remember_retired(retired, call, at.pot);
            done.calls_retired = done.calls_retired.saturating_add(1);
        }
        if self.active() > 0 && self.demand.idle(&config.sizing, now) {
            self.leases.iter_mut().filter(|l| l.phase == Phase::Active).for_each(|l| l.retire());
            done.customers_idled = done.customers_idled.saturating_add(1);
        }
        for lease in self.leases.iter().filter(|l| l.held > 0) {
            let deadline = lease.expires_at_millis.saturating_add(config.drain_millis_max);
            if lease.phase == Phase::Draining && now >= deadline {
                overdue.insert((at.pot, lease.lease.token));
            }
        }
        self.leases.is_empty()
            && self.pending_call.is_none()
            && self.demand.idle(&config.sizing, now)
            && now > self.expires_high.saturating_add(config.expiry_margin_millis)
    }
}

/// Where and when one account is swept.
struct Sweep<'a> {
    pot: Pot,
    now: u64,
    config: &'a BookConfig,
}

/// A request to set money aside. Named fields: the amount and the time are both numbers.
#[derive(Debug, Clone, Copy)]
pub struct HoldRequest {
    pub request: RequestId,
    pub caller: Caller,
    pub amount: Charge,
    pub rate: RateCard,
    pub funding: Funding,
    pub now: UnixMillis,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HoldRefusal {
    /// R3: this request id has an open hold or was settled a moment ago.
    DuplicateRequest,
    /// `holds_max` holds are open.
    TooManyHolds,
    /// R10: the settlement queue has no place to promise this hold. Only from
    /// [`crate::wallet::Wallet::hold`]; the book alone does not know the queue.
    NoSettlementPlace,
}

/// Money set aside for one request. Not `Clone`, and issued only by [`LeaseBook::hold`]: the only
/// things to do with it are [`Hold::settle`] (then [`LeaseBook::settle`]) or
/// [`LeaseBook::release`], both by value, so a hold cannot be settled twice, settled and released,
/// or settled without having been taken (wallet T2, C17).
#[must_use = "settle or release a hold, or the money stays locked until the sweeper runs"]
#[derive(Debug)]
pub struct Hold(HeldTerms);

impl Hold {
    const fn issue(terms: HeldTerms) -> Self {
        Self(terms)
    }

    /// A hold the book never issued, for tests of what the book does with one. Only with the
    /// `test-support` feature, which no service build enables.
    #[cfg(feature = "test-support")]
    pub const fn forge_for_tests(terms: HeldTerms) -> Self {
        Self(terms)
    }

    pub const fn terms(&self) -> &HeldTerms {
        &self.0
    }
    pub const fn request(&self) -> RequestId {
        self.0.request()
    }
    pub const fn caller(&self) -> Caller {
        self.0.caller()
    }
    pub const fn amount(&self) -> Charge {
        self.0.amount()
    }
    pub const fn rate(&self) -> &RateCard {
        self.0.rate()
    }
    pub const fn funding(&self) -> Funding {
        self.0.funding()
    }

    /// The request produced output: consume the hold into the settlement that closes it.
    pub fn settle(self, attempt: AttemptFacts, served: Served) -> Settlement {
        Settlement::new(self.0, attempt, served)
    }

    /// The row of a hedge's losing attempt (ADR 0014): the same terms, not the hold. It charges
    /// nobody and pays the miner for its prompt from our pot; the hold stays open for the winner.
    /// Settled with [`LeaseBook::settle_loser`], which never touches a hold.
    pub fn loser(&self, attempt: AttemptFacts, served: Served) -> Settlement {
        debug_assert_eq!(attempt.hedge, HedgeRole::Loser);
        debug_assert!(!served.charges_customer(), "a lost hedge charges nobody");
        Settlement::new(self.0, attempt, served)
    }
}

/// What `hold` answered.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "a hold carries its rate card's provider costs; boxing would allocate per request"
)]
pub enum Admission {
    Held(Hold),
    /// Not enough leased money on this router. Ask `want_more`.
    Insufficient {
        available: Charge,
    },
    Refused(HoldRefusal),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GrantRefusal {
    /// Token 0 means "no lease" on the wire. Nothing can be returned under it either.
    ZeroToken,
    /// R4: at or below the newest token seen. A duplicate delivery: ignore it, return nothing.
    StaleToken,
    /// A call this book made and has already had its answer for: a repeated delivery. Nothing
    /// is taken and nothing is returned; the first delivery was the real one (O4).
    RepeatedCall,
    /// The answer to a call the book retired unanswered (timed out, or given back while it was
    /// open). The ledger made the lease, so it goes back whole; a second delivery of it is a
    /// repeat.
    RetiredCall,
    /// A call this book never made, or not for this customer. Nothing is taken or returned.
    UnaskedCall,
    /// Its lifetime is within the margin on arrival.
    AlreadyExpired,
    /// `LEASES_PER_CUSTOMER_MAX` leases are still draining.
    TooManyLeases,
}

/// What `grant` did with a lease.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use = "a refused lease may carry money that must go back to the ledger"]
pub enum Granted {
    Accepted,
    /// A lease of zero: the balance is empty. Remembered as the newest token, nothing else.
    Empty,
    /// Not taken. When `give_back` is set the whole lease must be appended to the spool as a
    /// return, or its money stays out of circulation until the ledger's sweeper finds it.
    Refused {
        reason: GrantRefusal,
        give_back: Option<LeaseReturn>,
    },
}

/// How a settlement found its hold.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SettlePath {
    /// The hold was open: the normal case.
    Tracked,
    /// R3: settled a moment ago; the stored result is returned and nothing moves.
    Repeat,
    /// R8: no matching open hold. `leased` says whether an active lease covered the charge.
    Orphan { leased: bool },
    /// A hedge's losing attempt: its own row, on us, beside the winner's (ADR 0014).
    HedgeLoser,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use = "the record must be appended to the spool"]
pub struct SettleOutcome {
    pub settled: Settled,
    /// What to append to the spool. `None` only for a repeat.
    pub record: Option<SettlementRecord>,
    pub path: SettlePath,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Released {
    Freed,
    /// No matching open hold: nothing moved.
    Unknown,
}

/// What one call of `expire` did.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Expired {
    pub leases_expired: u32,
    pub holds_reaped: u32,
    pub customers_idled: u32,
    pub accounts_pruned: u32,
    /// Lease calls retired unanswered.
    pub calls_retired: u32,
}

/// Counts since the book was made. `holds_issued` equals the three ways a hold closes plus the
/// holds still open: that is "exactly once" as a number.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Counters {
    pub holds_issued: u64,
    pub holds_settled: u64,
    pub holds_released: u64,
    /// Rows written for hedges' losing attempts: not holds, so outside the identity above.
    pub hedge_losers: u64,
    pub holds_reaped: u64,
    pub settles_repeated: u64,
    pub settles_orphan_leased: u64,
    pub settles_orphan_unleased: u64,
    pub releases_unknown: u64,
    pub grants_refused: u64,
}

/// One lease as the book holds it, for tests, metrics and the fuzzers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeaseView {
    pub lease: Lease,
    pub phase: Phase,
    pub available: u64,
    pub held: u64,
    pub charged: u64,
    pub returning: u64,
    pub returned: u64,
}

/// A lease call to send: how much, under which id (the ledger answers one id once).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeaseAsk {
    pub amount: Charge,
    pub call_id: u64,
}

/// The in-memory state for all customers on one router. See the module comment for the rules.
#[derive(Debug)]
pub struct LeaseBook {
    config: BookConfig,
    /// This router, named in every record it writes.
    router: RouterInstance,
    accounts: BTreeMap<Pot, Account>,
    /// Customers with at least one account: what `customers_max` limits.
    customers_known: u32,
    holds: BTreeMap<RequestId, HoldEntry>,
    recent: BTreeMap<RequestId, Settled>,
    recent_order: VecDeque<RequestId>,
    /// The id the next lease call gets. Ids only rise, so a repeated delivery is told from an
    /// unasked one with no memory of past calls; the router starts them where no earlier boot's
    /// can be (P0 §4).
    next_call: u64,
    /// The issue number the next hold gets. Starts at 1: 0 means never issued.
    next_issue: u64,
    /// Calls retired unanswered, and whose they were, up to `RETIRED_CALLS_MAX`, oldest first by
    /// id (ids only rise).
    retired_calls: BTreeMap<u64, Pot>,
    /// Calls answered while the caller had no room to show the grant (`hold_call`), and whose
    /// they were, until the grant is shown: its first showing is told from a repeat by this, not
    /// by `retired_calls`, which may forget the call meanwhile. No call is opened while one is
    /// here, so it holds at most the calls that were open together: one per account. With each,
    /// the book's clock when the grant was first held back: its lifetime runs from then on the
    /// book's clock too, whatever the caller's clock does meanwhile (R9).
    held_calls: BTreeMap<u64, (Pot, u64)>,
    /// Customers with something for `take_returns`.
    dirty: BTreeSet<Pot>,
    /// The pot `take_returns` served last: the next take starts after it, so a capped take does
    /// not always begin at the lowest pot.
    returned_last: Option<Pot>,
    now_millis: u64,
    counters: Counters,
}

impl LeaseBook {
    /// `first_call`: the id of this boot's first lease call, above any earlier boot's (the
    /// router derives it from its boot time).
    pub fn new(config: BookConfig, router: RouterInstance, first_call: u64) -> Self {
        config.sizing.debug_check();
        debug_assert!(config.holds_max > 0, "a book that can hold nothing is a mistake");
        Self {
            config,
            router,
            accounts: BTreeMap::new(),
            customers_known: 0,
            holds: BTreeMap::new(),
            recent: BTreeMap::new(),
            recent_order: VecDeque::new(),
            retired_calls: BTreeMap::new(),
            held_calls: BTreeMap::new(),
            next_call: first_call,
            next_issue: 1,
            dirty: BTreeSet::new(),
            returned_last: None,
            now_millis: 0,
            counters: Counters::default(),
        }
    }

    /// R9: the book's clock is the highest value it was ever shown.
    fn tick(&mut self, now: UnixMillis) -> u64 {
        self.now_millis = self.now_millis.max(now.get());
        self.now_millis
    }

    /// Shows the book a time and does nothing else: the wallet's calls that carry a time the
    /// book's own do not take (a release, a writer's poll) still move its clock (R9).
    pub(crate) fn see(&mut self, now: UnixMillis) {
        let _ = self.tick(now);
    }

    fn refresh_dirty(&mut self, pot: Pot) {
        let pending = self.accounts.get(&pot).is_some_and(Account::pending);
        if pending {
            self.dirty.insert(pot);
        } else {
            self.dirty.remove(&pot);
        }
    }

    /// Whether the customer has an account in any pot. Cash is the lowest pot, so the first
    /// account at or after the customer's cash pot is the customer's, if there is one.
    fn customer_known(&self, customer: CustomerId) -> bool {
        self.accounts
            .range(Pot::cash(customer)..)
            .next()
            .is_some_and(|(p, _)| p.customer == customer)
    }

    /// The account, made on first sight while there is room for another customer. Another pot
    /// of a known customer needs no room: `customers_max` counts customers, not pots (M15).
    fn account_or_new(&mut self, pot: Pot) -> Option<&mut Account> {
        if !self.accounts.contains_key(&pot) {
            if !self.customer_known(pot.customer) {
                if self.customers_known >= self.config.customers_max {
                    return None;
                }
                self.customers_known = self.customers_known.saturating_add(1);
            }
            self.accounts.insert(pot, Account::default());
        }
        self.accounts.get_mut(&pot)
    }

    /// Forget an account; the customer too when it was their last.
    fn forget(&mut self, pot: Pot) {
        if self.accounts.remove(&pot).is_some() && !self.customer_known(pot.customer) {
            debug_assert!(self.customers_known > 0, "a known customer was counted");
            self.customers_known = self.customers_known.saturating_sub(1);
        }
    }

    /// Only the call the book is waiting on is answered, once: a replay of an earlier answer
    /// finds no pending call however long ago it was, so returned money cannot come back. The
    /// first answer to a retired call is told apart, so its lease can go back whole.
    fn take_call(&mut self, lease: &Lease) -> Result<(), GrantRefusal> {
        let next = self.next_call;
        let pot = Pot::of_lease(lease);
        let held = self.held_calls.get(&lease.call_id).is_some_and(|(held, _)| *held == pot);
        if held {
            self.held_calls.remove(&lease.call_id);
        }
        let account = self.accounts.get_mut(&pot);
        match account {
            Some(account) if account.pending_call == Some(lease.call_id) => {
                account.pending_call = None;
                Ok(())
            }
            _ if self.retired_calls.get(&lease.call_id) == Some(&pot) => {
                self.retired_calls.remove(&lease.call_id);
                Err(GrantRefusal::RetiredCall)
            }
            // Its first showing, after the call was retired and forgotten while it waited.
            _ if held => Err(GrantRefusal::RetiredCall),
            _ if lease.call_id < next => Err(GrantRefusal::RepeatedCall),
            _ => Err(GrantRefusal::UnaskedCall),
        }
    }

    /// The caller has `lease`, the answer to one of this book's calls, and no room to show it
    /// yet: its call is remembered as unshown until it is, whatever `retired_calls` forgets, so
    /// its first showing is taken or goes back whole and never counts as a repeat. A lease for
    /// a call already answered (a repeat) or never asked changes nothing. Until it is shown no
    /// lease call is opened (`want_more`, `ask`). `now` is when it could not be shown: its time
    /// held back counts from then on the book's clock, never from an older time the book saw.
    pub fn hold_call(&mut self, lease: &Lease, now: UnixMillis) {
        let now = self.tick(now);
        let (call, pot) = (lease.call_id, Pot::of_lease(lease));
        let pending = self.accounts.get(&pot).is_some_and(|a| a.pending_call == Some(call));
        if lease.token != 0 && (pending || self.retired_calls.get(&call) == Some(&pot)) {
            let _ = self.held_calls.entry(call).or_insert((pot, now));
        }
    }

    /// Whether a new lease call may be opened: not while a grant waits to be shown, so the
    /// grants held are at most the calls that were open together.
    fn may_open(&self, account: Option<&Account>) -> bool {
        self.held_calls.is_empty() || account.is_some_and(|a| a.pending_call.is_some())
    }

    /// Take a lease the ledger granted, received now.
    pub fn grant(&mut self, lease: Lease, now: UnixMillis) -> Granted {
        self.grant_received(lease, now, now)
    }

    /// Take a lease the caller received at `received` and could not show before `now`. Its
    /// lifetime ran meanwhile (O3: it counts from the moment the router receives the lease): what
    /// is left of it is counted from now, and a lease with none left goes back whole.
    pub fn grant_received(
        &mut self,
        lease: Lease,
        received: UnixMillis,
        now: UnixMillis,
    ) -> Granted {
        // Measured on the clock as shown, like the ask interval: both times are the caller's.
        let kept_raw = now.get().saturating_sub(received.get());
        let now = self.tick(now);
        // A grant held back is also measured on the book's clock from when it was: a clock that
        // stepped back meanwhile does not give it back the time it was kept.
        let pot = Pot::of_lease(&lease);
        let parked = self.held_calls.get(&lease.call_id).filter(|(held, _)| *held == pot);
        let kept_millis = parked.map_or(kept_raw, |(_, at)| kept_raw.max(now.saturating_sub(*at)));
        let outcome = self.grant_inner(lease, kept_millis, now);
        if matches!(outcome, Granted::Refused { .. }) {
            self.counters.grants_refused = self.counters.grants_refused.saturating_add(1);
        }
        self.refresh_dirty(Pot::of_lease(&lease));
        self.debug_check_customer(Pot::of_lease(&lease));
        outcome
    }

    fn grant_inner(&mut self, lease: Lease, kept_millis: u64, now: u64) -> Granted {
        let router = self.router;
        let refuse = |reason, returnable: bool| {
            let whole = LeaseReturnFields {
                customer: lease.customer,
                router,
                token: lease.token,
                amount: lease.amount,
                last: true,
                at: UnixMillis::new(now),
            };
            let give_back = if returnable { LeaseReturn::new(whole).ok() } else { None };
            Granted::Refused { reason, give_back }
        };
        if lease.token == 0 {
            return refuse(GrantRefusal::ZeroToken, false);
        }
        if let Err(reason) = self.take_call(&lease) {
            let returnable = reason == GrantRefusal::RetiredCall && units_of(lease.amount) > 0;
            return refuse(reason, returnable);
        }
        let config = self.config;
        let Some(account) = self.accounts.get_mut(&Pot::of_lease(&lease)) else {
            // `take_call` found the account: it has a pending call, so it is never pruned.
            debug_assert!(false, "an awaited call has an account");
            return refuse(GrantRefusal::UnaskedCall, false);
        };
        match account.admit(lease, kept_millis, now, &config) {
            Ok(granted) => granted,
            Err((reason, returnable)) => refuse(reason, returnable),
        }
    }

    /// Set money aside for one request. Never overdraws: the money comes out of leases the
    /// ledger has already subtracted from the balance.
    pub fn hold(&mut self, ask: HoldRequest) -> Admission {
        let now = self.tick(ask.now);
        let pot = Pot { customer: ask.caller.customer, funding: ask.funding };
        self.expire_customer(pot, now);
        if self.holds.contains_key(&ask.request) || self.recent.contains_key(&ask.request) {
            return Admission::Refused(HoldRefusal::DuplicateRequest);
        }
        if self.holds.len() >= self.config.holds_max as usize {
            return Admission::Refused(HoldRefusal::TooManyHolds);
        }
        let units = units_of(ask.amount);
        let sizing = self.config.sizing;
        let parts = if units == 0 {
            // A hold of nothing needs no lease. It is still a hold: tracked, closed once.
            [NO_PART; ACTIVE_LEASES_MAX]
        } else {
            let Some(account) = self.account_or_new(pot) else {
                return Admission::Insufficient { available: Charge::ZERO };
            };
            let Some(parts) = account.take(units) else {
                account.demand.refused(&sizing, units, now);
                let available = u64::try_from(account.available()).unwrap_or(u64::MAX);
                return Admission::Insufficient { available: charge_of(available) };
            };
            account.demand.admitted(&sizing, units, now);
            parts
        };
        let issue = self.next_issue;
        self.next_issue = self.next_issue.saturating_add(1);
        let entry = HoldEntry { issue, pot, units, opened_millis: now, parts };
        self.holds.insert(ask.request, entry);
        self.counters.holds_issued = self.counters.holds_issued.saturating_add(1);
        self.refresh_dirty(pot);
        self.debug_check_customer(pot);
        let terms = HeldTerms::new(ask.request, ask.caller, ask.amount, ask.rate, ask.funding);
        Admission::Held(Hold::issue(terms.issued(issue)))
    }

    /// The open hold this value stands for, removed from the book, if there is one. A hold whose
    /// customer or amount differs from the book's is not ours (rule R3).
    fn take_entry(&mut self, hold: &HeldTerms) -> Option<HoldEntry> {
        if !self.is_open(hold) {
            return None;
        }
        self.holds.remove(&hold.request())
    }

    fn is_open(&self, hold: &HeldTerms) -> bool {
        self.holds.get(&hold.request()).is_some_and(|entry| {
            entry.issue == hold.issue()
                && entry.pot == Pot::of_terms(hold)
                && entry.units == units_of(hold.amount())
        })
    }

    /// Whether `settle` would take this settlement as an orphan (R8): no open hold matches it
    /// and no result is stored for it. Its record then has no reserved place in the queue (R10).
    pub(crate) fn is_orphan(&self, settlement: &Settlement) -> bool {
        !self.is_open(settlement.terms()) && !self.recent.contains_key(&settlement.request())
    }

    /// Close a request that produced output. Always succeeds (rule R8).
    pub fn settle(&mut self, settlement: Settlement, now: UnixMillis) -> SettleOutcome {
        let now = self.tick(now);
        let pot = Pot::of_terms(settlement.terms());
        let computed = settlement.compute();
        let charged = units_of(computed.charged);
        let (parts, path) = if let Some(entry) = self.take_entry(settlement.terms()) {
            let parts = match self.accounts.get_mut(&pot) {
                Some(account) => account.close(&entry, charged),
                None => {
                    debug_assert_eq!(entry.units, 0, "only a hold of nothing has no account");
                    [LeasePart::NONE; PARTS_MAX]
                }
            };
            self.counters.holds_settled = self.counters.holds_settled.saturating_add(1);
            (parts, SettlePath::Tracked)
        } else if let Some(stored) = self.recent.get(&settlement.request()) {
            self.counters.settles_repeated = self.counters.settles_repeated.saturating_add(1);
            let settled = Settled { fresh: false, ..*stored };
            return SettleOutcome { settled, record: None, path: SettlePath::Repeat };
        } else {
            self.settle_orphan(pot, charged)
        };
        self.remember(settlement.request(), computed);
        self.refresh_dirty(pot);
        self.debug_check_customer(pot);
        let record = settle_record(&settlement, computed, parts, self.router, now);
        debug_assert!(record.is_some(), "a computed settlement is always a valid record");
        SettleOutcome { settled: computed, record, path }
    }

    /// A hedge's losing attempt (ADR 0014): a row of its own, unique on (request, attempt). It
    /// charges nothing, so no lease moves and the request's hold is left for the winner.
    pub fn settle_loser(&mut self, settlement: Settlement, now: UnixMillis) -> SettleOutcome {
        let now = self.tick(now);
        let computed = settlement.compute();
        debug_assert_eq!(settlement.attempt().hedge, HedgeRole::Loser);
        debug_assert_eq!(computed.charged, Charge::ZERO, "a lost hedge charges nobody");
        self.counters.hedge_losers = self.counters.hedge_losers.saturating_add(1);
        let parts = [LeasePart::NONE; PARTS_MAX];
        let record = settle_record(&settlement, computed, parts, self.router, now);
        debug_assert!(record.is_some(), "a computed settlement is always a valid record");
        SettleOutcome { settled: computed, record, path: SettlePath::HedgeLoser }
    }

    /// R8: charge an active lease when one covers it, else leave it to the ledger.
    fn settle_orphan(&mut self, pot: Pot, charged: u64) -> ([LeasePart; PARTS_MAX], SettlePath) {
        let taken = match self.accounts.get_mut(&pot) {
            Some(account) if charged > 0 => {
                account.take(charged).map(|parts| account.close_parts(&parts, charged, charged))
            }
            _ => None,
        };
        let leased = taken.is_some();
        if leased {
            self.counters.settles_orphan_leased =
                self.counters.settles_orphan_leased.saturating_add(1);
        } else {
            self.counters.settles_orphan_unleased =
                self.counters.settles_orphan_unleased.saturating_add(1);
        }
        (taken.unwrap_or([LeasePart::NONE; PARTS_MAX]), SettlePath::Orphan { leased })
    }

    /// R3: remember the result, forgetting the oldest when full.
    fn remember(&mut self, request: RequestId, settled: Settled) {
        let max = self.config.settled_recent_max as usize;
        if max == 0 {
            return;
        }
        if self.recent.insert(request, settled).is_none() {
            self.recent_order.push_back(request);
        }
        if self.recent_order.len() > max
            && let Some(oldest) = self.recent_order.pop_front()
        {
            self.recent.remove(&oldest);
        }
        debug_assert_eq!(self.recent.len(), self.recent_order.len());
        debug_assert!(self.recent.len() <= max);
    }

    /// Close the open hold of a request whose hold answer never reached it (the call timed out,
    /// O9; G3): all of it is free again. A hold value that arrives later is then unknown here.
    pub fn abandon(&mut self, request: RequestId) -> Released {
        let entry = self.holds.remove(&request);
        self.close_released(entry)
    }

    /// Close a request that produced no output: all of its hold is free again.
    pub fn release(&mut self, hold: Hold) -> Released {
        let entry = self.take_entry(hold.terms());
        self.close_released(entry)
    }

    /// A release or an abandon: the hold, already out of the book, is freed whole.
    fn close_released(&mut self, entry: Option<HoldEntry>) -> Released {
        let Some(entry) = entry else {
            self.counters.releases_unknown = self.counters.releases_unknown.saturating_add(1);
            return Released::Unknown;
        };
        self.free_entry(&entry);
        self.counters.holds_released = self.counters.holds_released.saturating_add(1);
        self.debug_check_customer(entry.pot);
        Released::Freed
    }

    /// Give a closed hold's money back to its leases, charging nothing.
    fn free_entry(&mut self, entry: &HoldEntry) {
        if let Some(account) = self.accounts.get_mut(&entry.pot) {
            let parts = account.close(entry, 0);
            debug_assert_eq!(parts, [LeasePart::NONE; PARTS_MAX], "freeing charges nothing");
        }
        self.refresh_dirty(entry.pot);
    }

    /// How much more to ask the ledger for, or `None`. See [`sizing::want`]. The book remembers
    /// what it asked: a grant that comes back smaller starts the ask interval.
    ///
    /// The caller keeps ONE lease request in flight per customer and applies grants in the
    /// order the ledger issued them (rule R4 treats an out-of-order token as a duplicate).
    pub fn want_more(&mut self, pot: Pot, now: UnixMillis) -> Option<LeaseAsk> {
        let shown = now.get();
        let now = self.tick(now);
        let sizing = self.config.sizing;
        if !self.may_open(self.accounts.get(&pot)) {
            return None;
        }
        let account = self.accounts.get_mut(&pot)?;
        if account.leases.len() >= LEASES_PER_CUSTOMER_MAX {
            return None;
        }
        // The wait after a short grant is measured on the clock as shown, not on the book's
        // high-water mark: after a clock step backwards the high-water mark stands still (R9),
        // and a wait measured on it would keep the router from asking for as long as the step
        // was. A wait longer than any this code sets can only come from such a step.
        let wait_max = sizing.ask_interval_millis.saturating_mul(EMPTY_WAIT_FACTOR);
        let remaining = account.quiet_until_millis.saturating_sub(shown);
        if remaining > 0 && remaining <= wait_max {
            return None;
        }
        let want = sizing::want(&sizing, &account.demand, account.available(), now)?;
        debug_assert!(want > 0, "asking for nothing is not asking");
        // Still waiting: ask again under the same id AND the same amount, so the ledger answers
        // with the grant it may already have made (O4), and a full grant of the first amount is
        // not taken for a short one (Codex pass 6). Otherwise a new call for what is wanted now.
        // A call opened by `ask` asked for nothing in particular: it takes this amount.
        if account.pending_call.is_none() || account.wanted == 0 {
            account.wanted = want;
        }
        let want = account.wanted;
        let call_id = account.open_call(&mut self.next_call, now);
        Some(LeaseAsk { amount: charge_of(want), call_id })
    }

    /// The ledger answered the pending call `call_id` with `BelowFloor`: less than one floor per
    /// live router is free. The call is done, and for the empty-grant wait the customer is held
    /// directly against the ledger (`direct`) and no lease is asked for. False when `call_id` is
    /// not the call this book waits on for `pot` (a late or foreign answer, ignored).
    pub fn below_floor(&mut self, pot: Pot, call_id: u64, now: UnixMillis) -> bool {
        let shown = now.get();
        let wait = self.config.sizing.ask_interval_millis.saturating_mul(EMPTY_WAIT_FACTOR);
        let Some(account) = self.accounts.get_mut(&pot) else { return false };
        if account.pending_call != Some(call_id) {
            return false;
        }
        account.pending_call = None;
        account.wanted = 0;
        account.quiet_until_millis = shown.saturating_add(wait);
        account.direct_until_millis = shown.saturating_add(wait);
        debug_assert!(self.direct(pot, now), "a below-floor answer starts direct holds");
        true
    }

    /// Whether `pot` is held directly against the ledger now, after a `BelowFloor` answer. Like
    /// the ask interval, measured on the clock as shown, and over once the wait is over even if
    /// the clock stepped back (a remaining wait longer than any this code sets).
    pub fn direct(&self, pot: Pot, now: UnixMillis) -> bool {
        let wait = self.config.sizing.ask_interval_millis.saturating_mul(EMPTY_WAIT_FACTOR);
        self.accounts.get(&pot).is_some_and(|a| {
            let remaining = a.direct_until_millis.saturating_sub(now.get());
            remaining > 0 && remaining <= wait
        })
    }

    /// Opens a lease call for `pot` outside the sizing rule (start-up, tests): the id a grant
    /// must carry to be taken. The pending call when there is one; `None` when the book has no
    /// room for another account. Stamped with `now`, not the last time the book saw, so a call
    /// opened after a quiet spell is not retired at once.
    pub fn ask(&mut self, pot: Pot, now: UnixMillis) -> Option<u64> {
        let now = self.tick(now);
        if !self.may_open(self.accounts.get(&pot)) {
            return None;
        }
        let mut next_call = self.next_call;
        let call_id = self.account_or_new(pot)?.open_call(&mut next_call, now);
        self.next_call = next_call;
        Some(call_id)
    }

    /// Stop using this customer's leases: what is not held goes back (collect it with
    /// `take_returns`), holds in flight drain (rule R5), and a call still open is retired, so a
    /// lease it brings goes straight back. Returns the unused amount.
    pub fn give_back(&mut self, pot: Pot) -> Charge {
        let Some(account) = self.accounts.get_mut(&pot) else {
            return Charge::ZERO;
        };
        let unused = u64::try_from(account.available()).unwrap_or(u64::MAX);
        for lease in account.leases.iter_mut().filter(|l| l.phase == Phase::Active) {
            lease.retire();
        }
        if let Some(call) = account.pending_call.take() {
            remember_retired(&mut self.retired_calls, call, pot);
        }
        debug_assert_eq!(account.available(), 0, "nothing is admitted after a give-back");
        self.refresh_dirty(pot);
        self.debug_check_customer(pot);
        charge_of(unused)
    }

    /// R5 for one customer: leases past their time stop admitting.
    fn expire_customer(&mut self, pot: Pot, now: u64) -> u32 {
        let margin = self.config.expiry_margin_millis;
        let Some(account) = self.accounts.get_mut(&pot) else {
            return 0;
        };
        let expired = account.expire_leases(now, margin);
        if expired > 0 {
            self.refresh_dirty(pot);
        }
        expired
    }

    /// The periodic sweep: expire leases (R5), retire calls left unanswered, return the leases
    /// of idle customers, reap holds that outlived their lease (R6), forget customers with
    /// nothing left. Linear in accounts and open holds.
    pub fn expire(&mut self, now: UnixMillis) -> Expired {
        let now = self.tick(now);
        let config = self.config;
        let mut done = Expired::default();
        let mut overdue: BTreeSet<(Pot, u64)> = BTreeSet::new();
        let mut forgettable: Vec<Pot> = Vec::new();
        for (&pot, account) in &mut self.accounts {
            let sweep = Sweep { pot, now, config: &config };
            if account.sweep(&sweep, &mut self.retired_calls, &mut overdue, &mut done) {
                forgettable.push(pot);
            }
            if account.pending() {
                self.dirty.insert(pot);
            } else {
                self.dirty.remove(&pot);
            }
        }
        for pot in forgettable {
            debug_assert!(!self.dirty.contains(&pot), "an account with nothing left is clean");
            self.forget(pot);
            done.accounts_pruned = done.accounts_pruned.saturating_add(1);
        }
        done.holds_reaped = self.reap(&overdue, now);
        done
    }

    /// R6: close, as released, every hold with a share in an overdue lease, and every hold of
    /// nothing older than the drain time.
    fn reap(&mut self, overdue: &BTreeSet<(Pot, u64)>, now: u64) -> u32 {
        let drain = self.config.drain_millis_max;
        let doomed_entry = |entry: &HoldEntry| {
            if entry.units == 0 {
                return now >= entry.opened_millis.saturating_add(drain);
            }
            entry.parts.iter().any(|p| p.token != 0 && overdue.contains(&(entry.pot, p.token)))
        };
        let doomed: Vec<RequestId> =
            self.holds.iter().filter(|(_, e)| doomed_entry(e)).map(|(r, _)| *r).collect();
        let mut reaped = 0u32;
        for request in doomed {
            let Some(entry) = self.holds.remove(&request) else { continue };
            self.free_entry(&entry);
            reaped = reaped.saturating_add(1);
        }
        self.counters.holds_reaped = self.counters.holds_reaped.saturating_add(u64::from(reaped));
        reaped
    }

    /// Collect up to `max` returns for the spool, removing the leases that are finished. A
    /// return handed out here is the caller's to deliver: the book counts it as returned.
    pub fn take_returns(&mut self, max: u32, out: &mut Vec<LeaseReturn>) -> u32 {
        let at = UnixMillis::new(self.now_millis);
        let mut taken = 0u32;
        while taken < max {
            // Round the pots from the one after the last served: a capped take, ended before
            // the highest, goes on there next time, however often the lower ones owe again.
            let after = self.returned_last.and_then(|last| {
                self.dirty.range((Bound::Excluded(last), Bound::Unbounded)).next()
            });
            let Some(&pot) = after.or_else(|| self.dirty.first()) else { break };
            self.returned_last = Some(pot);
            let Some(account) = self.accounts.get_mut(&pot) else {
                debug_assert!(false, "a dirty pot has an account");
                self.dirty.remove(&pot);
                continue;
            };
            let mut index = 0usize;
            while taken < max {
                let Some(lease) = account.leases.get_mut(index) else { break };
                if !lease.pending() {
                    index = index.saturating_add(1);
                    continue;
                }
                let fields = LeaseReturnFields {
                    customer: pot.customer,
                    router: self.router,
                    token: lease.lease.token,
                    amount: charge_of(lease.returning),
                    last: lease.closable(),
                    at,
                };
                lease.returned = lease.returned.saturating_add(lease.returning);
                lease.returning = 0;
                lease.debug_check();
                debug_assert!(!lease.pending() || fields.last, "only a final return is left");
                if fields.last {
                    // The final return is out: the lease is finished and forgotten.
                    account.leases.remove(index);
                } else {
                    index = index.saturating_add(1);
                }
                match LeaseReturn::new(fields) {
                    Ok(record) => out.push(record),
                    Err(_) => debug_assert!(false, "a lease in the book has a non-zero token"),
                }
                taken = taken.saturating_add(1);
            }
            self.refresh_dirty(pot);
            if taken >= max {
                break;
            }
        }
        taken
    }
}

/// Remember a call retired unanswered, forgetting the oldest beyond `RETIRED_CALLS_MAX`.
fn remember_retired(retired: &mut BTreeMap<u64, Pot>, call: u64, pot: Pot) {
    retired.insert(call, pot);
    if retired.len() > RETIRED_CALLS_MAX {
        retired.pop_first();
    }
    debug_assert!(retired.len() <= RETIRED_CALLS_MAX);
}

fn settle_record(
    settlement: &Settlement,
    computed: Settled,
    parts: [LeasePart; PARTS_MAX],
    router: RouterInstance,
    now: u64,
) -> Option<SettlementRecord> {
    let hold = settlement.terms();
    let facts = settlement.attempt();
    computed.debug_check(hold.amount());
    SettlementRecord::new(SettlementFields {
        request: hold.request(),
        caller: hold.caller(),
        held: hold.amount(),
        priced: computed.priced,
        charged: computed.charged,
        shortfall: computed.shortfall,
        owed: computed.owed,
        parts,
        served: *settlement.served(),
        funding: hold.funding(),
        attempt: facts.attempt,
        router,
        payee: facts.payee,
        slot: facts.slot,
        group: facts.group,
        provider: facts.provider,
        model: hold.rate().model(),
        rate_version: hold.rate().version(),
        ttft_ms: facts.ttft_ms,
        tokens_per_sec: facts.tokens_per_sec,
        hedge: facts.hedge,
        speed: facts.speed,
        expected_cached: facts.expected_cached,
        recovered: false,
        at: UnixMillis::new(now),
    })
    .ok()
}

// ------------------------------------------------------------------ views and checks

impl LeaseBook {
    pub const fn config(&self) -> &BookConfig {
        &self.config
    }
    pub const fn counters(&self) -> Counters {
        self.counters
    }
    pub fn holds_open(&self) -> u32 {
        u32::try_from(self.holds.len()).unwrap_or(u32::MAX)
    }
    /// Customers with an account, in any pot.
    pub const fn customers(&self) -> u32 {
        self.customers_known
    }
    /// Accounts: one per customer and pot.
    pub fn accounts(&self) -> u32 {
        u32::try_from(self.accounts.len()).unwrap_or(u32::MAX)
    }
    /// True when `take_returns` has something to hand out.
    pub fn returns_pending(&self) -> bool {
        !self.dirty.is_empty()
    }
    /// What the customer can still be admitted against on this router.
    pub fn available(&self, pot: Pot) -> u128 {
        self.accounts.get(&pot).map_or(0, Account::available)
    }
    /// The customer's leases, oldest first.
    pub fn leases(&self, pot: Pot) -> Vec<LeaseView> {
        let Some(account) = self.accounts.get(&pot) else {
            return Vec::new();
        };
        account
            .leases
            .iter()
            .map(|l| LeaseView {
                lease: l.lease,
                phase: l.phase,
                available: l.available,
                held: l.held,
                charged: l.charged,
                returning: l.returning,
                returned: l.returned,
            })
            .collect()
    }

    /// The cheap check, run after every operation on a customer.
    fn debug_check_customer(&self, pot: Pot) {
        let Some(account) = self.accounts.get(&pot) else {
            return;
        };
        debug_assert!(account.leases.len() <= LEASES_PER_CUSTOMER_MAX);
        debug_assert!(account.active() <= ACTIVE_LEASES_MAX);
        let mut previous = 0u64;
        for lease in &account.leases {
            lease.debug_check();
            debug_assert_eq!(Pot::of_lease(&lease.lease), pot);
            debug_assert!(lease.lease.token > previous, "R4: leases are kept by rising token");
            debug_assert!(lease.lease.token <= account.token_high);
            previous = lease.lease.token;
        }
        debug_assert_eq!(self.dirty.contains(&pot), account.pending());
    }

    /// Every invariant of the book, checked in full. Linear in customers and open holds: for
    /// tests and fuzzers, not for the request path.
    pub fn debug_check(&self) {
        debug_assert!(self.holds.len() <= self.config.holds_max as usize);
        debug_assert!(self.customers_known <= self.config.customers_max);
        let mut customers = 0u32;
        let mut last = None;
        for pot in self.accounts.keys() {
            if last != Some(pot.customer) {
                customers = customers.saturating_add(1);
                last = Some(pot.customer);
            }
        }
        debug_assert_eq!(customers, self.customers_known, "customers are counted, not pots");
        debug_assert!(self.recent.len() <= self.config.settled_recent_max as usize);
        debug_assert!(self.retired_calls.len() <= RETIRED_CALLS_MAX);
        debug_assert!(self.retired_calls.keys().all(|&call| call < self.next_call));
        debug_assert!(self.held_calls.keys().all(|&call| call < self.next_call));
        debug_assert_eq!(self.recent.len(), self.recent_order.len());
        let c = &self.counters;
        let closed =
            c.holds_settled.saturating_add(c.holds_released).saturating_add(c.holds_reaped);
        debug_assert_eq!(
            c.holds_issued,
            closed.saturating_add(self.holds.len() as u64),
            "R3: every hold issued is open or was closed exactly once"
        );
        self.debug_check_holds();
        for pot in &self.dirty {
            debug_assert!(self.accounts.contains_key(pot));
        }
    }

    /// The open holds and the leases agree on what is held.
    fn debug_check_holds(&self) {
        let mut held: BTreeMap<(Pot, u64), u128> = BTreeMap::new();
        for entry in self.holds.values() {
            let sum: u128 = entry.parts.iter().map(|p| u128::from(p.units)).sum();
            debug_assert_eq!(sum, u128::from(entry.units), "R2: the parts are the hold");
            for part in entry.parts.iter().filter(|p| p.token != 0) {
                debug_assert!(part.units > 0, "a part with a token carries money");
                let total = held.entry((entry.pot, part.token)).or_default();
                *total = total.saturating_add(u128::from(part.units));
            }
        }
        for (&pot, account) in &self.accounts {
            self.debug_check_customer(pot);
            for lease in &account.leases {
                let open = held.remove(&(pot, lease.lease.token)).unwrap_or(0);
                debug_assert_eq!(u128::from(lease.held), open, "held is the sum of open holds");
            }
        }
        debug_assert!(held.is_empty(), "R5: every open hold's lease is still in the book");
    }
}
