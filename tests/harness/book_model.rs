//! `LeaseBook` against a reference model, over any sequence of operations.
//!
//! The model is written to be obviously right, not fast: vectors, linear scans, 128-bit sums, no
//! limits of its own. After every operation the two must agree on the answer and on every
//! number of every lease. On top of that an independent "ledger's eye" check follows each lease
//! through the records the book emits: what was charged to a lease plus what was returned from
//! it never exceeds it, equals it exactly at the final return, and nothing mentions a lease
//! after its final return.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use sn46_types::ids::{CustomerId, RequestId, RouterInstance, UnixMillis};
use sn46_types::money::{Funding, Lease, Settled};
use sn46_wallet::book::Hold;
use sn46_wallet::book::{
    ACTIVE_LEASES_MAX, Admission, BookConfig, GrantRefusal, Granted, HoldRefusal, HoldRequest,
    LEASES_PER_CUSTOMER_MAX, LeaseBook, Phase, Pot, RETIRED_CALLS_MAX, Released, SettlePath,
};
use sn46_wallet::record::{LeasePart, LeaseReturn, SettlementRecord};
use sn46_wallet::sizing::Sizing;

use super::{Bytes, HoldMeta, caller, card, charge, facts, provider, request, served, slot};

const CUSTOMERS: u64 = 5;
const POTS: [Funding; 3] = [Funding::Cash, Funding::Promo, Funding::Canary];

/// The model keeps one account per customer and pot, as the book does, under one number.
fn pot_key(customer: u64, funding: Funding) -> u64 {
    customer * 4 + u64::from(funding.code() - 1)
}

/// The book's pot for a model key.
fn pot_of(key: u64) -> Pot {
    let funding = Funding::from_code(u8::try_from(key % 4).unwrap() + 1).unwrap();
    Pot { customer: CustomerId::new(key / 4), funding }
}

/// Every key a customer below `CUSTOMERS` can have.
fn all_keys() -> impl Iterator<Item = u64> {
    (0..CUSTOMERS).flat_map(|c| POTS.map(|f| pot_key(c, f)))
}

/// A lease token: the pot's code in the low bits, so tokens never repeat across one customer's
/// pots (the ledger's lease ids are unique) while staying monotone within a pot.
fn token_in(n: u64, funding: Funding) -> u64 {
    (n << 2) | u64::from(funding.code() - 1)
}

#[derive(Debug, Clone)]
struct MLease {
    token: u64,
    amount: u64,
    expires: u64,
    active: bool,
    available: u128,
    held: u128,
    charged: u128,
    returning: u128,
    returned: u128,
}

impl MLease {
    fn retire(&mut self) {
        self.active = false;
        self.returning += self.available;
        self.available = 0;
    }
    fn give(&mut self, units: u128) {
        if self.active {
            self.available += units;
        } else {
            self.returning += units;
        }
    }
    fn closable(&self) -> bool {
        !self.active && self.held == 0
    }
    fn pending(&self) -> bool {
        self.returning > 0 || self.closable()
    }
}

#[derive(Debug, Default)]
struct MAccount {
    leases: Vec<MLease>,
    token_high: u64,
    expires_high: u64,
    last_hold: Option<u64>,
    pending_call: Option<u64>,
    pending_since: u64,
}

impl MAccount {
    fn available(&self) -> u128 {
        self.leases.iter().filter(|l| l.active).map(|l| l.available).sum()
    }
    fn idle(&self, idle_millis: u64, now: u64) -> bool {
        self.last_hold.is_none_or(|last| now.saturating_sub(last) >= idle_millis)
    }
    fn take(&mut self, units: u128) -> Option<Vec<(u64, u128)>> {
        if self.available() < units {
            return None;
        }
        let mut parts = Vec::new();
        let mut remaining = units;
        for lease in self.leases.iter_mut().filter(|l| l.active) {
            let share = lease.available.min(remaining);
            if share > 0 {
                lease.available -= share;
                lease.held += share;
                remaining -= share;
                parts.push((lease.token, share));
            }
        }
        assert_eq!(remaining, 0);
        self.retire_exhausted();
        Some(parts)
    }
    fn retire_exhausted(&mut self) {
        let newest_active = self.leases.iter().rposition(|l| l.active);
        for (index, lease) in self.leases.iter_mut().enumerate() {
            if lease.active && lease.available == 0 && Some(index) != newest_active {
                lease.retire();
            }
        }
    }
    /// Charge `charged` to the parts, oldest first; free the rest. Returns (token, charged).
    fn close(&mut self, parts: &[(u64, u128)], charged: u128) -> Vec<(u64, u128)> {
        let mut out = Vec::new();
        let mut remaining = charged;
        for &(token, units) in parts {
            let lease = self.leases.iter_mut().find(|l| l.token == token).expect("lease exists");
            let take = units.min(remaining);
            lease.held -= units;
            lease.charged += take;
            lease.give(units - take);
            remaining -= take;
            if take > 0 {
                out.push((token, take));
            }
        }
        out
    }
}

#[derive(Debug, Clone)]
struct MHold {
    issue: u64,
    customer: u64,
    amount: u64,
    opened: u64,
    parts: Vec<(u64, u128)>,
}

#[derive(Debug, PartialEq, Eq)]
enum MGrant {
    Accepted,
    Empty,
    Refused(GrantRefusal, bool),
}

#[derive(Debug, PartialEq, Eq)]
enum MHoldAnswer {
    /// With the issue number the book must have given the hold.
    Held(u64),
    Insufficient(u64),
    Refused(HoldRefusal),
}

struct Model {
    config: BookConfig,
    accounts: BTreeMap<u64, MAccount>,
    holds: BTreeMap<RequestId, MHold>,
    recent: VecDeque<(RequestId, Settled)>,
    /// The id the next lease call gets.
    next_call: u64,
    /// Calls retired unanswered, by id, with the pot they were for: their late grant goes back.
    retired: BTreeMap<u64, u64>,
    /// The issue number of the last hold admitted.
    issued: u64,
    now: u64,
    /// The pot `take_returns` served last: the next take starts after it.
    returned_last: Option<u64>,
}

impl Model {
    fn tick(&mut self, now: u64) -> u64 {
        self.now = self.now.max(now);
        self.now
    }

    /// Customers with an account in any pot: `customers_max` counts these, not pots.
    fn customers(&self) -> usize {
        self.accounts.keys().map(|key| key / 4).collect::<BTreeSet<_>>().len()
    }

    fn account_or_new(&mut self, key: u64) -> Option<&mut MAccount> {
        let known = self.accounts.keys().any(|k| k / 4 == key / 4);
        let room = known || self.customers() < self.config.customers_max as usize;
        if !room {
            return None;
        }
        Some(self.accounts.entry(key).or_default())
    }

    /// A grant for a call that is not the one awaited: the first answer to a retired call goes
    /// back whole (when it carries money), anything else takes and returns nothing.
    fn refused_call(&mut self, lease: &Lease) -> MGrant {
        let key = pot_key(lease.customer.get(), lease.funding);
        if self.retired.get(&lease.call_id) == Some(&key) {
            self.retired.remove(&lease.call_id);
            return MGrant::Refused(GrantRefusal::RetiredCall, lease.amount.units().get() > 0);
        }
        let reason = if lease.call_id < self.next_call {
            GrantRefusal::RepeatedCall
        } else {
            GrantRefusal::UnaskedCall
        };
        MGrant::Refused(reason, false)
    }

    fn retire(&mut self, call: u64, key: u64) {
        self.retired.insert(call, key);
        if self.retired.len() > RETIRED_CALLS_MAX {
            self.retired.pop_first();
        }
    }

    /// The book's `ask`: the pending call, or a new one; none without room for the customer.
    fn ask(&mut self, customer: u64, now: u64) -> Option<u64> {
        let now = self.tick(now);
        let next = self.next_call;
        let account = self.account_or_new(customer)?;
        if let Some(call) = account.pending_call {
            return Some(call);
        }
        account.pending_call = Some(next);
        account.pending_since = now;
        self.next_call = next + 1;
        Some(next)
    }

    /// What the book's `want_more` did, when it asked: the same call again, or the next new one.
    fn asked(&mut self, customer: u64, call_id: u64) {
        let next = self.next_call;
        let now = self.now;
        let account = self.accounts.get_mut(&customer).expect("want_more asks for known customers");
        match account.pending_call {
            Some(pending) => assert_eq!(call_id, pending, "unanswered: asked again under its id"),
            None => {
                assert_eq!(call_id, next, "a new call takes the next id");
                account.pending_call = Some(call_id);
                account.pending_since = now;
                self.next_call = next + 1;
            }
        }
    }

    fn grant(&mut self, lease: Lease, now: u64) -> MGrant {
        let now = self.tick(now);
        let margin = self.config.expiry_margin_millis;
        if lease.token == 0 {
            return MGrant::Refused(GrantRefusal::ZeroToken, false);
        }
        let key = pot_key(lease.customer.get(), lease.funding);
        let awaited =
            self.accounts.get(&key).is_some_and(|a| a.pending_call == Some(lease.call_id));
        if !awaited {
            return self.refused_call(&lease);
        }
        let account = self.accounts.get_mut(&key).unwrap();
        account.pending_call = None;
        let expires = now.saturating_add(u64::from(lease.lifetime_millis));
        if lease.token <= account.token_high {
            return MGrant::Refused(GrantRefusal::StaleToken, false);
        }
        account.token_high = lease.token;
        account.expires_high = account.expires_high.max(expires);
        let amount = lease.amount.units().get();
        if amount == 0 {
            return MGrant::Empty;
        }
        if expires <= now.saturating_add(margin) {
            return MGrant::Refused(GrantRefusal::AlreadyExpired, true);
        }
        if account.leases.len() >= LEASES_PER_CUSTOMER_MAX {
            return MGrant::Refused(GrantRefusal::TooManyLeases, true);
        }
        if account.leases.iter().filter(|l| l.active).count() >= ACTIVE_LEASES_MAX {
            account.leases.iter_mut().find(|l| l.active).unwrap().retire();
        }
        account.leases.push(MLease {
            token: lease.token,
            amount,
            expires,
            active: true,
            available: u128::from(amount),
            held: 0,
            charged: 0,
            returning: 0,
            returned: 0,
        });
        account.retire_exhausted();
        MGrant::Accepted
    }

    fn expire_customer(&mut self, customer: u64, now: u64) {
        let margin = self.config.expiry_margin_millis;
        if let Some(account) = self.accounts.get_mut(&customer) {
            for lease in account.leases.iter_mut().filter(|l| l.active) {
                if lease.expires <= now.saturating_add(margin) {
                    lease.retire();
                }
            }
        }
    }

    fn hold(&mut self, meta: &HoldMeta, now: u64) -> MHoldAnswer {
        let now = self.tick(now);
        self.expire_customer(pot_key(meta.customer, meta.funding()), now);
        if self.holds.contains_key(&meta.request)
            || self.recent.iter().any(|(r, _)| *r == meta.request)
        {
            return MHoldAnswer::Refused(HoldRefusal::DuplicateRequest);
        }
        if self.holds.len() >= self.config.holds_max as usize {
            return MHoldAnswer::Refused(HoldRefusal::TooManyHolds);
        }
        let mut parts = Vec::new();
        if meta.amount > 0 {
            let Some(account) = self.account_or_new(pot_key(meta.customer, meta.funding())) else {
                return MHoldAnswer::Insufficient(0);
            };
            account.last_hold = Some(account.last_hold.unwrap_or(0).max(now));
            match account.take(u128::from(meta.amount)) {
                Some(taken) => parts = taken,
                None => {
                    let available = u64::try_from(account.available()).unwrap_or(u64::MAX);
                    return MHoldAnswer::Insufficient(available);
                }
            }
        }
        self.issued += 1;
        let hold = MHold {
            issue: self.issued,
            customer: pot_key(meta.customer, meta.funding()),
            amount: meta.amount,
            opened: now,
            parts,
        };
        self.holds.insert(meta.request, hold);
        MHoldAnswer::Held(self.issued)
    }

    fn matching(&mut self, meta: &HoldMeta) -> Option<MHold> {
        let hold = self.holds.get(&meta.request)?;
        if hold.issue != meta.issue
            || hold.customer != pot_key(meta.customer, meta.funding())
            || hold.amount != meta.amount
        {
            return None;
        }
        self.holds.remove(&meta.request)
    }

    /// The path, the charged parts, and for a repeat the stored result.
    fn settle(
        &mut self,
        meta: &HoldMeta,
        computed: Settled,
        now: u64,
    ) -> (SettlePath, Vec<(u64, u128)>, Option<Settled>) {
        self.tick(now);
        let charged = u128::from(computed.charged.units().get());
        let (path, parts) = if let Some(hold) = self.matching(meta) {
            let parts = match self.accounts.get_mut(&pot_key(meta.customer, meta.funding())) {
                Some(account) => account.close(&hold.parts, charged),
                None => Vec::new(),
            };
            (SettlePath::Tracked, parts)
        } else if let Some((_, stored)) = self.recent.iter().find(|(r, _)| *r == meta.request) {
            return (SettlePath::Repeat, Vec::new(), Some(*stored));
        } else {
            let taken = match self.accounts.get_mut(&pot_key(meta.customer, meta.funding())) {
                Some(account) if charged > 0 => {
                    account.take(charged).map(|parts| account.close(&parts, charged))
                }
                _ => None,
            };
            let leased = taken.is_some();
            (SettlePath::Orphan { leased }, taken.unwrap_or_default())
        };
        if self.config.settled_recent_max > 0 {
            match self.recent.iter_mut().find(|(r, _)| *r == meta.request) {
                Some(slot) => slot.1 = computed,
                None => self.recent.push_back((meta.request, computed)),
            }
            if self.recent.len() > self.config.settled_recent_max as usize {
                self.recent.pop_front();
            }
        }
        (path, parts, None)
    }

    fn release(&mut self, meta: &HoldMeta) -> Released {
        let Some(hold) = self.matching(meta) else {
            return Released::Unknown;
        };
        if let Some(account) = self.accounts.get_mut(&pot_key(meta.customer, meta.funding())) {
            account.close(&hold.parts, 0);
        }
        Released::Freed
    }

    fn give_back(&mut self, customer: u64) -> u64 {
        let Some(account) = self.accounts.get_mut(&customer) else {
            return 0;
        };
        let unused = u64::try_from(account.available()).unwrap_or(u64::MAX);
        account.leases.iter_mut().filter(|l| l.active).for_each(MLease::retire);
        if let Some(call) = account.pending_call.take() {
            self.retire(call, customer);
        }
        unused
    }

    /// (leases expired, holds reaped, customers idled, accounts pruned)
    fn expire(&mut self, now: u64) -> (u32, u32, u32, u32, u32) {
        let now = self.tick(now);
        let (margin, drain) = (self.config.expiry_margin_millis, self.config.drain_millis_max);
        let idle_millis = self.config.sizing.idle_millis;
        let (mut expired, mut idled, mut pruned, mut retired) = (0, 0, 0, 0);
        let timeout = self.config.call_timeout_millis;
        let mut overdue = Vec::new();
        let mut retired_now = Vec::new();
        let customers: Vec<u64> = self.accounts.keys().copied().collect();
        for customer in customers {
            let account = self.accounts.get_mut(&customer).unwrap();
            for lease in account.leases.iter_mut().filter(|l| l.active) {
                if lease.expires <= now.saturating_add(margin) {
                    lease.retire();
                    expired += 1;
                }
            }
            if now >= account.pending_since.saturating_add(timeout)
                && let Some(call) = account.pending_call.take()
            {
                retired_now.push((call, customer));
                retired += 1;
            }
            if account.leases.iter().any(|l| l.active) && account.idle(idle_millis, now) {
                account.leases.iter_mut().filter(|l| l.active).for_each(MLease::retire);
                idled += 1;
            }
            for lease in &account.leases {
                if !lease.active && lease.held > 0 && now >= lease.expires.saturating_add(drain) {
                    overdue.push((customer, lease.token));
                }
            }
            if account.leases.is_empty()
                && account.pending_call.is_none()
                && account.idle(idle_millis, now)
                && now > account.expires_high.saturating_add(margin)
            {
                self.accounts.remove(&customer);
                pruned += 1;
            }
        }
        for (call, key) in retired_now {
            self.retire(call, key);
        }
        let doomed: Vec<RequestId> = self
            .holds
            .iter()
            .filter(|(_, h)| {
                if h.amount == 0 {
                    return now >= h.opened.saturating_add(drain);
                }
                h.parts.iter().any(|(t, _)| overdue.contains(&(h.customer, *t)))
            })
            .map(|(r, _)| *r)
            .collect();
        let reaped = doomed.len() as u32;
        for request in doomed {
            let hold = self.holds.remove(&request).unwrap();
            if let Some(account) = self.accounts.get_mut(&hold.customer) {
                account.close(&hold.parts, 0);
            }
        }
        (expired, reaped, idled, pruned, retired)
    }

    /// (customer, token, amount, last), in the order the book hands them out.
    fn take_returns(&mut self, max: u32) -> Vec<(u64, u64, u64, bool)> {
        let mut out = Vec::new();
        // The pots that owe, from the one after the last served, round to the start.
        let owing = |a: &MAccount| a.leases.iter().any(|l| l.pending());
        let keys: Vec<u64> =
            self.accounts.iter().filter(|(_, a)| owing(a)).map(|(k, _)| *k).collect();
        let after = |k: &&u64| self.returned_last.is_some_and(|last| **k > last);
        let order: Vec<u64> =
            keys.iter().filter(after).chain(keys.iter().filter(|k| !after(k))).copied().collect();
        for customer in order {
            if out.len() as u32 >= max {
                break;
            }
            self.returned_last = Some(customer);
            let account = self.accounts.get_mut(&customer).unwrap();
            let mut index = 0;
            while index < account.leases.len() && (out.len() as u32) < max {
                let lease = &mut account.leases[index];
                if !lease.pending() {
                    index += 1;
                    continue;
                }
                let last = lease.closable();
                out.push((
                    customer / 4,
                    lease.token,
                    u64::try_from(lease.returning).unwrap(),
                    last,
                ));
                lease.returned += lease.returning;
                lease.returning = 0;
                if last {
                    account.leases.remove(index);
                } else {
                    index += 1;
                }
            }
        }
        out
    }
}

/// What a ledger would see of each lease, from the records alone.
#[derive(Default)]
struct LedgerEye {
    /// (customer, token) -> (granted, charged + returned so far, closed)
    leases: BTreeMap<(u64, u64), (u128, u128, bool)>,
}

impl LedgerEye {
    fn granted(&mut self, lease: &Lease) {
        let key = (lease.customer.get(), lease.token);
        let old = self.leases.insert(key, (u128::from(lease.amount.units().get()), 0, false));
        // A token may come round again only after the account was forgotten, which needs the
        // old lease closed and every expiry the book ever saw to be in the past. The ledger
        // never reissues a token; the fuzzer does.
        assert!(old.is_none_or(|(_, _, closed)| closed), "a live token was accepted twice");
    }
    fn used(&mut self, customer: u64, token: u64, units: u128, last: bool) {
        let entry = self.leases.get_mut(&(customer, token)).expect("a record names a known lease");
        assert!(!entry.2, "a record names lease {token} after its final return");
        entry.1 += units;
        assert!(entry.1 <= entry.0, "lease {token} was charged and returned beyond its amount");
        if last {
            assert_eq!(entry.1, entry.0, "at the final return a lease is fully accounted for");
            entry.2 = true;
        }
    }
    fn settle(&mut self, record: &SettlementRecord) {
        let fields = record.fields();
        for part in fields.parts {
            if part.token != 0 {
                let units = u128::from(part.amount.units().get());
                self.used(fields.caller.customer.get(), part.token, units, false);
            }
        }
    }
    fn ret(&mut self, record: &LeaseReturn) {
        let f = record.fields();
        self.used(f.customer.get(), f.token, u128::from(f.amount.units().get()), f.last);
    }
}

struct Run {
    book: LeaseBook,
    model: Model,
    eye: LedgerEye,
    open: Vec<(Hold, HoldMeta)>,
    closed: Vec<HoldMeta>,
    now: u64,
    next_request: u128,
}

fn config(b: &mut Bytes<'_>) -> BookConfig {
    let floor = b.below(17);
    BookConfig {
        holds_max: 1 + b.below(24) as u32,
        customers_max: 1 + b.below(4) as u32,
        settled_recent_max: b.below(9) as u32,
        expiry_margin_millis: b.below(4),
        drain_millis_max: b.below(21),
        call_timeout_millis: b.below(30),
        sizing: Sizing {
            window_millis: 1 + b.below(8),
            horizon_windows: 1 + b.below(3) as u32,
            floor_units: floor,
            ceiling_units: floor + b.below(200),
            refill_divisor: 1 + b.below(3) as u32,
            idle_millis: 1 + b.below(30),
            ask_interval_millis: b.below(5),
        },
    }
}

fn expected_parts(parts: &[(u64, u128)]) -> [LeasePart; 2] {
    let mut out = [LeasePart::NONE; 2];
    for (slot, &(token, units)) in out.iter_mut().zip(parts) {
        *slot = LeasePart { token, amount: charge(u64::try_from(units).unwrap()) };
    }
    assert!(parts.len() <= 2, "a hold spans at most two leases");
    out
}

impl Run {
    fn grant(&mut self, b: &mut Bytes<'_>) {
        let customer = b.below(CUSTOMERS);
        let funding = POTS[usize::from(b.u8() % 3)];
        let key = pot_key(customer, funding);
        let high = self.model.accounts.get(&key).map_or(0, |a| a.token_high);
        let token = match b.u8() % 8 {
            0 => 0,
            1 => high,
            2 => token_in(b.below(6), funding),
            3 => token_in(b.u64() >> 2, funding),
            _ => token_in((high >> 2).saturating_add(1), funding),
        };
        let lifetime_millis = match b.u8() % 6 {
            0 => u32::MAX,
            1 => 0,
            _ => u32::try_from(b.below(40)).unwrap(),
        };
        // Mostly the call the book awaits; sometimes an earlier or a never-made one, so repeats
        // and unasked grants are explored.
        let call_id = match b.u8() % 8 {
            0 => b.below(self.model.next_call.saturating_add(2)),
            1 => b.u64(),
            _ => {
                let got = self.book.ask(pot_of(key), UnixMillis::new(self.now));
                assert_eq!(got, self.model.ask(key, self.now));
                got.unwrap_or(u64::MAX)
            }
        };
        let lease = Lease {
            customer: CustomerId::new(customer),
            funding,
            amount: charge(b.amount()),
            lifetime_millis,
            token,
            call_id,
        };
        let got = self.book.grant(lease, UnixMillis::new(self.now));
        let want = self.model.grant(lease, self.now);
        if std::env::var_os("ARTIFACT").is_some() {
            println!("grant {lease:?} now {} -> {got:?} / {want:?}", self.now);
        }
        match got {
            Granted::Accepted => {
                assert_eq!(want, MGrant::Accepted);
                self.eye.granted(&lease);
            }
            Granted::Empty => assert_eq!(want, MGrant::Empty),
            Granted::Refused { reason, give_back } => {
                assert_eq!(want, MGrant::Refused(reason, give_back.is_some()));
                if let Some(record) = give_back {
                    let f = record.fields();
                    assert_eq!((f.customer, f.token, f.amount, f.last), {
                        (lease.customer, lease.token, lease.amount, true)
                    });
                }
            }
        }
    }

    fn hold(&mut self, b: &mut Bytes<'_>) {
        let id = if b.u8() % 4 == 0 {
            u128::from(b.below(12))
        } else {
            self.next_request += 1;
            1_000 + self.next_request
        };
        let meta = HoldMeta {
            request: request(id),
            customer: b.below(CUSTOMERS),
            amount: b.amount(),
            card: b.u8(),
            promo: b.flag(),
            issue: 0,
        };
        let got = self.book.hold(HoldRequest {
            request: meta.request,
            caller: caller(meta.customer),
            amount: charge(meta.amount),
            rate: card(meta.card),
            funding: meta.funding(),
            now: UnixMillis::new(self.now),
        });
        let want = self.model.hold(&meta, self.now);
        match got {
            Admission::Held(hold) => {
                let MHoldAnswer::Held(issue) = want else { panic!("model refused: {want:?}") };
                assert_eq!(hold.terms().issue(), issue);
                let meta = HoldMeta { issue, ..meta };
                assert_eq!(hold.request(), meta.request);
                assert_eq!(hold.amount(), charge(meta.amount));
                self.open.push((hold, meta));
            }
            Admission::Insufficient { available } => {
                assert_eq!(want, MHoldAnswer::Insufficient(available.units().get()));
                assert!(
                    u128::from(meta.amount)
                        > self.book.available(pot_of(pot_key(meta.customer, meta.funding())))
                );
            }
            Admission::Refused(why) => assert_eq!(want, MHoldAnswer::Refused(why)),
        }
    }

    /// A hold to close: a real open one, or a forgery (a copy of an open one, of a closed one,
    /// or one that never existed).
    fn pick(&mut self, b: &mut Bytes<'_>) -> Option<(Hold, HoldMeta)> {
        match b.u8() % 8 {
            0 if !self.open.is_empty() => {
                let (_, meta) = self.open[b.below(self.open.len() as u64) as usize];
                Some((meta.forge(), meta))
            }
            1 if !self.closed.is_empty() => {
                let meta = self.closed[b.below(self.closed.len() as u64) as usize];
                Some((meta.forge(), meta))
            }
            2 => {
                let meta = HoldMeta {
                    request: request(u128::from(b.below(12))),
                    customer: b.below(CUSTOMERS),
                    amount: b.amount(),
                    card: b.u8(),
                    promo: b.flag(),
                    issue: 0,
                };
                Some((meta.forge(), meta))
            }
            _ if !self.open.is_empty() => {
                let index = b.below(self.open.len() as u64) as usize;
                Some(self.open.swap_remove(index))
            }
            _ => None,
        }
    }

    fn settle(&mut self, b: &mut Bytes<'_>) {
        let Some((hold, meta)) = self.pick(b) else { return };
        let settlement = hold.settle(facts(slot(), provider(b.u8())), served(b));
        let computed = settlement.compute();
        let got = self.book.settle(settlement, UnixMillis::new(self.now));
        let (path, parts, stored) = self.model.settle(&meta, computed, self.now);
        assert_eq!(got.path, path);
        if path == SettlePath::Repeat {
            assert!(got.record.is_none(), "a repeat writes nothing");
            assert_eq!(got.settled, Settled { fresh: false, ..stored.unwrap() });
            return;
        }
        assert_eq!(got.settled, computed);
        got.settled.debug_check(charge(meta.amount));
        let record = got.record.expect("a settlement always yields a record");
        assert_eq!(record.fields().parts, expected_parts(&parts));
        assert_eq!(record.settled(), computed);
        assert_eq!(record.request(), meta.request);
        self.eye.settle(&record);
        self.closed.push(meta);
    }

    fn release(&mut self, b: &mut Bytes<'_>) {
        let Some((hold, meta)) = self.pick(b) else { return };
        let got = self.book.release(hold);
        assert_eq!(got, self.model.release(&meta));
        if got == Released::Freed {
            self.closed.push(meta);
        }
    }

    fn take_returns(&mut self, max: u32) {
        let mut out = Vec::new();
        let taken = self.book.take_returns(max, &mut out);
        assert_eq!(taken as usize, out.len());
        assert!(taken <= max);
        let want = self.model.take_returns(max);
        let got: Vec<_> = out
            .iter()
            .map(|r| r.fields())
            .map(|f| (f.customer.get(), f.token, f.amount.units().get(), f.last))
            .collect();
        assert_eq!(got, want);
        out.iter().for_each(|record| self.eye.ret(record));
    }

    fn compare(&self) {
        self.book.debug_check();
        assert_eq!(self.book.holds_open() as usize, self.model.holds.len());
        assert_eq!(self.book.customers() as usize, self.model.customers());
        assert_eq!(self.book.accounts() as usize, self.model.accounts.len());
        let mut pending = false;
        for customer in all_keys() {
            let got = self.book.leases(pot_of(customer));
            let empty = Vec::new();
            let want = self.model.accounts.get(&customer).map_or(&empty, |a| &a.leases);
            assert_eq!(got.len(), want.len(), "pot {customer}");
            for (g, w) in got.iter().zip(want) {
                assert_eq!(g.lease.token, w.token);
                assert_eq!(g.lease.amount.units().get(), w.amount);
                assert_eq!(g.phase == Phase::Active, w.active);
                let numbers = [g.available, g.held, g.charged, g.returning, g.returned];
                let wanted = [w.available, w.held, w.charged, w.returning, w.returned];
                assert_eq!(
                    numbers.map(u128::from),
                    wanted,
                    "customer {customer} lease {}",
                    w.token
                );
                assert_eq!(wanted.iter().sum::<u128>(), u128::from(w.amount), "conservation");
                pending |= w.pending();
            }
        }
        assert_eq!(self.book.returns_pending(), pending);
        let c = self.book.counters();
        assert_eq!(
            c.holds_issued,
            c.holds_settled + c.holds_released + c.holds_reaped + u64::from(self.book.holds_open())
        );
    }

    /// The end of every run: close everything and check that every lease is accounted for to
    /// the unit and gone from the book.
    fn wind_down(&mut self) {
        for (hold, meta) in std::mem::take(&mut self.open) {
            let got = self.book.release(hold);
            assert_eq!(got, self.model.release(&meta));
        }
        for customer in all_keys() {
            let got = self.book.give_back(pot_of(customer));
            assert_eq!(got.units().get(), self.model.give_back(customer));
        }
        self.compare();
        // Holds reaped earlier whose values were never closed are gone from the book already.
        let mut rounds = 0;
        while self.book.returns_pending() {
            self.take_returns(3);
            rounds += 1;
            assert!(rounds < 1_000, "returns never run dry");
        }
        self.compare();
        assert_eq!(self.book.holds_open(), 0);
        for customer in all_keys() {
            assert!(self.book.leases(pot_of(customer)).is_empty(), "a lease lingers");
        }
        for (key, (granted, used, closed)) in &self.eye.leases {
            assert!(closed, "lease {key:?} never got its final return");
            assert_eq!(granted, used);
        }
    }
}

pub fn run(data: &[u8]) {
    let mut b = Bytes::new(data);
    let config = config(&mut b);
    let mut run = Run {
        book: LeaseBook::new(config, RouterInstance::new(1), 1),
        model: Model {
            config,
            accounts: BTreeMap::new(),
            holds: BTreeMap::new(),
            recent: VecDeque::new(),
            next_call: 1,
            retired: BTreeMap::new(),
            issued: 0,
            now: 0,
            returned_last: None,
        },
        eye: LedgerEye::default(),
        open: Vec::new(),
        closed: Vec::new(),
        now: 0,
        next_request: 0,
    };
    let mut steps = 0;
    while !b.done() && steps < 400 {
        steps += 1;
        match b.u8() % 16 {
            0..=2 => run.grant(&mut b),
            3..=6 => run.hold(&mut b),
            7..=8 => run.settle(&mut b),
            9 => run.release(&mut b),
            10 => {
                let customer = pot_key(b.below(CUSTOMERS), POTS[usize::from(b.u8() % 3)]);
                let want = run.book.want_more(pot_of(customer), UnixMillis::new(run.now));
                run.model.tick(run.now);
                if let Some(want) = want {
                    assert!(want.amount.units().get() > 0, "asking for nothing is not asking");
                    assert!(run.model.accounts.contains_key(&customer));
                    run.model.asked(customer, want.call_id);
                }
            }
            11 => {
                let customer = pot_key(b.below(CUSTOMERS), POTS[usize::from(b.u8() % 3)]);
                let got = run.book.give_back(pot_of(customer));
                assert_eq!(got.units().get(), run.model.give_back(customer));
                assert_eq!(run.book.available(pot_of(customer)), 0);
            }
            12 => {
                let got = run.book.expire(UnixMillis::new(run.now));
                let want = run.model.expire(run.now);
                let got = (
                    got.leases_expired,
                    got.holds_reaped,
                    got.customers_idled,
                    got.accounts_pruned,
                    got.calls_retired,
                );
                assert_eq!(got, want);
            }
            13 => run.now = run.now.saturating_add(b.below(12)),
            // The clock jumps: backwards, or to the end of time.
            14 => run.now = if b.flag() { b.below(30) } else { b.u64() },
            _ => run.take_returns(b.below(4) as u32),
        }
        run.compare();
    }
    run.wind_down();
}
