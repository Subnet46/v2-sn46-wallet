//! How big a lease should be: what a router asks for, and what the ledger grants.
//!
//! The cost of leasing is stranded money (experiment L: a wallet of 3,000 holds cut into fixed
//! slices of 500 left 27% of itself idle on two routers while the third refused requests). Two
//! rules keep it small, and both are plain functions here so they can be tested with numbers:
//!
//! - the ROUTER asks for what its own recent traffic needs ([`want`]): a multiple of the holds it
//!   took in the last window, between a floor and a ceiling, only when it has fallen below half of
//!   that, and nothing at all once the customer goes quiet (the book then returns the lease);
//! - the LEDGER never hands one router more than a share of what is free ([`grant_amount`]): `free
//!   / (2 x routers)`, but never less than a small floor, so the last crumbs of a wallet go out
//!   whole to whoever asks instead of being cut ever finer.

/// The router's side of the rule. All amounts in units (10^-10 USD), times in milliseconds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Sizing {
    /// Demand is measured over windows of this length.
    pub window_millis: u64,
    /// The target is this many windows of demand.
    pub horizon_windows: u32,
    /// Never ask for a target below this (unless a single refused hold was larger).
    pub floor_units: u64,
    /// Never hold a target above this (unless a single refused hold was larger).
    pub ceiling_units: u64,
    /// Ask again when what is available falls below `target / refill_divisor`.
    pub refill_divisor: u32,
    /// A customer with no hold for this long is idle: its unused lease money goes back.
    pub idle_millis: u64,
    /// After the ledger granted less than was asked (the balance is running out), wait this
    /// long before asking again, so an empty wallet under load costs a few lease calls a second
    /// and not one per refused request.
    pub ask_interval_millis: u64,
}

impl Sizing {
    /// The numbers recommended in `corner-cases-wallet.md`: 2 s windows, 4 s of demand as the
    /// target, refill below half, $0.01 floor, $50 ceiling, idle after 5 s, 250 ms between asks
    /// once a grant came back short.
    pub const RECOMMENDED: Self = Self {
        window_millis: 2_000,
        horizon_windows: 2,
        floor_units: 100_000_000,
        ceiling_units: 500_000_000_000,
        refill_divisor: 2,
        idle_millis: 5_000,
        ask_interval_millis: 250,
    };

    pub fn debug_check(&self) {
        debug_assert!(self.window_millis > 0, "a window has a length");
        debug_assert!(self.horizon_windows > 0, "the target covers at least one window");
        debug_assert!(self.refill_divisor > 0, "the refill threshold is a fraction of the target");
        debug_assert!(self.floor_units <= self.ceiling_units, "the floor is below the ceiling");
    }
}

/// The most a running window is scaled up by.
const EXTRAPOLATE_MAX: u64 = 8;

/// What one customer has recently asked of this router: two windows of hold amounts, admitted or
/// refused, and the largest hold that was refused for lack of lease money.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Demand {
    window_start_millis: u64,
    current_units: u64,
    previous_units: u64,
    unmet_units: u64,
    last_hold_millis: u64,
    seen: bool,
}

impl Demand {
    /// The two windows as they stand at `now`: (previous, current). A clock that went backwards
    /// leaves them as they are.
    fn rolled(&self, sizing: &Sizing, now: u64) -> (u64, u64, u64) {
        let elapsed = now.saturating_sub(self.window_start_millis);
        let window = sizing.window_millis.max(1);
        if elapsed >= window.saturating_mul(2) {
            return (0, 0, now);
        }
        if elapsed >= window {
            let start = self.window_start_millis.saturating_add(window);
            return (self.current_units, 0, start);
        }
        (self.previous_units, self.current_units, self.window_start_millis)
    }

    fn roll(&mut self, sizing: &Sizing, now: u64) {
        let (previous, current, start) = self.rolled(sizing, now);
        debug_assert!(start >= self.window_start_millis, "windows only move forward");
        self.previous_units = previous;
        self.current_units = current;
        self.window_start_millis = start;
    }

    /// A hold of `units` was admitted.
    pub fn admitted(&mut self, sizing: &Sizing, units: u64, now: u64) {
        self.roll(sizing, now);
        self.current_units = self.current_units.saturating_add(units);
        self.last_hold_millis = self.last_hold_millis.max(now);
        self.seen = true;
        // The need that was refused has now been met, or a smaller request got through: either
        // way the next refusal states the need afresh.
        self.unmet_units = 0;
    }

    /// A hold of `units` was refused for lack of lease money. It counts as demand all the same:
    /// what was asked for is what the next lease must cover, or a router starting cold would
    /// size its leases by the little it managed to admit.
    pub fn refused(&mut self, sizing: &Sizing, units: u64, now: u64) {
        self.roll(sizing, now);
        self.current_units = self.current_units.saturating_add(units);
        self.unmet_units = self.unmet_units.max(units);
        self.last_hold_millis = self.last_hold_millis.max(now);
        self.seen = true;
    }

    /// Hold amounts per window: the last full window, or the running one scaled up to a full
    /// window if that is more. The scaling is what lets a router that starts cold under load
    /// reach the right lease size in three asks, not ten; it is capped at 8x (a window is
    /// never taken to be less than an eighth gone), so one stray request cannot ask for much.
    pub fn per_window(&self, sizing: &Sizing, now: u64) -> u64 {
        let (previous, current, start) = self.rolled(sizing, now);
        let window = sizing.window_millis.max(1);
        let floor = window.div_ceil(EXTRAPOLATE_MAX);
        let elapsed = now.saturating_sub(start).clamp(floor, window);
        // Rounds down. 128 bits: units x milliseconds does not fit in 64.
        let scaled = u128::from(current)
            .saturating_mul(u128::from(window))
            .checked_div(u128::from(elapsed))
            .unwrap_or(u128::from(current));
        let scaled = u64::try_from(scaled).unwrap_or(u64::MAX);
        debug_assert!(scaled >= current, "a running window is never scaled down");
        previous.max(scaled)
    }

    pub const fn unmet(&self) -> u64 {
        self.unmet_units
    }

    /// No hold, admitted or refused, for `idle_millis`. A customer never seen is idle.
    pub fn idle(&self, sizing: &Sizing, now: u64) -> bool {
        if !self.seen {
            return true;
        }
        now.saturating_sub(self.last_hold_millis) >= sizing.idle_millis
    }
}

/// What this router should have on hand for the customer: `horizon` windows of demand, at least
/// the floor and the largest refused hold, at most the ceiling (a single hold above the ceiling
/// still gets a lease of its own size: refusing it for ever would be worse).
pub fn target(sizing: &Sizing, demand: &Demand, now: u64) -> u64 {
    sizing.debug_check();
    let need = demand.per_window(sizing, now).saturating_mul(u64::from(sizing.horizon_windows));
    let bounded = need.clamp(sizing.floor_units, sizing.ceiling_units.max(sizing.floor_units));
    let target = bounded.max(demand.unmet());
    debug_assert!(target >= sizing.floor_units);
    debug_assert!(target >= demand.unmet());
    target
}

/// How much more to ask the ledger for, or `None` when there is enough or the customer is idle.
/// `available` is what the router can still admit against, summed over its active leases.
pub fn want(sizing: &Sizing, demand: &Demand, available: u128, now: u64) -> Option<u64> {
    if demand.idle(sizing, now) {
        return None;
    }
    let target = target(sizing, demand, now);
    let low = target.checked_div(u64::from(sizing.refill_divisor.max(1))).unwrap_or(target);
    let enough_for_traffic = available >= u128::from(low);
    let enough_for_refused = demand.unmet() == 0 || available >= u128::from(demand.unmet());
    if enough_for_traffic && enough_for_refused {
        return None;
    }
    let have = u64::try_from(available).unwrap_or(u64::MAX);
    let more = target.saturating_sub(have);
    debug_assert!(more > 0 || have >= target, "asking means something is missing");
    if more == 0 { None } else { Some(more) }
}

/// The ledger's side of the rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GrantRule {
    /// One router gets at most `free / (share_divisor x routers)` per lease.
    pub share_divisor: u32,
    /// A free balance at or below this is not divided: whoever asks gets what they ask for.
    pub whole_below_units: u64,
}

impl GrantRule {
    /// The numbers recommended in `corner-cases-wallet.md`: half an even share per lease, and
    /// balances of $0.05 or less go out undivided.
    pub const RECOMMENDED: Self = Self { share_divisor: 2, whole_below_units: 500_000_000 };
}

/// One request for a lease, as the ledger sees it. Named fields: three numbers of one type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GrantAsk {
    pub want_units: u64,
    /// The customer's balance not leased to anyone.
    pub free_units: u64,
    /// Routers alive right now (by heartbeat). Zero is treated as one.
    pub routers: u32,
}

/// How much the ledger grants. Never more than asked, never more than is free.
pub fn grant_amount(rule: &GrantRule, ask: GrantAsk) -> u64 {
    let cap = ask.want_units.min(ask.free_units);
    if ask.free_units <= rule.whole_below_units {
        return cap;
    }
    let divisor =
        u64::from(rule.share_divisor.max(1)).saturating_mul(u64::from(ask.routers.max(1)));
    // Rounds down: the remainder stays free, it is not lost.
    let share = ask.free_units.checked_div(divisor).unwrap_or(ask.free_units);
    let granted = cap.min(share.max(rule.whole_below_units));
    debug_assert!(granted <= ask.want_units, "never more than asked");
    debug_assert!(granted <= ask.free_units, "never more than is free");
    granted
}

#[cfg(test)]
mod tests {
    use super::*;

    const S: Sizing = Sizing {
        window_millis: 1_000,
        horizon_windows: 2,
        floor_units: 100,
        ceiling_units: 10_000,
        refill_divisor: 2,
        idle_millis: 5_000,
        ask_interval_millis: 0,
    };

    #[test]
    fn a_customer_never_seen_wants_nothing() {
        assert_eq!(want(&S, &Demand::default(), 0, 1_000), None);
    }

    #[test]
    fn a_refused_hold_asks_for_at_least_itself() {
        let mut d = Demand::default();
        d.refused(&S, 50_000, 10);
        // above the ceiling, but one request needs it
        assert_eq!(want(&S, &d, 0, 10), Some(50_000));
        assert_eq!(want(&S, &d, 49_999, 10), Some(1));
        assert_eq!(want(&S, &d, 50_000, 10), None);
        // and what was refused counts as demand: 50,000 in the first 10 ms of a window, scaled
        // up by the most allowed
        assert_eq!(d.per_window(&S, 10), 400_000);
        assert_eq!(d.per_window(&S, 999), 50_050);
        assert_eq!(d.per_window(&S, 1_000), 50_000);
    }

    #[test]
    fn steady_traffic_refills_below_half_of_two_windows() {
        let mut d = Demand::default();
        for i in 0..10 {
            d.admitted(&S, 100, i * 100);
        }
        assert_eq!(d.per_window(&S, 1_000), 1_000);
        assert_eq!(target(&S, &d, 1_000), 2_000);
        assert_eq!(want(&S, &d, 1_000, 1_000), None);
        assert_eq!(want(&S, &d, 999, 1_000), Some(1_001));
        // half way through the first window the rate is already known
        let mut cold = Demand::default();
        for i in 0..5 {
            cold.admitted(&S, 100, i * 100);
        }
        assert_eq!(cold.per_window(&S, 500), 1_000);
    }

    #[test]
    fn the_window_forgets_and_an_idle_customer_wants_nothing() {
        let mut d = Demand::default();
        d.admitted(&S, 5_000, 0);
        assert_eq!(d.per_window(&S, 0), 40_000);
        assert_eq!(d.per_window(&S, 1_500), 5_000);
        assert_eq!(d.per_window(&S, 2_000), 0);
        assert_eq!(want(&S, &d, 0, 4_999), Some(100));
        assert_eq!(want(&S, &d, 0, 5_000), None);
    }

    #[test]
    fn a_clock_going_backwards_changes_nothing() {
        let mut d = Demand::default();
        d.admitted(&S, 700, 10_000);
        d.admitted(&S, 300, 3);
        assert_eq!(d.per_window(&S, 10_999), 1_001);
        assert_eq!(d.per_window(&S, 11_000), 1_000);
        assert!(!d.idle(&S, 0));
    }

    #[test]
    fn huge_demand_saturates() {
        let mut d = Demand::default();
        d.admitted(&S, u64::MAX, 0);
        d.admitted(&S, u64::MAX, 0);
        assert_eq!(target(&S, &d, 0), 10_000);
        d.refused(&S, u64::MAX, 0);
        assert_eq!(want(&S, &d, u128::from(u64::MAX) + 5, 0), None);
        assert_eq!(d.per_window(&S, 0), u64::MAX);
        assert_eq!(want(&S, &d, 0, 0), Some(u64::MAX));
    }

    #[test]
    fn the_ledger_grants_a_share_and_small_balances_whole() {
        let rule = GrantRule { share_divisor: 2, whole_below_units: 100 };
        let ask = |want_units, free_units| GrantAsk { want_units, free_units, routers: 3 };
        assert_eq!(grant_amount(&rule, ask(10_000, 6_000)), 1_000);
        assert_eq!(grant_amount(&rule, ask(500, 6_000)), 500);
        // a share would be 20: the floor of 100 applies
        assert_eq!(grant_amount(&rule, ask(10_000, 120)), 100);
        // at or below the floor nothing is divided
        assert_eq!(grant_amount(&rule, ask(10_000, 100)), 100);
        assert_eq!(grant_amount(&rule, ask(10_000, 1)), 1);
        assert_eq!(grant_amount(&rule, ask(10_000, 0)), 0);
        assert_eq!(grant_amount(&rule, ask(0, 6_000)), 0);
        let zero_routers = GrantAsk { want_units: u64::MAX, free_units: u64::MAX, routers: 0 };
        assert_eq!(grant_amount(&rule, zero_routers), u64::MAX / 2);
    }
}
