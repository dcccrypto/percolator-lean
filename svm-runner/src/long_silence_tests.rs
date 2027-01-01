//! A market whose price stays away for 24,901 slots, with margins of 20% and 10% and steps of 0.9%. What can be done
//! on the way, and what two traders have afterwards, for several values of `maxStaleness`.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

const SILENCE: u64 = 24_901;
const STEP: u64 = 90;

/// Ann is long and Bob is short 10 contracts at $100, with $1,000 each. The last price is from this slot.
fn open(limit: u64) -> (World, Address, Owner, Owner) {
    let mut w = World::new();
    let terms = Terms { im_bps: 2_000, mm_bps: 1_000, max_move_bps: STEP, max_staleness: limit, ..w.terms() };
    let m = w.market_with(&terms);
    w.donate(DEPOSIT_BANKRUPTCY_BUFFER, m, 50 * U);
    let (ann, bob) = (w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(m, &ann, &bob, 10 * U).unwrap();
    w.wait(2);
    w.price(m, 100 * U);
    (w, m, ann, bob)
}

/// The price walks to `to`, one full step every two slots, and somebody settles after every step.
fn walk(w: &mut World, m: Address, ann: &Owner, to: u64) {
    loop {
        let old = w.of_market(m, "markPrice");
        let most = old * STEP / 10_000;
        let new = to.clamp(old - most, old + most);
        w.wait(2);
        if w.price_if(m, new).is_err() {
            return;
        }
        let _ = w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]);
        w.keeper_if();
        w.keeper_if();
        if new == to {
            return;
        }
    }
}

/// Anybody can end the market once the silence is longer than its limit, and then the next price is refused.
#[test]
fn the_end_of_a_market_by_its_limit() {
    for limit in [32, 600, 1_500, 4_500, 9_000, SILENCE - 1, SILENCE, 30_000] {
        let (mut w, m, _ann, _bob) = open(limit);
        w.wait(SILENCE);
        let ended = w.send(w.market_ix(START_WIND_DOWN, m), &[]).is_ok();
        w.wait(2);
        let priced = w.price_if(m, 100 * U + 500_000).is_ok();
        println!("       [silence] limit {limit:>6}: ended by anybody {ended}, next price taken {priced}");
        assert_eq!((ended, priced), (limit < SILENCE, limit >= SILENCE), "limit {limit}");
    }
}

/// Bob's money at the end, for a price that returns at $92.84 and at $35.30. Somebody ends the market as soon as that
/// works (`limit` 600), or Ann takes out what she can on the way, or nobody does anything before the price is back.
#[test]
fn what_the_short_side_has_at_the_end() {
    for (to, won) in [(92_840_000, 71_600_000u64), (35_300_000, 647 * U)] {
        // a short limit: no money leaves at the old price, and the market ends at it
        let (mut w, m, ann, bob) = open(600);
        w.wait(600);
        assert!(w.send(w.market_ix(START_WIND_DOWN, m), &[]).is_err(), "the price still counts");
        w.wait(1);
        assert!(w.withdraw(&ann, 1).is_err(), "the price is too old to take money out");
        w.send(w.market_ix(START_WIND_DOWN, m), &[]).unwrap();
        walk(&mut w, m, &ann, to);
        w.refresh(ann.pfl);
        w.refresh(bob.pfl);
        let short = w.money(&bob);
        assert_eq!((w.money(&ann), short), (1_000 * U, 1_000 * U), "both are as before");

        // a long limit: the market lives, and the old price counts for taking money out
        let (mut w, m, ann, bob) = open(30_000);
        w.wait(SILENCE);
        w.withdraw(&ann, 799 * U).unwrap();
        walk(&mut w, m, &ann, to);
        w.refresh(bob.pfl);
        let long = w.money(&bob);

        // the same, and nobody takes money out before the price is back
        let (mut w, m, ann, bob) = open(30_000);
        w.wait(SILENCE);
        walk(&mut w, m, &ann, to);
        w.refresh(ann.pfl);
        w.refresh(bob.pfl);
        let both = w.money(&bob);
        w.check();
        println!("       [silence] price back at {to}: short side won {won}; has: ended {short}, withdrawn {long}, held {both}");
        assert!(both.abs_diff(1_000 * U + won) < U / 100, "{both}");
        if won > 250 * U {
            assert!(long < 1_260 * U, "{long}");
        }
    }
}
