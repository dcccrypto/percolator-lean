//! Op 13 on a position under the floor: free money, its lock and its own unpaid gain are less than three fifths of its
//! margin. Anybody may close it at a young price, and nobody pays for that (our change to upstream, #457).
//!
//! On upstream's program Op 13 refuses every live position. So `floor_counts_free_money`,
//! `floor_counts_her_own_unpaid_gain` and `floor_dead_side_as_before` pass there too, and the other seven fail.
//! In all stories: ten contracts at $100, 5% maintenance margin. So at the price p the margin is p / 2 dollars, the
//! floor is 3p / 10, and Ann, long with $100, reaches it between $92.79 and $92.78.
use super::*;
use crate::world::*;

const LIVE: &str = "Custom(118)";
const STALE_POSITION: &str = "Custom(122)";
const ABOVE: u64 = 92_790_000;
const UNDER: u64 = 92_780_000;

/// Ann and Cat are ten long each, Bob is twenty short. Ann has $100.
fn two_longs() -> (World, Address, Owner, Owner, Owner) {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, cat) = (w.owner(100 * U), w.owner(10_000 * U), w.owner(10_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.trade(btc, &cat, &bob, 10 * U).unwrap();
    (w, btc, ann, bob, cat)
}

fn clear(w: &mut World, mkt: Address, o: &Owner) -> Sent {
    w.send(w.clear_ix(mkt, o.pfl), &[])
}

/// Refused with this code, and nothing has changed.
fn refused(w: &mut World, mkt: Address, o: &Owner, code: &str, why: &str) {
    let before = (w.data(mkt), w.data(o.pfl));
    let error = clear(w, mkt, o).expect_err(why);
    assert!(error.contains(code), "{why}: {error}");
    assert!(before == (w.data(mkt), w.data(o.pfl)), "{why}: something changed");
}

/// A cent above the floor the position stays, a cent below anybody closes it. Ann gets her lock back, the buffer and the
/// pool pay nothing, both sides have ten contracts less, and the market goes on.
#[test]
fn floor_is_three_fifths() {
    let (mut w, btc, ann, bob, cat) = two_longs();
    w.donate(DEPOSIT_BUFFER, btc, 200 * U);
    w.prices(&[(btc, ABOVE)]);
    refused(&mut w, btc, &ann, LIVE, "a cent above the floor");
    w.prices(&[(btc, UNDER)]);
    let pots = ["buffer", "realizedPool", "insurance", "insFronted", "totalPosPnl", "kLong", "kShort", "markPrice"];
    let before = pots.map(|p| w.of_market(btc, p));
    let (units, _) = clear(&mut w, btc, &ann).unwrap();
    println!("       [core] a position under the floor is closed: {units} CU");
    assert_eq!(pots.map(|p| w.of_market(btc, p)), before, "nobody pays");
    assert_eq!((w.of_portfolio(ann.pfl, "capital"), w.of_portfolio(ann.pfl, "totalLockedMm")), (27_800_000, 0));
    assert!(w.markets_of(ann.pfl).is_empty());
    assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "activeLegs")), (ACTIVE, 2));
    assert_eq!((w.of_market(btc, "oiLong"), w.of_market(btc, "oiShort")), (10 * U, 10 * U));
    assert_eq!((w.of_market(btc, "rawBasisLong"), w.of_market(btc, "rawBasisShort")), (10 * U, 20 * U));
    w.check();
    // the two that stay go on with ten contracts against each other
    let sum = w.money(&bob) + w.money(&cat);
    w.prices(&[(btc, 95 * U)]);
    assert!(sum - (w.money(&bob) + w.money(&cat)) < 100, "what one wins the other loses");
    w.withdraw(&ann, 27_800_000).unwrap();
    w.check();
}

/// At an old price nobody is closed. At the first new one she is.
#[test]
fn floor_needs_a_young_price() {
    let (mut w, btc, ann, _, _) = two_longs();
    w.prices(&[(btc, UNDER)]);
    w.wait(MAX_STALENESS);
    let last = w.svm.clone();
    clear(&mut w, btc, &ann).expect("the last slot of the price");
    w.svm = last;
    w.wait(1);
    refused(&mut w, btc, &ann, LIVE, "one slot later");
    w.price(btc, UNDER);
    clear(&mut w, btc, &ann).unwrap();
}

/// Money that she pays in counts at once, also before a refresh puts it into the lock.
#[test]
fn floor_counts_free_money() {
    let (mut w, btc, ann, _, _) = two_longs();
    w.prices(&[(btc, UNDER)]);
    let tok = create_tok_acc(&mut w.svm, &w.mint, &ann.kp.pubkey(), 100_000);
    w.send(w.pay_ix(DEPOSIT, ann.pfl, ann.kp.pubkey(), tok, 100_000), &[&ann.kp]).unwrap();
    assert_eq!(w.of_portfolio(ann.pfl, "capital"), 100_000);
    refused(&mut w, btc, &ann, LIVE, "ten cents are enough");
}

/// Her own gain counts, although the market cannot pay it yet.
#[test]
fn floor_counts_her_own_unpaid_gain() {
    let (mut w, btc, ann, bob, cat) = two_longs();
    w.prices(&[(btc, UNDER)]);
    assert_eq!(w.money(&ann), 27_800_000);
    w.prices_without_keeper(&[(btc, 92_900_000)]);
    w.refresh(ann.pfl); // Bob has not paid in yet
    assert_eq!((w.money(&ann), w.of_position(&ann, btc, "posPnl")), (27_800_000, 1_200_000));
    refused(&mut w, btc, &ann, LIVE, "29.00 against a floor of 27.87");
    w.keeper();
    assert_eq!(w.money(&ann), 29 * U);
    let _ = (bob, cat);
}

/// A gain that is not enough stays hers after the closing: flat, and paid when the losers have paid.
#[test]
fn floor_leaves_the_unpaid_gain() {
    let (mut w, btc, ann, bob, _) = two_longs();
    w.prices(&[(btc, 92 * U)]);
    w.prices_without_keeper(&[(btc, 92_200_000)]);
    w.refresh(ann.pfl);
    clear(&mut w, btc, &ann).unwrap();
    let left = ["side", "rawBasis", "lockedMm", "cachedMm", "cachedIm", "posPnl"].map(|n| w.of_position(&ann, btc, n));
    assert_eq!(left, [0, 0, 0, 0, 0, 2 * U]);
    assert_eq!(w.of_portfolio(ann.pfl, "capital"), 20 * U);
    w.refresh(bob.pfl);
    w.refresh(ann.pfl);
    assert_eq!(w.money(&ann), 22 * U);
    assert!(w.markets_of(ann.pfl).is_empty());
    w.check();
}

/// The margin is the one of now, not the recorded one. Dan's short is closed first, that cuts the long side to one half,
/// so Ann needs only half the margin and is not under the floor any more, whatever her record says.
#[test]
fn floor_uses_the_margin_of_now() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, dan, fay) = (w.owner(100 * U), w.owner(10_000 * U), w.owner(94 * U), w.owner(10_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.prices_without_keeper(&[(btc, 84 * U)]);
    w.trade(btc, &fay, &dan, 10 * U).unwrap();
    w.prices_without_keeper(&[(btc, 92_500_000)]);
    w.refresh(ann.pfl);
    w.refresh(dan.pfl);
    assert_eq!((w.money(&ann), w.money(&dan)), (25 * U, 9 * U));
    clear(&mut w, btc, &dan).unwrap();
    assert_eq!((w.of_market(btc, "oiLong"), w.of_market(btc, "rawBasisLong")), (10 * U, 20 * U));
    assert!(w.money(&ann) < w.of_position(&ann, btc, "cachedMm") * 3 / 5, "her record is from before the cut");
    refused(&mut w, btc, &ann, LIVE, "$25 against a floor of $13.88");
}

/// The rest of her side must keep at least one contract for a thousand units on both sides. Op 12 would end the market in
/// that case; Op 13 refuses, and the market goes on.
#[test]
fn floor_never_cuts_too_far() {
    for (rest, closes) in [(5_000, false), (20_000, true)] {
        let mut w = World::new();
        let btc = w.market();
        let (ann, bob, cat) = (w.owner(100 * U), w.owner(10_000 * U), w.owner(100 * U));
        w.trade(btc, &ann, &bob, 10 * U).unwrap();
        w.trade(btc, &cat, &bob, rest).unwrap();
        w.prices(&[(btc, UNDER)]);
        if closes {
            clear(&mut w, btc, &ann).unwrap();
        } else {
            refused(&mut w, btc, &ann, LIVE, "0.005 contracts for 10.005 units");
        }
        assert_eq!(w.of_market(btc, "status"), ACTIVE);
        w.check();
    }
}

/// In a market that winds down nothing is new: every position goes, also a healthy one, and the other side keeps its
/// contracts.
#[test]
fn floor_dead_side_as_before() {
    let (mut w, btc, ann, bob, cat) = two_longs();
    w.wait(MAX_STALENESS + 1);
    w.send(w.market_ix(START_WIND_DOWN, btc), &[]).unwrap();
    clear(&mut w, btc, &ann).unwrap();
    assert_eq!((w.of_market(btc, "oiLong"), w.of_market(btc, "oiShort")), (10 * U, 20 * U));
    clear(&mut w, btc, &cat).unwrap();
    clear(&mut w, btc, &bob).unwrap();
    assert_eq!((w.money(&ann), w.money(&bob), w.money(&cat)), (100 * U, 10_000 * U, 10_000 * U));
    w.send(w.market_ix(RESOLVE, btc), &[]).unwrap();
    w.check();
}

/// What the price did must be booked first.
#[test]
fn floor_needs_a_settled_position() {
    let (mut w, btc, ann, _, _) = two_longs();
    w.prices(&[(btc, UNDER)]);
    w.wait(2);
    w.price(btc, UNDER - 10_000);
    refused(&mut w, btc, &ann, STALE_POSITION, "a price that is not booked");
    w.send_all(&[w.whole_portfolio_ix(vec![10], ann.pfl), w.clear_ix(btc, ann.pfl)], &[]).unwrap();
    assert!(w.markets_of(ann.pfl).is_empty());
}

/// The one exception to "nobody takes what is covered" (Headline 1a). Ann's gain in ETH would cover her BTC, but it is not
/// booked yet. A stranger closes her BTC. It costs her nothing but the position. After a refresh it is refused.
#[test]
fn floor_does_not_see_a_gain_elsewhere_before_a_refresh() {
    for refresh_first in [false, true] {
        let mut w = World::new();
        let (btc, eth) = (w.market(), w.market());
        let (ann, bob, cat) = (w.owner(200 * U), w.owner(10_000 * U), w.owner(10_000 * U));
        w.trade(btc, &ann, &bob, 10 * U).unwrap();
        w.trade(btc, &cat, &bob, 10 * U).unwrap();
        w.trade(eth, &bob, &ann, 10 * U).unwrap();
        // $125 are lost: all her free money and half of the lock in BTC. The $50 locked for ETH stay there
        w.prices(&[(btc, 87_500_000)]);
        assert_eq!((w.of_position(&ann, btc, "lockedMm"), w.of_position(&ann, eth, "lockedMm")), (25 * U, 50 * U));
        let settled = w.of_position(&ann, btc, "entryK");
        while w.of_market(eth, "markPrice") > 93 * U {
            w.wait(2);
            let old = w.of_market(eth, "markPrice");
            w.price(eth, old - old * MAX_MOVE_BPS / 10_000);
        }
        w.refresh(bob.pfl);
        assert_eq!(w.of_market(btc, "kLong"), settled);
        if refresh_first {
            w.refresh(ann.pfl);
            refused(&mut w, btc, &ann, LIVE, "her gain is booked");
        } else {
            clear(&mut w, btc, &ann).unwrap();
        }
        w.refresh(ann.pfl);
        w.refresh(ann.pfl);
        let gain = 10 * (PRICE - w.of_market(eth, "markPrice"));
        assert_eq!(w.money(&ann), 75 * U + gain, "refresh first: {refresh_first}");
        w.check();
    }
}
