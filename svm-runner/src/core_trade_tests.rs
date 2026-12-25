//! Core on the real virtual machine, with trades between owners: stories that a trader would tell.
//! The promises cover the operations; these are spot checks. Markets start at $100, with 10% initial and 5% maintenance
//! margin and no trade fee.
use super::*;
use crate::world::*;

/// Closes what is broke in the portfolio. Anybody may call it.
fn close_broken(w: &World, o: &Owner) -> Instruction {
    w.whole_portfolio_ix(vec![12], o.pfl)
}

/// The winner gets exactly what the loser loses, and both leave with everything.
#[test]
fn one_market_two_owners() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    let (cu, bytes) = w.trade(btc, &ann, &bob, 5 * U).unwrap();
    println!("       [core] a trade: {cu} CU, {bytes} bytes");
    w.prices(&[(btc, 110 * U)]);
    assert_eq!((w.money(&ann), w.money(&bob)), (150 * U, 50 * U));
    w.trade(btc, &bob, &ann, 5 * U).unwrap();
    w.check();
    assert_eq!(w.all_withdraw([&ann, &bob]), [150 * U, 50 * U]);
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
}

/// Long one market and short another. Both fall by a quarter: the loss of $250 is more than the owner has, but the
/// other market pays the same, and nobody may touch the portfolio. Smaller positions need less margin, and what is free
/// now opens a third one.
#[test]
fn a_hedge_over_two_markets() {
    let mut w = World::new();
    let (btc, eth, sol) = (w.market(), w.market(), w.market());
    let (ann, bob) = (w.owner(230 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.trade(eth, &bob, &ann, 10 * U).unwrap();
    let third = w.trade_ix(sol, &ann, &bob, 8 * U, 0);
    w.refused(third, &[&ann.kp, &bob.kp], "$200 of $230 are margin, and this needs $80");
    w.prices(&[(btc, 75 * U), (eth, 75 * U)]);
    assert_eq!(w.money(&ann), 230 * U);
    w.refused(close_broken(&w, &ann), &[], "a healthy portfolio");
    w.trade(sol, &ann, &bob, 8 * U).unwrap(); // the two need only $150 now
    w.trade(sol, &bob, &ann, 8 * U).unwrap();
    w.trade(btc, &bob, &ann, 10 * U).unwrap();
    w.trade(eth, &ann, &bob, 10 * U).unwrap();
    w.check();
    w.all_withdraw([&ann, &bob]);
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
}

/// Eight markets in one portfolio, and no room for a ninth.
#[test]
fn eight_markets_in_one_portfolio() {
    let mut w = World::new();
    let markets: Vec<Address> = (0..9).map(|_| w.market()).collect();
    let (eight, ninth) = (&markets[..8], markets[8]);
    let (ann, bob, cat) = (w.owner(500 * U), w.owner(500 * U), w.owner(500 * U));
    let mut most = (0, 0);
    for m in eight {
        most = most.max(w.trade(*m, &ann, &bob, U).unwrap());
    }
    println!("       [core] a trade with eight markets on both sides: {} CU, {} bytes", most.0, most.1);
    let ix = w.trade_ix(ninth, &ann, &cat, U, 0);
    w.refused(ix, &[&ann.kp, &cat.kp], "a ninth position");
    // every market moves its own way: 1 + 2 - 3 + 4 + 5 - 6 + 7 + 8
    let targets: Vec<(Address, u64)> =
        eight.iter().zip(1..).map(|(m, i)| (*m, if i % 3 == 0 { PRICE - i * U } else { PRICE + i * U })).collect();
    w.prices(&targets);
    assert_eq!((w.money(&ann), w.money(&bob)), (518 * U, 482 * U));
    for m in eight {
        w.trade(*m, &bob, &ann, U).unwrap();
    }
    w.trade(ninth, &ann, &cat, U).unwrap();
    w.trade(ninth, &cat, &ann, U).unwrap();
    w.check();
    w.all_withdraw([&ann, &bob, &cat]);
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
}

/// Each has eight markets, and only one is the same. That makes fifteen in one trade, the most there can be.
#[test]
fn fifteen_markets_in_one_trade() {
    let mut w = World::new();
    let markets: Vec<Address> = (0..15).map(|_| w.market()).collect();
    let (ann, bob, cat) = (w.owner(500 * U), w.owner(500 * U), w.owner(2_000 * U));
    for (o, theirs) in [(&ann, &markets[..8]), (&bob, &markets[7..])] {
        for m in theirs {
            w.trade(*m, o, &cat, U).unwrap();
            let next = w.owner(100 * U);
            w.trade(*m, &cat, &next, U).unwrap(); // Cat needs the place again
        }
    }
    let (units, bytes) = w.trade(markets[7], &ann, &bob, 2 * U).unwrap();
    println!("       [core] a trade with fifteen markets: {units} CU, {bytes} bytes");
    assert_eq!((w.units(&ann, markets[7]), w.units(&bob, markets[7])), (3 * U, U));
    w.check();
}

/// Eight markets can be traded in one call, not nine.
#[test]
fn eight_trades_in_one_call() {
    let mut w = World::new();
    let markets: Vec<Address> = (0..9).map(|_| w.market()).collect();
    let (ann, bob) = (w.owner(500 * U), w.owner(500 * U));
    let orders: Vec<Order> = markets.iter().map(|m| Order::of(*m, U)).collect();
    let (units, bytes) = w.send(w.trades_ix(&ann, &bob, &orders[..8]), &[&ann.kp, &bob.kp]).unwrap();
    println!("       [core] eight trades in one call: {units} CU, {bytes} bytes");
    // out of all eight and into the ninth: each has one position in the end
    let error = w.send(w.trades_ix(&bob, &ann, &orders), &[&bob.kp, &ann.kp]).unwrap_err();
    assert!(error.contains("InvalidArgument"), "{error}");
    w.send(w.trades_ix(&bob, &ann, &orders[..8]), &[&bob.kp, &ann.kp]).unwrap();
    assert!(w.markets_of(ann.pfl).is_empty() && w.markets_of(bob.pfl).is_empty());
    w.check();
}

/// Who says "I only reduce" is never turned around. The other side may do what it likes.
#[test]
fn only_reduce() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, cat) = (w.owner(100 * U), w.owner(100 * U), w.owner(100 * U));
    w.trade(btc, &ann, &bob, 3 * U).unwrap();
    let buys = |units| Order { buyer_only_reduces: true, ..Order::of(btc, units) };
    let sells = |units| Order { seller_only_reduces: true, ..Order::of(btc, units) };
    for (order, buyer, seller, why) in [
        (buys(3 * U + 1), &bob, &cat, "to buy back more than the short"),
        (sells(3 * U + 1), &cat, &ann, "to sell more than the long"),
        (buys(U), &ann, &cat, "to add to a long"),
        (sells(U), &ann, &cat, "to open a short"),
    ] {
        let ix = w.trades_ix(buyer, seller, &[order]);
        w.refused(ix, &[&buyer.kp, &seller.kp], why);
    }
    let ix = w.trades_ix(&bob, &cat, &[buys(3 * U)]);
    w.send(ix, &[&bob.kp, &cat.kp]).unwrap(); // Cat takes the short over
    let ix = w.trades_ix(&cat, &ann, &[Order { buyer_only_reduces: true, ..sells(3 * U) }]);
    w.send(ix, &[&cat.kp, &ann.kp]).unwrap();
    assert_eq!(w.all_withdraw([&ann, &bob, &cat]), [100 * U; 3]);
    w.check();
}

/// Two markets in one call: the margin is checked once, after both. And it is both or none.
#[test]
fn out_of_one_market_into_another() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob) = (w.owner(50 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 5 * U).unwrap();
    let alone = w.trade_ix(eth, &bob, &ann, 5 * U, 0);
    w.refused(alone, &[&bob.kp, &ann.kp], "all her money is margin in the other market");
    let far = [Order::of(btc, 5 * U), Order { price: 90 * U, ..Order::of(eth, 5 * U) }];
    let ix = w.trades_ix(&bob, &ann, &far);
    w.refused(ix, &[&bob.kp, &ann.kp], "one of the two prices is too far away");
    assert_eq!((w.units(&ann, btc), w.units(&ann, eth)), (5 * U, 0));
    let ix = w.trades_ix(&bob, &ann, &[Order::of(btc, 5 * U), Order::of(eth, 5 * U)]);
    w.send(ix, &[&bob.kp, &ann.kp]).unwrap();
    assert_eq!((w.markets_of(ann.pfl), w.units(&ann, eth)), (vec![eth], 5 * U));
    assert_eq!((w.money(&ann), w.money(&bob)), (50 * U, 1_000 * U));
    w.check();
}

/// Our track: an unpaid gain counts nothing towards a new position, also when half of it is paid in, and it cannot be
/// withdrawn. When all of it is paid the same trade goes through. (Upstream counts the paid share.)
#[test]
fn an_unpaid_gain_opens_no_position() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob) = (w.owner(40 * U), w.owner(500 * U));
    let (loser1, loser2) = (w.owner(500 * U), w.owner(500 * U));
    w.trade(btc, &ann, &bob, U).unwrap();
    w.trade(eth, &loser1, &ann, U).unwrap();
    w.trade(eth, &loser2, &ann, U).unwrap();
    // Ann loses $10 in BTC and gains $20 in ETH
    w.prices_without_keeper(&[(btc, 90 * U), (eth, 90 * U)]);
    w.refresh(ann.pfl);
    assert_eq!(w.money(&ann), 30 * U);
    // with one more BTC, $36 of initial margin are needed
    let one = w.trade_ix(btc, &ann, &bob, U, 0);
    w.refused(one.clone(), &[&ann.kp, &bob.kp], "nobody has paid the gain");
    w.refresh(loser1.pfl);
    w.refresh(ann.pfl);
    assert_eq!(w.money(&ann), 30 * U);
    let two = w.trade_ix(btc, &ann, &bob, 2 * U, 0);
    w.refused(two, &[&ann.kp, &bob.kp], "$45 are more than $30 and the paid half of the gain");
    w.withdraw(&ann, 4 * U).expect_err("$27 of the $30 are needed, and the gain does not help");
    let why = w.send(one.clone(), &[&ann.kp, &bob.kp]).expect_err("$36 are needed and $30 are paid");
    assert!(why.contains("Custom(107)"), "{why}");
    // now the other loser pays too
    w.refresh(loser2.pfl);
    w.refresh(ann.pfl);
    assert_eq!(w.money(&ann), 50 * U);
    w.send(one, &[&ann.kp, &bob.kp]).expect("now it is her money");
    w.withdraw(&ann, 14 * U).unwrap();
    w.withdraw(&ann, 1).expect_err("nothing is free");
    w.check();
}

/// The market of one position winds down, and anybody clears it (Op 13) before the loser has paid. What is left is a
/// record without contracts that waits for the gain. It does not stop Ann from trading elsewhere, and later she is paid.
#[test]
fn a_cleared_position_that_waits_for_its_gain() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob, cat) = (w.owner(100 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(eth, &bob, &ann, 2 * U).unwrap();
    w.prices_without_keeper(&[(eth, 90 * U)]);
    w.wait(MAX_STALENESS + 1);
    w.price(btc, PRICE);
    w.send(w.market_ix(START_WIND_DOWN, eth), &[]).unwrap();
    w.refresh(ann.pfl);
    w.send(w.clear_ix(eth, ann.pfl), &[]).unwrap();
    assert_eq!((w.units(&ann, eth), w.of_position(&ann, eth, "posPnl")), (0, 20 * U));
    w.refresh(ann.pfl);
    w.trade(btc, &ann, &cat, U).unwrap();
    w.trade(btc, &cat, &ann, U).unwrap();
    w.refresh(bob.pfl);
    w.send(w.clear_ix(eth, bob.pfl), &[]).unwrap();
    w.send(w.market_ix(RESOLVE, eth), &[]).unwrap();
    w.send(w.claim_ix(eth, ann.pfl), &[]).unwrap();
    assert_eq!((w.money(&ann), w.markets_of(ann.pfl).len()), (120 * U, 0));
    w.check();
}

/// Our track: two traders have a gain in the same market, and the money there is enough for one of them. Neither may open
/// with it, so it is never counted twice. When the last loser has paid, both are paid and both open.
#[test]
fn two_winners_cannot_count_the_same_money() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, cat, bob) = (w.owner(36 * U), w.owner(41 * U), w.owner(1_000 * U));
    let (paying, late) = (w.owner(500 * U), w.owner(500 * U));
    w.trade(btc, &ann, &bob, U).unwrap();
    w.trade(btc, &cat, &bob, U).unwrap();
    w.trade(eth, &paying, &ann, U).unwrap();
    w.trade(eth, &late, &ann, U).unwrap();
    w.trade(eth, &late, &cat, 2 * U).unwrap();
    w.prices_without_keeper(&[(btc, 90 * U), (eth, 90 * U)]);
    w.refresh(paying.pfl); // $10, the only money there is
    for (o, money) in [(&ann, 26 * U), (&cat, 31 * U)] {
        w.refresh(o.pfl);
        assert_eq!(w.money(o), money);
        let before = w.data(eth);
        let why = w.trade(btc, o, &bob, U).expect_err("$36 are needed");
        assert!(why.contains("Custom(107)"), "{why}");
        assert!(w.data(eth) == before);
    }
    w.refresh(late.pfl);
    for (o, money) in [(&ann, 46 * U), (&cat, 51 * U)] {
        w.refresh(o.pfl);
        assert_eq!(w.money(o), money);
        w.trade(btc, o, &bob, U).expect("paid money opens it");
        assert_eq!(w.of_portfolio(o.pfl, "totalIm"), 36 * U);
    }
    w.check();
}

/// Between maintenance and initial margin one can still sell, at a price up to 5% below the mark.
#[test]
fn a_way_out_inside_the_band() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob) = (w.owner(100 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.prices(&[(btc, 95 * U)]);
    assert_eq!((w.money(&ann), w.of_portfolio(ann.pfl, "totalIm")), (50 * U, 95 * U));
    let edge = 90_250_000;
    let below = w.trade_ix(btc, &bob, &ann, 5 * U, edge - 1);
    w.refused(below, &[&bob.kp, &ann.kp], "outside the band it takes initial margin");
    let more = w.trade_ix(btc, &ann, &bob, U, 0);
    w.refused(more, &[&ann.kp, &bob.kp], "nothing can be opened");
    let sale = w.trade_ix(btc, &bob, &ann, 5 * U, edge);
    w.send(sale, &[&bob.kp, &ann.kp]).unwrap();
    assert_eq!((w.money(&ann), w.units(&ann, btc)), (26_250_000, 5 * U));
    w.check();
}

/// Nobody pays their own money out to a second account through a price far from the mark, if a position needs it.
#[test]
fn a_far_price_moves_no_margin() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, second, bob) = (w.owner(1_000 * U), w.owner(100 * U), w.owner(2_000 * U));
    w.trade(eth, &ann, &bob, 90 * U).unwrap(); // needs $900
    w.trade(btc, &second, &ann, U / 10).unwrap();
    let close = |w: &World, price: u64| w.trade_ix(btc, &ann, &second, U / 10, price);
    let far = close(&w, 5_000 * U);
    w.refused(far, &[&ann.kp, &second.kp], "$490 would leave $510");
    let near = close(&w, 600 * U);
    w.send(near, &[&ann.kp, &second.kp]).unwrap();
    assert_eq!((w.money(&ann), w.money(&second)), (950 * U, 150 * U));
    w.check();
}

/// Ann goes broke in a bad market. She also holds a position in a good one. The bad market winds down; not one byte of
/// the good market or of any position in it changes, and it trades on.
#[test]
fn a_bad_market_stays_alone() {
    let mut w = World::new();
    let (good, bad) = (w.market(), w.market());
    w.donate(DEPOSIT_BUFFER, bad, U);
    let (ann, bob) = (w.owner(120 * U), w.owner(1_000 * U));
    let (cat, dan) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(good, &ann, &bob, 2 * U).unwrap();
    w.trade(bad, &ann, &bob, 10 * U).unwrap();
    w.trade(good, &cat, &dan, 5 * U).unwrap();
    w.prices_without_keeper(&[(bad, 85 * U)]);
    let good_things = |w: &World| (w.data(good), [&ann, &bob, &cat, &dan].map(|o| w.position(o.pfl, good)));
    let before = good_things(&w);
    let refresh = w.whole_portfolio_ix(vec![10], ann.pfl);
    w.refused(refresh, &[], "something is broke, so it has to be closed");
    let close = close_broken(&w, &ann);
    w.send(close, &[]).unwrap();
    assert_eq!((w.of_market(bad, "status"), w.of_market(bad, "buffer")), (WINDING_DOWN, 0));
    assert_eq!(w.units(&ann, bad), 0);
    assert!(good_things(&w) == before, "the good market and its positions");
    w.check();

    w.prices(&[(good, 102 * U)]);
    w.trade(good, &cat, &dan, U).unwrap();
    w.trade(good, &dan, &cat, 6 * U).unwrap();
    assert_eq!(w.all_withdraw([&cat, &dan]), [110 * U, 90 * U]);
    w.check();
}

/// The buffer pays what a loser cannot. The market stays open, and the winner gets everything.
#[test]
fn the_buffer_pays() {
    let mut w = World::new();
    let btc = w.market();
    w.donate(DEPOSIT_BUFFER, btc, 50 * U);
    let (ann, bob, cat) = (w.owner(40 * U), w.owner(500 * U), w.owner(300 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.trade(btc, &cat, &bob, 6 * U).unwrap();
    // Ann owes $48 and has $40
    w.prices_without_keeper(&[(btc, 88 * U)]);
    let close = close_broken(&w, &ann);
    w.send(close, &[]).unwrap();
    assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "buffer")), (ACTIVE, 42 * U));
    w.keeper();
    assert_eq!([&ann, &bob, &cat].map(|o| w.money(o)), [0, 620 * U, 228 * U]);
    // and somebody new can still trade
    let dan = w.owner(100 * U);
    w.trade(btc, &dan, &bob, U).unwrap();
    w.check();
}

/// The price dies. No new positions, anybody starts the wind-down, and everybody gets out with everything.
#[test]
fn a_dead_price_ends_the_market() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, cat) = (w.owner(100 * U), w.owner(200 * U), w.owner(100 * U));
    w.trade(btc, &ann, &bob, 2 * U).unwrap();
    w.trade(btc, &cat, &bob, U).unwrap();
    w.prices_without_keeper(&[(btc, 103 * U)]);
    w.wait(MAX_STALENESS + 1);
    let open = w.trade_ix(btc, &ann, &bob, U, 0);
    w.refused(open.clone(), &[&ann.kp, &bob.kp], "a new position at a dead price");
    w.send(w.market_ix(START_WIND_DOWN, btc), &[]).unwrap();
    w.refused(open, &[&ann.kp, &bob.kp], "a new position in a wind-down");

    w.trade(btc, &bob, &ann, U).unwrap(); // whoever agrees can still close
    for o in [&ann, &cat, &bob] {
        w.refresh(o.pfl);
        w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
        w.check();
    }
    w.send(w.market_ix(RESOLVE, btc), &[]).unwrap();
    for o in [&cat, &ann] {
        w.send(w.claim_ix(btc, o.pfl), &[]).unwrap();
    }
    assert_eq!(w.all_withdraw([&ann, &bob, &cat]), [106 * U, 191 * U, 103 * U]);
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
}

/// A price that arrives in the slot of the last refresh counts at once: nothing can be taken out at the old one.
#[test]
fn a_price_in_the_same_slot() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(btc, &ann, &bob, 5 * U).unwrap();
    w.wait(2);
    w.refresh(ann.pfl);
    w.price(btc, 99_250_000);
    // $50 were free at the old price. The loss is $3.75, and the position needs $49.625 now.
    w.withdraw(&ann, 1).expect_err("not refreshed at the new price");
    let five = w.trade_ix(btc, &ann, &bob, 5 * U, 0);
    w.refused(five, &[&ann.kp, &bob.kp], "ten contracts need $99.25");
    w.refresh(ann.pfl);
    assert_eq!(w.money(&ann), 96_250_000);
    w.withdraw(&ann, 46_625_001).expect_err("one more than is free");
    w.withdraw(&ann, 46_625_000).unwrap();
    w.check();
}

/// Long one market and short another, both 20% down. The loss of $80 alone is more than Ann's free money and that lock.
/// Once the loser of the other market has paid, nobody can close that side, and her refresh pays the loss.
#[test]
fn one_side_of_a_hedge() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob, cat) = (w.owner(95 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.trade(eth, &cat, &ann, 4 * U).unwrap();
    w.prices_without_keeper(&[(btc, 80 * U), (eth, 80 * U)]);
    w.refresh(cat.pfl);
    w.refused(close_broken(&w, &ann), &[], "both sides together are healthy");
    w.refresh(ann.pfl);
    assert_eq!((w.money(&ann), w.units(&ann, btc)), (95 * U, 4 * U));
    w.check();
}

/// The same hedge, but the loser of the other market has not paid yet. This records what happens today, it is no
/// promise: Ann's gain does not count, so anybody can close the side that loses, although both together are healthy.
/// It pays all but the $16 that the other side has locked. $1 is missing, and with an empty buffer that market ends.
/// See #265, #336 and #366.
#[test]
fn one_side_of_a_hedge_before_the_loser_pays() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob, cat) = (w.owner(95 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.trade(eth, &cat, &ann, 4 * U).unwrap();
    w.prices_without_keeper(&[(btc, 80 * U), (eth, 80 * U)]);
    w.send(close_broken(&w, &ann), &[]).unwrap();
    assert_eq!((w.money(&ann), w.units(&ann, btc), w.units(&ann, eth)), (16 * U, 0, 4 * U));
    assert_eq!([btc, eth].map(|m| w.of_market(m, "status")), [WINDING_DOWN, ACTIVE]);
    w.check();
}

/// Two traders hold opposite hedges, and each owes the other $100, more than their cash. A record of today, too:
/// neither can be refreshed first, both lose one side, and both markets end. The old Core ended the same way.
#[test]
fn a_circle_of_two_hedges() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob) = (w.owner(95 * U), w.owner(95 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.trade(eth, &bob, &ann, 4 * U).unwrap();
    w.prices_without_keeper(&[(btc, 75 * U), (eth, 75 * U)]);
    for o in [&ann, &bob] {
        w.refused(w.whole_portfolio_ix(vec![10], o.pfl), &[], "one side cannot pay, and the gain is not paid yet");
    }
    for o in [&ann, &bob] {
        w.send(close_broken(&w, o), &[]).unwrap();
        assert_eq!(w.money(o), 15 * U);
    }
    assert_eq!([&ann, &bob].map(|o| (w.units(o, btc), w.units(o, eth))), [(0, 4 * U), (4 * U, 0)]);
    assert_eq!([btc, eth].map(|m| w.of_market(m, "status")), [WINDING_DOWN, WINDING_DOWN]);
    w.check();
}

/// Ann is broke in two markets, and one of them winds down already. One call closes both, and her healthy position in a
/// third market keeps its lock. (Two broke positions once blocked each other: #109, #110.)
#[test]
fn two_broke_positions_in_one_call() {
    let mut w = World::new();
    let markets = [w.market(), w.market(), w.market()];
    let [btc, eth, good] = markets;
    for m in [btc, eth] {
        w.donate(DEPOSIT_BUFFER, m, 100 * U);
    }
    let (ann, bob) = (w.owner(100 * U), w.owner(2_000 * U));
    w.trade(good, &ann, &bob, U).unwrap();
    for m in [btc, eth] {
        w.trade(m, &ann, &bob, 4 * U).unwrap();
    }
    w.prices_without_keeper(&[(btc, 80 * U)]);
    w.wait(MAX_STALENESS + 1);
    w.send(w.market_ix(START_WIND_DOWN, btc), &[]).unwrap();
    w.prices_without_keeper(&[(eth, 80 * U), (good, PRICE)]);
    w.refused(w.whole_portfolio_ix(vec![10], ann.pfl), &[], "two positions are broke");
    w.send(close_broken(&w, &ann), &[]).unwrap();
    assert_eq!(markets.map(|m| w.units(&ann, m)), [0, 0, U]);
    // She owes $160 and has $100, of which $5 stay locked in the good market. The buffers pay the other $65.
    assert_eq!(w.money(&ann), 5 * U);
    assert_eq!(w.of_market(btc, "buffer") + w.of_market(eth, "buffer"), 135 * U);
    assert_eq!(markets.map(|m| w.of_market(m, "status")), [WINDING_DOWN, ACTIVE, ACTIVE]);
    w.check();
}

/// One wrong account at a time. Each instruction is refused with it, and works without it.
#[test]
fn one_wrong_account() {
    let mut w = World::new();
    // another DEX of the same program, whose market and portfolio have the same numbers as ours
    let (their_dex, their_market, they) = (w.dex, w.market(), w.owner(1_000 * U));
    w.new_dex();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob, cat) = (w.owner(150 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(eth, &ann, &bob, 2 * U).unwrap();
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    let wrong = [(their_dex, "another DEX"), (their_market, "a market of another DEX"),
        (they.pfl, "a portfolio of another DEX"), (they.kp.pubkey(), "a stranger"),
        (cat.pfl, "somebody else's portfolio")];
    let keys = [&ann.kp, &bob.kp, &cat.kp, &they.kp];
    let ix = w.trade_ix(btc, &ann, &bob, U, 0);
    one_wrong(&mut w, "Trade", ix, &wrong, &keys);
    let ix = w.pay_ix(WITHDRAW, ann.pfl, ann.kp.pubkey(), ann.tok, U);
    one_wrong(&mut w, "Withdraw", ix, &wrong, &keys);
    let ix = w.whole_portfolio_ix(vec![10], ann.pfl);
    one_wrong(&mut w, "Refresh", ix, &wrong, &keys);
    w.prices_without_keeper(&[(btc, 80 * U)]);
    let ix = close_broken(&w, &ann);
    one_wrong(&mut w, "Close what is broke", ix, &wrong, &keys);
}

/// Sends `ix` with each of its accounts replaced by each of `wrong` and by each of its other accounts, then without its
/// last account, then without each signature, and in the end as it is.
fn one_wrong(w: &mut World, name: &str, ix: Instruction, wrong: &[(Address, &str)], keys: &[&Keypair]) {
    let signers = |ix: &Instruction| -> Vec<&Keypair> {
        keys.iter().copied().filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect()
    };
    let own = ix.accounts.iter().map(|a| (a.pubkey, "an account that is there twice"));
    let wrong: Vec<(Address, &str)> = wrong.iter().copied().chain(own).collect();
    for place in 0..ix.accounts.len() {
        for (account, what) in wrong.iter().filter(|(a, _)| *a != ix.accounts[place].pubkey) {
            let mut bad = ix.clone();
            // the wrong owner signs, too
            if bad.accounts[place].is_signer && !keys.iter().any(|k| k.pubkey() == *account) {
                continue;
            }
            bad.accounts[place].pubkey = *account;
            let signed = signers(&bad);
            w.refused(bad, &signed, &format!("{name}: {what} in place {place}"));
        }
        if ix.accounts[place].is_signer {
            let mut bad = ix.clone();
            bad.accounts[place].is_signer = false;
            let signed = signers(&bad);
            w.refused(bad, &signed, &format!("{name}: no signature in place {place}"));
        }
    }
    let mut bad = ix.clone();
    bad.accounts.pop();
    let signed = signers(&bad);
    w.refused(bad, &signed, &format!("{name}: the last account is missing"));
    let signed = signers(&ix);
    w.send(ix, &signed).unwrap_or_else(|e| panic!("{name} with the right accounts: {e}"));
}
