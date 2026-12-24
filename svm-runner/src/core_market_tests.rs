//! Core on the real virtual machine: what a market does with fees, funding, its insurance and its buffer.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

/// Contracts of the owner in this market: long is positive, short is negative.
fn contracts(w: &World, o: &Owner, mkt: Address) -> i64 {
    let units = w.units(o, mkt) as i64;
    w.position(o.pfl, mkt).map_or(0, |p| if number(&p, 0, "Leg", "side") == 1 { units } else { -units })
}

/// Who opens or takes over pays the fee, who closes or hands over does not. All fees go to the market's reward account.
#[test]
fn fees_handovers_and_a_flip() {
    let mut w = World::new();
    let btc = w.market_with(&Terms { trade_fee_bps: 20, ..w.terms() });
    let all = [0; 4].map(|_| w.owner(500 * U));
    let [ann, bob, cat, dan] = &all;
    let now = |w: &World| all.each_ref().map(|o| contracts(w, o, btc) / U as i64);
    let cents = |w: &World| all.each_ref().map(|o| (500 * U - w.money(o)) / (U / 100));
    w.trade(btc, ann, bob, 2 * U).unwrap();
    assert_eq!((now(&w), cents(&w)), ([2, -2, 0, 0], [40, 40, 0, 0]));
    w.trade(btc, cat, ann, U).unwrap(); // Ann hands one over to Cat
    w.trade(btc, bob, dan, U).unwrap(); // and Bob one to Dan
    assert_eq!((now(&w), cents(&w)), ([1, -1, 1, -1], [40, 40, 20, 20]));
    w.trade(btc, bob, ann, 3 * U).unwrap(); // both close one and turn around
    assert_eq!((now(&w), cents(&w)), ([-2, 2, 1, -1], [80, 80, 20, 20]));
    assert_eq!((w.of_market(btc, "oiLong"), w.of_market(btc, "rewardAccrued")), (3 * U, 2 * U));
    w.trade(btc, ann, bob, 2 * U).unwrap();
    w.trade(btc, dan, cat, U).unwrap();
    assert_eq!((now(&w), cents(&w)), ([0; 4], [80, 80, 20, 20]));
    w.check();
}

/// The oracle can let one side pay the other, but only as fast as the market allows.
#[test]
fn funding_goes_both_ways() {
    let mut w = World::new();
    // at most 1% in eight hours
    let btc = w.market_with(&Terms { funding_cfg: 100 << 32, ..w.terms() });
    let without = w.market();
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(btc, &ann, &bob, 2 * U).unwrap();
    w.trade(without, &ann, &bob, U).unwrap();
    let admin = w.admin.insecure_clone();
    w.prices(&[]);
    let most = 27_777_777; // for 200 slots, for one coin, in index units (10,000 to a unit of price)
    // what is paid rounds up and what is received rounds down, so both ways leave each one unit short
    for (side, money) in [(0, (100 * U - 5_556, 100 * U + 5_555)), (1, (100 * U - 1, 100 * U - 1))] {
        w.wait(200);
        let price = |w: &World, mkt: Address, funding: u64| {
            ix_update_oracle(w.core, mkt, admin.pubkey(), PRICE, side, funding)
        };
        w.refused(price(&w, btc, most + 1), &[&admin], "too much for 200 slots");
        w.refused(price(&w, without, 1), &[&admin], "a market without funding");
        w.send(price(&w, btc, most), &[&admin]).unwrap();
        w.price(without, PRICE);
        w.keeper();
        assert_eq!((w.money(&ann), w.money(&bob)), money);
        w.check();
    }
}

/// The smallest rate, on $100: the payer cranks every slot for 100 slots, and the receiver gets what one crank after
/// 100 slots gives. A slot's funding is a small part of one unit of price.
#[test]
fn funding_cranked_every_slot() {
    let mut w = World::new();
    let terms = Terms { funding_cfg: 1 << 32, ..w.terms() };
    let (often, once) = (w.market_with(&terms), w.market_with(&terms));
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    let (cat, dan) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(often, &ann, &bob, 5 * U).unwrap();
    w.trade(once, &cat, &dan, 5 * U).unwrap();
    let admin = w.admin.insecure_clone();
    w.prices(&[]);
    let price = |w: &World, mkt: Address, funding: u64| ix_update_oracle(w.core, mkt, admin.pubkey(), PRICE, 0, funding);
    let start = (w.money(&bob), w.money(&dan));
    for _ in 0..100 {
        w.wait(1);
        w.send(price(&w, often, 1_388), &[&admin]).unwrap(); // all that one slot allows
    }
    w.send(price(&w, once, 138_888), &[&admin]).unwrap();
    w.keeper();
    // $0.0000139 a coin, 5 coins
    assert_eq!((w.money(&bob) - start.0, w.money(&dan) - start.1), (69, 69));
    w.check();
}

/// Insurance pays a winner before the loser has paid, up to half of it. What the loser and the buffer pay later goes to
/// the insurance first.
#[test]
fn insurance_lends_to_a_winner() {
    let mut w = World::new();
    let btc = w.market_with(&Terms { max_front_bps: 5_000, ..w.terms() });
    w.donate(DEPOSIT_INSURANCE, btc, 80 * U);
    w.donate(DEPOSIT_BUFFER, btc, 50 * U);
    let (ann, bob) = (w.owner(40 * U), w.owner(200 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    let pots = |w: &World| ["insurance", "insFronted", "buffer", "realizedPool"].map(|p| w.of_market(btc, p) / U);
    w.prices_without_keeper(&[(btc, 91 * U)]);
    w.refresh(bob.pfl);
    assert_eq!((w.money(&bob), pots(&w)), (236 * U, [44, 36, 50, 0]));
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.refresh(bob.pfl);
    assert_eq!((w.money(&bob), pots(&w)), (236 * U, [44, 36, 50, 0]), "$12 more would be more than half");
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap(); // she owes $48 and has $40
    assert_eq!((w.money(&ann), pots(&w)), (0, [80, 0, 42, 12]));
    w.refresh(bob.pfl);
    assert_eq!((w.money(&bob), pots(&w)), (248 * U, [80, 0, 42, 0]));
    w.check();
}

/// The loser is $80 short and there is no buffer. Both winners get the same share, whoever comes first.
#[test]
fn a_shortfall_is_shared() {
    for first in [0, 1] {
        let mut w = World::new();
        let btc = w.market();
        let (winners, loser) = ([w.owner(200 * U), w.owner(200 * U)], w.owner(220 * U));
        for o in &winners {
            w.trade(btc, o, &loser, 5 * U).unwrap();
        }
        w.prices_without_keeper(&[(btc, 130 * U)]);
        w.send(w.whole_portfolio_ix(vec![12], loser.pfl), &[]).unwrap();
        assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "realizedPool")), (WINDING_DOWN, 220 * U));
        let order = [&winners[first], &winners[1 - first]];
        for o in order {
            w.refresh(o.pfl);
            w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
            w.refresh(o.pfl);
            assert_eq!(w.money(o), 200 * U, "nobody is paid before the end");
        }
        w.send(w.market_ix(RESOLVE, btc), &[]).unwrap();
        for o in order {
            w.send(w.claim_ix(btc, o.pfl), &[]).unwrap();
            assert_eq!(w.money(o), 310 * U);
        }
        w.check();
    }
}

/// Ann is the only long, against three shorts of Bob and one of Cat, who has only `cats` dollars. Then Ann is closed as
/// broke, the buffer pays the $20 that are missing, and the shorts stand against nobody.
fn shorts_against_nobody(cats: u64) -> (World, Address, Owner, Owner) {
    let mut w = World::new();
    let btc = w.market();
    w.donate(DEPOSIT_BUFFER, btc, 50 * U);
    w.prices(&[(btc, 130 * U)]);
    let (ann, bob, cat) = (w.owner(52 * U), w.owner(1_000 * U), w.owner(cats * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.prices_without_keeper(&[(btc, 100 * U)]);
    w.trade(btc, &bob, &cat, U).unwrap();
    w.prices_without_keeper(&[(btc, 112 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    assert_eq!(["status", "buffer", "oiLong", "oiShort"].map(|p| w.of_market(btc, p)), [ACTIVE, 30 * U, 0, 0]);
    (w, btc, bob, cat)
}

/// The market stays open. Anybody can clear the shorts, they get what they won, and new traders come.
#[test]
fn a_side_without_the_other() {
    let (mut w, btc, bob, cat) = shorts_against_nobody(100);
    for o in [&cat, &bob] {
        w.refresh(o.pfl);
        w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
    }
    assert_eq!((w.money(&cat), w.money(&bob)), (88 * U, 1_084 * U));
    w.trade(btc, &cat, &bob, U).unwrap();
    assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "buffer")), (ACTIVE, 30 * U));
    w.check();
}

/// The same with a short that is broke itself. The buffer pays the $2 and the market stays open: a side that had no
/// contract before cannot be cut further (#56, item 10).
#[test]
fn a_broke_side_without_the_other() {
    let (mut w, btc, bob, cat) = shorts_against_nobody(10);
    w.send(w.whole_portfolio_ix(vec![12], cat.pfl), &[]).unwrap();
    assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "buffer")), (ACTIVE, 28 * U));
    w.refresh(bob.pfl);
    w.send(w.clear_ix(btc, bob.pfl), &[]).unwrap();
    let (dan, eve) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(btc, &dan, &eve, U).unwrap();
    assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "buffer")), (ACTIVE, 28 * U));
    w.check();
}

/// A cut can leave a position that is worth no contract. It still locks the least margin, and nobody has to wait for
/// its owner: anybody can clear it, and then the owner can open again. It never stops the other side from closing
/// (#236).
#[test]
fn dust_keeps_its_margin() {
    let mut w = World::new();
    let btc = w.market_with(&Terms { min_mm: U, ..w.terms() });
    w.donate(DEPOSIT_BUFFER, btc, 50 * U);
    let (ann, bob, cat) = (w.owner(40 * U), w.owner(500 * U), w.owner(300 * U));
    let (dan, eve, fay) = (w.owner(10 * U), w.owner(10 * U), w.owner(10 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.trade(btc, &cat, &bob, 6 * U).unwrap();
    w.trade(btc, &cat, &dan, 1).unwrap();
    w.trade(btc, &cat, &eve, 5).unwrap();
    w.trade(btc, &fay, &bob, 2).unwrap();
    // Ann is broke, and six of ten shorts are left
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    w.keeper();
    w.trade(btc, &eve, &cat, 2).unwrap(); // two of the three contracts that Eve has left
    w.trade(btc, &bob, &fay, 2).unwrap(); // Fay closes everything
    assert!(w.markets_of(fay.pfl).is_empty());
    for o in [&dan, &eve] {
        assert_eq!(w.units(o, btc), 1);
        assert_eq!(w.of_portfolio(o.pfl, "totalLockedMm"), U);
        let free = w.of_portfolio(o.pfl, "capital");
        w.withdraw(o, free + 1).expect_err("the least margin");
        w.withdraw(o, free).unwrap();
        w.send(w.clear_ix(btc, o.pfl), &[]).unwrap();
        w.trade(btc, &cat, o, U / 100).unwrap();
        assert_eq!(w.of_portfolio(o.pfl, "totalLockedMm"), U);
    }
    w.refused(w.clear_ix(btc, bob.pfl), &[], "to clear a position that is worth something");
    w.keeper();
    w.check();
}

/// After a crash the mark lags. Who only closes agrees on any price; nobody opens there. Then the empty market takes
/// the real price at once.
#[test]
fn out_at_the_real_price() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, cat) = (w.owner(25 * U), w.owner(50 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, U).unwrap();
    w.wait(2);
    let admin = w.admin.insecure_clone();
    let real = ix_update_oracle(w.core, btc, admin.pubkey(), 80 * U, 0, 0);
    w.refused(real, &[&admin], "too far for a market with positions");
    let open = w.trade_ix(btc, &cat, &bob, U, 82 * U);
    w.refused(open, &[&cat.kp, &bob.kp], "to open so far from the mark");
    let close = w.trade_ix(btc, &bob, &ann, U, 82 * U);
    w.send(close, &[&bob.kp, &ann.kp]).unwrap();
    assert_eq!((w.money(&ann), w.money(&bob)), (7 * U, 68 * U));
    w.price(btc, 80 * U);
    w.trade(btc, &cat, &bob, U).unwrap();
    w.check();
}

/// The maintenance margin pays five full price moves in which no keeper comes. Eight are too many: the buffer pays.
#[test]
fn five_moves_without_a_keeper() {
    for moves in [5, 8] {
        let mut w = World::new();
        let btc = w.market();
        w.donate(DEPOSIT_BUFFER, btc, 50 * U);
        let (ann, bob) = (w.owner(100 * U), w.owner(1_000 * U));
        w.trade(btc, &bob, &ann, 10 * U).unwrap();
        w.prices(&[(btc, 104_700_000)]); // $53 are left, and $52.35 is the maintenance margin
        let mut price = 104_700_000;
        for _ in 0..moves {
            price += price * MAX_MOVE_BPS / 10_000;
            w.wait(2);
            w.price(btc, price);
        }
        let owes = 10 * (price - PRICE);
        let close = w.whole_portfolio_ix(vec![12], ann.pfl);
        if moves == 5 {
            w.refused(close, &[], "she can pay");
            w.refresh(ann.pfl);
            assert_eq!((w.money(&ann), w.of_market(btc, "buffer")), (100 * U - owes, 50 * U));
        } else {
            w.send(close, &[]).unwrap();
            assert_eq!((w.money(&ann), w.of_market(btc, "buffer")), (0, 150 * U - owes));
        }
        w.check();
    }
}

/// Two losses in two markets, and no keeper came. Both are paid out of the same purse, and no buffer pays for a trader
/// who still has money. (In the old Core the order of the refreshes could make a buffer pay.)
#[test]
fn two_losses_and_one_purse() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    w.donate(DEPOSIT_BUFFER, btc, 1_000 * U);
    let (ann, bob) = (w.owner(2_000 * U), w.owner(5_000 * U));
    w.trade(btc, &bob, &ann, 10 * U).unwrap();
    w.trade(eth, &ann, &bob, 180 * U).unwrap();
    w.prices_without_keeper(&[(btc, 112 * U), (eth, 94 * U)]);
    let close = w.whole_portfolio_ix(vec![12], ann.pfl);
    w.refused(close, &[], "she can pay both");
    w.refresh(ann.pfl);
    assert_eq!((w.money(&ann), w.of_market(btc, "buffer")), (800 * U, 1_000 * U));
    w.check();
}
