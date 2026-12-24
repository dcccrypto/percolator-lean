//! What each call of the Core costs: the smallest case, and the most expensive one with eight positions.
use super::*;
use crate::amm::*;
use crate::core_takeover_tests::many_markets;
use crate::new_market::{ix_new_market, Terms};
use crate::world::*;

const OPERATIONS: [(u8, &str); 23] = [
    (0, "new DEX"),
    (2, "new market"),
    (4, "price"),
    (5, "new portfolio"),
    (DEPOSIT, "pay in"),
    (WITHDRAW, "withdraw"),
    (DEPOSIT_INSURANCE, "pay into the insurance"),
    (WITHDRAW_INSURANCE, "take from the insurance"),
    (10, "settle a portfolio"),
    (11, "trade"),
    (12, "close what is broke"),
    (13, "clear a position after the end"),
    (START_WIND_DOWN, "start the end of a market"),
    (15, "take over"),
    (RESOLVE, "resolve a market"),
    (17, "claim after the end"),
    (19, "close a portfolio"),
    (21, "take the fees"),
    (22, "name a matcher"),
    (23, "trade with a matcher"),
    (DEPOSIT_BUFFER, "pay into the buffer"),
    (WITHDRAW_BUFFER, "take from the buffer"),
    (26, "close a market"),
];

/// Every operation, with at most one position.
fn one_market(w: &mut World) {
    let admin = w.admin.insecure_clone();
    let key = admin.pubkey();
    let terms = Terms { insurance_auth: key, buffer_auth: key, trade_fee_bps: 10, ..w.terms() };
    let new = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
    let btc = new.pubkey();
    w.send(ix_new_market(w.core, w.dex, btc, w.mint, key, &terms), &[&new]).unwrap();
    w.markets.push(btc);
    w.wait(1);
    w.price(btc, PRICE);
    w.donate(DEPOSIT_INSURANCE, btc, 7 * U);
    w.donate(DEPOSIT_BUFFER, btc, 5 * U);
    let (ann, bob) = (w.owner(20 * U), w.owner(100 * U));
    w.refresh(ann.pfl);
    w.withdraw(&ann, U).unwrap();
    w.send(ix_set_portfolio_matcher(w.core, ann.pfl, ann.kp.pubkey(), Some(SYSTEM_PROGRAM_ID)), &[&ann.kp]).unwrap();
    w.trade(btc, &ann, &bob, U).unwrap();
    w.prices_without_keeper(&[(btc, 70 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap(); // $6 short, so the market ends
    w.refresh(bob.pfl);
    w.send(w.clear_ix(btc, bob.pfl), &[]).unwrap();
    w.send(w.market_ix(RESOLVE, btc), &[]).unwrap();
    w.send(w.claim_ix(btc, bob.pfl), &[]).unwrap();
    let tok = create_tok_acc(&mut w.svm, &w.mint, &key, 0);
    let fees = w.of_market(btc, "rewardAccrued");
    w.send(ix_claim_reward(w.core, w.dex, btc, key, w.mint, w.vault, tok, TOKEN_PROGRAM_ID, fees), &[&admin]).unwrap();
    // a market that nobody used: its price dies
    let old = w.market_with(&terms);
    w.donate(DEPOSIT_INSURANCE, old, U);
    w.donate(DEPOSIT_BUFFER, old, U);
    w.wait(MAX_STALENESS + 1);
    w.send(w.market_ix(START_WIND_DOWN, old), &[]).unwrap();
    w.send(w.market_ix(RESOLVE, old), &[]).unwrap();
    for op in [WITHDRAW_INSURANCE, WITHDRAW_BUFFER] {
        w.send(w.pay_ix(op, old, key, tok, U), &[&admin]).unwrap();
    }
    w.send(w.close_market_ix(old, key), &[]).unwrap();
    let all = w.money(&ann);
    if all > 0 {
        w.withdraw(&ann, all).unwrap();
    }
    w.send(w.close_portfolio_ix(ann.pfl, ann.kp.pubkey()), &[&ann.kp]).unwrap();
}

/// Ann and Bob have eight positions each, every market moved its own way, some up and some down, and with funding.
/// `shared` markets are the same ones. Everything is settled for the first time since then.
fn eight_positions(w: &mut World, shared: usize) {
    w.new_dex();
    let admin = w.admin.insecure_clone();
    let terms = Terms { trade_fee_bps: 10, funding_cfg: 100 << 32, ..w.terms() };
    let markets: Vec<Address> = (0..16 - shared).map(|_| w.market_with(&terms)).collect();
    for m in &markets {
        w.donate(DEPOSIT_INSURANCE, *m, 100 * U);
    }
    let [ann, bob, cat, dan] = [2_000 * U; 4].map(|money| w.owner(money));
    let (anns, bobs) = (&markets[..8], &markets[8 - shared..]);
    for (of, one, other) in [(anns, &ann, &cat), (bobs, &bob, &dan)] {
        for (i, m) in of.iter().enumerate() {
            let (buyer, seller) = if i % 2 == 0 { (one, other) } else { (other, one) };
            w.trade(*m, buyer, seller, 2 * U + 1).unwrap();
        }
    }
    let up = |i: usize| if i % 3 == 0 { PRICE + 5 * U + 7 } else { PRICE - 3 * U - 7 };
    let targets: Vec<(Address, u64)> = markets.iter().enumerate().map(|(i, m)| (*m, up(i))).collect();
    w.prices_without_keeper(&targets);
    w.wait(2);
    for (m, price) in &targets {
        w.send(ix_update_oracle(w.core, *m, admin.pubkey(), *price, 1, 200_000), &[&admin]).unwrap();
    }
    // everything that a trade needs
    let settle = |w: &World, o: &Owner| w.whole_portfolio_ix(vec![10], o.pfl);
    let withdraw = w.pay_ix(WITHDRAW, cat.pfl, cat.kp.pubkey(), cat.tok, U);
    let trade = w.trade_ix(anns[7], &ann, &bob, U, 0);
    let both = vec![settle(w, &ann), settle(w, &bob)];
    let traders = vec![&ann.kp, &bob.kp];
    let mut all = vec![("settle and withdraw", vec![settle(w, &cat), withdraw], vec![&cat.kp])];
    if shared == 8 {
        all.push(("settle both and trade", [both, vec![trade]].concat(), traders));
    } else {
        // too many accounts for one transaction
        all.extend([("settle both", both, vec![]), ("trade", vec![trade], traders)]);
    }
    for (what, ixs, keys) in all {
        let (units, bytes) = w.send_all(&ixs, &keys).unwrap();
        println!("       [core] eight positions, {what}: {units} CU, {bytes} bytes (markets in common: {shared})");
    }
    w.withdraw(&cat, U).unwrap();
    w.withdraw(&ann, U).unwrap();
    w.refresh(dan.pfl);
    w.trade(anns[7], &ann, &bob, U).unwrap();
    w.trade(anns[7], &bob, &ann, 4 * U).unwrap();
}

/// Ann has eight positions and is broke in the first `broke` of them. The buffers pay, or are too small and the markets
/// end.
fn broke_positions(w: &mut World, broke: usize, buffer: u64) {
    w.new_dex();
    let markets: Vec<Address> = (0..8).map(|_| w.market()).collect();
    let (ann, bob) = (w.owner(90 * U), w.owner(2_000 * U));
    for (i, m) in markets.iter().enumerate() {
        w.donate(DEPOSIT_BUFFER, *m, buffer);
        w.trade(*m, &ann, &bob, if i == 0 { 2 * U } else { U }).unwrap();
    }
    w.prices_without_keeper(&markets[..broke].iter().map(|m| (*m, 40 * U)).collect::<Vec<_>>());
    let (units, bytes) = w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    println!("       [core] eight positions, broke and closed: {broke}, {units} CU, {bytes} bytes");
    assert_eq!(w.markets_of(ann.pfl).len(), 8 - broke);
    w.refresh(bob.pfl);
    w.check();
}

/// Ann trades with a PropAmm in one market, then in eight at once. She and the PropAmm have positions in all of them,
/// and every market moved.
fn with_a_matcher(w: &mut World) {
    w.new_dex();
    let terms = Terms { trade_fee_bps: 10, ..w.terms() };
    let markets: Vec<Address> = (0..8).map(|_| w.market_with(&terms)).collect();
    let amm = prop_amm(w, 2_000 * U, &markets);
    let ann = w.owner(2_000 * U);
    let every = |units: u64, turned: bool| -> Vec<Ask> {
        let ask = |(i, m): (usize, &Address)| if (i % 2 == 0) == turned { sell(*m, units) } else { buy(*m, units) };
        markets.iter().enumerate().map(ask).collect()
    };
    fill(w, &amm, &ann, &[buy(markets[0], U)]).unwrap();
    fill(w, &amm, &ann, &every(2 * U + 1, false)).unwrap();
    w.prices(&markets.iter().map(|m| (*m, PRICE + 3 * U + 7)).collect::<Vec<_>>());
    let (units, bytes) = fill(w, &amm, &ann, &every(5 * U, true)).unwrap(); // each position turns around
    println!("       [core] eight positions, a matcher turns all: {units} CU, {bytes} bytes");
    w.check();
}

/// The table for the documentation. Op 0 looks for the address of the vault, and each try costs 1,500.
#[test]
fn compute_units() {
    let mut w = World::new();
    one_market(&mut w);
    eight_positions(&mut w, 8);
    eight_positions(&mut w, 1);
    for (broke, buffer) in [(1, 200 * U), (8, 200 * U), (8, U)] {
        broke_positions(&mut w, broke, buffer);
    }
    for (each, same) in [(1, 1), (8, 8), (8, 1)] {
        let (mkt, ann, cat) = many_markets(&mut w, each, same);
        w.keeper();
        w.takeover(mkt, &ann, &cat).unwrap();
    }
    with_a_matcher(&mut w);
    println!("| Op | What it does | Smallest | Largest |");
    println!("|---:|---|---:|---:|");
    for (op, what) in OPERATIONS {
        let units = || w.used.iter().filter(|(o, _)| *o == op).map(|(_, units)| *units);
        println!("| {op} | {what} | {} | {} |", units().min().unwrap(), units().max().unwrap());
    }
}
