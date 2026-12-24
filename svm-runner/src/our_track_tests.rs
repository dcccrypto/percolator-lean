//! Our changes to upstream d0ff038d, and the older bugs that we want to see fixed, on the real virtual machine.
//!
//! Our changes: (1) an unpaid gain counts 0 towards initial margin; (2) Op 4 funding is in index units, 1/10,000 of a
//! price unit, in Core and (3) in the OracleAdapter.
//!
//! Every test runs on any set of programs in `build/`. The tests `funding_*` and `credit_*` fail on the programs of
//! d0ff038d. The tests `issue_*` pass on both: the fixes are upstream's. The tests `limit_*` pass on both too, and a
//! pass means that the limit is STILL THERE: they record it, they do not promise it.
use super::*;
use crate::amm::{buy, fill, fill_ix, prop_amm, sell};
use crate::new_market::{market_at, market_without_price, Terms};
use crate::world::*;

const INSUFFICIENT_MARGIN: &str = "Custom(107)";
const ORACLE_STALE: &str = "Custom(106)";
const STALE_POSITION: &str = "Custom(122)";

/// The smallest funding setting a market can have: 1 bps in eight hours.
const SMALL_CAP: u64 = 1 << 32;
const FIVE: u64 = 5 * U;
/// Coins of each side in the funding stories: $500,000 at $5.
const COINS: u64 = 100_000;
/// The slots of the funding stories. In this time the small cap is exactly 10 price units for a $5 token.
const N: u64 = 1_440;

fn send_price(w: &mut World, mkt: Address, price: u64, side: u8, funding: u64) -> Sent {
    let admin = w.admin.insecure_clone();
    w.send(ix_update_oracle(w.core, mkt, admin.pubkey(), price, side, funding), &[&admin])
}

/// The largest funding that Core takes with this price now, in whatever unit the program counts. Nothing is changed.
fn largest(w: &mut World, mkt: Address, price: u64, side: u8) -> u64 {
    let (mut yes, mut no) = (0u64, 1u64 << 40);
    let saved = w.svm.clone();
    send_price(w, mkt, price, side, 0).expect("this price without funding");
    w.svm = saved.clone();
    while no - yes > 1 {
        let mid = yes + (no - yes) / 2;
        if send_price(w, mkt, price, side, mid).is_ok() {
            yes = mid;
        } else {
            no = mid;
        }
        w.svm = saved.clone();
    }
    yes
}

fn market_at_price(w: &mut World, price: u64, terms: &Terms) -> Address {
    let mkt = market_at(&mut w.svm, &w.payer, w.core, w.dex, w.mint, &w.admin, price, terms);
    w.markets.push(mkt);
    mkt
}

/// Ann is long and Bob is short 100,000 coins of a $5 token with the smallest funding cap.
fn five_dollar_market() -> (World, Address, Owner, Owner) {
    let mut w = World::new();
    let terms = Terms { funding_cfg: SMALL_CAP, ..w.terms() };
    let mkt = market_at_price(&mut w, FIVE, &terms);
    let (ann, bob) = (w.owner(100_000 * U), w.owner(100_000 * U));
    w.trade(mkt, &ann, &bob, COINS * U).unwrap();
    (w, mkt, ann, bob)
}

/// Settles everybody and says what Ann and Bob gained.
fn gains(w: &mut World, owners: [&Owner; 2], before: [u64; 2]) -> [i64; 2] {
    w.keeper();
    w.check();
    [0, 1].map(|i| w.money(owners[i]) as i64 - before[i] as i64)
}

/// The funding in a result: what the payer lost and what the receiver got, without the price move.
fn funding_of(gained: [i64; 2], side: u8, price_move: i64) -> (i64, i64) {
    let price_part = price_move * COINS as i64; // of the long
    let long_funding = gained[0] - price_part;
    let short_funding = gained[1] + price_part;
    match side {
        0 => (-long_funding, short_funding), // the longs pay
        _ => (-short_funding, long_funding),
    }
}

/// The story of #406: whoever pays funding cannot escape it by cranking in every slot. Both sides pay in turn, while
/// the price rises or falls by one unit per crank (or all at once). Rounding: each crank loses less than one index
/// unit (1/10,000 of a price unit) per coin, so `N` cranks lose at most `N * coins / 10,000` millionths of a dollar.
#[test]
fn funding_every_slot_costs_as_much_as_one_crank() {
    for side in [0u8, 1] {
        for dir in [1i64, -1] {
            let (mut w, mkt, ann, bob) = five_dollar_market();
            let price = |slots: u64| (FIVE as i64 + dir * slots as i64) as u64;
            let start = w.svm.clone();
            let before = [w.money(&ann), w.money(&bob)];

            w.wait(1);
            let each = largest(&mut w, mkt, price(1), side);
            send_price(&mut w, mkt, price(1), side, each).unwrap();
            for slot in 2..=N {
                w.wait(1);
                send_price(&mut w, mkt, price(slot), side, each).unwrap();
            }
            let gained = gains(&mut w, [&ann, &bob], before);
            let (paid_each, got_each) = funding_of(gained, side, dir * N as i64);

            w.svm = start;
            w.wait(N);
            let all = largest(&mut w, mkt, price(N), side);
            send_price(&mut w, mkt, price(N), side, all).unwrap();
            let gained = gains(&mut w, [&ann, &bob], before);
            let (paid_once, got_once) = funding_of(gained, side, dir * N as i64);

            println!("  [core] side {side} pays, price {dir:+}: every slot {paid_each} (limit {each}), \
                one crank {paid_once} (limit {all}), millionths of a dollar");
            let most_lost = (N * COINS / 10_000) as i64;
            assert!(paid_each > 0 && paid_each >= paid_once - most_lost && paid_each <= paid_once + 1,
                "every slot the payer paid {paid_each}, in one crank {paid_once}");
            assert!(got_each <= paid_each && got_once <= paid_once, "nobody gets more than was paid");
            assert!(paid_each - got_each <= 1 && paid_once - got_once <= 1, "and no less, but for one millionth");
            // the limits, in index units: mark * 100 * slots / 7,200,000, rounded down
            assert_eq!((each, all), (69, 100_000));
        }
    }
}

/// The limit is exact, and the price move takes from the same room. With funding, a long can lose while the price
/// rises.
#[test]
fn funding_one_unit_above_the_limit_is_refused() {
    let (mut w, mkt, ann, bob) = five_dollar_market();
    let before = [w.money(&ann), w.money(&bob)];
    let admin = w.admin.insecure_clone();
    let core = w.core;
    let price = |p: u64, side: u8, f: u64| ix_update_oracle(core, mkt, admin.pubkey(), p, side, f);

    // one slot after the last price: the cap of one slot binds
    w.wait(1);
    w.refused(price(FIVE, 0, 70), &[&admin], "one above the cap of one slot");
    let start = w.svm.clone();
    send_price(&mut w, mkt, FIVE, 0, 69).expect("the cap of one slot, in index units");

    // 1,440 slots: the cap is 100,000 index units
    w.svm = start.clone();
    w.wait(N - 1);
    w.refused(price(FIVE, 0, 100_001), &[&admin], "one above the cap");
    w.refused(price(FIVE, 2, 1), &[&admin], "no third side");
    // the price may move by 0.75%, and the funding gets what the price left of that
    let budget = FIVE * MAX_MOVE_BPS / 10_000;
    w.refused(price(FIVE + budget + 1, 0, 0), &[&admin], "the price alone moves too far");
    w.refused(price(FIVE + budget, 0, 1), &[&admin], "no room is left");
    w.refused(price(FIVE - budget + 3, 1, 30_001), &[&admin], "one above the room of three price units");
    assert_eq!(largest(&mut w, mkt, FIVE - budget + 3, 1), 30_000);
    assert_eq!(largest(&mut w, mkt, FIVE + budget, 0), 0);

    let later = w.svm.clone();
    for side in [0u8, 1] {
        for step in [3i64, -3, 20] {
            w.svm = later.clone();
            let f = 100_000; // 10 price units
            send_price(&mut w, mkt, (FIVE as i64 + step) as u64, side, f).unwrap();
            let gained = gains(&mut w, [&ann, &bob], before);
            let signed = if side == 0 { -(f as i64) } else { f as i64 };
            let long = (step * 10_000 + signed) * COINS as i64 / 10_000;
            println!("  [core] price {step:+}, side {side} pays: long {}, short {}", gained[0], gained[1]);
            assert_eq!(gained, [long, -long], "price {step:+}, side {side}");
        }
    }
}

/// Ann was long and went broke, so the short side was cut: Bob holds 100,000 units for 60,000 contracts. Each unit's
/// charge is rounded up in every crank. Stated rounding: Bob pays at most one index unit per unit and crank more than
/// in one crank.
#[test]
fn funding_on_a_cut_side_is_rounded_up_in_every_crank() {
    let mut w = World::new();
    let terms = Terms { funding_cfg: SMALL_CAP, ..w.terms() };
    let mkt = market_at_price(&mut w, FIVE, &terms);
    w.donate(DEPOSIT_BUFFER, mkt, 20_000 * U);
    let (ann, cat, bob) = (w.owner(21_000 * U), w.owner(100_000 * U), w.owner(100_000 * U));
    w.trade(mkt, &ann, &bob, 40_000 * U).unwrap();
    w.trade(mkt, &cat, &bob, 60_000 * U).unwrap();
    w.prices_without_keeper(&[(mkt, 4_400_000)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    w.keeper();
    assert_eq!(["oiShort", "rawBasisShort"].map(|p| w.of_market(mkt, p) / U), [60_000, 100_000]);
    let mark = w.of_market(mkt, "markPrice");
    let before = w.money(&bob);
    let start = w.svm.clone();

    w.wait(1);
    let each = largest(&mut w, mkt, mark, 1);
    send_price(&mut w, mkt, mark, 1, each).unwrap();
    for _ in 1..N {
        w.wait(1);
        send_price(&mut w, mkt, mark, 1, each).unwrap();
    }
    w.keeper();
    let paid_each = before - w.money(&bob);
    w.svm = start;
    w.wait(N);
    let all = largest(&mut w, mkt, mark, 1);
    send_price(&mut w, mkt, mark, 1, all).unwrap();
    w.keeper();
    let paid_once = before - w.money(&bob);
    let due = each as u128 * N as u128 * 60_000 / 10_000;
    println!("  [core] cut side (60,000 contracts on 100,000 units): every slot {paid_each} (limit {each}), \
        one crank {paid_once} (limit {all}), {due} is what the sent funding asks for");
    assert!(paid_each > 0, "the payer paid {paid_each}");
    assert!(paid_each <= paid_once + N * 100_000 / 10_000);
    assert!(paid_each as u128 >= due);
    w.check();
}

/// The unit has a floor too. One slot's cap for a $0.05 token is below one index unit, so who cranks in every slot
/// still pays nothing; one crank for the whole time pays. The floor is at `mark * rate_bps < 72,000`: $0.072 at
/// 1 bps in eight hours, $0.0072 at 10 bps. (#406 is fixed above it, not below.)
#[test]
fn limit_406_a_very_cheap_token_still_escapes_funding() {
    let mut w = World::new();
    let terms = Terms { funding_cfg: SMALL_CAP, ..w.terms() };
    let mark = 50_000;
    let mkt = market_at_price(&mut w, mark, &terms);
    let (ann, bob) = (w.owner(100_000 * U), w.owner(100_000 * U));
    w.trade(mkt, &ann, &bob, 10_000_000 * U).unwrap(); // $500,000
    let start = w.svm.clone();
    w.wait(1);
    let each = largest(&mut w, mkt, mark, 0);
    w.svm = start;
    w.wait(N);
    let all = largest(&mut w, mkt, mark, 0);
    let before = w.money(&ann);
    send_price(&mut w, mkt, mark, 0, all).unwrap();
    w.keeper();
    let paid_once = before - w.money(&ann);
    println!("  [core] $0.05 token: limit of one slot {each}, of {N} slots {all}; one crank costs {paid_once}");
    assert_eq!(each, 0, "if this is not 0, the limit is gone");
    assert!(paid_once > 0);
}

// ---- the OracleAdapter ----

const ADAPTER_SIZE: usize = 472;

struct Adapter {
    program: Address,
    record: Address,
    authority: Address,
    feed: Address,
    mkt: Address,
}

/// A custom feed: price in E6, no confidence band, published in this slot.
fn publish(w: &mut World, feed: Address, price: u64) {
    let slot = get_slot(&w.svm);
    let mut data = vec![0u8; 32];
    data[0..4].copy_from_slice(b"FEED");
    data[8..16].copy_from_slice(&price.to_le_bytes());
    data[24..32].copy_from_slice(&slot.to_le_bytes());
    let owner = Address::new_from_array([7; 32]);
    w.svm.set_account(feed, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
}

/// A market whose price comes from the adapter, with a custom feed at `price`, after its first crank. The adapter's own
/// funding rate is high, so the market's cap is what binds.
fn adapter_market(w: &mut World, price: u64, terms: &Terms) -> Adapter {
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("oracle_adapter.so")).unwrap();
    let record = Keypair::new();
    let authority = Address::find_program_address(&[b"orac", record.pubkey().as_ref()], &program).0;
    let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, authority, terms);
    w.markets.push(mkt);
    create_prog_acc_at(&mut w.svm, record.pubkey(), &program, ADAPTER_SIZE);
    let feed = Address::new_unique();
    publish(w, feed, price);
    let mut data = vec![0u8; 109]; // [0, no quote, custom feed, .., age @4, confidence @12, funding @20, ..]
    data[4..12].copy_from_slice(&100u64.to_le_bytes());
    data[12..20].copy_from_slice(&100u64.to_le_bytes());
    data[20..28].copy_from_slice(&100u64.to_le_bytes());
    let read = |k| AccountMeta::new_readonly(k, false);
    let accounts = vec![AccountMeta::new(record.pubkey(), true), read(authority), read(w.core), read(mkt), read(feed)];
    w.send(Instruction { program_id: program, accounts, data }, &[&record]).unwrap();
    let a = Adapter { program, record: record.pubkey(), authority, feed, mkt };
    w.wait(1);
    crank(w, &a, price).unwrap();
    a
}

/// The feed publishes, and one transaction records it and cranks. Returns what the adapter sent to Core:
/// (mark, side that pays, funding).
fn crank(w: &mut World, a: &Adapter, price: u64) -> Result<(u64, u8, u64), String> {
    publish(w, a.feed, price);
    let record = Instruction {
        program_id: a.program,
        accounts: vec![AccountMeta::new(a.record, false), AccountMeta::new_readonly(a.feed, false)],
        data: vec![2, 0],
    };
    let crank = Instruction {
        program_id: a.program,
        accounts: vec![
            AccountMeta::new_readonly(a.record, false),
            AccountMeta::new(a.mkt, false),
            AccountMeta::new_readonly(a.authority, false),
            AccountMeta::new_readonly(w.core, false),
        ],
        data: vec![1],
    };
    w.send_all(&[record, crank], &[])?;
    let [sent] = &w.inner[..] else { panic!("{} calls", w.inner.len()) };
    let number = |at: usize| u64::from_le_bytes(sent[at..at + 8].try_into().unwrap());
    Ok((number(1), sent[9], number(10)))
}

fn adapter_story() -> (World, Adapter, Owner, Owner) {
    let mut w = World::new();
    let terms = Terms { funding_cfg: SMALL_CAP, ..w.terms() };
    let a = adapter_market(&mut w, FIVE, &terms);
    let (ann, bob) = (w.owner(100_000 * U), w.owner(100_000 * U));
    w.trade(a.mkt, &ann, &bob, COINS * U).unwrap();
    (w, a, ann, bob)
}

/// The same story through the adapter and a feed. A feed above the mark makes the shorts pay, below it the longs.
/// The feed moves by one unit in every slot, so there is a gap at every crank.
#[test]
fn funding_through_the_adapter_every_slot_costs_as_much_as_one_crank() {
    for dir in [1i64, -1] {
        let (mut w, a, ann, bob) = adapter_story();
        let side = if dir > 0 { 1 } else { 0 };
        let price = |slots: u64| (FIVE as i64 + dir * slots as i64) as u64;
        let start = w.svm.clone();
        let before = [w.money(&ann), w.money(&bob)];

        let mut sent = std::collections::BTreeSet::new();
        for slot in 1..=N {
            w.wait(1);
            let (mark, pays, funding) = crank(&mut w, &a, price(slot)).unwrap();
            assert_eq!(mark, price(slot), "the mark follows the feed");
            sent.insert((pays, funding));
        }
        let gained = gains(&mut w, [&ann, &bob], before);
        let (paid_each, got_each) = funding_of(gained, side, dir * N as i64);

        w.svm = start;
        w.wait(N);
        let (mark, pays, funding) = crank(&mut w, &a, price(N)).unwrap();
        assert_eq!(mark, price(N));
        let gained = gains(&mut w, [&ann, &bob], before);
        let (paid_once, got_once) = funding_of(gained, side, dir * N as i64);

        println!("  [adapter] feed {dir:+}: every slot {paid_each} (sent {sent:?}), one crank {paid_once} \
            (sent side {pays}, {funding}), millionths of a dollar");
        let most_lost = (N * COINS / 10_000) as i64;
        assert!(paid_each > 0 && paid_each >= paid_once - most_lost && paid_each <= paid_once + 1,
            "every slot the payer paid {paid_each}, in one crank {paid_once}");
        assert!(got_each <= paid_each && got_once <= paid_once);
        assert_eq!(sent.into_iter().collect::<Vec<_>>(), [(side, 69)]);
        assert_eq!((pays, funding), (side, 100_000));
    }
}

// ---- credit ----

/// Ann has a paid $30 and a gain of $20 in ETH, of which one of the two losers has paid $10 in. She is long 1 BTC and
/// short 2 ETH at $90, which ask for $27 of initial margin. Upstream lets the paid half of the gain open more.
fn a_winner_who_is_half_paid(w: &mut World, btc: Address, eth: Address) -> (Owner, Owner) {
    let (ann, bob) = (w.owner(40 * U), w.owner(500 * U));
    let (loser1, loser2) = (w.owner(500 * U), w.owner(500 * U));
    w.trade(btc, &ann, &bob, U).unwrap();
    w.trade(eth, &loser1, &ann, U).unwrap();
    w.trade(eth, &loser2, &ann, U).unwrap();
    w.prices_without_keeper(&[(btc, 90 * U), (eth, 90 * U)]);
    w.refresh(loser1.pfl);
    w.refresh(ann.pfl);
    assert_eq!((w.money(&ann), w.of_position(&ann, eth, "posPnl")), (30 * U, 20 * U), "$30 paid, $20 not paid");
    (ann, bob)
}

/// `who` deposits `amount` more.
fn add_money(w: &mut World, who: &Owner, amount: u64) {
    let tok = create_tok_acc(&mut w.svm, &w.mint, &who.kp.pubkey(), amount);
    w.send(w.pay_ix(DEPOSIT, who.pfl, who.kp.pubkey(), tok, amount), &[&who.kp]).unwrap();
}

#[track_caller]
fn refused_with<T: std::fmt::Debug>(result: Result<T, String>, code: &str, why: &str) {
    match result {
        Ok(done) => panic!("{why}: it went through ({done:?})"),
        Err(error) => assert!(error.contains(code), "{why}: {error}"),
    }
}

/// One more BTC asks for $36. Ann has $30 of paid money, so she cannot open (Op 11), until she has $36.
#[test]
fn credit_an_unpaid_gain_opens_no_trade() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob) = a_winner_who_is_half_paid(&mut w, btc, eth);
    let more = w.trade_ix(btc, &ann, &bob, U, 0);
    let r = w.send(more.clone(), &[&ann.kp, &bob.kp]);
    refused_with(r, INSUFFICIENT_MARGIN, "$36 are asked for and $30 are paid");
    add_money(&mut w, &ann, 6 * U - 1);
    let r = w.send(more.clone(), &[&ann.kp, &bob.kp]);
    refused_with(r, INSUFFICIENT_MARGIN, "one millionth is missing");
    add_money(&mut w, &ann, 1);
    w.send(more, &[&ann.kp, &bob.kp]).expect("$36 of paid money");
    assert_eq!(w.units(&ann, btc), 2 * U);
    w.check();
}

/// The same through a matcher (Op 23). The PropAmm asks $90.54, so Ann has $29.46 after the trade and needs $36.
#[test]
fn credit_an_unpaid_gain_opens_no_matcher_trade() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let amm = prop_amm(&mut w, 200 * U, &[btc]);
    let (ann, _bob) = a_winner_who_is_half_paid(&mut w, btc, eth);
    let r = fill(&mut w, &amm, &ann, &[buy(btc, U)]);
    refused_with(r, INSUFFICIENT_MARGIN, "$36 are asked for and $29.46 would be paid");
    add_money(&mut w, &ann, 6_540_000 - 1);
    let r = fill(&mut w, &amm, &ann, &[buy(btc, U)]);
    refused_with(r, INSUFFICIENT_MARGIN, "one millionth is missing");
    add_money(&mut w, &ann, 1);
    fill(&mut w, &amm, &ann, &[buy(btc, U)]).expect("$36 of paid money");
    assert_eq!(w.units(&ann, btc), 2 * U);
    w.check();
}

/// The same for a takeover (Op 15). Tia has a paid $30 and an unpaid gain; taking over Vic's two BTC asks for $36.
#[test]
fn credit_an_unpaid_gain_carries_no_takeover() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (tia, vic, bob) = (w.owner(30 * U), w.owner(20 * U), w.owner(500 * U));
    let (loser1, loser2) = (w.owner(500 * U), w.owner(500 * U));
    w.trade(btc, &vic, &bob, 2 * U).unwrap();
    w.trade(eth, &loser1, &tia, U).unwrap();
    w.trade(eth, &loser2, &tia, U).unwrap();
    w.prices_without_keeper(&[(btc, 90 * U), (eth, 90 * U)]);
    w.refresh(loser1.pfl);
    w.refresh(tia.pfl);
    w.refresh(vic.pfl);
    assert_eq!((w.money(&tia), w.of_position(&tia, eth, "posPnl")), (30 * U, 20 * U));
    assert_eq!(w.money(&vic), 0);
    let r = w.takeover(btc, &vic, &tia);
    refused_with(r, INSUFFICIENT_MARGIN, "$36 are asked for and $30 are paid");
    add_money(&mut w, &tia, 6 * U - 1);
    let r = w.takeover(btc, &vic, &tia);
    refused_with(r, INSUFFICIENT_MARGIN, "one millionth is missing");
    add_money(&mut w, &tia, 1);
    w.takeover(btc, &vic, &tia).expect("$36 of paid money");
    assert_eq!(w.units(&tia, btc), 2 * U);
    w.check();
}

// ---- #389 and #404: no way out at an old price ----

/// The same owner opens one more portfolio and pays `money` in.
fn second_portfolio(w: &mut World, of: &Owner, money: u64) -> Owner {
    let kp = of.kp.insecure_clone();
    let pfl = create_prog_acc_kp(&mut w.svm, &w.core, size("Portfolio") + MAX_LEGS * size("Leg"));
    w.send(w.new_portfolio_ix(pfl.pubkey(), kp.pubkey()), &[&pfl, &kp]).unwrap();
    w.portfolios.push(pfl.pubkey());
    let tok = create_tok_acc(&mut w.svm, &w.mint, &kp.pubkey(), money);
    let o = Owner { kp, tok, pfl: pfl.pubkey() };
    w.send(w.pay_ix(DEPOSIT, o.pfl, o.kp.pubkey(), o.tok, money), &[&o.kp]).unwrap();
    o
}

/// Alice has $5,000 and is long 100 at $100 in market A, against Bob. B is another, new market.
fn alice_in_a() -> (World, Address, Address, Owner, Owner) {
    let mut w = World::new();
    let (a, b) = (w.market(), w.market());
    let (alice, bob) = (w.owner(5_000 * U), w.owner(100_000 * U));
    w.trade(a, &alice, &bob, 100 * U).unwrap();
    (w, a, b, alice, bob)
}

/// A's last price is `age` slots old (the market allows 50), B's price is new.
fn let_a_grow_old(w: &mut World, a: Address, b: Address, age: u64) {
    let last = w.of_market(a, "lastOracleSlot");
    set_slot(&mut w.svm, last + age);
    w.price(b, PRICE);
}

/// A's real price of $70 arrives. Alice pays her $3,000 and Bob gets them.
fn alice_pays_in_full(mut w: World, a: Address, alice: &Owner, bob: &Owner) {
    let before = [w.money(alice), w.money(bob)];
    w.prices_without_keeper(&[(a, 70 * U)]);
    w.refresh(alice.pfl);
    w.refresh(bob.pfl);
    assert_eq!([before[0] - w.money(alice), w.money(bob) - before[1]], [3_000 * U; 2]);
    w.check();
}

/// #389: with a price one slot too old, no money leaves a portfolio with an open position, also not after a refresh.
#[test]
fn issue_389_no_cash_out_at_an_old_price() {
    let (mut w, a, b, alice, bob) = alice_in_a();
    let_a_grow_old(&mut w, a, b, MAX_STALENESS);
    let saved = w.svm.clone();
    w.withdraw(&alice, U).expect("exactly as old as allowed");
    w.svm = saved;
    w.wait(1);
    refused_with(w.withdraw(&alice, 3_980 * U), STALE_POSITION, "one slot too old");
    let ixs = [w.whole_portfolio_ix(vec![10], alice.pfl),
        w.pay_ix(WITHDRAW, alice.pfl, alice.kp.pubkey(), alice.tok, 1)];
    refused_with(w.send_all(&ixs, &[&alice.kp]), STALE_POSITION, "one millionth, after a refresh");
    alice_pays_in_full(w, a, &alice, &bob);
}

/// #404: Alice owns a second portfolio with $20. While both are flat against each other in B at a young price, two
/// signed closing trades at a far price would move $3,980 to it. With A's price too old the paying side is refused.
/// Opening that pair then, and selling to a matcher, are refused too.
#[test]
fn issue_404_no_exit_by_trades_against_an_own_portfolio() {
    let (mut w, a, b, alice, bob) = alice_in_a();
    let p2 = second_portfolio(&mut w, &alice, 20 * U);
    let flat = w.svm.clone();

    // the pair is opened too late: refused
    let_a_grow_old(&mut w, a, b, MAX_STALENESS + 1);
    let open = w.trade_ix(b, &p2, &alice, 2 * U, 0);
    refused_with(w.send(open, &[&alice.kp]), ORACLE_STALE, "to open while A is old");

    // the pair is opened in time, and closed late
    w.svm = flat;
    w.trade(b, &p2, &alice, 2 * U).unwrap();
    let close = w.trade_ix(b, &alice, &p2, U, 2_090 * U); // Alice buys back at $2,090: she pays $1,990
    let young = w.svm.clone();
    let_a_grow_old(&mut w, a, b, MAX_STALENESS);
    w.send_all(&[close.clone(), close.clone()], &[&alice.kp]).expect("with a young price this is just a trade");
    assert_eq!(w.money(&p2), 4_000 * U);
    w.svm = young;
    let_a_grow_old(&mut w, a, b, MAX_STALENESS + 1);
    refused_with(w.send_all(&[close.clone(), close.clone()], &[&alice.kp]), ORACLE_STALE, "two closing trades");
    refused_with(w.send(close, &[&alice.kp]), ORACLE_STALE, "one closing trade");
    assert_eq!(w.money(&p2), 20 * U);
    alice_pays_in_full(w, a, &alice, &bob);
}

/// The same through Op 23: Alice closes in B against a matcher, at its price, which costs her money.
#[test]
fn issue_404_no_exit_through_a_matcher() {
    let (mut w, a, b, alice, bob) = alice_in_a();
    let amm = prop_amm(&mut w, 1_000 * U, &[b]);
    fill(&mut w, &amm, &alice, &[buy(b, 5 * U)]).unwrap();
    let_a_grow_old(&mut w, a, b, MAX_STALENESS + 1);
    let ix = fill_ix(&w, &amm, &alice, &[sell(b, 5 * U)]);
    refused_with(w.send(ix, &[&alice.kp]), ORACLE_STALE, "a sale below the mark while A is old");
    alice_pays_in_full(w, a, &alice, &bob);
}

/// Known limit (#389): closing at the market's own price stays possible at any age ("at the mark one can always get
/// out"). Alice opened an own pair while the price was young; later her position goes to the short side of that pair at
/// the old price, and both rich portfolios leave. Bob can only get what the third one holds.
#[test]
fn limit_389_close_at_the_mark_against_an_own_pair() {
    let mut w = World::new();
    let (a, b) = (w.market(), w.market());
    let (alice, bob) = (w.owner(5_000 * U), w.owner(100_000 * U));
    let (p2, p3) = (second_portfolio(&mut w, &alice, 1_100 * U), second_portfolio(&mut w, &alice, 1_100 * U));
    w.trade(a, &alice, &bob, 100 * U).unwrap();
    let pair = w.trade_ix(a, &p3, &p2, 100 * U, 0);
    w.send(pair, &[&alice.kp]).unwrap();
    let_a_grow_old(&mut w, a, b, MAX_STALENESS + 1);
    let swap = w.trade_ix(a, &p2, &alice, 100 * U, 0);
    w.send(swap, &[&alice.kp]).expect("a close at the mark needs no young price");
    w.withdraw(&alice, 5_000 * U).expect("she has no position any more");
    w.withdraw(&p2, 1_100 * U).unwrap();
    let before = w.money(&bob);
    w.prices_without_keeper(&[(a, 70 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], p3.pfl), &[]).unwrap();
    w.refresh(bob.pfl);
    let paid = w.money(&bob) - before;
    println!("  [core] own pair: Alice took $6,100 out at the old price; Bob won $3,000 and has ${} paid, market {}",
        paid / U, w.of_market(a, "status"));
    assert!(paid < 3_000 * U, "if Bob is paid in full, the limit is gone");
}

// ---- #405: a price step that rounds to 0 ----

const LIVE_MOVE: u64 = 5;

/// Core: a $0.001 token and 5 bps per slot. The allowed step is 0, so the price cannot move at all, and the old price
/// still counts as fresh: nobody can wind the market down.
#[test]
fn limit_405_core_keeps_a_cheap_price_young_that_cannot_move() {
    let mut w = World::new();
    let terms = Terms { max_move_bps: LIVE_MOVE, ..w.terms() };
    let mkt = market_at_price(&mut w, 1_000, &terms);
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(mkt, &ann, &bob, 1_000 * U).unwrap();
    for _ in 0..3 {
        w.wait(MAX_STALENESS);
        refused_with(send_price(&mut w, mkt, 999, 0, 0), "Custom(104)", "one millionth of a dollar is too far");
        refused_with(send_price(&mut w, mkt, 1_001, 0, 0), "Custom(104)", "one up is too far");
        send_price(&mut w, mkt, 1_000, 0, 0).expect("the same price again");
    }
    w.refused(w.market_ix(START_WIND_DOWN, mkt), &[], "the price is young");
    w.trade(mkt, &ann, &bob, U).expect("and people still trade on it");
}

/// Adapter, #405 fixed: a token falls from $0.01 to $0.001. The mark follows down to $0.001999, where 5 bps round to 0.
/// From there a crank that cannot move the mark is refused, so the old price is not made fresh, and trades stop.
/// Before the fix every such crank succeeded and people traded at twice the feed's price.
#[test]
fn issue_405_adapter_refuses_a_crank_that_cannot_move() {
    let mut w = World::new();
    let terms = Terms { max_move_bps: LIVE_MOVE, ..w.terms() };
    let a = adapter_market(&mut w, 10_000, &terms);
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(a.mkt, &ann, &bob, 1_000 * U).unwrap();
    let mut cranks = 0;
    let mut mark = 10_000;
    while mark > 1_999 {
        w.wait(2);
        mark = crank(&mut w, &a, 1_000).unwrap().0;
        cranks += 1;
        assert!(cranks < 10_000);
    }
    let last = w.of_market(a.mkt, "lastOracleSlot");
    for _ in 0..20 {
        w.wait(MAX_STALENESS / 10);
        refused_with(crank(&mut w, &a, 1_000), "Custom(104)", "a crank that cannot move");
    }
    assert_eq!(w.of_market(a.mkt, "lastOracleSlot"), last, "the old price is not made young");
    assert!(w.trade(a.mkt, &ann, &bob, U).is_err(), "no trade at $0.001999, while the feed says $0.001");
    println!("  [adapter] mark $0.001999 after {cranks} cranks, then refused");
}

// ---- #412: the funding of the wait ----

/// The adapter measures the gap at the crank and charges it for the whole time since the last one. An extra crank at an
/// unchanged price, which anybody may send, ends that time without charging. Here Bob (short) is about to pay.
#[test]
fn limit_412_an_extra_crank_forgives_the_wait() {
    let (mut w, a, ann, bob) = adapter_story();
    let start = w.svm.clone();
    let before = [w.money(&ann), w.money(&bob)];
    w.wait(N);
    let (_, side, funding) = crank(&mut w, &a, FIVE + 1).unwrap();
    let (paid, _) = funding_of(gains(&mut w, [&ann, &bob], before), 1, 1);

    w.svm = start;
    w.wait(N - 1);
    assert_eq!(crank(&mut w, &a, FIVE).unwrap(), (FIVE, 0, 0), "an unchanged price charges nothing");
    w.wait(1);
    let (_, _, late) = crank(&mut w, &a, FIVE + 1).unwrap();
    let (paid_late, _) = funding_of(gains(&mut w, [&ann, &bob], before), 1, 1);
    println!("  [adapter] one crank after the wait: sent {funding} to side {side}, cost {paid}; with an extra crank \
        just before: sent {late}, cost {paid_late}");
    assert!(paid > 0 && paid_late * 100 < paid, "if both cost the same, the limit is gone");
}

// ---- #408: fees of a market whose target token is expensive ----

/// The fees of a market with a 0.2% trade fee are auctioned for a token. The auction starts at `rate`, never goes below
/// `lowest`, and the token is worth `fair` atoms per million quote atoms. Each epoch has new fees of about $40, and an
/// honest bidder bids when the reserve is below the market price. Returns (paid to the bidder, left in the module).
fn auctions(rate: u64, lowest: u64, fair: u64) -> (u64, u64) {
    let mut w = World::new();
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("reward_module.so")).unwrap();
    let config = create_prog_acc_kp(&mut w.svm, &program, REW_SIZE);
    let cfg = config.pubkey();
    let authority = Address::find_program_address(&[b"rewm", cfg.as_ref()], &program).0;
    let terms = Terms { trade_fee_bps: 20, reward_recipient: authority, ..w.terms() };
    let mkt = w.market_with(&terms);
    let (ann, bob) = (w.owner(10_000 * U), w.owner(10_000 * U));
    let bidder = Keypair::new();
    w.svm.airdrop(&bidder.pubkey(), 10_000_000_000).unwrap();
    let target = Address::new_unique();
    let data = make_spl_mint(6, u64::MAX / 4, &bidder.pubkey());
    let owner = TOKEN_PROGRAM_ID;
    w.svm.set_account(target, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
    let quote = create_tok_acc(&mut w.svm, &w.mint, &authority, 0);
    let escrow = create_tok_acc(&mut w.svm, &target, &authority, 0);
    let source = create_tok_acc(&mut w.svm, &target, &bidder.pubkey(), u64::MAX / 8);
    let paid = create_tok_acc(&mut w.svm, &w.mint, &bidder.pubkey(), 0);

    let rw = |k| AccountMeta::new(k, false);
    let ro = |k| AccountMeta::new_readonly(k, false);
    let call = |data: Vec<u64>, op: u8, accounts: Vec<AccountMeta>| Instruction {
        program_id: program,
        accounts,
        data: [vec![op], data.iter().flat_map(|n| n.to_le_bytes()).collect()].concat(),
    };
    let init = call(vec![32, 1_000, rate, lowest], 0, vec![AccountMeta::new(cfg, true), ro(w.core), ro(w.dex), ro(mkt),
        ro(authority), ro(w.mint), ro(quote), ro(target), ro(escrow), ro(TOKEN_PROGRAM_ID)]);
    w.send(init, &[&config]).unwrap();

    for _ in 0..20 {
        w.price(mkt, PRICE);
        w.trade(mkt, &ann, &bob, 100 * U).unwrap();
        w.trade(mkt, &bob, &ann, 100 * U).unwrap();
        let epoch = create_prog_acc_kp(&mut w.svm, &program, EPOCH_SIZE);
        let start = call(vec![], 1, vec![rw(cfg), AccountMeta::new(epoch.pubkey(), true), rw(w.dex), rw(mkt),
            ro(authority), ro(w.mint), rw(w.vault), rw(quote), ro(TOKEN_PROGRAM_ID), ro(w.core)]);
        w.send(start, &[&epoch]).unwrap();
        let pot = token_amount(&w.svm, &quote) - read_u64(&w.svm, &cfg, 336) - read_u64(&w.svm, &cfg, 344);
        let reserve = (pot as u128 * read_u64(&w.svm, &cfg, 312) as u128).div_ceil(1_000_000) as u64;
        let bid = (pot as u128 * fair as u128 / 1_000_000) as u64;
        let bid = bid.saturating_sub(reserve);
        let receipt = create_prog_acc_kp(&mut w.svm, &program, BID_SIZE);
        if bid > 0 {
            let ix = call(vec![bid], 2, vec![ro(cfg), rw(epoch.pubkey()), AccountMeta::new(receipt.pubkey(), true),
                AccountMeta::new_readonly(bidder.pubkey(), true), rw(source), rw(escrow), rw(target),
                ro(TOKEN_PROGRAM_ID)]);
            w.send(ix, &[&receipt, &bidder]).unwrap();
        }
        w.wait(32);
        let settle = call(vec![], 3, vec![rw(cfg), rw(epoch.pubkey()), ro(authority), rw(escrow), rw(target),
            ro(TOKEN_PROGRAM_ID)]);
        w.send(settle, &[]).unwrap();
        if bid > 0 {
            let claim = call(vec![], 4, vec![rw(cfg), ro(epoch.pubkey()), rw(receipt.pubkey()),
                AccountMeta::new(bidder.pubkey(), true), ro(authority), rw(quote), rw(paid), ro(w.mint),
                ro(TOKEN_PROGRAM_ID)]);
            w.send(claim, &[&bidder]).unwrap();
        }
    }
    (token_amount(&w.svm, &paid), token_amount(&w.svm, &quote))
}

/// #408: a token like gold ($4,400, 6 decimals: a fair rate of 227), auction started at 1,000. With a lowest rate of 1
/// the rate falls until the bidder comes, and the fees are spent. A creator who sets the lowest rate to the starting
/// rate gets the old bug: nothing is ever spent. So a client must not default the lowest rate to the starting rate.
#[test]
fn issue_408_a_low_lowest_rate_spends_the_fees() {
    let (paid, left) = auctions(1_000, 1, 227);
    println!("  [reward] lowest 1: paid ${:.2}, left ${:.2}", paid as f64 / 1e6, left as f64 / 1e6);
    assert!(paid > 7 * left, "paid {paid}, left {left}");
    let (paid, left) = auctions(1_000, 1_000, 227);
    println!("  [reward] lowest = start: paid ${:.2}, left ${:.2}", paid as f64 / 1e6, left as f64 / 1e6);
    assert!(paid == 0 && left > 0);
}
