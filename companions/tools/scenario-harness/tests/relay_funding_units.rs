//! FeedRelay counts funding in Core's K units (1/10,000 price unit), so how often a relay market is cranked does not decide how much funding it pays.
//! Until this fix the relay counted whole price units: at $0.10 a crank every 30 slots paid nothing (first two tests: council repros, both red on relay 0aff61bf).
use scenario_harness::addons::feedrelay::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};

const CARRY: usize = 336; // RelayCfg.fundCarry
const DEN: i128 = 7_200_000; // price * rate * slots per K unit

struct Paid { k: i128, landed: u64, carry: i128, due: i128 }

fn relay(sc: &mut Scenario, price: u64, name: &str) -> FeedRelayStack {
    let mp = MarketParams { init_price: price, funding_cfg: 500 | (5 << 32), max_oi: 10_000_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: 100,
        max_staleness: 1_500, ..Default::default() };
    let fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams::default(), mp);
    let (a, b) = (sc.w.user(&format!("a{name}"), 10_000), sc.w.user(&format!("b{name}"), 10_000));
    sc.w.deposit(a, 5_000).unwrap();
    sc.w.deposit(b, 5_000).unwrap();
    sc.w.trade(fr.market, a, b, TRADE_OPEN, 1_000 * POS_SCALE * POS_SCALE / price).unwrap(); // $1,000 a side
    fr
}

/// Longs owe 5 bps per 8 h (base rate = cap). The source alternates between `price` and `price + jump_bp`; one crank every `every` slots.
/// `k`: K units the longs paid. `due`: what they owe for the time up to the last landed crank, over `DEN`.
fn paid(sc: &mut Scenario, fr: &mut FeedRelayStack, jump_bp: u64, slots: u64, every: u64) -> Paid {
    let m = fr.market;
    let price = sc.w.mkt_u64(m, MKT_MARK_PRICE);
    let side = |sc: &Scenario, off| sc.w.mkt_u64(m, off) as i64 as i128;
    let (l0, s0, c0) = (side(sc, MKT_K_LONG), side(sc, MKT_K_SHORT), fr.cfg_state(&sc.w));
    let mut due = c0.fund_carry as i128;
    for i in 1..=slots / every {
        let (mark, last, n) = (sc.w.mkt_u64(m, MKT_MARK_PRICE), sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT), fr.cfg_state(&sc.w).crank_count);
        sc.w.warp(every);
        let p = if i % 2 == 1 { price + price * jump_bp / 10_000 } else { price };
        fr.set_feed_price(&mut sc.w, p, p / 2_500);
        fr.crank(&mut sc.w).unwrap();
        if fr.cfg_state(&sc.w).crank_count > n { due += mark as i128 * 500 * (sc.w.slot() - last) as i128; }
    }
    let moved = (sc.w.mkt_u64(m, MKT_MARK_PRICE) as i128 - price as i128) * 10_000;
    let k = moved - (side(sc, MKT_K_LONG) - l0);
    let c = fr.cfg_state(&sc.w);
    sc.expect_eq("the shorts receive what the longs pay", side(sc, MKT_K_SHORT) - s0 + moved, k);
    sc.expect_eq("the relay's own total is the same amount", (c.cum_fund_k - c0.cum_fund_k) as i128, k);
    Paid { k, landed: c.crank_count - c0.crank_count, carry: c.fund_carry as i128, due }
}

/// Paid plus carried is price x rate x time, to the last unit, at any crank spacing; and at most one K unit per landed crank waits in the carry.
fn check(sc: &mut Scenario, name: &str, p: &Paid) {
    println!("[relay-units] {name}: paid {} of {} K, {} landed, carry {} K", p.k, p.due / DEN, p.landed, p.carry / DEN);
    sc.expect_eq(&format!("{name}: paid + carry = owed"), p.k * DEN + p.carry, p.due);
    sc.expect(&format!("{name}: at most 1 K unit per crank open"), p.carry <= (p.landed as i128 + 1) * DEN, format!("carry {} K, {} landed", p.carry / DEN, p.landed));
}

#[test]
fn flat_price_pays_the_same_at_any_crank_spacing() {
    run("relay-units-flat", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for price in [1_000u64, 100_000, 5_000_000, 58_000_000] {
            for every in [1u64, 30, 100, 1_450] {
                let name = format!("${} every {every}", price as f64 / 1e6);
                let mut fr = relay(sc, price, &name);
                let p = paid(sc, &mut fr, 0, 7_200, every);
                check(sc, &name, &p);
            }
        }
    });
}

/// A source that moves 6 bp at each crank (largest step 100 bps). The old relay paid nothing at $1 with a crank every slot or every 100 slots, and nothing at $58 every slot.
#[test]
fn a_moving_price_pays_the_same_at_any_crank_spacing() {
    run("relay-units-moving", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for price in [1_000_000u64, 58_000_000] {
            for every in [1u64, 100, 200] {
                let name = format!("${} moving 6 bp every {every}", price as f64 / 1e6);
                let mut fr = relay(sc, price, &name);
                let p = paid(sc, &mut fr, 6, 18_000, every);
                check(sc, &name, &p);
            }
        }
    });
}

/// The stored carry means the same before and after the upgrade (price x rate x slots), so a relay upgraded in place still owes what the old one owed.
#[test]
fn carry_of_the_old_relay_survives_an_upgrade() {
    run("relay-units-upgrade", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let mut fr = relay(sc, 58_000_000, "u");
        // 0.9 of a price unit left over by the whole-unit relay (a remainder over 72e9): 9,000 K.
        let mut acc = sc.w.svm.get_account(&fr.cfg).unwrap();
        acc.data[CARRY..CARRY + 8].copy_from_slice(&64_800_000_000u64.to_le_bytes());
        sc.w.svm.set_account(fr.cfg, acc).unwrap();
        let p = paid(sc, &mut fr, 0, 300, 10);
        println!("[relay-units] upgrade: paid {} K, {} landed, carry {} K", p.k, p.landed, p.carry / DEN);
        sc.expect_eq("paid + carry = owed, the old carry included", p.k * DEN + p.carry, p.due);
        sc.expect("the crank pays", p.k > 0 && p.landed > 0, format!("{} K", p.k));
    });
}
