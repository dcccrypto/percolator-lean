//! FeedRelay counts funding in Core's K units (1/10,000 price unit), so how often a relay market is cranked does not decide how much funding it pays.
//! Until this fix the relay counted whole price units: at $0.10 a crank every 30 slots paid nothing (first two tests: council repros, both red on relay 0aff61bf).
use scenario_harness::addons::feedrelay::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};

const CARRY: usize = 336; // RelayCfg.fundCarry
const DEN: i128 = 7_200_000; // price * rate * slots per K unit

struct Paid { k: i128, landed: u64, carry: i128, due: i128 }

fn relay(sc: &mut Scenario, price: u64, name: &str) -> FeedRelayStack { relay_with(sc, price, 100, 1_500, name) }

fn relay_with(sc: &mut Scenario, price: u64, max_move: u64, stale: u64, name: &str) -> FeedRelayStack {
    let mp = MarketParams { init_price: price, funding_cfg: 500 | (5 << 32), max_oi: 10_000_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: max_move,
        max_staleness: stale, ..Default::default() };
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

/// Limit 7 of `docs/funding-known-limits.md`. With the rate at the cap a later update has no room for the fraction Core rounds off, so it is lost once the carry is full:
/// at most one K unit per landed crank. The relay waits for a better spacing, except when the source moves more than 5 bp or the largest step is under 2 price units.
#[test]
fn limit_7_rate_at_the_cap() {
    run("relay-limit-7", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for (price, max_move, jump, every, want) in [(10_000u64, 100u64, 6u64, 1u64, 0i128), (28_000, 100, 6, 1, 9_000), (100_000, 100, 6, 1, 54_000), (1_000_000, 100, 6, 1, 621_000), (9_900, 2, 0, 2, 5_400), (10_000, 2, 0, 2, 6_231)] {
            let name = format!("${} move {max_move} jump {jump} bp every {every}", price as f64 / 1e6);
            let mut fr = relay_with(sc, price, max_move, 300, &name);
            let p = paid(sc, &mut fr, jump, 9_000, every);
            let (due, lost) = (p.due / DEN, (p.due - p.carry) / DEN - p.k);
            println!("[relay-units] {name}: paid {} of {due} K, {} landed, carry {} K, lost {lost} K", p.k, p.landed, p.carry / DEN);
            sc.expect_eq(&format!("{name}: paid"), p.k, want);
            sc.expect(&format!("{name}: at most 1 K unit lost per crank"), lost <= p.landed as i128, format!("{lost} K, {} landed", p.landed));
        }
    });
}

/// The first crank of the new relay cuts a carry of the old one to its own limit. That costs at most one price unit (10,000 K), once; at $58 nothing (test above).
#[test]
fn upgrade_cuts_at_most_one_price_unit() {
    run("relay-units-upgrade-low", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for (price, want) in [(10_000u64, 9_827i128), (100_000, 8_895)] {
            let mut fr = relay_with(sc, price, 100, 300, &format!("low{price}"));
            set_carry(sc, &fr, 9_930 * DEN as u64);
            let p = paid(sc, &mut fr, 0, 300, 10);
            let lost = (p.due - p.carry) / DEN - p.k;
            println!("[relay-units] upgrade at {price}: paid {} K, carry {} K, lost {lost} K", p.k, p.carry / DEN);
            sc.expect_eq(&format!("price {price}: lost of the old carry"), lost, want);
            sc.expect("less than one price unit", lost < 10_000, format!("{lost} K"));
        }
    });
}

fn set_carry(sc: &mut Scenario, fr: &FeedRelayStack, v: u64) {
    let mut acc = sc.w.svm.get_account(&fr.cfg).unwrap();
    acc.data[CARRY..CARRY + 8].copy_from_slice(&v.to_le_bytes());
    sc.w.svm.set_account(fr.cfg, acc).unwrap();
}

/// $144 at 5 bps per 8 h: exactly one price unit of funding per slot. A crank after two slots keeps exactly two units of its price step for it, also when the carry is larger than the cap; one K unit more needs a third.
#[test]
fn the_reserve_is_the_funding_rounded_up() {
    run("relay-units-reserve", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for (price, carry, kept) in [(144_000_000u64, 0u64, 2u64), (144_000_000, 30_000, 2), (144_010_000, 0, 3), (143_999_999, 0, 2)] {
            let mut fr = relay(sc, price, &format!("r{price}{carry}"));
            set_carry(sc, &fr, carry * DEN as u64);
            sc.w.warp(2);
            let step = price * 100 / 10_000;
            fr.set_feed_price(&mut sc.w, price + step, 0);
            fr.crank(&mut sc.w).unwrap();
            sc.expect_eq(&format!("price {price}, carry {carry} K: units of the step kept for funding"), price + step - fr.mark(&sc.w), kept);
            sc.expect_eq("and paid", fr.cfg_state(&sc.w).cum_fund_k, price * 1_000 / 7_200_000);
        }
    });
}

/// A very high price and the largest cap: the carry stops at 2^27 price units, whatever is owed.
#[test]
fn the_carry_stops_at_its_limit() {
    run("relay-units-carry-limit", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let price = 600_000_000_000u64;
        let mp = MarketParams { init_price: price, funding_cfg: 1_000 << 32, max_oi: 10_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: 100, max_staleness: 1_500, ..Default::default() };
        let mut fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams::default(), mp);
        let (a, b) = (sc.w.user("ca", 100_000), sc.w.user("cb", 100_000));
        sc.w.deposit(a, 50_000).unwrap();
        sc.w.deposit(b, 50_000).unwrap();
        sc.w.trade(fr.market, a, b, TRADE_OPEN, POS_SCALE / 100).unwrap();
        let limit = (1u64 << 27) * 10_000 * DEN as u64;
        for (carry, want) in [(limit, limit), (limit + 7, limit + 7), (limit + DEN as u64, limit), (limit + 9_999 * DEN as u64, limit)] {
            set_carry(sc, &fr, carry);
            sc.w.warp(10);
            let far = fr.mark(&sc.w) * 3 / 2;
            fr.set_feed_price(&mut sc.w, far, 0); // the price takes the whole step, nothing is paid
            fr.crank(&mut sc.w).unwrap();
            sc.expect_eq(&format!("carry {carry}: kept"), fr.cfg_state(&sc.w).fund_carry, want);
        }
    });
}

/// A negative premium: the shorts pay, and a market that empties afterwards still takes its cranks.
#[test]
fn shorts_pay_a_negative_premium() {
    run("relay-units-shorts-pay", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let mp = MarketParams { init_price: 58_000_000, funding_cfg: 5 << 32, max_oi: 10_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: 100, max_staleness: 1_500, ..Default::default() };
        let mut fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams { mult_bps: 10_000, ..Default::default() }, mp);
        let m = fr.market;
        let (a, b) = (sc.w.user("sa", 10_000), sc.w.user("sb", 10_000));
        sc.w.deposit(a, 5_000).unwrap();
        sc.w.deposit(b, 5_000).unwrap();
        sc.w.trade(m, a, b, TRADE_OPEN, POS_SCALE).unwrap();
        let mkt = sc.w.mkt(m);
        let mut acc = sc.w.svm.get_account(&mkt).unwrap();
        acc.data[352..360].copy_from_slice(&((1u64 << 62) - 800).to_le_bytes()); // premiumEwma, -8 bps
        sc.w.svm.set_account(mkt, acc).unwrap();
        let k = |sc: &Scenario| [MKT_K_LONG, MKT_K_SHORT].map(|o| sc.w.mkt_u64(m, o) as i64);
        let k0 = k(sc);
        for _ in 0..3 {
            sc.w.warp(30);
            fr.set_feed_price(&mut sc.w, 58_000_000, 0);
            fr.crank(&mut sc.w).unwrap();
        }
        let k1 = k(sc);
        sc.expect_eq("90 slots: (longs, shorts)", (k1[0] - k0[0], k1[1] - k0[1]), (362_499, -362_499));
        sc.w.trade(m, a, b, TRADE_CLOSE, POS_SCALE).unwrap();
        for p in [58_000_000u64, 60_000_000] {
            sc.w.warp(30);
            fr.set_feed_price(&mut sc.w, p, 0);
            fr.crank(&mut sc.w).unwrap();
            sc.expect_eq("the empty market takes the source price", fr.mark(&sc.w), p);
        }
    });
}

/// Limit 9 on a relay market. The longs were reduced to 1/10, 1/100 or 1/1000 by a bankruptcy (state words injected) and owe the cap. Core rounds up per raw unit on every paying crank,
/// so the relay sends a whole number of K units per raw unit and carries the rest: the longs pay at most what is due at their rate (price / 16 at the cap), and the shorts get what they pay.
/// K units per unit of open interest over 900 slots. With a quiet source the relay waits until something can be charged; with a jumping one (a crank lands every slot) a cheap market pays nothing.
#[test]
fn limit_9_a_reduced_side_on_a_relay_market() {
    run("relay-limit-9", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        sc.w.auto_check = false;
        for (price, r, jump, rate, want) in [
            (30_000u64, 10u64, 6u64, 500u64, (0i64, 0i64)), (30_000, 10, 0, 500, (-1_500, 1_500)), (30_000, 100, 6, 500, (0, 0)), (30_000, 100, 0, 500, (-1_800, 1_800)), (17_742, 10, 0, 500, (-890, 890)), (1_000_000, 10, 6, 500, (-54_000, 54_000)), (1_000_000, 10, 0, 500, (-62_100, 62_100)),
            (58_000_000, 10, 6, 500, (-3_622_500, 3_622_500)), (58_000_000, 1_000, 6, 500, (-3_600_000, 3_600_000)), (58_000_000, 1_000, 0, 500, (-3_600_000, 3_600_000)),
            (58_000_000, 1_000, 6, 300, (-2_175_000, 2_175_000)), (1_000_000, 100, 0, 300, (-37_500, 37_500)), // a rate below the cap: 3 bps per 8 h
        ] {
            let name = format!("${} 1/{r} jump {jump} bp rate {rate}", price as f64 / 1e6);
            let mut fr = relay_with(sc, price, 100, 300, &name);
            let (m, mkt) = (fr.market, sc.w.mkt(fr.market));
            let mut a = sc.w.svm.get_account(&mkt).unwrap();
            for (off, v) in [(MKT_OI_LONG, POS_SCALE), (MKT_OI_SHORT, POS_SCALE), (MKT_RAW_BASIS_LONG, r * POS_SCALE), (MKT_RAW_BASIS_SHORT, POS_SCALE)] {
                a.data[off..off + 8].copy_from_slice(&v.to_le_bytes());
            }
            a.data[344..352].copy_from_slice(&(rate | (5 << 32)).to_le_bytes()); // fundingCfg
            sc.w.svm.set_account(mkt, a).unwrap();
            let k = |sc: &Scenario| [MKT_K_LONG, MKT_K_SHORT].map(|o| sc.w.mkt_u64(m, o) as i64);
            let k0 = k(sc);
            for i in 1..=900 {
                sc.w.warp(1);
                fr.set_feed_price(&mut sc.w, if i % 2 == 1 { price + price * jump / 10_000 } else { price }, price / 2_500);
                fr.crank(&mut sc.w).unwrap();
            }
            let (d, moved) = (k(sc), (fr.mark(&sc.w) as i64 - price as i64) * 10_000);
            let due = (price * rate * 900 / 7_200_000) as i64;
            println!("[relay-units] limit 9 {name}: longs {}, shorts {}, due {due}, moved {moved}, landed {}", (d[0] - k0[0]) * r as i64, d[1] - k0[1], fr.cfg_state(&sc.w).crank_count);
            sc.expect(&format!("{name}: at most what is due"), (k0[0] - d[0]) * r as i64 <= due, "");
            sc.expect_eq(&format!("{name}: (longs, shorts)"), ((d[0] - k0[0]) * r as i64, d[1] - k0[1]), want);
        }
    });
}
