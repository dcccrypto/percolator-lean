//! FeedRelay counts funding in Core's K units (1/10,000 price unit), so how often a relay market is cranked does not decide how much funding it pays.
//! Until this fix the relay counted whole price units: at $0.10 a crank every 30 slots paid nothing (first two tests: council repros, both red on relay 0aff61bf).
use scenario_harness::addons::feedrelay::*;
use scenario_harness::addons::pushfeed::Rng;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::UserId;
use solana_signer::Signer;

const CARRY: usize = 336; // RelayCfg.fundCarry
const DEN: i128 = 7_200_000; // price * rate * slots per K unit

const DOC: &str = include_str!("../../../docs/funding-known-limits.md");

/// A share of `b` in per cent, rounded down to 0.1.
fn share(a: i128, b: i128) -> String { if b == 0 { "-".into() } else { format!("{}.{}%", a * 1_000 / b / 10, a * 1_000 / b % 10) } }

/// The document states what was just measured: `text` is built from the measured numbers and must be in it word for word.
fn doc_says(sc: &mut Scenario, text: &str) {
    println!("[says] {text}");
    let flat = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    sc.expect(&format!("docs/funding-known-limits.md says: {text}"), flat(DOC).contains(&flat(text)), "looked up word for word");
}

/// The table of the document whose first line is `lines[0]` has exactly these lines (printed as `[tag] line`), written from what was just measured.
fn table_is(sc: &mut Scenario, tag: &str, lines: &[String]) {
    for l in lines { println!("[{tag}] {l}"); }
    let doc: Vec<&str> = DOC.lines().map(str::trim).collect();
    let at = doc.iter().position(|l| *l == lines[0]).unwrap_or(0);
    let from = doc[..at].iter().rposition(|l| !l.starts_with('|')).map_or(0, |i| i + 1);
    let table: Vec<&str> = doc[from..].iter().take_while(|l| l.starts_with('|')).skip(2).copied().collect();
    let missing = lines.iter().filter(|l| !table.contains(&l.as_str())).count();
    sc.expect(&format!("docs/funding-known-limits.md: table of {tag}"), table == lines, format!("{missing} of {} lines missing, {} in the document", lines.len(), table.len()));
}

struct Paid { k: i128, landed: u64, carry: i128, due: i128 }

fn relay(sc: &mut Scenario, price: u64, name: &str) -> FeedRelayStack { relay_with(sc, price, 100, 1_500, name) }

fn relay_with(sc: &mut Scenario, price: u64, max_move: u64, stale: u64, name: &str) -> FeedRelayStack {
    let mp = MarketParams { init_price: price, funding_cfg: 500 | (5 << 32), max_oi: (10_000_000 * POS_SCALE).min(1_000_000_000_000_000_000 / price), im_bps: 1_000, mm_bps: 600, max_move_bps: max_move,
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

/// The first crank of the new relay cuts a carry of the old one to its own limit. That costs less than one price unit (10,000 K), once.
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

/// Limit 7: what the relay still carries when everybody closes is not paid; the first update that lands on the empty market drops it (a held crank leaves it: next test). While positions are open the carry stays.
#[test]
fn an_empty_market_drops_the_carry() {
    run("relay-units-empty-carry", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for (price, rate) in [(58_000_000u64, 500i64), (100_000, 50), (100_000, -50)] {
            let mut fr = relay_with(sc, price, 100, 300, &format!("e{price}{rate}"));
            set_rate(sc, &fr, rate);
            for i in 0..10u64 { // every update takes the whole step and pays nothing
                sc.w.warp(10);
                let p = fr.mark(&sc.w);
                fr.set_feed_price(&mut sc.w, if i % 2 == 0 { p + p * 3 / 200 } else { p - p * 3 / 200 }, 0);
                fr.crank(&mut sc.w).unwrap();
            }
            let kept = fr.cfg_state(&sc.w).fund_carry;
            sc.expect(&format!("price {price}, rate {rate}: something is carried"), kept as i128 > 50 * DEN, format!("{} K", kept as i128 / DEN));
            let n = sc.w.users.len();
            sc.w.trade(fr.market, UserId(n - 2), UserId(n - 1), TRADE_CLOSE, 1_000 * POS_SCALE * POS_SCALE / price).unwrap(); // the two users of relay_with close
            sc.expect_eq("the market is empty", sc.w.mkt_u64(fr.market, MKT_OI_LONG) + sc.w.mkt_u64(fr.market, MKT_OI_SHORT), 0);
            sc.w.warp(30);
            let p = fr.mark(&sc.w);
            fr.set_feed_price(&mut sc.w, p, 0);
            fr.crank(&mut sc.w).unwrap();
            sc.expect_eq(&format!("price {price}, rate {rate}: carry after one crank of the empty market"), fr.cfg_state(&sc.w).fund_carry, 0);
        }
    });
}

/// Limit 7, the held case: a crank within `minFundDt` slots at an unchanged price succeeds without an update, so on an empty market it leaves the carry; the first crank that lands drops it.
/// (The sentence "the first crank of an empty market drops the carry" was false for this crank: council fix406k-r3, F2.)
#[test]
fn a_held_crank_keeps_the_carry_of_an_empty_market() {
    run("relay-units-held-carry", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for (price, rate) in [(58_000_000u64, 500i64), (100_000, -50)] {
            let mut fr = relay_with(sc, price, 100, 300, &format!("h{price}{rate}"));
            set_rate(sc, &fr, rate);
            for i in 0..10u64 { // every update takes the whole step and pays nothing
                sc.w.warp(10);
                let p = fr.mark(&sc.w);
                fr.set_feed_price(&mut sc.w, if i % 2 == 0 { p + p * 3 / 200 } else { p - p * 3 / 200 }, 0);
                fr.crank(&mut sc.w).unwrap();
            }
            let kept = fr.cfg_state(&sc.w).fund_carry;
            sc.expect(&format!("price {price}, rate {rate}: something is carried"), kept as i128 > 50 * DEN, format!("{} K", kept as i128 / DEN));
            let n = sc.w.users.len();
            sc.w.trade(fr.market, UserId(n - 2), UserId(n - 1), TRADE_CLOSE, 1_000 * POS_SCALE * POS_SCALE / price).unwrap();
            sc.expect_eq("the market is empty", sc.w.mkt_u64(fr.market, MKT_OI_LONG) + sc.w.mkt_u64(fr.market, MKT_OI_SHORT), 0);
            let c0 = fr.cfg_state(&sc.w);
            sc.expect("minFundDt is 10 slots", c0.min_fund_dt == 10, format!("{}", c0.min_fund_dt));
            sc.w.warp(5); // within minFundDt, price unchanged
            let p = fr.mark(&sc.w);
            fr.set_feed_price(&mut sc.w, p, 0);
            fr.crank(&mut sc.w).unwrap();
            let c1 = fr.cfg_state(&sc.w);
            sc.expect_eq(&format!("price {price}, rate {rate}: the crank was held (no landing)"), c1.crank_count, c0.crank_count);
            sc.expect_eq(&format!("price {price}, rate {rate}: a held crank leaves the carry"), c1.fund_carry, kept);
            sc.w.warp(30); // past minFundDt
            let p = fr.mark(&sc.w);
            fr.set_feed_price(&mut sc.w, p, 0);
            fr.crank(&mut sc.w).unwrap();
            let c2 = fr.cfg_state(&sc.w);
            sc.expect(&format!("price {price}, rate {rate}: the crank landed"), c2.crank_count > c0.crank_count, format!("{} -> {}", c0.crank_count, c2.crank_count));
            sc.expect_eq(&format!("price {price}, rate {rate}: the first landing on the empty market drops the carry"), c2.fund_carry, 0);
        }
        doc_says(sc, "The first update that lands on an empty market drops the carry; a crank held within `minFundDt` slots at an unchanged price (it succeeds without an update) leaves it.");
    });
}

/// Limit 5 on the relay: a gap over 720,000 slots counts 720,000; the funding of the rest is lost, not carried. 1% of the cap, $58, two relays made together:
/// A is cranked after 720,000 slots, B after 1,440,000. B pays what A pays and carries nothing.
#[test]
fn a_gap_over_720000_slots_counts_720000() {
    run("relay-units-long-gap", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let price = 58_000_000u64;
        let mut fa = relay_with(sc, price, 100, 300, "ga");
        let mut fb = relay_with(sc, price, 100, 300, "gb");
        set_rate(sc, &fa, 5);
        set_rate(sc, &fb, 5);
        let (a0, b0) = (fa.cfg_state(&sc.w).cum_fund_k as i128, fb.cfg_state(&sc.w).cum_fund_k as i128);
        sc.w.warp(720_000);
        fa.set_feed_price(&mut sc.w, price, 0);
        fa.crank(&mut sc.w).unwrap();
        sc.w.warp(720_000);
        fb.set_feed_price(&mut sc.w, price, 0);
        fb.crank(&mut sc.w).unwrap();
        let (pa, pb) = (fa.cfg_state(&sc.w).cum_fund_k as i128 - a0, fb.cfg_state(&sc.w).cum_fund_k as i128 - b0);
        let carry = fb.cfg_state(&sc.w).fund_carry as i128;
        let due = |slots: i128| price as i128 * 5 * slots / DEN;
        println!("[relay-units] long gap: A (720,000 slots) paid {pa} K of {} K due, B (1,440,000) paid {pb} K of {} K due, carry B {carry}", due(720_000), due(1_440_000));
        sc.expect("A pays about what is due for 720,000 slots", pa > 0 && (pa - due(720_000)).abs() <= 2, format!("{pa} of {}", due(720_000)));
        sc.expect_eq("B pays what A pays", pb, pa);
        sc.expect("what B pays is half of what is due for its gap", (pb * 2 - due(1_440_000)).abs() <= 4, format!("{pb} of {}", due(1_440_000)));
        sc.expect("B carries under 1 K unit", carry < DEN, format!("{carry}"));
        doc_says(sc, &format!("A gap over 720,000 slots counts 720,000 slots: the funding of the rest is lost, not carried (at 1% of the cap, a gap of 1,440,000 slots pays {} of what is due).", share(pb, due(1_440_000))));
    });
}

/// Limit 6 on random markets: an update at which the source is further from the mark than the largest step plus the smaller of 5 bp and half a step pays nothing and carries what is due;
/// any other update pays or carries it. Something is lost only when the carry is full.
#[test]
fn limit_6_beyond_the_step() {
    run("relay-limit-6-random", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let mut r = Rng(0x406);
        let (mut n, mut beyond, mut within, mut at_half, mut lost, mut bad, mut first) = (0u64, 0u64, 0u64, 0u64, 0u64, [0u64; 3], String::new());
        for i in 0..300u64 {
            let price = 10u64.pow(r.range(3, 8) as u32) * r.range(10, 99);
            let (max_move, stale) = ([2u64, 5, 20, 100][r.range(0, 3) as usize], [300u64, 1_500][r.range(0, 1) as usize]);
            let admin = sc.w.admin.pubkey();
            sc.w.svm.airdrop(&admin, 1_000_000_000).unwrap(); // rent of one more relay
            let mut fr = relay_with(sc, price, max_move, stale, &format!("j{i}"));
            let rate = r.range(5, 500) as i64;
            set_rate(sc, &fr, if r.chance(50) { rate } else { -rate });
            let sg = if sc.w.mkt_u64(fr.market, 352) as i64 >= 1i64 << 62 { 1i128 } else { -1 };
            let m = fr.market; let w = |sc: &Scenario, o: usize| sc.w.mkt_u64(m, o) as i64 as i128;
            for _ in 0..30 {
                let (p0, k0, last, c) = (w(sc, MKT_MARK_PRICE), w(sc, MKT_K_LONG), w(sc, MKT_LAST_ORACLE_SLOT), fr.cfg_state(&sc.w));
                let gap = match r.range(0, 2) { 0 => 1, 1 => r.range(2, 30), _ => r.range(30, stale / 4) };
                // up to twice the point where the rule starts, and often right at it
                let step = p0 * max_move as i128 / if gap == 1 { 20_000 } else { 10_000 };
                let edge = step + (p0 * 5 / 10_000).min(step / 2);
                let d = if r.chance(40) { (edge + r.range(0, 2) as i128 - 1).max(0) } else { r.range(0, 2 * edge as u64) as i128 };
                sc.w.warp(gap);
                fr.set_feed_price(&mut sc.w, if r.chance(50) { p0 + d } else { (p0 - d).max(1) } as u64, 0);
                fr.crank(&mut sc.w).unwrap();
                let s = fr.cfg_state(&sc.w);
                if s.crank_count == c.crank_count { continue; }
                let (mv, dt) = ((w(sc, MKT_MARK_PRICE) - p0) * 10_000, w(sc, MKT_LAST_ORACLE_SLOT) - last);
                let step = p0 * max_move as i128 / if dt == 1 { 20_000 } else { 10_000 }; // a held crank leaves the gap longer
                let edge = step + (p0 * 5 / 10_000).min(step / 2);
                let fee = sg * (mv - (w(sc, MKT_K_LONG) - k0));
                let left = p0 * rate as i128 * dt + c.fund_carry as i128 - s.fund_carry as i128 - fee * DEN; // not charged and not carried
                let slots = stale as i128 - (stale as i128 / 8).max((stale as i128 / 2).min(300));
                let full = s.fund_carry as i128 / DEN >= p0 * 500 * slots / DEN;
                n += 1; at_half += (dt == 1) as u64; if d > edge { beyond += 1; } else if fee > 0 { within += 1; } lost += (left > 0) as u64;
                let mut fail = |b: usize, t: String| { bad[b] += 1; if first.is_empty() { first = format!("market {i}, ${}, step {max_move} bps, maxStaleness {stale}, rate {rate}, {dt} slots, source {d} from the mark, limit {edge}: {t}", p0 as f64 / 1e6); } };
                if d > edge && fee != 0 { fail(0, format!("{fee} charged")); }
                if left < 0 || (left > 0 && !full) { fail(1, format!("{left} not charged and not carried, carry {} K", s.fund_carry as i128 / DEN)); }
                if fee < 0 { fail(2, format!("{fee} charged")); }
            }
        }
        println!("[limit 6] {n} random updates, {at_half} one slot after the last, {beyond} beyond the limit, {within} within it that pay, {lost} lose something to a full carry; first failure: {first}");
        sc.expect("the settings reach every case", n > 5_000 && beyond > 1_500 && within > 1_000 && at_half > 500 && lost > 50, format!("{n}, {beyond}, {within}, {at_half}, {lost}"));
        sc.expect_eq("updates outside limit 6: (paid beyond the limit, lost without a full carry, paid the wrong way)", bad, [0; 3]);
        doc_says(sc, "An update at which the source is further from the mark than the largest step plus 5 bp (or plus half a step, if that is less) pays no funding: the price takes the whole step. The unpaid part is carried; once the carry is full the rest is lost.");
        doc_says(sc, "The largest step is `maxMoveBps`, and half of it in an update one slot after the last.");
    });
}

/// The FeedRelay table of limit 7 in `docs/funding-known-limits.md` (limits 6 and 7): what is paid and what is still owed, against the unrounded amount due.
/// The source goes up and down by `jump` price units, each level for `hold` cranks; `hold` 0: up by `jump` at every crank.
#[test]
fn limits_6_and_7_table() {
    run("relay-limit-7-table", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let sol = 58_000_000u64;
        let mut lines = vec![];
        for (price, name, max_move, jump, hold, rate, every) in [
            (sol, "$58", 100u64, 0u64, 1u64, 500i64, 1u64), (sol, "$58", 100, 0, 1, 500, 30), (sol, "$58", 100, sol * 45 / 10_000, 1, 500, 1), (sol, "$58", 100, sol * 55 / 10_000, 1, 500, 1),
            (sol, "$58", 100, sol * 98 / 10_000, 1, 500, 30), (sol, "$58", 100, sol * 105 / 10_000, 1, 500, 30),
            (sol, "$58", 100, sol * 6 / 10_000, 1, 500, 1), (1_000_000, "$1", 100, 600, 1, 500, 1), (100_000, "$0.10", 100, 60, 1, 500, 1), (28_000, "$0.028", 100, 16, 1, 500, 1), (10_000, "$0.01", 100, 6, 1, 500, 1),
            (1_000_000, "$1", 100, 600, 1, 450, 1), (100_000, "$0.10", 100, 60, 1, 450, 1), (28_000, "$0.028", 100, 16, 1, 300, 1), (28_000, "$0.028", 100, 16, 1, 250, 1), (10_000, "$0.01", 100, 6, 1, 250, 1),
            (sol, "$58", 100, sol * 150 / 10_000, 1, 500, 1), (sol, "$58", 100, sol * 150 / 10_000, 1, 500, 30), (sol, "$58", 5, sol * 6 / 10_000, 1, 500, 1), (sol, "$58", 5, sol * 6 / 10_000, 1, 500, 30), (sol, "$58", 5, sol * 10 / 10_000, 1, 500, 30), (sol, "$58", 5, sol * 30 / 10_000, 1, 500, 30),
            (sol, "$58", 5, sol * 5 / 10_000, 0, 500, 30), (sol, "$58", 5, sol * 6 / 10_000, 0, 500, 30), (sol, "$58", 100, sol * 6 / 10_000, 1, 5, 1),
            (100_000, "$0.10", 2, 20, 2, 500, 1), (28_000, "$0.028", 2, 5, 2, 500, 1), (14_300, "$0.0143", 2, 2, 2, 500, 1), (9_900, "$0.0099", 2, 0, 1, 500, 2),
        ] {
            let mut fr = relay_with(sc, price, max_move, 300, &format!("t{name}{jump}{rate}{every}{max_move}{hold}"));
            set_rate(sc, &fr, rate);
            let m = fr.market; let w = |sc: &Scenario, o: usize| sc.w.mkt_u64(m, o) as i64 as i128;
            let (mut k, mut due) = (0i128, 0i128);
            for i in 0..9_000 / every {
                let (p0, kl, last) = (w(sc, MKT_MARK_PRICE), w(sc, MKT_K_LONG), w(sc, MKT_LAST_ORACLE_SLOT));
                sc.w.warp(every);
                fr.set_feed_price(&mut sc.w, if hold == 0 { price + jump * (i + 1) } else if i / hold % 2 == 0 { price + jump } else { price }, 0);
                fr.crank(&mut sc.w).unwrap();
                k += (w(sc, MKT_MARK_PRICE) - p0) * 10_000 - (w(sc, MKT_K_LONG) - kl);
                due += p0 * rate as i128 * (w(sc, MKT_LAST_ORACLE_SLOT) - last);
            }
            let carry = fr.cfg_state(&sc.w).fund_carry as i128;
            sc.expect(&format!("{name}: paid and owed are at most what is due"), k * DEN + carry <= due, format!("{k} {carry} {due}"));
            let bp = if jump == 0 { "0".to_string() } else { format!("{:.1}{}", jump as f64 * 10_000.0 / price as f64, if hold == 0 { " one way" } else { "" }) };
            lines.push(format!("| {name} | {max_move} | {bp} | {}% | {every} | {} | {} | {} |", rate / 5, share(k * DEN, due), share(carry, due), share(due - k * DEN - carry, due)));
        }
        table_is(sc, "limit 7 relay", &lines);
        doc_says(sc, "9,000 slots, `maxStaleness` 300, `minFundDt` 10, no smoothing; the source goes up and down by the given amount at every crank (at `maxMoveBps` 2 at every second one), or one way where it says so:");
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

/// Raw basis and open interest of both sides, as a bankruptcy leaves them (state words injected): `rl` and `rs` paper units on `oi` units of open interest.
fn reduce(sc: &mut Scenario, fr: &FeedRelayStack, oi: u64, rl: u64, rs: u64) {
    let mkt = sc.w.mkt(fr.market);
    let mut a = sc.w.svm.get_account(&mkt).unwrap();
    for (off, v) in [(MKT_OI_LONG, oi), (MKT_OI_SHORT, oi), (MKT_RAW_BASIS_LONG, rl), (MKT_RAW_BASIS_SHORT, rs)] {
        a.data[off..off + 8].copy_from_slice(&(v * POS_SCALE).to_le_bytes());
    }
    sc.w.svm.set_account(mkt, a).unwrap();
}

/// Funding at `rate` with a cap of 5 bps: above 0 the longs pay (base rate), below 0 the shorts (stored premium).
fn set_rate(sc: &mut Scenario, fr: &FeedRelayStack, rate: i64) {
    let mkt = sc.w.mkt(fr.market);
    let mut a = sc.w.svm.get_account(&mkt).unwrap();
    a.data[344..352].copy_from_slice(&(rate.max(0) as u64 | (5 << 32)).to_le_bytes());
    a.data[352..360].copy_from_slice(&((1i64 << 62) + rate.min(0)).to_le_bytes());
    sc.w.svm.set_account(mkt, a).unwrap();
    let mut c = sc.w.svm.get_account(&fr.cfg).unwrap();
    c.data[304..312].copy_from_slice(&10_000u64.to_le_bytes()); // multBps: the premium counts once
    sc.w.svm.set_account(fr.cfg, c).unwrap();
}

/// A quiet source, cranked every slot for `slots`. Returns what the payers pay, what the other side gets and what is due up to the last landing,
/// in K units per unit of open interest, times the open interest `oi` (so that a side with raw basis `raw` has moved `raw` times its K).
fn quiet(sc: &mut Scenario, fr: &mut FeedRelayStack, slots: u64, rate: i64) -> (i128, i128, i128, i128) {
    let (m, price) = (fr.market, fr.mark(&sc.w));
    let w = |sc: &Scenario, off| sc.w.mkt_u64(m, off) as i64 as i128;
    let (kl, ks, last) = (w(sc, MKT_K_LONG), w(sc, MKT_K_SHORT), sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT));
    for _ in 0..slots {
        sc.w.warp(1);
        fr.set_feed_price(&mut sc.w, price, 0);
        fr.crank(&mut sc.w).unwrap();
    }
    let (rl, rs, oi) = (w(sc, MKT_RAW_BASIS_LONG), w(sc, MKT_RAW_BASIS_SHORT), w(sc, MKT_OI_LONG));
    let due = price as i128 * rate.abs() as i128 * (sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT) - last) as i128 / DEN;
    let (longs, shorts) = ((kl - w(sc, MKT_K_LONG)) * rl / POS_SCALE as i128, (w(sc, MKT_K_SHORT) - ks) * rs / POS_SCALE as i128);
    let (pay, get) = if rate > 0 { (longs, shorts) } else { (-shorts, -longs) };
    (pay, get, due * oi / POS_SCALE as i128, oi / POS_SCALE as i128)
}

/// Limit 9, sides that do not divide evenly (council repros: the previous relay charged 1.6 times what is due in the first row). With a quiet source the payers pay what is due
/// (at most what the carry holds apart) and the other side gets at least 15/16 of it: the relay waits while Core's rounding would keep more. 7,200 slots.
/// (price, rate: below 0 the shorts pay, open interest, long and short paper units, paid and received in K units times the open interest, carry x 7,200,000).
/// On 7 units of open interest the last fraction does not divide evenly either: the carry gives up the whole fraction.
#[test]
fn limit_9_uneven_sides_pay_what_is_due() {
    run("relay-limit-9-uneven", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        sc.w.auto_check = false;
        for (price, rate, oi, rl, rs, want) in [
            (10_000u64, 100i64, 10u64, 19u64, 10u64, (9_975i128, 9_450i128, 4_000_000u64)),
            (10_000, -100, 10, 10, 19, (9_975, 9_450, 4_000_000)),
            (10_000, 300, 10, 19, 10, (29_925, 28_350, 6_000_000)),
            (30_000, 100, 10, 19, 10, (29_925, 28_350, 6_000_000)),
            (100_000, 100, 10, 19, 10, (99_978, 98_040, 15_840_000)),
            (1_000_000, 100, 10, 19, 10, (999_989, 995_020, 7_920_000)),
            (10_000, 100, 10, 10, 11, (9_860, 9_570, 800_000)),
            (10_000, -100, 10, 11, 10, (9_860, 9_570, 800_000)),
            (100_000, 300, 10, 100, 190, (300_000, 285_000, 0)),
            (100_000, 100, 10, 100, 190, (99_600, 94_620, 8_000_000)),
            (100_000, -100, 10, 100, 190, (99_180, 95_700, 400_000)),
            (1_000_000, 300, 10, 1_000, 1_010, (3_000_000, 2_828_000, 0)),
            (58_000_000, 300, 10, 9_900, 9_990, (173_992_500, 168_381_450, 5_400_000_000)),
            (58_000_000, 300, 10, 10, 9_990, (173_995_830, 173_995_830, 3_002_400_000)),
            (10_000, 100, 7, 19, 7, (6_954, 6_832, 6_314_216)),
        ] {
            let name = format!("${} rate {rate}, {rl}:{rs} on {oi}", price as f64 / 1e6);
            let mut fr = relay_with(sc, price, 100, 300, &name);
            set_rate(sc, &fr, rate);
            reduce(sc, &fr, oi, rl, rs);
            let (pay, get, due, oi) = quiet(sc, &mut fr, 7_200, rate);
            let c = fr.cfg_state(&sc.w);
            println!("[relay-units] {name}: paid {pay}, received {get}, due {due}, landed {}, carry {} [{pay}, {get}, {}]", c.crank_count, c.fund_carry / DEN as u64, c.fund_carry);
            // due is floored, the carry holds the rest
            sc.expect(&format!("{name}: paid + carry = due"), (pay + oi * (c.fund_carry as i128 / DEN) - due).abs() <= oi, format!("{pay} + {} of {due}", c.fund_carry as i128 / DEN));
            sc.expect(&format!("{name}: the other side gets at least 15/16"), get <= pay && get * 16 >= pay * 15, format!("{get} of {pay}"));
            sc.expect_eq(&format!("{name}: (paid, received, carry)"), (pay, get, c.fund_carry), want);
        }
    });
}

/// Limit 9 with a source that moves at every crank (council round 2). Core rounds the price move and the funding of an update once, together, so on a side that does not divide
/// evenly the same amount costs the payer one K unit per paper unit less at some prices. The relay takes off the carry what Core charges: charged plus carried is what is due.
/// The relay of round 2 (0048997a) took off the full amount: at $0.10 the longs paid 12,785 of 15,004. At $0.05, cranked every slot, one whole unit is all that fits under the cap:
/// the carry fills up and the longs pay 3,420 of 7,502 on both relays.
/// (price, rate: below 0 the shorts pay, long and short paper units on 10 units of open interest, slots per crank, jump in bp, charged in K units, carry x 7,200,000).
#[test]
fn limit_9_a_moving_source_on_uneven_sides() {
    run("relay-limit-9-moving", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        sc.w.auto_check = false;
        for (price, rate, rl, rs, every, jump, want) in [
            (50_000u64, 300i64, 19u64, 10u64, 1u64, 6u64, (34_200i128, 3_745_800_000u64)), (50_000, -300, 10, 19, 1, 6, (34_200, 3_753_000_000)),
            (50_000, 300, 18, 10, 1, 6, (32_400, 3_753_000_000)), (100_000, 300, 18, 10, 1, 6, (150_030, 10_800_000)), (100_000, -300, 10, 18, 1, 6, (150_030, 10_800_000)),
            (12_000, 300, 19, 10, 30, 6, (17_974, 22_500_000)), (100_000, 300, 18, 10, 30, 20, (150_138, 8_640_000)), (1_000_000, 300, 19, 10, 1, 6, (1_500_430, 14_400_000)),
            (1_000_000, -300, 10, 19, 1, 6, (1_500_411, 28_080_000)), (58_000_000, 300, 19, 10, 1, 6, (87_026_080, 14_400_000)), (1_000_000, 300, 10, 19, 1, 6, (1_500_440, 7_200_000)),
        ] {
            let name = format!("${} rate {rate}, {rl}:{rs}, {jump} bp every {every}", price as f64 / 1e6);
            let mut fr = relay_with(sc, price, 100, 300, &name);
            set_rate(sc, &fr, rate);
            reduce(sc, &fr, 10, rl, rs);
            let m = fr.market;
            // what a side with `raw` paper units on 10 of open interest gains in one update that moves it by `x` K units: down is rounded up, up is rounded down
            let side = |raw: u64, x: i128| if raw <= 10 { x } else if x >= 0 { x * 10 / raw as i128 } else { -((-x * 10 + raw as i128 - 1) / raw as i128) };
            let (pr, sg, off) = if rate > 0 { (rl, 1, MKT_K_LONG) } else { (rs, -1, MKT_K_SHORT) };
            let (mut charged, mut due, mut over) = (0i128, 0i128, 0i128);
            let mut c = fr.cfg_state(&sc.w);
            for i in 0..3_600 / every {
                let (p0, k0, last) = (fr.mark(&sc.w) as i128, sc.w.mkt_u64(m, off) as i64 as i128, sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT));
                sc.w.warp(every);
                fr.set_feed_price(&mut sc.w, if i % 2 == 0 { price + price * jump / 10_000 } else { price }, 0);
                fr.crank(&mut sc.w).unwrap();
                let (p1, k1, n) = (fr.mark(&sc.w) as i128, sc.w.mkt_u64(m, off) as i64 as i128, fr.cfg_state(&sc.w));
                let fee = (side(pr, sg * (p1 - p0) * 10_000) - (k1 - k0)) * pr.max(10) as i128; // K units times open interest
                let owed = p0 * rate.abs() as i128 * (sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT) - last) as i128;
                // every crank on its own: what is due plus the old carry = what Core charges plus the new carry, to one fraction
                let left = (owed + c.fund_carry as i128 - n.fund_carry as i128) * 10 - fee * DEN;
                // (once the carry is full, a cap of 5 bps over 150 slots here, the rest is dropped: limit 7)
                let full = n.fund_carry as i128 / DEN >= p0 * 500 * 150 / DEN;
                if left < 0 || (left > 10 && !full) { over = over.max(left.abs()); }
                charged += fee; due += owed; c = n;
            }
            let carry = fr.cfg_state(&sc.w).fund_carry;
            println!("[relay-units] {name}: charged {} of {} K, carry {} [({charged}, {carry})]", charged / 10, due / DEN, carry / DEN as u64);
            sc.expect_eq(&format!("{name}: no crank books more or less than Core charges"), over, 0);
            sc.expect_eq(&format!("{name}: (charged, carry)"), (charged, carry), want);
        }
    });
}

/// Limit 9, what the other side gets of what is paid (council round 2, F2 and F3). Core rounds the winner's side down once per update and per paper unit, so the more paper there is
/// per unit of open interest and the smaller a payment is, the more of it stays in the pool. The relay waits for a bigger payment only while the source is quiet (under 5 bp), and not
/// longer than half of `maxStaleness`. (price, rate, payer and receiver paper units per 1,000 of open interest, jump in tenths of a bp, per mille of what is due that is charged and
/// that arrives.) A crank in every slot, 3,600 slots.
#[test]
fn limit_9_what_the_other_side_gets() {
    run("relay-limit-9-share", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        sc.w.auto_check = false;
        let mut lines = vec![];
        for (price, rate, rp, rr, jump10, want) in [
            (10_000u64, 10u64, 1_000u64, 1_500u64, 0u64, (1000i128, 780i128)), (30_000, 100, 1_900, 1_000, 0, (999, 946)), (1_000_000, 250, 990_000, 999_000, 0, (997, 815)), (1_000_000, 250, 1_900, 1_000, 30, (999, 995)),
            (1_000_000, 250, 1_000, 10_000, 30, (999, 999)), (1_000_000, 250, 10_300, 9_700, 30, (999, 1011)), (1_000_000, 250, 101_000, 103_000, 0, (999, 946)), (1_000_000, 250, 101_000, 103_000, 30, (968, 987)),
            (58_000_000, 250, 1_900, 3_300, 30, (999, 999)), (58_000_000, 250, 1_000, 999_000, 30, (999, 999)), (58_000_000, 250, 101_000, 103_000, 0, (999, 999)), (58_000_000, 250, 101_000, 103_000, 30, (999, 994)),
            (58_000_000, 250, 990_000, 999_000, 0, (999, 959)), (58_000_000, 250, 990_000, 999_000, 30, (999, 1008)), (58_000_000, 500, 990_000, 999_000, 30, (889, 897)), (58_000_000, 500, 101_000, 103_000, 80, (977, 971)),
            (100_000, 500, 10_300, 9_700, 80, (0, 0)), (100_000, 250, 10_300, 9_700, 80, (0, 0)), (1_000_000, 500, 10_300, 9_700, 80, (815, 837)), (1_000_000, 500, 101_000, 103_000, 80, (0, 0)),
            // the worst share that arrives when the price moves at every crank, found with an exact model over rates, ratios and jumps of 5 to 10 bp
            (50_000, 300, 1_890, 1_000, 60, (453, 479)), (100_000, 100, 1_890, 1_000, 98, (999, 528)), (1_000_000, 100, 10_300, 9_700, 89, (999, 941)), (58_000_000, 100, 10_300, 9_700, 98, (999, 995)),
            // a very low rate at $58
            (58_000_000, 5, 50_000, 52_500, 80, (999, 524)), (58_000_000, 5, 50_000, 52_500, 0, (1000, 945)), (58_000_000, 500, 62_500, 74_300, 80, (992, 977)),
            // one side reduced to 1/10, rate at the cap, a source that jumps 6 bp and one that stands still
            (58_000_000, 500, 10_000, 1_000, 60, (999, 999)), (1_000_000, 500, 10_000, 1_000, 60, (863, 863)), (30_000, 500, 10_000, 1_000, 60, (0, 0)), (1_000_000, 500, 10_000, 1_000, 0, (993, 993)), (30_000, 500, 10_000, 1_000, 0, (800, 800)),
        ] {
            let name = format!("${} rate {rate}, {}:{}, {} bp", price as f64 / 1e6, rp as f64 / 1e3, rr as f64 / 1e3, jump10 as f64 / 10.0);
            let mut fr = relay_with(sc, price, 100, 300, &name);
            set_rate(sc, &fr, rate as i64);
            let m = fr.market;
            let mkt = sc.w.mkt(m);
            let mut a = sc.w.svm.get_account(&mkt).unwrap();
            for (o, v) in [(MKT_OI_LONG, 1_000), (MKT_OI_SHORT, 1_000), (MKT_RAW_BASIS_LONG, rp), (MKT_RAW_BASIS_SHORT, rr)] { a.data[o..o + 8].copy_from_slice(&(v * 1_000u64).to_le_bytes()); }
            sc.w.svm.set_account(mkt, a).unwrap();
            let side = |raw: u64, x: i128| if raw <= 1_000 { x } else if x >= 0 { x * 1_000 / raw as i128 } else { -((-x * 1_000 + raw as i128 - 1) / raw as i128) };
            let w = |sc: &Scenario, o: usize| sc.w.mkt_u64(m, o) as i64 as i128;
            let (mut pay, mut get, mut due) = (0i128, 0i128, 0i128);
            for i in 0..3_600u64 {
                let (p0, kl, ks, last) = (w(sc, MKT_MARK_PRICE), w(sc, MKT_K_LONG), w(sc, MKT_K_SHORT), w(sc, MKT_LAST_ORACLE_SLOT));
                sc.w.warp(1);
                fr.set_feed_price(&mut sc.w, if i % 2 == 0 { price + price * jump10 / 100_000 } else { price }, 0);
                fr.crank(&mut sc.w).unwrap();
                let mv = (w(sc, MKT_MARK_PRICE) - p0) * 10_000;
                pay += (side(rp, mv) - (w(sc, MKT_K_LONG) - kl)) * rp as i128;
                get += ((w(sc, MKT_K_SHORT) - ks) - side(rr, -mv)) * rr as i128;
                due += p0 * rate as i128 * (w(sc, MKT_LAST_ORACLE_SLOT) - last);
            }
            let left = |raw: u64| if raw <= 1_000 { "whole".to_string() } else { format!("1/{}", raw as f64 / 1e3) };
            let carry = fr.cfg_state(&sc.w).fund_carry as i128;
            lines.push(format!("| ${} | {} | {} | {} | {}% | {} | {} | {} | {} |", price as f64 / 1e6, left(rp), left(rr), jump10 as f64 / 10.0, rate / 5,
                share(pay * DEN, due * 1_000), share(carry, due), share(due - pay * DEN / 1_000 - carry, due), share(get, pay)));
            let (pay, get) = (pay * DEN / due, get * DEN / due); // the open interest of 1,000 makes it per mille
            println!("[relay-units] {name}: of what is due {pay} per mille is charged and {get} arrive, carry {} K, landed {}", fr.cfg_state(&sc.w).fund_carry / DEN as u64, fr.cfg_state(&sc.w).crank_count);
            sc.expect_eq(&format!("{name}: (charged, arrives)"), (pay, get), want);
        }
        table_is(sc, "limit 9 relay", &lines);
        doc_says(sc, "`maxMoveBps` 100, `maxStaleness` 300, `minFundDt` 10, a crank tried in every slot, 3,600 slots:");
    });
}

/// The one rule behind limit 9, checked on Core's own words at every crank: what is due plus the old carry = what Core took from the payer beyond the price move + the new carry
/// (+ what a full carry drops). Every price with every pair of ratios, crank spacing and price move, both directions of funding. The relay of round 2 (0048997a) breaks it
/// whenever the price moves on a payer whose side does not divide evenly.
#[test]
fn every_crank_books_what_core_applied() {
    run("relay-books-core", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        sc.w.auto_check = false;
        const OI: u64 = 999_983;
        let oi = OI as i128;
        let (mut cells, mut cranks, mut moved, mut dropped, mut wrong, mut for_nothing, mut worst) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, String::new());
        for price in [12_000u64, 50_000, 1_000_000, 58_000_000, 2_900_000_000, 87_000_000_000] {
            for rate in [150i64, -300, 500] {
                let mut fr = relay_with(sc, price, 100, 300, &format!("g{price}{rate}"));
                set_rate(sc, &fr, rate);
                let (m, w) = (fr.market, |sc: &Scenario, m, o: usize| sc.w.mkt_u64(m, o) as i64 as i128);
                for (rp, rr) in [(1_889u64, 1_000u64), (1_800, 1_000), (1_091, 1_000), (3_300, 1_900), (10_300, 9_700), (101_000, 1_001), (1_000, 1_889), (999_000, 990_000)] {
                    // open interest and paper units with no factor in common, so that every rounding in the relay's books shows
                    let [rp, rr] = [rp, rr].map(|r| if r == 1_000 { OI } else { r * 1_000 + 7 });
                    let (rl, rs) = if rate > 0 { (rp, rr) } else { (rr, rp) };
                    let mkt = sc.w.mkt(m);
                    let mut a = sc.w.svm.get_account(&mkt).unwrap();
                    for (o, v) in [(MKT_OI_LONG, OI), (MKT_OI_SHORT, OI), (MKT_RAW_BASIS_LONG, rl), (MKT_RAW_BASIS_SHORT, rs)] {
                        a.data[o..o + 8].copy_from_slice(&v.to_le_bytes());
                    }
                    sc.w.svm.set_account(mkt, a).unwrap();
                    let part = |raw: u64, x: i128| { let r = raw as i128; if raw <= OI { x } else if x >= 0 { x * oi / r } else { -((-x * oi + r - 1) / r) } };
                    let side = |x: i128| part(rp, x);
                    let (sg, off, off2) = if rate > 0 { (1, MKT_K_LONG, MKT_K_SHORT) } else { (-1, MKT_K_SHORT, MKT_K_LONG) };
                    for every in [1u64, 2, 5, 30, 100] {
                        for move_ in [0u64, 1, price / 10_000, price * 6 / 10_000, price * 20 / 10_000] { // the source moves away and back by 0, 1 unit (less than the funding of a long gap), 1, 6 or 20 bp
                            cells += 1;
                            for i in 0..12 {
                                let (p0, k0, o0, last, c) = (w(sc, m, MKT_MARK_PRICE), w(sc, m, off), w(sc, m, off2), sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT), fr.cfg_state(&sc.w));
                                sc.w.warp(every);
                                fr.set_feed_price(&mut sc.w, if i % 2 == 0 { price + move_ } else { price }, 0);
                                fr.crank(&mut sc.w).unwrap();
                                let n = fr.cfg_state(&sc.w);
                                if n.crank_count == c.crank_count { continue; }
                                let mv = sg * (w(sc, m, MKT_MARK_PRICE) - p0) * 10_000;
                                let fee = (side(mv) - (w(sc, m, off) - k0)) * rp as i128; // K units times open interest
                                let gets = (w(sc, m, off2) - o0) - part(rr, -mv);
                                if fee > 0 && gets <= 0 { for_nothing += 1; }
                                let owed = p0 * rate.abs() as i128 * (sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT) - last) as i128;
                                let left = (owed + c.fund_carry as i128 - n.fund_carry as i128) * oi - fee * DEN;
                                let full = n.fund_carry as i128 / DEN >= p0 * 500 * 150 / DEN;
                                cranks += 1; if mv != 0 { moved += 1; } if left > oi && full { dropped += 1; }
                                if left < 0 || (left > oi && !full) {
                                    wrong += 1;
                                    if worst.is_empty() { worst = format!("${} rate {rate}, payer {rp} other {rr} on {OI}, every {every}, moves by {move_}: {} K", price as f64 / 1e6, left / DEN / oi); }
                                }
                            }
                        }
                    }
                }
            }
        }
        println!("[relay-units] books what Core applied: {cells} settings, {cranks} landed cranks, {moved} with a moving price, {dropped} dropped something because the carry was full, {wrong} wrong; first: {worst}");
        sc.expect("the grid moves the price", moved > 10_000, format!("{moved} of {cranks}"));
        sc.expect_eq("cranks where due + old carry is not charged + new carry", wrong, 0);
        sc.expect_eq("cranks that charge one side while the other gets nothing", for_nothing, 0);
        doc_says(sc, "On oracle_adapter and FeedRelay markets no side pays more than what is due because of it, and nothing is charged while the other side gets nothing.");
        doc_says(sc, "A FeedRelay carries it and pays it when a later update has room, so while a market is open and has positions it loses something only when the carry is full or the gap is over 720,000 slots.");
    });
}

/// The relay takes the payer's charge from the payer's side and the other side's rounding from the other side. Core keeps the open interest of both sides equal, so the unequal
/// numbers here are injected only to tell the sides apart. (rate, open interest and paper units of the longs, of the shorts, what longs and shorts move in K units times open interest, landings).
#[test]
fn each_side_counts_with_its_own_numbers() {
    run("relay-own-side", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        sc.w.auto_check = false;
        for (rate, (oil, rl), (ois, rs), want) in [
            (100i64, (10u64, 19u64), (7u64, 7u64), (-4_940i64, 3_276i64, 52u64)), (-100, (7, 7), (10, 19), (3_276, -4_940, 52)),
            (100, (10, 10), (7, 10), (-4_860, 3_240, 27)), (-100, (7, 10), (10, 10), (3_240, -4_860, 27)),
        ] {
            let name = format!("rate {rate}, longs {rl} on {oil}, shorts {rs} on {ois}");
            let mut fr = relay_with(sc, 10_000, 100, 300, &name);
            set_rate(sc, &fr, rate);
            reduce(sc, &fr, oil, rl, rs);
            let (m, mkt) = (fr.market, sc.w.mkt(fr.market));
            let mut a = sc.w.svm.get_account(&mkt).unwrap();
            a.data[MKT_OI_SHORT..MKT_OI_SHORT + 8].copy_from_slice(&(ois * POS_SCALE).to_le_bytes());
            sc.w.svm.set_account(mkt, a).unwrap();
            let k = |sc: &Scenario| [(rl, MKT_K_LONG), (rs, MKT_K_SHORT)].map(|(r, o)| sc.w.mkt_u64(m, o) as i64 * r as i64);
            let (k0, last) = (k(sc), sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT));
            let _ = quiet(sc, &mut fr, 3_600, rate);
            let (k1, c) = (k(sc), fr.cfg_state(&sc.w));
            let got = (k1[0] - k0[0], k1[1] - k0[1], c.crank_count);
            println!("[relay-units] {name}: {got:?} carry {}", c.fund_carry);
            sc.expect_eq(&format!("{name}: (longs, shorts, landings)"), got, want);
            // what the payer was charged and the carry add up to what is due, to one fraction per landing
            let (oi, pay) = if rate > 0 { (oil, -got.0) } else { (ois, -got.1) };
            let due = 10_000 * 100 * (sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT) - last) as i128;
            let left = due * oi as i128 - pay as i128 * DEN - c.fund_carry as i128 * oi as i128;
            sc.expect(&format!("{name}: charged + carried = due"), (0..=(c.crank_count * oi) as i128).contains(&left), format!("{left}"));
            reduce(sc, &fr, oil.min(ois), rl, rs); // equal again: the harness checks that at the end
        }
    });
}

/// Open interest 0 with positions left on paper, as after a bankruptcy that took all of it: the relay keeps the price going and nobody is charged.
#[test]
fn a_wiped_out_market_keeps_its_price() {
    run("relay-wiped-out", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        sc.w.auto_check = false;
        for (rate, rl, rs) in [(100i64, 10u64, 0u64), (100, 0, 10), (100, 19, 10), (-100, 10, 0), (-100, 0, 10), (-100, 10, 19)] {
            let name = format!("rate {rate}, {rl}:{rs} on 0");
            let mut fr = relay_with(sc, 58_000_000, 100, 300, &name);
            set_rate(sc, &fr, rate);
            reduce(sc, &fr, 0, rl, rs);
            let m = fr.market;
            let k = |sc: &Scenario| [(rl, MKT_K_LONG), (rs, MKT_K_SHORT)].map(|(r, o)| if r > 0 { sc.w.mkt_u64(m, o) } else { 0 });
            let before = k(sc);
            for i in 1..=300u64 {
                sc.w.warp(1);
                fr.set_feed_price(&mut sc.w, 58_000_000 + 58_000 * i, 0);
                fr.crank(&mut sc.w).unwrap();
            }
            println!("[relay-units] {name}: mark {} landed {}", fr.mark(&sc.w), fr.cfg_state(&sc.w).crank_count);
            sc.expect(&format!("{name}: the mark follows"), fr.mark(&sc.w) >= 58_000_000 + 58_000 * 299, format!("{}", fr.mark(&sc.w)));
            sc.expect_eq(&format!("{name}: no position gains or loses"), k(sc), before);
        }
    });
}

/// The same after a bankruptcy made with ordinary instructions: a short goes bankrupt, the bad debt buffer takes its size over and the longs are left with 53 of 100.
#[test]
fn limit_9_a_real_bankruptcy() {
    run("relay-limit-9-real", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let mp = MarketParams { init_price: 10_000, funding_cfg: 100 | (5 << 32), max_oi: 10_000_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: 100, max_staleness: 300, ..Default::default() };
        let mut fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams::default(), mp);
        let m = fr.market;
        let [short, long, other, keeper] = ["short", "long", "other", "keeper"].map(|n| sc.w.user(n, 10_000));
        sc.w.deposit(short, 60).unwrap();
        sc.w.deposit(long, 5_000).unwrap();
        sc.w.deposit(other, 5_000).unwrap();
        sc.w.fund_buffer(m, keeper, 1_000).unwrap();
        sc.w.trade(m, long, short, TRADE_OPEN, 47_000 * POS_SCALE).unwrap();
        sc.w.trade(m, long, other, TRADE_OPEN, 53_000 * POS_SCALE).unwrap();
        for _ in 0..60 {
            sc.w.warp(2);
            fr.set_feed_price(&mut sc.w, 12_000, 0);
            fr.crank(&mut sc.w).unwrap();
        }
        sc.w.liquidate(m, short, keeper, 0, 0).unwrap();
        let w = |sc: &Scenario, off| sc.w.mkt_u64(m, off);
        sc.expect_eq("(long paper units, open interest)", (w(sc, MKT_RAW_BASIS_LONG), w(sc, MKT_OI_LONG)), (100_000 * POS_SCALE, 53_000 * POS_SCALE));
        for u in [long, other] { sc.w.refresh_leg(m, u, false).unwrap(); }
        let before = [long, other].map(|u| sc.w.equity_in_core(u) as i64);
        let (pay, get, due, oi) = quiet(sc, &mut fr, 7_200, 100);
        for u in [long, other] { sc.w.refresh_leg(m, u, false).unwrap(); }
        let moved = [long, other].map(|u| sc.w.equity_in_core(u) as i64);
        println!("[relay-units] real bankruptcy: longs pay {} K, shorts get {} K, due {} K; quote units: {} and {}", pay / oi, get / oi, due / oi, before[0] - moved[0], moved[1] - before[1]);
        sc.expect("the longs pay what is due", pay <= due + oi && pay + 2 * oi >= due, format!("{pay} of {due}"));
        sc.expect("the shorts get at least 15/16 of it", get * 16 >= pay * 15 && get <= pay, format!("{get} of {pay}"));
    });
}

/// Limits 7 and 9 below the cap: funding is still lost when what accrues between two cranks is more than one crank may charge, that is Core's cap for the gap in whole K units
/// (on a reduced side in whole K units per paper unit). (price, rate, paper units per 10, paid, lost) in K units; 6 bp jumps, a crank every slot, 3,000 slots, cap 500.
#[test]
fn a_rate_below_the_cap_can_still_lose() {
    run("relay-below-cap", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        sc.w.auto_check = false;
        for (price, base, rl, all) in [(10_000u64, 250u64, 10u64, false), (28_000, 300, 10, false), (28_000, 250, 10, true), (100_000, 400, 10, true), (1_000_000, 450, 10, true), (1_000_000, 250, 1_000, false), (1_000_000, 250, 100, true), (58_000_000, 450, 10_000, true)] {
            let name = format!("${} rate {base}, {rl} on 10", price as f64 / 1e6);
            let mut fr = relay_with(sc, price, 100, 300, &name);
            set_rate(sc, &fr, base as i64);
            reduce(sc, &fr, 10, rl, 10);
            let (m, k0) = (fr.market, sc.w.mkt_u64(fr.market, MKT_K_SHORT) as i64);
            for i in 1..=3_000u64 {
                sc.w.warp(1);
                fr.set_feed_price(&mut sc.w, if i % 2 == 1 { price + price * 6 / 10_000 } else { price }, price / 2_500);
                fr.crank(&mut sc.w).unwrap();
            }
            let got = sc.w.mkt_u64(m, MKT_K_SHORT) as i64 - k0 + (fr.mark(&sc.w) as i64 - price as i64) * 10_000;
            let (due, carry) = (price * base * 3_000 / DEN as u64, fr.cfg_state(&sc.w).fund_carry / DEN as u64);
            println!("[relay-units] below the cap {name}: paid {got} of {due} K, carry {carry} K");
            // the price itself moves by 6 bp during the run, so what is due is known to 0.1%
            sc.expect(&format!("{name}: nothing lost = {all}"), (got as u64 + carry + due / 1_000 + 2 >= due) == all, format!("{got} + {carry} of {due}"));
        }
    });
}

/// Limits 6 and 7 at `maxMoveBps` 2: cranked every slot the largest step is 1 bp, so a source that moves by 1.4 to 2 bp uses all of it and costs funding, although it moves by less than 5 bp.
#[test]
fn limit_7_small_steps() {
    run("relay-limit-7-steps", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for (price, max_move, jump, want) in [(14_300u64, 2u64, 2u64, 503i128), (28_000, 2, 5, 771), (100_000, 2, 20, 936), (28_000, 2, 1, 999), (14_300, 5, 4, 1_000), (100_000, 5, 40, 997)] {
            let name = format!("${} move {max_move} bp jump {jump} units", price as f64 / 1e6);
            let mut fr = relay_with(sc, price, max_move, 300, &name);
            let (m, k0, last) = (fr.market, sc.w.mkt_u64(fr.market, MKT_K_SHORT) as i64 as i128, sc.w.mkt_u64(fr.market, MKT_LAST_ORACLE_SLOT));
            for i in 0..7_200u64 {
                sc.w.warp(1);
                fr.set_feed_price(&mut sc.w, if i % 4 < 2 { price + jump } else { price }, 0);
                fr.crank(&mut sc.w).unwrap();
            }
            let got = sc.w.mkt_u64(m, MKT_K_SHORT) as i64 as i128 - k0 + (fr.mark(&sc.w) as i128 - price as i128) * 10_000;
            let due = price as i128 * 500 * (sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT) - last) as i128 / DEN;
            println!("[relay-units] {name}: paid {got} of {due} K, {} per mille", got * 1_000 / due);
            sc.expect_eq(&format!("{name}: paid, per mille"), got * 1_000 / due, want);
        }
    });
}
