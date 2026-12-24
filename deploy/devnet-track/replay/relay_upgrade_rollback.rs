//! Core and FeedRelay are replaced in place and put back, with a running relay market: the carry the relay has stored means the same to both, so nobody pays
//! a jump at the switch and every crank lands. The running total (offset 328) is not checked: on such a market it adds old and new units, and no program reads it. Phases: today's devnet programs, new, today's (rollback), new.
use scenario_harness::addons::feedrelay::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

const D: &str = "/Users/khubair/leanmig/lanes/repin-latest-1223/";

#[test]
fn relay_market_through_upgrade_and_rollback() {
    let elf = |new: bool, n: &str| std::fs::read(format!("{D}{}/{n}.so", if new { "rehearsal/elfs-412k" } else { "w/seq/harness/elfs" })).unwrap();
    run("relay-upgrade-rollback", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for price in [100_000u64, 1_000_000, 58_000_000] { for (jump, every) in [(0u64, 1u64), (0, 30), (0, 1_450), (6, 1), (6, 100), (6, 200)] { for stay_back in [false, true] {
            let mp = MarketParams { init_price: price, funding_cfg: 500 | (5 << 32), max_oi: 10_000_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: 100, max_staleness: 1_500, ..Default::default() };
            let mut fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams::default(), mp);
            let (m, core, rp) = (fr.market, sc.w.core, fr.rp);
            let (a, b) = (sc.w.user(&format!("a{price}{jump}{every}{stay_back}"), 10_000), sc.w.user(&format!("b{price}{jump}{every}{stay_back}"), 10_000));
            sc.w.deposit(a, 5_000).unwrap(); sc.w.deposit(b, 5_000).unwrap();
            let (qty, mut ka, mut ca) = (1_000 * POS_SCALE * POS_SCALE / price, 0i128, 0i128); let mut line = String::new();
            for (ph, new) in [false, true, false, true].into_iter().enumerate().take(if stay_back { 3 } else { 4 }) {
                sc.w.svm.add_program(core, &elf(new, "core_percolator")).unwrap(); sc.w.svm.add_program(rp, &elf(new, "feed_relay")).unwrap();
                if ph == 0 { sc.w.trade(m, a, b, TRADE_OPEN, qty).unwrap(); (ka, ca) = (sc.w.mkt_u64(m, MKT_K_LONG) as i64 as i128, (sc.w.capital(a) + sc.w.locked_mm(a)) as i128); }
                let (k0, p0, c0, slots) = (sc.w.mkt_u64(m, MKT_K_LONG) as i64 as i128, sc.w.mkt_u64(m, MKT_MARK_PRICE) as i128, fr.cfg_state(&sc.w), 5_800u64);
                let since = (sc.w.slot() - sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT)) as i128; // not charged yet when the programs are replaced
                let (mut worst, mut kp, mut pp, mut floor) = (0i128, k0, p0, 0i128);
                for i in 1..=slots / every {
                    sc.w.warp(every);
                    let last = sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT);
                    let p = if i % 2 == 1 { price + price * jump / 10_000 } else { price };
                    fr.set_feed_price(&mut sc.w, p, p / 2_500); fr.crank(&mut sc.w).unwrap(); // every crank lands
                    let (k, q) = (sc.w.mkt_u64(m, MKT_K_LONG) as i64 as i128, sc.w.mkt_u64(m, MKT_MARK_PRICE) as i128);
                    if sc.w.mkt_u64(m, MKT_LAST_ORACLE_SLOT) > last { floor += pp * 500 * (sc.w.slot() - last) as i128 / 7_200_000; }
                    worst = worst.max((q - pp) * 10_000 - (k - kp)); (kp, pp) = (k, q);
                }
                let (c, paid) = (fr.cfg_state(&sc.w), (pp - p0) * 10_000 - (kp - k0));
                let due = ((price + price * jump / 10_000) as i128 * 500 * ((slots / every * every) as i128 + since) + c0.fund_carry as i128) / 7_200_000;
                let most = price as i128 * 500 * 1_500 / 7_200_000 + 10_001; // no single update charges more than the cap for the longest wait, plus one old unit
                line += &format!(" | {} paid {paid} of {due}, largest update {worst}, carry {} K", if new { "new" } else { "old" }, c.fund_carry / 7_200_000);
                sc.expect("never more than is owed", paid <= due + 1, format!("{price} {jump} {every} phase {ph}: {paid} of {due}"));
                sc.expect("no jump at the switch", worst <= most.max(price as i128 * 500 * every as i128 / 7_200_000 + 10_001), format!("{price} {jump} {every} phase {ph}: {worst} > {most}"));
                if new { sc.expect("the new relay charges at least what each update owes, rounded down", paid >= floor, format!("{price} {jump} {every} phase {ph}: {paid} of {due}, floor {floor}")); }
            }
            println!("[switch] {} ${} jumps {jump} bp every {every}{line}", if stay_back { "ends on the old programs:" } else { "ends on the new programs:" }, price as f64 / 1e6);
            for u in [a, b] { let r = sc.w.refresh_leg(m, u, false); sc.expect_ok("both can still settle", r); }
            sc.w.trade(m, a, b, TRADE_CLOSE, qty).unwrap();
            let (want, got) = ((sc.w.mkt_u64(m, MKT_K_LONG) as i64 as i128 - ka) * qty as i128 / 10_000 / POS_SCALE as i128, sc.w.capital(a) as i128 - ca);
            println!("[money] long: {got} of {want} by the index (price moves and funding of all phases)");
            if want <= 0 { sc.expect("the payer pays what the index says, no matter which Core charged it", (want - got).abs() <= 2, format!("{price} {jump} {every}: {got} of {want}")); }
            for u in [a, b] { let c = sc.w.capital(u); let r = sc.w.withdraw(u, c); sc.expect_ok("and both can withdraw all of it", r); }
        } } }
    });
}
