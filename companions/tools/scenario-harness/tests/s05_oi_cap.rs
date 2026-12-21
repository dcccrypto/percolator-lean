//! S05: the per-market open-interest cap. With maxOi = 50 units, opening 60 is refused (114) and 50 is accepted;
//! OI long == OI short is checked after every landed tx by the harness.
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn s05_oi_cap() {
    run("s05-oi-cap", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let m = sc.w.market(MarketParams { max_oi: 50 * POS_SCALE, ..Default::default() });
        let alice = sc.w.user("alice", 10_000);
        let bob = sc.w.user("bob", 10_000);
        sc.w.deposit(alice, 5_000).unwrap();
        sc.w.deposit(bob, 5_000).unwrap();
        let r = sc.w.trade(m, alice, bob, TRADE_OPEN, 60 * POS_SCALE);
        sc.expect_err("60 > maxOi 50 is refused", r, Some(perr::OI_LIMIT_EXCEEDED));
        let r = sc.w.trade(m, alice, bob, TRADE_OPEN, 50 * POS_SCALE);
        sc.expect_ok("50 == maxOi lands", r);
        let r = sc.w.trade(m, alice, bob, TRADE_OPEN, POS_SCALE);
        sc.expect_err("one more unit is refused", r, Some(perr::OI_LIMIT_EXCEEDED));
        sc.expect_eq("oi long", sc.w.mkt_u64(m, MKT_OI_LONG), 50 * POS_SCALE);
    });
}
