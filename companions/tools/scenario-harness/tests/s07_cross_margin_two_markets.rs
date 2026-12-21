//! S07: one portfolio, two markets. Alice is long A and short B against Bob; both legs share her capital. Prices move
//! on both markets, both legs close, and the portfolio's cached margins match its legs at every step (checked by the
//! harness after each tx).
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn s07_cross_margin_two_markets() {
    run("s07-cross-margin-two-markets", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let a = sc.w.market(MarketParams::default());
        let b = sc.w.market(MarketParams::default());
        let alice = sc.w.user("alice", 5_000);
        let bob = sc.w.user("bob", 5_000);
        sc.w.deposit(alice, 1_000).unwrap();
        sc.w.deposit(bob, 2_000).unwrap();
        sc.w.trade(a, alice, bob, TRADE_OPEN, 20 * POS_SCALE).unwrap(); // alice long A
        sc.w.trade(b, bob, alice, TRADE_OPEN, 20 * POS_SCALE).unwrap(); // alice short B
        sc.expect("alice has two legs", sc.w.leg(alice, a).is_some() && sc.w.leg(alice, b).is_some(), "both legs open".to_string());
        sc.expect("margin is locked per leg", sc.w.locked_mm(alice) > 0, format!("locked {}", sc.w.locked_mm(alice)));
        sc.w.set_price(a, 105 * POS_SCALE);
        sc.w.set_price(b, 103 * POS_SCALE);
        let r = sc.w.trade(a, alice, bob, TRADE_CLOSE, 20 * POS_SCALE);
        sc.expect_ok("close A", r);
        let r = sc.w.trade(b, bob, alice, TRADE_CLOSE, 20 * POS_SCALE);
        sc.expect_ok("close B", r);
        sc.w.refresh_leg(a, alice, false).ok();
        sc.w.refresh_leg(b, alice, false).ok();
        sc.w.refresh_leg(a, bob, false).ok();
        sc.w.refresh_leg(b, bob, false).ok();
        sc.expect("both flat", sc.w.leg(alice, a).is_none() && sc.w.leg(alice, b).is_none(), "flat".to_string());
        // alice: +20x5 on A (+100), -20x3 on B (short, price rose: -60) => net +40
        sc.expect_eq("alice equity = 1000 + 40", sc.w.equity_in_core(alice), 1_040_000_000);
        sc.expect_eq("bob equity = 2000 - 40", sc.w.equity_in_core(bob), 1_960_000_000);
    });
}
