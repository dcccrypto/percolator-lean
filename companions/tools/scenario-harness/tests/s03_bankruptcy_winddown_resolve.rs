//! S03: a bankruptcy on a market with an empty bad-debt buffer winds the market down at once; the lifecycle
//! (wind-down, resolve after the exit window, claim) pays everybody and leaves the vault empty after the last withdrawal.
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn s03_bankruptcy_winddown_resolve() {
    run("s03-bankruptcy-winddown-resolve", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let m = sc.w.market(MarketParams::default());
        let alice = sc.w.user("alice", 1_000);
        let bob = sc.w.user("bob", 10_000);
        let keeper = sc.w.user("keeper", 0);
        sc.w.deposit(alice, 250).unwrap();
        sc.w.deposit(bob, 3_000).unwrap();
        sc.w.trade(m, alice, bob, TRADE_OPEN, 40 * POS_SCALE).unwrap();
        sc.w.set_price(m, 88 * POS_SCALE); // loss $480 > her $250
        let r = sc.w.liquidate(m, alice, keeper, 0, 0);
        sc.expect_ok("bankrupt liquidation (no buffer)", r);
        sc.expect_eq("market is in wind-down", sc.w.read_u8(&sc.w.mkt(m), MKT_STATUS), STATUS_WINDDOWN);
        sc.w.warp(150); // past exitWindow 100
        let r = sc.w.resolve_market(m);
        sc.expect_err("resolve with open interest left is refused (nonzeroOi)", r, Some(perr::NONZERO_OI));
        let r = sc.w.clear_dead_leg(m, bob);
        sc.expect_ok("bob's orphaned short is cleared after the exit window", r);
        let r = sc.w.resolve_market(m);
        sc.expect_ok("resolve after the exit window", r);
        sc.expect_eq("market resolved", sc.w.read_u8(&sc.w.mkt(m), MKT_STATUS), STATUS_RESOLVED);
        let r = sc.w.claim_resolved(m, bob);
        sc.expect_ok("bob claims his resolved leg", r);
        sc.w.trace_state("after claim", m, &[alice, bob]);
        let cap = sc.w.capital(bob);
        let r = sc.w.withdraw(bob, cap);
        sc.expect_ok("bob withdraws everything", r);
        sc.expect("bob never lost money on the short", sc.w.wallet_usdc(bob) >= 10_000_000_000, format!("bob wallet {}", sc.w.wallet_usdc(bob)));
        sc.expect("the vault holds only unclaimed buckets (R/I/B/F), no free capital", sc.w.dex_u64(DEX_TOTAL_CAPITAL) == 0, format!("C = {}", sc.w.dex_u64(DEX_TOTAL_CAPITAL)));
    });
}
