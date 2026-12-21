//! S01: the basic life of a position on the certified Core.
//! Alice goes long 10 units at $100, Bob short. Price moves to $110, the pair closes, both withdraw.
//! Checks: every step conserves C+I+R+F+B == V and SPL == V; profit is paid by the loser (zero sum);
//! the vault holds exactly the deposits minus the withdrawals.
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn s01_open_close_withdraw() {
    run("s01-open-close-withdraw", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let m = sc.w.market(MarketParams::default());
        let alice = sc.w.user("alice", 1_000);
        let bob = sc.w.user("bob", 1_000);
        sc.w.deposit(alice, 500).unwrap();
        sc.w.deposit(bob, 500).unwrap();
        let q = 10 * POS_SCALE;
        let r = sc.w.trade(m, alice, bob, TRADE_OPEN, q);
        sc.expect_ok("open 10 @ $100", r);
        sc.expect_eq("oiLong == oiShort == 10", (sc.w.mkt_u64(m, MKT_OI_LONG), sc.w.mkt_u64(m, MKT_OI_SHORT)), (q, q));
        sc.w.set_price(m, 110 * POS_SCALE);
        let r = sc.w.trade(m, alice, bob, TRADE_CLOSE, q); // mode 1: (long holder, short holder) both close
        sc.expect_ok("close at $110", r);
        sc.expect_eq("flat after close", (sc.w.leg(alice, m), sc.w.leg(bob, m)), (None, None));
        sc.expect_eq("alice profit waits in the leg as posPnl", sc.w.pos_pnl(alice, m), 100_000_000);
        let r = sc.w.refresh_leg(m, alice, false);
        sc.expect_ok("refresh alice's leg (profit becomes capital)", r);
        let (ca, cb) = (sc.w.capital(alice), sc.w.capital(bob));
        sc.expect("alice won $100 minus nothing, bob lost it", ca == 600_000_000 && cb == 400_000_000, format!("alice {ca} bob {cb}"));
        let r = sc.w.withdraw(alice, ca);
        sc.expect_ok("alice withdraws", r);
        let r = sc.w.withdraw(bob, cb);
        sc.expect_ok("bob withdraws", r);
        sc.expect_eq("vault empty", sc.w.dex_u64(DEX_VAULT_BALANCE), 0);
        sc.expect_eq("alice wallet", sc.w.wallet_usdc(alice), 1_100_000_000);
        sc.expect_eq("bob wallet", sc.w.wallet_usdc(bob), 900_000_000);
    });
}
