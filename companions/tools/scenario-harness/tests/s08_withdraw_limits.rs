//! S08: collateral withdrawal respects initial margin. With a position open, a withdrawal may not take equity below the
//! portfolio's total IM (capital + locked MM - IM can leave, one unit more is refused with insufficientMargin 107);
//! the rest leaves after the position is closed.
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn s08_withdraw_limits() {
    run("s08-withdraw-limits", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let m = sc.w.market(MarketParams::default());
        let alice = sc.w.user("alice", 1_000);
        let bob = sc.w.user("bob", 1_000);
        sc.w.deposit(alice, 500).unwrap();
        sc.w.deposit(bob, 500).unwrap();
        sc.w.trade(m, alice, bob, TRADE_OPEN, 40 * POS_SCALE).unwrap(); // notional $4,000, IM $200 locked
        let (free, locked) = (sc.w.capital(alice), sc.w.locked_mm(alice));
        let im = sc.w.read_u64(&sc.w.users[alice.0].pfl, PFL_TOTAL_IM);
        let max_out = free + locked - im;
        sc.note(format!("alice free {free} locked {locked} IM {im} => may withdraw {max_out}"));
        let r = sc.w.withdraw(alice, max_out + 1);
        sc.expect_err("one base unit past (equity - IM) is refused", r, Some(perr::INSUFFICIENT_MARGIN));
        let r = sc.w.withdraw(alice, max_out);
        sc.expect_ok("exactly equity - IM leaves", r);
        let r = sc.w.trade(m, alice, bob, TRADE_CLOSE, 40 * POS_SCALE);
        sc.expect_ok("close", r);
        let left = sc.w.capital(alice);
        let r = sc.w.withdraw(alice, left);
        sc.expect_ok("the rest leaves after the close", r);
        sc.expect_eq("alice wallet has everything back", sc.w.wallet_usdc(alice), 1_000_000_000);
    });
}
