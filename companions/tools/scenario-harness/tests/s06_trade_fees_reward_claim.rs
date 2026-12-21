//! S06: trade fees accrue to the market's reward recipient (bucket F) and only that recipient can claim them.
//! Conservation C+I+R+F+B == V holds across the accrual and the claim.
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn s06_trade_fees_reward_claim() {
    run("s06-trade-fees-reward-claim", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let carol = sc.w.user("carol-creator", 0);
        let ck = sc.w.key(carol);
        let m = sc.w.market(MarketParams { trade_fee_bps: 10, reward_recipient: Some(ck), ..Default::default() });
        let alice = sc.w.user("alice", 10_000);
        let bob = sc.w.user("bob", 10_000);
        let mallory = sc.w.user("mallory", 0);
        sc.w.deposit(alice, 5_000).unwrap();
        sc.w.deposit(bob, 5_000).unwrap();
        sc.w.trade(m, alice, bob, TRADE_OPEN, 100 * POS_SCALE).unwrap();
        // fee per side = ceil(100 * $100 * 10 bps) = $10, both sides pay, F accrues 2 x $10
        sc.expect_eq("F accrued (2 x $10)", sc.w.mkt_u64(m, MKT_REWARD_ACCRUED), 20_000_000);
        let r = sc.w.claim_reward(m, mallory, 0);
        sc.expect_err("a stranger cannot claim", r, None);
        let r = sc.w.claim_reward(m, carol, 0);
        sc.expect_ok("the recipient claims everything", r);
        sc.expect_eq("carol's wallet", sc.w.wallet_usdc(carol), 20_000_000);
        sc.expect_eq("F is empty", sc.w.dex_u64(DEX_TOTAL_REWARDS), 0);
    });
}
