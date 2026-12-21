//! S09: the insurance bucket I. Anyone can fund it; only the market's insurance authority can withdraw; I is part of
//! the conservation equation throughout.
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use solana_signer::Signer;

#[test]
fn s09_insurance_authority() {
    run("s09-insurance-authority", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let auth = sc.w.admin_key();
        let m = sc.w.market(MarketParams { insurance_auth: Some(auth), ..Default::default() });
        let lp = sc.w.user("lp", 1_000);
        let mallory = sc.w.user("mallory", 1_000);
        let r = sc.w.fund_insurance(m, lp, 400);
        sc.expect_ok("lp funds insurance", r);
        sc.expect_eq("I == 400", sc.w.dex_u64(DEX_TOTAL_INSURANCE), 400_000_000);
        // mallory signs a withdrawal as if she were the authority
        let ml = &sc.w.users[mallory.0];
        let ix = ix_pool(sc.w.core, 9, sc.w.dex, sc.w.mkt(m), ml.kp.pubkey(), ml.tok, sc.w.mint, sc.w.vault, 400_000_000);
        let r = sc.w.send_users(&[ix], &[mallory]);
        sc.expect_err("a stranger cannot withdraw insurance", r, None);
        let r = sc.w.pool_withdraw_admin(m, 9, lp, 150_000_000);
        sc.expect_ok("the authority withdraws 150", r);
        sc.expect_eq("I == 250", sc.w.dex_u64(DEX_TOTAL_INSURANCE), 250_000_000);
        sc.expect_eq("lp wallet 1000 - 400 + 150", sc.w.wallet_usdc(lp), 750_000_000);
    });
}
