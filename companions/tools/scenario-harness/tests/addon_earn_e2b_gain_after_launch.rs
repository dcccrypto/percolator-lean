//! EarnTranche E2b: a gain AFTER a ticket was launched does not reach the ticket. PV caps a queued withdrawal at its request-time
//! snapshot (`exitCapPayout`, PV:894-905): the ticket is paid `min(live, snapshot)`, the surplus stays in the vault for the remaining
//! holders, and the class prices already include it (`ancNavNat`: the junior value after the gain rises by exactly the ticket's forfeit).
use scenario_harness::addons::earn::*;
use scenario_harness::scenario::{run, Expect};

const NEEDS: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];

#[test]
fn addon_earn_e2b_gain_after_launch() {
    run("addon-earn-e2b-gain-after-launch", file!(), Expect::Pass, NEEDS, |sc| {
        let b = standard_bed(&mut sc.w);
        let e = &b.e;
        let sam_sh = sc.w.tok_balance(&b.sam.s_tok);
        let w0 = sc.w.wallet_usdc(b.sam.u);
        sc.w.warp(1);
        let t = e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, sam_sh).unwrap();
        sc.w.warp(1);
        e.to_launch_window(&mut sc.w, 1);
        let r = e.launch(&mut sc.w);
        sc.expect_ok("launch at price 1.0", r);
        let s = e.snap(&sc.w);
        // v = floor(99_999_000 * min(299_999_000, 100e6) / 100e6) = 99_999_000; q = v (cap = T); snapshot = q
        sc.expect_eq("launch value, PV shares, snapshot", (s.cfg.grp_s_val, s.cfg.grp_s_pv, s.rec_exit_cap), (99_999_000, 99_999_000, 99_999_000));
        let jv0 = s.junior_value();
        // ---- gain 60 USDC AFTER the launch: the vault is now worth 360e6 for 300e6 PV shares
        e.gain(&mut sc.w, b.cp, 60_000_000);
        let s = e.snap(&sc.w);
        // anticipated NAV: the open queue settles at min(live, snapshot) = 99_999_000, so the classes see (R - B) * (cap - 99_999_000) / (T - pend)
        let want_nav = (200_000_000u128 * (360_000_000u128 - 99_999_000) / (300_000_000u128 - 99_999_000)) as u64;
        sc.expect_eq("anticipated NAV (queue paid at its snapshot, the rest is the junior's)", s.nav, want_nav);
        sc.expect("junior value rose by about the whole gain minus nothing for the ticket", s.junior_value() > jv0 + 59_000_000, format!("{} -> {}", jv0, s.junior_value()));
        e.to_unlock(&mut sc.w);
        // at the unlock live > snapshot: PV pays the snapshot, so a stranger may complete
        let r = e.complete(&mut sc.w, &t, false, None);
        sc.expect_ok("stranger completes (PV pays exactly the snapshot)", r);
        let paid = sc.w.wallet_usdc(b.sam.u) - w0;
        sc.expect_eq("sam is paid exactly his request-time value, not a share of the later gain", paid, 99_999_000);
        let s2 = e.snap(&sc.w);
        sc.expect("the junior's value after payout is not below the anticipated one (no value left the classes)", s2.junior_value() >= s.junior_value(), format!("{} -> {}", s.junior_value(), s2.junior_value()));
        let r = e.close_batch(&mut sc.w);
        sc.expect_ok("close", r);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}
