//! EarnTranche E3: the waterfall in loss. The vault loses value (fixture: the vault portfolio pays a Core counterparty, zero-sum);
//! the loss hits the junior first (`junior value = NAV - min(NAV, C)`), the senior only once the junior is exhausted
//! (`loss_senior_after_junior`); exits after the loss pay the reduced amounts; every landed tx is checked by the World's
//! conservation invariants.
//!
//! Bed: junior 200e6 (jane, 199_998_000 shares), senior 100e6 (sam, 99_999_000 shares), PV cap = T = 300e6, NAV = hw = 299_999_000, C = 100e6.
use scenario_harness::addons::earn::*;
use scenario_harness::scenario::{run, Expect};

const NEEDS: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];

/// Loss 60 USDC (less than the junior): the junior absorbs it, the senior is whole and exits at full value; the junior exits at a lower price.
#[test]
fn addon_earn_e3a_loss_hits_junior_first() {
    run("addon-earn-e3a-loss-hits-junior-first", file!(), Expect::Pass, NEEDS, |sc| {
        let b = standard_bed(&mut sc.w);
        let e = &b.e;
        let tok0 = e.total_tokens(&sc.w);
        e.loss(&mut sc.w, b.cp, 60_000_000);
        sc.w.warp(1);
        let r = e.sync(&mut sc.w, false);
        sc.expect_ok("sync after the loss", r);
        let s = e.snap(&sc.w);
        // NAV = floor(299_999_000 * 240e6 / 300e6) = 239_999_200
        sc.expect_eq("NAV after the loss", s.nav, 239_999_200);
        sc.expect_eq("claim and hw untouched by a loss", (s.cfg.senior_claim, s.cfg.hw_nav), (100_000_000, 299_999_000));
        sc.expect_eq("senior value is still the whole claim", s.senior_value(), 100_000_000);
        sc.expect_eq("junior value took the loss: 199_999_000 -> 139_999_200 (the 1000 PV dead shares carry 200 of the 60e6)", s.junior_value(), 139_999_200);
        sc.expect_eq("senior + junior = NAV", s.senior_value() + s.junior_value(), s.nav);

        // ---- sam (senior) exits: full value 99_999_000. v = floor(p * min(NAV, C) / S) = 99_999_000; q = floor(v * 300e6 / 240e6) = 124_998_750
        let sam_sh = sc.w.tok_balance(&b.sam.s_tok);
        sc.w.warp(1);
        let t = e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, sam_sh).unwrap();
        let paid = e.exit_cycle(&mut sc.w, &t);
        let paid = sc.expect_ok("sam's exit cycle", paid).unwrap_or(0);
        sc.expect_eq("senior is paid in full after a loss the junior covers (launch value 99_999_000, 124_998_750 PV shares x 0.8)", paid, 99_999_000);
        let s = e.snap(&sc.w);
        sc.expect("junior value did not fall because the senior left", s.junior_value() >= 139_999_200, format!("{}", s.junior_value()));
        let jv_before_exit = s.junior_value();

        // ---- jane (junior) exits part: shares 100_000_000 of 199_998_000. Cover: C is now 1000-ish, so a partial and a full exit both fit
        let jane_sh = sc.w.tok_balance(&b.jane.j_tok);
        let half = jane_sh / 2;
        let sn = e.snap(&sc.w);
        let want_v = (half as u128 * sn.junior_value() as u128 / sn.j_total() as u128) as u64;
        sc.w.warp(1);
        let t = e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, half).unwrap();
        let paid_j = e.exit_cycle(&mut sc.w, &t);
        let paid_j = sc.expect_ok("jane's partial exit cycle", paid_j).unwrap_or(0);
        sc.expect("junior is paid the reduced value (price < 1): below the 99_999_000 she put in per half", paid_j < half, format!("paid {paid_j} for {half} shares"));
        sc.expect("junior paid <= launch value, within 2 atoms", paid_j <= want_v && want_v - paid_j <= 2, format!("paid {paid_j} want {want_v}"));
        let sf = e.snap(&sc.w);
        sc.expect("the remaining junior's price per share did not fall because a holder exited (jv/Sj non-decreasing)", sf.junior_value() as u128 * sn.j_total() as u128 >= sn.junior_value() as u128 * sf.j_total() as u128, format!("{} / {} vs {} / {}", sf.junior_value(), sf.j_total(), sn.junior_value(), sn.j_total()));
        let _ = jv_before_exit;
        sc.expect_eq("every quote token is still where the books say", e.total_tokens(&sc.w), tok0);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

/// Loss 250 USDC (more than the junior's 199_999_000): the junior is wiped out, the senior takes the rest; the junior cannot exit (cover);
/// the senior exits at the reduced value.
#[test]
fn addon_earn_e3b_loss_exhausts_junior() {
    run("addon-earn-e3b-loss-exhausts-junior", file!(), Expect::Pass, NEEDS, |sc| {
        let b = standard_bed(&mut sc.w);
        let e = &b.e;
        let tok0 = e.total_tokens(&sc.w);
        // first the junior-only part: after 60 the senior is whole (E3a); then 190 more
        e.loss(&mut sc.w, b.cp, 60_000_000);
        sc.w.warp(1);
        e.sync(&mut sc.w, false).unwrap();
        let s1 = e.snap(&sc.w);
        e.loss(&mut sc.w, b.cp, 190_000_000);
        sc.w.warp(1);
        let r = e.sync(&mut sc.w, false);
        sc.expect_ok("sync after the second loss", r);
        let s2 = e.snap(&sc.w);
        // cap = 50e6 for 300e6 PV shares: NAV = floor(299_999_000 / 6) = 49_999_833 < C
        sc.expect_eq("NAV after 250e6 of loss", s2.nav, 49_999_833);
        sc.expect_eq("senior value fell below the claim: it takes only what the junior could not", s2.senior_value(), 49_999_833);
        sc.expect_eq("junior value 0", s2.junior_value(), 0);
        sc.expect("senior value was whole at the first loss and dropped only in the second", s1.senior_value() == 100_000_000 && s2.senior_value() < s1.senior_value(), format!("{} -> {}", s1.senior_value(), s2.senior_value()));
        sc.expect_eq("claim unchanged (a loss never edits C)", s2.cfg.senior_claim, 100_000_000);

        // ---- junior cannot exit: its value is 0 and the cover (10% of C) cannot hold
        sc.w.warp(1);
        let jane_sh = sc.w.tok_balance(&b.jane.j_tok);
        let r = e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, jane_sh / 2);
        let tj = sc.expect_ok("asking is free: a ticket that waits takes no cover (v10)", r).unwrap();
        e.to_ripe(&mut sc.w, &tj);
        let r = e.complete(&mut sc.w, &tj, true, None);
        sc.expect_err("a junior with no value left cannot leave the seniors without cover (coverViolated 1007)", r, Some(terr::COVER_VIOLATED));
        let r = e.cancel_exit(&mut sc.w, &tj);
        sc.expect_ok("she takes the shares back", r);
        sc.expect_eq("all of them", sc.w.tok_balance(&b.jane.j_tok), jane_sh);

        // ---- sam exits at the reduced price: v = floor(99_999_000 * 49_999_833 / 100e6) ; q = floor(v * 300e6 / 50e6) = 6v ; pays floor(q * 50e6 / 300e6)
        let sam_sh = sc.w.tok_balance(&b.sam.s_tok);
        let v = (sam_sh as u128 * 49_999_833u128 / 100_000_000u128) as u64;
        let q = (v as u128 * 300_000_000u128 / 50_000_000u128) as u64;
        let want = (q as u128 * 50_000_000u128 / 300_000_000u128) as u64;
        let t = e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, sam_sh).unwrap();
        let paid = e.exit_cycle(&mut sc.w, &t);
        let paid = sc.expect_ok("sam's exit cycle", paid).unwrap_or(0);
        sc.expect_eq("sam is paid exactly the reduced amount (floor of floor)", paid, want);
        sc.expect("sam bears the loss: paid is about half of the 99_999_000 he could have had", paid < 50_000_000 && paid > 49_000_000, format!("{paid}"));
        sc.expect("rounding never favours the exiter: paid <= exact pro-rata value", paid as u128 * 100_000_000 <= sam_sh as u128 * 49_999_833, format!("{paid}"));
        sc.expect_eq("every quote token is still where the books say", e.total_tokens(&sc.w), tok0);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

/// A loss AFTER the launch: the ticket bears it (PV pays `min(live, snapshot)` = live), a stranger may not complete (below PV's cap
/// the owner must sign), the owner signs and receives exactly the live value; the junior's value absorbs the loss before the senior's.
#[test]
fn addon_earn_e3c_loss_after_launch() {
    run("addon-earn-e3c-loss-after-launch", file!(), Expect::Pass, NEEDS, |sc| {
        let b = legacy_bed(&mut sc.w);
        let e = &b.e;
        let sam_sh = sc.w.tok_balance(&b.sam.s_tok);
        let w0 = sc.w.wallet_usdc(b.sam.u);
        sc.w.warp(1);
        let t = e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, sam_sh).unwrap();
        sc.w.warp(1);
        e.to_launch_window(&mut sc.w, 1);
        e.launch(&mut sc.w).unwrap();
        let s = e.snap(&sc.w);
        sc.expect_eq("launched at price 1.0: 99_999_000 PV shares, value 99_999_000", (s.cfg.grp_s_pv, s.cfg.grp_s_val), (99_999_000, 99_999_000));
        e.loss(&mut sc.w, b.cp, 30_000_000);
        let s = e.snap(&sc.w);
        let want_nav = (200_000_000u128 * (270_000_000u128 - 89_999_100) / (300_000_000u128 - 99_999_000)) as u64;
        sc.expect_eq("class NAV after the loss = ancNav (the queue settles at live 89_999_100, the rest is the classes')", s.nav, want_nav);
        sc.expect_eq("senior value = the 1000 atoms of claim left for the dead shares (sam's claim left with his ticket)", s.senior_value(), 1_000);
        sc.expect("the junior absorbed the loss: its value fell below the 199_999_000 it had", s.junior_value() < 199_999_000 && s.junior_value() == s.nav - 1_000, format!("{}", s.junior_value()));
        e.to_unlock(&mut sc.w);
        let r = e.complete(&mut sc.w, &t, false, None);
        sc.expect("a stranger may not pay a ticket below PV's cap (owner signature required)", r.is_err(), format!("{:?}", r.as_ref().err().map(|f| (f.code, &f.text))));
        let r = e.complete(&mut sc.w, &t, true, None);
        sc.expect_ok("the owner signs and completes", r);
        // live = floor(99_999_000 * 270e6 / 300e6) = 89_999_100
        sc.expect_eq("sam bears 10% of the loss on his ticket: live = floor(x * cap / T)", sc.w.wallet_usdc(b.sam.u) - w0, 89_999_100);
        let r = e.close_batch(&mut sc.w);
        sc.expect_ok("close", r);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}
