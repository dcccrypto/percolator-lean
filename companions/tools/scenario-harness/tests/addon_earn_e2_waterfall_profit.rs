//! EarnTranche E2: the waterfall in profit. The vault gains value (fixture: a Core counterparty pays the vault portfolio, zero-sum
//! inside Core); `Sync` crystallises the gain above the high-water mark. Spec (`bump6Nat`, `syncCfg`): the senior claim C grows by
//! `floor(floor(gain * C / hw) * seniorTargetBps / 1e4)` (the senior's target share of ITS pro-rata part of the gain), the junior
//! keeps the residual `NAV - min(NAV, C)`; a recovery after a loss does not bump again; an exiting senior is priced at the
//! synced claim and its exit never takes value from the junior.
//!
//! Bed (E1): junior 200 USDC (jane), senior 100 USDC (sam), PV cap = T = 300e6, receipt 299_999_000 PV shares, NAV = hw = 299_999_000, C = 100e6.
use scenario_harness::addons::earn::*;
use scenario_harness::scenario::{run, Expect};

const NEEDS: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];

#[test]
fn addon_earn_e2_waterfall_profit() {
    run("addon-earn-e2-waterfall-profit", file!(), Expect::Pass, NEEDS, |sc| {
        let b = standard_bed(&mut sc.w);
        let e = &b.e;
        let tok0 = e.total_tokens(&sc.w);
        let s0 = e.snap(&sc.w);
        sc.expect_eq("bed: NAV = hw = 299_999_000, C = 100e6", (s0.nav, s0.cfg.hw_nav, s0.cfg.senior_claim), (299_999_000, 299_999_000, 100_000_000));

        // ---- GAIN 30 USDC to the vault. Before any Sync the cfg still holds the old claim.
        e.gain(&mut sc.w, b.cp, 30_000_000);
        let s = e.snap(&sc.w);
        sc.expect_eq("vault capital 330e6, PV shares 300e6: NAV = floor(299_999_000 * 330e6 / 300e6)", (s.cap, s.nav), (330_000_000, 329_998_900));
        sc.expect_eq("claim not yet bumped before a Sync", s.cfg.senior_claim, 100_000_000);

        // ---- Sync (permissionless): gain over hw = 329_998_900 - 299_999_000 = 29_999_900
        //      floor(29_999_900 * 100e6 / 299_999_000) = 10_000_000 (the senior's pro-rata part: C/hw = exactly 1/3 of... 29_999_900/299_999_000 = 0.1)
        //      bump = floor(10_000_000 * 3000 / 10000) = 3_000_000
        let r = e.sync(&mut sc.w, false);
        sc.expect_ok("anyone syncs", r);
        let s = e.snap(&sc.w);
        sc.expect_eq("claim C = 100e6 + 3_000_000", s.cfg.senior_claim, 103_000_000);
        sc.expect_eq("hw = NAV", s.cfg.hw_nav, 329_998_900);
        sc.expect_eq("senior value = min(NAV, C): the senior gets its priority share first", s.senior_value(), 103_000_000);
        sc.expect_eq("junior value = the residual", s.junior_value(), 226_998_900);
        sc.expect_eq("senior + junior = NAV (conservation of the waterfall)", s.senior_value() + s.junior_value(), s.nav);
        let bump = model::bump6(329_998_900, 299_999_000, 100_000_000, 3000, 100_000_000, 1000);
        sc.expect_eq("the model's bump matches the chain", bump as u64, 3_000_000);
        // senior got 3.0e6 of a 29_999_900 gain (10.0% of it, = its 30% target x its 1/3 pro-rata share); the junior got the rest
        sc.expect_eq("junior's gain = gain - bump", s.junior_value() - 199_999_000, 29_999_900 - 3_000_000);
        sc.expect("senior share of the gain is at most its pro-rata part: bump * hw <= gain * C", (3_000_000u128) * 299_999_000 <= 29_999_900u128 * 100_000_000, String::new());

        // ---- a second Sync at the same NAV changes nothing (crank-timing independence)
        let before = s.cfg.clone();
        sc.w.warp(1);
        let r = e.sync(&mut sc.w, false);
        sc.expect_ok("second sync", r);
        let s = e.snap(&sc.w);
        sc.expect_eq("claim and hw unchanged by a repeated sync", (s.cfg.senior_claim, s.cfg.hw_nav), (before.senior_claim, before.hw_nav));

        // ---- LOSS 20 then GAIN 20: the recovery does not bump the claim again (NAV never exceeds hw)
        e.loss(&mut sc.w, b.cp, 20_000_000);
        sc.w.warp(1);
        e.sync(&mut sc.w, false).unwrap();
        let s = e.snap(&sc.w);
        sc.expect_eq("after the loss: claim unchanged, hw unchanged", (s.cfg.senior_claim, s.cfg.hw_nav), (103_000_000, 329_998_900));
        sc.expect_eq("senior value still the whole claim (the junior took the loss)", s.senior_value(), 103_000_000);
        e.gain(&mut sc.w, b.cp, 20_000_000);
        sc.w.warp(1);
        e.sync(&mut sc.w, false).unwrap();
        let s = e.snap(&sc.w);
        sc.expect_eq("recovery to the old NAV: no second bump", (s.cfg.senior_claim, s.cfg.hw_nav, s.nav), (103_000_000, 329_998_900, 329_998_900));

        // ---- holders' values from shares
        let jane_sh = sc.w.tok_balance(&b.jane.j_tok);
        let sam_sh = sc.w.tok_balance(&b.sam.s_tok);
        let (sv, jv) = (s.senior_value() as u128, s.junior_value() as u128);
        let sam_val = (sam_sh as u128 * sv / s.s_total() as u128) as u64;
        let jane_val = (jane_sh as u128 * jv / s.j_total() as u128) as u64;
        sc.expect_eq("sam's senior value = floor(99_999_000 * 103e6 / 100e6)", sam_val, 102_998_970);
        sc.expect_eq("jane's junior value = floor(199_998_000 * 226_998_900 / 199_999_000)", jane_val, 226_997_764);

        // ---- sam exits at the synced claim: request (escrow), scheduled launch, PV pays
        let sam_wallet0 = sc.w.wallet_usdc(b.sam.u);
        sc.w.warp(1);
        let t = e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, sam_sh);
        let t = sc.expect_ok("sam requests exit of all his senior shares (escrow, no price)", t).unwrap();
        let s = e.snap(&sc.w);
        sc.expect_eq("escrowed shares stay in the class: S unchanged, pendS = shares", (s.s_total(), s.cfg.pend_s), (100_000_000, 99_999_000));
        sc.expect_eq("no value moved at the request: claim, NAV", (s.cfg.senior_claim, s.nav), (103_000_000, 329_998_900));
        sc.w.warp(1);
        e.to_launch_window(&mut sc.w, 1);
        let r = e.launch(&mut sc.w);
        sc.expect_ok("launch in the scheduled window (Sync(spot) + LaunchBatch)", r);
        let s = e.snap(&sc.w);
        // launch value v = floor(p * min(NAV, C) / S) = floor(99_999_000 * 103e6 / 100e6) = 102_998_970
        // PV shares q = floor(v * T / cap) = floor(102_998_970 * 300e6 / 330e6) = 93_635_427
        sc.expect_eq("launch value of sam's group", s.cfg.grp_s_val, 102_998_970);
        sc.expect_eq("sam's ticket PV shares = floor(v * T / cap)", s.cfg.grp_s_pv, 93_635_427);
        sc.expect_eq("senior claim falls by its pro-rata part floor(p * C / S) = 102_998_970", s.cfg.senior_claim, 103_000_000 - 102_998_970);
        sc.expect_eq("senior class shrinks to the dead shares", s.cfg.senior_shares, 1_000);
        sc.expect_eq("PV request queued = the ticket's PV shares", (s.rec_pending, s.cfg.tkt_pv), (93_635_427, 93_635_427));
        sc.expect_eq("PV snapshot cap = floor(q * cap / T) = 102_998_969", s.rec_exit_cap, 102_998_969);
        sc.expect_eq("junior value is exactly what it was before sam's launch (the exit takes nothing from the junior)", s.junior_value(), 226_998_900);
        let tk = e.ticket_state(&sc.w, &t.addr()).unwrap();
        sc.expect("ticket is escrowed-state 0 with ticketNo 1 and sam's shares", tk.state == 0 && tk.ticket_no == 1 && tk.shares == sam_sh && tk.owner == sc.w.key(b.sam.u), format!("{tk:?}"));
        // too early: before the unlock (launch + max(PV delay, withdraw delay) = +6)
        let r = e.complete(&mut sc.w, &t, false, None);
        sc.expect_err("CompleteExit before the unlock slot is refused (delayActive 1012)", r, Some(DELAY_ACTIVE));
        e.to_unlock(&mut sc.w);
        let r = e.complete(&mut sc.w, &t, false, None);
        sc.expect_ok("a stranger completes at the unlock (PV pays the snapshot cap, so no owner signature is needed)", r);
        let paid = sc.w.wallet_usdc(b.sam.u) - sam_wallet0;
        sc.expect_eq("sam is paid exactly what PV pays for 93_635_427 PV shares: min(floor(x*cap/T), floor(x*E/P)) = 102_998_969", paid, 102_998_969);
        sc.expect("rounding never favours the exiter: paid <= launch value", paid <= 102_998_970, format!("{paid}"));
        sc.expect_eq("ticket closed after the full payout", e.ticket_state(&sc.w, &t.addr()).is_none(), true);
        let s = e.snap(&sc.w);
        sc.expect("junior value did not fall by the payout (anc_complete_mono)", s.junior_value() >= 226_998_900, format!("{}", s.junior_value()));
        e.close_batch(&mut sc.w).map(|_| ()).unwrap_or_else(|f| panic!("close: {f}"));
        sc.expect_eq("batch closed", e.cfg_state(&sc.w).batch_active, 0);
        // sam's total: paid 102_998_969 for 100e6 put in (3.0% of profit incl. the senior bump, minus 1000 PV dead + 1000 class dead)
        sc.expect("sam made a profit on his 100 USDC", paid > 100_000_000, format!("{paid}"));

        // ---- jane exits the junior (cover: claim is now 1_030, need ceil(1030 * 10%) = 103)
        let jane_wallet0 = sc.w.wallet_usdc(b.jane.u);
        let sn = e.snap(&sc.w);
        sc.w.warp(1);
        let tj = e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, jane_sh);
        let tj = sc.expect_ok("jane requests exit of all her junior shares", tj).unwrap();
        // expected launch value: v = floor(p * Vj / Sj) at the launch slot; Vj = NAV - min(NAV, C)
        let vj = sn.junior_value() as u128;
        let want_v = (jane_sh as u128 * vj / sn.j_total() as u128) as u64;
        let paid_j = e.exit_cycle(&mut sc.w, &tj);
        let paid_j = sc.expect_ok("jane's exit cycle (launch, unlock, complete, close)", paid_j).unwrap_or(0);
        sc.expect("jane is paid at most her launch value, within 2 atoms of it (PV floor at each of two conversions)", paid_j <= want_v && want_v - paid_j <= 2, format!("paid {paid_j} want <= {want_v}"));
        sc.expect("jane made a profit on her 200 USDC (her wallet gained more than she put in)", paid_j > 200_000_000 && sc.w.wallet_usdc(b.jane.u) == jane_wallet0 + paid_j, format!("{paid_j}"));
        sc.expect_eq("every quote token is still where the books say", e.total_tokens(&sc.w), tok0);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}
