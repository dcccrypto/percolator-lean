//! EarnTranche E5 gate (e2e/tranche-gate-e2e.ts, probe-gate.ts): PV's per-withdraw exit gate (`pvRequireExitGate`: a paying withdrawal must
//! leave `postIm == 0 || postIm <= postEq / 5`, PV error 510) refuses a large ticket in one piece; the owner's partial path completes it.
//!
//! FIXTURE (as in the e2e): real fills cannot raise the vault's initial margin here (the vault is flat and only an OracleAmm matcher can
//! open positions for it), so the vault portfolio's cached `totalIm` and `matcherCtx` are set by an account write, and an account shaped
//! like the matcher's ctx (owner = the matcher program, 1856 B, magic MRET) is passed where PV's spot rule wants it (an open vault
//! passes `[market, ammCtx, feed]` after the fixed accounts: PV wants k >= 1 markets for an open vault, so the Core market is put into
//! WIND-DOWN (oracle stale, `start_wind_down`), where PV's withdraw rule skips its feed and only checks the market's shape). That makes the portfolio's cached margin sums disagree with its legs, which the
//! World's invariant would flag after every landed tx: for the window of the fixture the automatic check is switched off and replaced by an explicit one
//! that demands the violation list to be EXACTLY that one known line (every other conservation invariant must hold). It runs when the fixture is set and
//! after each tx that lands inside the window (the Sync+LaunchBatch tx and the owner's partial CompleteExit; refused txs change nothing), and the automatic
//! check is restored afterwards.
use scenario_harness::addons::earn::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use scenario_harness::world::World;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::AccountMeta;
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];
const PFL_MATCHER_CTX: usize = 112;
const MAGIC_MRET: u32 = 0x5445_524D;

fn set_im(w: &mut World, pfl: &Address, im: u64, ctx: Option<&Address>) {
    let mut acc: Account = w.svm.get_account(pfl).unwrap().into();
    acc.data[PFL_TOTAL_IM..PFL_TOTAL_IM + 8].copy_from_slice(&im.to_le_bytes());
    match ctx {
        Some(c) => acc.data[PFL_MATCHER_CTX..PFL_MATCHER_CTX + 32].copy_from_slice(c.as_ref()),
        None => acc.data[PFL_MATCHER_CTX..PFL_MATCHER_CTX + 32].fill(0),
    }
    w.svm.set_account(*pfl, acc).unwrap();
}

#[test]
fn addon_earn_e5d_pv_exit_gate() {
    run("addon-earn-e5d-pv-exit-gate", file!(), Expect::Pass, NEEDS, |sc| {
        let b = standard_bed(&mut sc.w);
        let e = &b.e;
        let sam_sh = sc.w.tok_balance(&b.sam.s_tok);
        // the market the vault serves goes into wind-down: PV's withdraw spot rule skips a wind-down market's feed
        sc.w.warp(2_100);
        let r = sc.w.start_wind_down(e.market, b.cp);
        sc.expect_ok("start wind-down (oracle stale)", r);
        sc.expect_eq("market is in WINDDOWN", sc.w.read_u8(&sc.w.mkt(e.market), MKT_STATUS), STATUS_WINDDOWN);
        let mkt = sc.w.mkt(e.market);
        let feed = {
            let k = Keypair::new().pubkey();
            sc.w.svm.set_account(k, Account { lamports: 1_000_000, data: vec![0u8; 8], owner: sc.w.core, executable: false, rent_epoch: 0 }).unwrap();
            k
        };
        sc.w.warp(1);
        let t = e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, sam_sh).unwrap();
        let ctx = {
            let k = Keypair::new().pubkey();
            let mut d = vec![0u8; 1856];
            d[0..4].copy_from_slice(&MAGIC_MRET.to_le_bytes());
            sc.w.svm.set_account(k, Account { lamports: 20_000_000, data: d, owner: e.matcher, executable: false, rent_epoch: 0 }).unwrap();
            k
        };
        let known = format!("portfolio {}: cached margin sums disagree with legs", e.vault_pfl);
        // from here until the margin is restored the World's auto check is replaced by `only_known`
        sc.w.auto_check = false;
        let im: u64 = 45_000_000;
        set_im(&mut sc.w, &e.vault_pfl, im, Some(&ctx));
        let ok_known = |w: &World| -> (bool, String) {
            let v = w.invariant_violations();
            (v.len() == 1 && v[0] == known, format!("{v:?}"))
        };
        let (k0, d0) = ok_known(&sc.w);
        sc.expect("fixture in place: the ONLY invariant violation is the vault portfolio's cached IM vs its (empty) legs", k0, d0);

        // ---- launch with the fixture in place: Sync(spot) passes [ammCtx] (open vault), LaunchBatch passes none
        sc.w.warp(1);
        e.to_launch_window(&mut sc.w, 1);
        let sy = ix_sync(e.tp, e.cfg, e.s_mint, e.j_mint, e.vault, e.receipt, e.vault_pfl, sc.w.core, true, &[mkt, ctx, feed]);
        let la = ix_launch_batch(e.tp, e.cfg, e.s_mint, e.j_mint, e.pv, pv_request_tail(e.vault, e.receipt, e.pda, e.vault_pfl, sc.w.core));
        let r = sc.w.send_as(&[sy, la], &[]);
        sc.expect_ok("[Sync(spot, ammCtx), LaunchBatch] with an open vault", r);
        let s = e.snap(&sc.w);
        sc.expect_eq("launched at price 1.0: 99_999_000 PV shares, value 99_999_000", (s.cfg.grp_s_pv, s.cfg.grp_s_val), (99_999_000, 99_999_000));
        sc.expect_eq("vault equity", s.cap, 300_000_000);
        let (k, d) = ok_known(&sc.w);
        sc.expect("after the launch: still only the known fixture line", k, d);
        e.to_unlock(&mut sc.w);
        let complete = |sc: &mut scenario_harness::scenario::Scenario, signs: bool, max: Option<u64>, with_extras: bool| {
            let mut ix = e.complete_ix(&sc.w, &t, signs, max);
            if with_extras {
                ix.accounts.extend([AccountMeta::new_readonly(mkt, false), AccountMeta::new_readonly(ctx, false), AccountMeta::new_readonly(feed, false)]);
            }
            if signs {
                let u = sc.w.users[b.sam.u.0].kp.insecure_clone();
                sc.w.send_as(&[ix], &[&u])
            } else {
                sc.w.send_as(&[ix], &[])
            }
        };

        // ---- gate line = equity - 5 * IM = 300e6 - 225e6 = 75e6 may leave in one withdraw; the whole ticket (99_999_000) may not
        let w0 = sc.w.wallet_usdc(b.sam.u);
        let before = e.snap(&sc.w);
        let r = complete(sc, false, None, true);
        sc.expect_err("a stranger's CompleteExit of the whole ticket: PV's exit gate refuses (imCapExceeded 510)", r, Some(verr::IM_CAP_EXCEEDED));
        let after = e.snap(&sc.w);
        sc.expect("nothing moved (the failed tx rolled back its materialisation): wallet, ticket still escrowed, group, receipt shares, queue", sc.w.wallet_usdc(b.sam.u) == w0 && e.ticket_state(&sc.w, &t.addr()).map(|k| (k.state, k.pv_shares)) == Some((0, 0)) && after.cfg.grp_s_pv == 99_999_000 && before.rec_shares == after.rec_shares && before.rec_pending == after.rec_pending && before.cfg.tkt_pv == after.cfg.tkt_pv, String::new());
        let r = complete(sc, true, None, true);
        sc.expect_err("the owner's whole-ticket CompleteExit is refused the same way (510)", r, Some(verr::IM_CAP_EXCEEDED));

        // ---- the owner's partial: 60_000_000 PV shares pay exactly 60_000_000 (price 1.0) and clear the gate (postEq 240e6, 5*IM 225e6 <= 240e6)
        let r = complete(sc, true, Some(60_000_000), true);
        sc.expect_ok("owner partial of 60_000_000 PV shares", r);
        sc.expect_eq("paid exactly PV's payout for the burn", sc.w.wallet_usdc(b.sam.u) - w0, 60_000_000);
        sc.expect_eq("ticket stays open with the rest of its PV shares", e.ticket_state(&sc.w, &t.addr()).map(|k| k.pv_shares), Some(39_999_000));
        let (k1, d1) = ok_known(&sc.w);
        sc.expect("still only the known fixture line", k1, d1);
        let r = complete(sc, true, None, true);
        sc.expect_err("the rest (39_999_000) in one piece leaves postEq 200_001_000 < 5 * IM: refused again (510)", r, Some(verr::IM_CAP_EXCEEDED));

        // ---- the margin falls back (a taker closing / a price move back): the gate clears, the rest completes
        set_im(&mut sc.w, &e.vault_pfl, 0, None);
        sc.w.auto_check = true;
        sc.w.check();
        sc.expect("fixture removed: the invariants are exact again", sc.w.violations.is_empty() && sc.w.invariant_violations().is_empty(), format!("{:?} {:?}", sc.w.violations, sc.w.invariant_violations()));
        let r = sc.w.send_as(&[e.complete_ix(&sc.w, &t, true, None)], &[&sc.w.users[b.sam.u.0].kp.insecure_clone()]);
        sc.expect_ok("the rest completes with the gate clear", r);
        sc.expect_eq("sam received exactly the whole launch value in two payouts", sc.w.wallet_usdc(b.sam.u) - w0, 99_999_000);
        let r = e.close_batch(&mut sc.w);
        sc.expect_ok("close", r);
        sc.expect("Core invariants clean at the end and nothing was recorded against the world", sc.w.violations.is_empty() && sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.violations));
    });
}
