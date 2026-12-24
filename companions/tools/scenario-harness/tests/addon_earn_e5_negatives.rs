//! EarnTranche E5 (negatives): every refusal below is a spec error code of `TErr` (EarnTranche.lean) and leaves state untouched.
//! e5a: InitPins / InitTranche gates (upgrade authority, pinned ids, parameter floors, mint and cash account shape).
//! e5b: the junior-first rule and the deposit cover boundary, exact to the atom.
//! e5c: Deposit / Sync / RequestExit / CancelExit / LaunchBatch / CompleteExit / CloseBatch refusals along one live exit.
use scenario_harness::addons::earn::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::{Fail, World};
use solana_account::Account;
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];

fn raw_account(w: &mut World, owner: &Address, data: Vec<u8>) -> Address {
    let k = Keypair::new().pubkey();
    w.svm.set_account(k, Account { lamports: 10_000_000, data, owner: *owner, executable: false, rent_epoch: 0 }).unwrap();
    k
}

#[test]
fn addon_earn_e5a_init_gates() {
    run("addon-earn-e5a-init-gates", file!(), Expect::Pass, NEEDS, |sc| {
        let tp = sc.w.load("earn_tranche");
        let pv = sc.w.load("core_percolator_vault");
        let pv2 = sc.w.load("core_percolator_vault"); // the same ELF under another program id: not the pinned one
        let matcher = sc.w.load("core_oracle_amm_matcher");
        let core = sc.w.core;
        let admin = sc.w.admin.insecure_clone();
        set_upgrade_authority(&mut sc.w, &tp, &admin.pubkey());

        // ---- InitPins
        let stranger = Keypair::new();
        sc.w.fund_sol(&stranger.pubkey(), 5_000_000_000);
        let r = sc.w.send_as(&[ix_init_pins(tp, stranger.pubkey(), core, pv)], &[&stranger]);
        sc.expect_err("InitPins by a key that is not the upgrade authority (notUpgradeAuth 1102)", r, Some(terr::NOT_UPGRADE_AUTH));
        let r = sc.w.send_as(&[ix_init_pins(tp, admin.pubkey(), core, tp)], &[&admin]);
        sc.expect_err("InitPins that names the tranche program itself as PV: a duplicate account (aliased 109)", r, Some(109));
        let dex = sc.w.dex;
        let r = sc.w.send_as(&[ix_init_pins(tp, admin.pubkey(), dex, pv)], &[&admin]);
        sc.expect_err("InitPins with a non-executable account as Core (progMismatch 1000)", r, Some(terr::PROG_MISMATCH));
        let r = sc.w.send_as(&[ix_init_pins(tp, admin.pubkey(), core, pv)], &[&admin]);
        sc.expect_ok("InitPins by the upgrade authority", r);
        let r = sc.w.send_as(&[ix_init_pins(tp, admin.pubkey(), core, pv2)], &[&admin]);
        sc.expect("a second InitPins (re-pin to another PV) is refused", r.is_err(), String::new());
        let pins = sc.w.svm.get_account(&derive_pins(&tp).0).unwrap();
        sc.expect("pins still hold the first PV id", pins.data[40..72] == *pv.as_ref(), String::new());

        // ---- InitTranche
        let m = sc.w.market(MarketParams::default());
        let mid = sc.w.markets[m.0].id;
        let (vault, vpfl, _, _) = make_pv_vault(&mut sc.w, &pv, &matcher, mid, 0, 0);
        let (vq, vqpfl, _, _) = make_pv_vault(&mut sc.w, &pv, &matcher, mid, 0, 6);
        let (vault2, vpfl2, _, _) = make_pv_vault(&mut sc.w, &pv2, &matcher, mid, 0, 0);
        let pins_addr = derive_pins(&tp).0;
        let qm = sc.w.mint;
        // the cfg account signs InitTranche: every attempt uses a fresh keypair-addressed account
        let attempt = |sc: &mut Scenario, p: &InitParams, vp: (Address, Address, Address), mint_auth_wrong: bool, shared_mint: bool, cash_owner_wrong: bool| -> Result<(), Fail> {
            let cfg_kp = Keypair::new();
            let cfg = cfg_kp.pubkey();
            sc.w.alloc_at(cfg, &tp, TRANCHE_CFG_SIZE);
            let (pda, bump) = derive_tranche_pda(&tp, &cfg);
            let other = Keypair::new().pubkey();
            let sm = raw_account(&mut sc.w, &TOKEN_PROGRAM_ID, spl_mint_data(6, if mint_auth_wrong { &other } else { &pda }));
            let jm = if shared_mint { sm } else { raw_account(&mut sc.w, &TOKEN_PROGRAM_ID, spl_mint_data(6, &pda)) };
            let cash = raw_account(&mut sc.w, &TOKEN_PROGRAM_ID, spl_token_data(&qm, if cash_owner_wrong { &other } else { &pda }, 0));
            let rc = sc.w.alloc(&vp.2, PV_RECEIPT_SIZE);
            let dex = sc.w.dex;
            let ix = ix_init_tranche(tp, cfg, core, dex, qm, vp.2, vp.0, rc, sm, jm, pda, bump, vp.1, pins_addr, cash, p);
            sc.w.send_as(&[ix], &[&cfg_kp]).map(|_| ())
        };
        let good = InitParams::default();
        let v1 = (vault, vpfl, pv);
        for (name, p) in [
            ("seniorTargetBps above 1e4", InitParams { senior_target_bps: 10_001, ..good.clone() }),
            ("juniorMinBps above 1e4", InitParams { junior_min_bps: 10_001, ..good.clone() }),
            ("withdrawDelay not above the vault's lockup (0)", InitParams { withdraw_delay: 0, exit_window: 1, ..good.clone() }),
            ("exitWindow 0", InitParams { exit_window: 0, ..good.clone() }),
            ("exitWindow above withdrawDelay", InitParams { exit_window: 7, ..good.clone() }),
            ("launchWindow 0", InitParams { launch_window: 0, ..good.clone() }),
            ("launchWindow == launchEvery (a window equal to the period would be always open)", InitParams { launch_window: 16, ..good.clone() }),
        ] {
            let r = attempt(sc, &p, v1, false, false, false);
            sc.expect_err(&format!("InitTranche: {name} (badParams 1005)"), r, Some(terr::BAD_PARAMS));
        }
        let r = attempt(sc, &good, (vq, vqpfl, pv), false, false, false);
        sc.expect_err("InitTranche on a vault with a withdraw queue (queuedVault 1116)", r, Some(1116));
        let r = attempt(sc, &good, (vault2, vpfl2, pv2), false, false, false);
        sc.expect_err("InitTranche on a PV that is not the pinned one, same ELF other id (badPins 1103)", r, Some(terr::BAD_PINS));
        let r = attempt(sc, &good, v1, true, false, false);
        sc.expect_err("InitTranche: share mint whose authority is not the tranche PDA (mintMismatch 1002)", r, Some(terr::MINT_MISMATCH));
        let r = attempt(sc, &good, v1, false, true, false);
        sc.expect("InitTranche: the same mint for both classes is refused", r.is_err(), String::new());
        let r = attempt(sc, &good, v1, false, false, true);
        sc.expect_err("InitTranche: cash account not owned by the PDA (badDestination 1013)", r, Some(terr::BAD_DESTINATION));
        let wrong_pfl = sc.w.alloc(&core, PFL_SIZE);
        let r = attempt(sc, &good, (vault, wrong_pfl, pv), false, false, false);
        sc.expect_err("InitTranche: portfolio that is not the vault's (pvMismatch 1003)", r, Some(terr::PV_MISMATCH));
        let r = attempt(sc, &good, v1, false, false, false);
        sc.expect_ok("InitTranche with the right accounts lands", r);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

/// Junior first: a senior deposit into a tranche with no junior is refused for cover (1007); the cover boundary is exact to the atom.
/// The senior claim C' must satisfy `ceil(C' * juniorMinBps / 1e4) <= Vj`; with Vj = 199_999_000 that is C' <= 1_999_990_000.
#[test]
fn addon_earn_e5b_cover_boundary() {
    run("addon-earn-e5b-cover-boundary", file!(), Expect::Pass, NEEDS, |sc| {
        let mut e = EarnStack::deploy(&mut sc.w, InitParams::default(), 0, MarketParams::default());
        let whale = e.holder(&mut sc.w, "whale", 5_000);
        let jane = e.holder(&mut sc.w, "jane", 1_000);
        let r = e.deposit(&mut sc.w, &whale, CLASS_SENIOR, 100_000_000, 0);
        sc.expect_err("a senior deposit with no junior is refused (coverViolated 1007)", r, Some(terr::COVER_VIOLATED));
        let s1 = e.snap(&sc.w);
        sc.expect("the refused deposit left no trace: no shares, no PV deposit, whale's wallet whole", s1.cfg.senior_shares == 0 && s1.pv_total == 0 && s1.rec_shares == 0 && sc.w.wallet_usdc(whale.u) == 5_000_000_000, String::new());
        let r = e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 200_000_000, 0);
        sc.expect_ok("junior genesis 200 (Vj = 199_999_000)", r);
        let r = e.deposit(&mut sc.w, &whale, CLASS_SENIOR, 1_999_990_001, 0);
        sc.expect_err("senior deposit making C' = 1_999_990_001: need ceil = 199_999_001 > Vj (coverViolated 1007)", r, Some(terr::COVER_VIOLATED));
        let s = e.snap(&sc.w);
        sc.expect_eq("nothing moved by the refusal", (s.cfg.senior_claim, s.cfg.senior_shares, s.pv_total), (0, 0, 200_000_000));
        let r = e.deposit(&mut sc.w, &whale, CLASS_SENIOR, 1_999_990_000, 0);
        sc.expect_ok("senior deposit making C' = 1_999_990_000: need = 199_999_000 = Vj, cover exactly met", r);
        let s = e.snap(&sc.w);
        sc.expect_eq("claim and junior value at the boundary", (s.cfg.senior_claim, s.junior_value()), (1_999_990_000, 199_999_000));
        sc.expect_eq("whale's senior shares = amount - 1000 class dead", sc.w.tok_balance(&whale.s_tok), 1_999_989_000);
        let r = e.deposit(&mut sc.w, &whale, CLASS_SENIOR, 10, 0);
        sc.expect_err("any further senior deposit breaks the cover (1007)", r, Some(terr::COVER_VIOLATED));
        // a junior deposit is never cover-limited and restores room
        let r = e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 10_000_000, 0);
        sc.expect_ok("a junior deposit lands", r);
        let r = e.deposit(&mut sc.w, &whale, CLASS_SENIOR, 10, 0);
        sc.expect_ok("and now the 10-atom senior deposit fits again (more junior = more room)", r);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

#[test]
fn addon_earn_e5c_live_exit_refusals() {
    run("addon-earn-e5c-live-exit-refusals", file!(), Expect::Pass, NEEDS, |sc| {
        let b = legacy_bed(&mut sc.w);
        let e = &b.e;
        let (jane, sam) = (b.jane, b.sam);
        let sam_sh = sc.w.tok_balance(&sam.s_tok);
        let jane_sh = sc.w.tok_balance(&jane.j_tok);
        let jane_kp = sc.w.users[jane.u.0].kp.insecure_clone();
        let sam_kp = sc.w.users[sam.u.0].kp.insecure_clone();
        let snap0 = e.snap(&sc.w);

        // ---- Deposit
        let mut b = b;
        let r = b.e.deposit_legacy(&mut sc.w, &sam, CLASS_SENIOR, 0, 0);
        sc.expect_err("Deposit of 0 (badParams 1005)", r, Some(terr::BAD_PARAMS));
        let e = &b.e;
        let mut ixs = e.deposit_ixs(&sc.w, &sam, CLASS_SENIOR, 1_000_000, 0);
        ixs[1].data[1] = 2;
        let r = sc.w.send_as(&ixs, &[&sam_kp]);
        sc.expect_err("Deposit with class 2 (badParams 1005)", r, Some(terr::BAD_PARAMS));
        let mut ixs = e.deposit_ixs(&sc.w, &sam, CLASS_SENIOR, 1_000_000, 0);
        ixs[1].accounts[2].pubkey = e.j_mint;
        let r = sc.w.send_as(&ixs, &[&sam_kp]);
        sc.expect_err("Deposit into the senior class with the junior mint (mintMismatch 1002)", r, Some(terr::MINT_MISMATCH));
        let mut ixs = e.deposit_ixs(&sc.w, &sam, CLASS_SENIOR, 1_000_000, 0);
        ixs[1].accounts[4].pubkey = e.matcher;
        let r = sc.w.send_as(&ixs, &[&sam_kp]);
        sc.expect_err("Deposit naming another program as PV (pvMismatch 1003)", r, Some(terr::PV_MISMATCH));
        let ixs = e.deposit_ixs(&sc.w, &sam, CLASS_SENIOR, 1_000_000, u64::MAX);
        b.e.set_delay(&mut sc.w, 0); // v7 refuses a deposit on a vault with a delay first (1116)
        let r = sc.w.send_as(&ixs, &[&sam_kp]);
        b.e.set_delay(&mut sc.w, 6);
        sc.expect_err("Deposit with minSharesOut above the mint (slippage 1009)", r, Some(terr::SLIPPAGE));
        // ---- Sync
        let mut ix = e.sync_ix(&sc.w, false);
        ix.accounts.swap(1, 2);
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect_err("Sync with the class mints swapped (mintMismatch 1002)", r, Some(terr::MINT_MISMATCH));
        // ---- RequestExit
        let r = e.request_exit(&mut sc.w, &sam, CLASS_SENIOR, 0);
        sc.expect_err("RequestExit of 0 shares (badParams 1005)", r.map(|_| ()), Some(terr::BAD_PARAMS));
        let r = e.request_exit(&mut sc.w, &sam, CLASS_SENIOR, sam_sh + 1);
        sc.expect_err("RequestExit of more shares than the holder has (SPL burn refuses)", r.map(|_| ()), None);
        let r = e.request_exit(&mut sc.w, &jane, CLASS_JUNIOR, jane_sh);
        sc.expect_err("RequestExit of all junior shares breaks the senior's cover (coverViolated 1007)", r.map(|_| ()), Some(terr::COVER_VIOLATED));
        let s = e.snap(&sc.w);
        sc.expect("every refusal above left the tranche as it was", s.cfg.senior_shares == snap0.cfg.senior_shares && s.cfg.junior_shares == snap0.cfg.junior_shares && s.cfg.open_tickets == 0 && s.nav == snap0.nav && s.cfg.pend_s == 0 && s.cfg.pend_j == 0 && sc.w.tok_balance(&sam.s_tok) == sam_sh && sc.w.tok_balance(&jane.j_tok) == jane_sh, format!("{:?}", s.cfg));
        // ---- CloseBatch / LaunchBatch with nothing to do
        let r = e.close_batch(&mut sc.w);
        sc.expect_err("CloseBatch with no open batch (notPending 1019)", r, Some(terr::NOT_PENDING));
        e.to_launch_window(&mut sc.w, 1);
        let r = e.launch(&mut sc.w);
        sc.expect_err("LaunchBatch with no escrowed ticket (noTickets 1105)", r, Some(terr::NO_TICKETS));
        e.to_outside_window(&mut sc.w);
        let r = e.launch(&mut sc.w);
        sc.expect_err("LaunchBatch outside the scheduled window (launchWindow 1107)", r, Some(terr::LAUNCH_WINDOW));

        // ---- Cancel
        sc.w.warp(1);
        let ta = e.request_exit(&mut sc.w, &sam, CLASS_SENIOR, sam_sh).unwrap();
        let r = e.cancel_exit(&mut sc.w, &ta);
        sc.expect_err("CancelExit in the request's own slot (notCancelable 1108)", r, Some(terr::NOT_CANCELABLE));
        sc.w.warp(1);
        let ix = ix_cancel_exit(e.tp, e.cfg, ta.addr(), sc.w.key(jane.u), e.s_mint, jane.s_tok, e.pda);
        let r = sc.w.send_as(&[ix], &[&jane_kp]);
        sc.expect_err("CancelExit signed by someone who is not the ticket owner (ticketMismatch 1011)", r, Some(terr::TICKET_MISMATCH));
        let mid = e.snap(&sc.w);
        sc.expect_eq("escrow: shares left the wallet, stayed in the class (pendS)", (sc.w.tok_balance(&sam.s_tok), mid.cfg.pend_s, mid.s_total()), (0, sam_sh, snap0.s_total()));
        let r = e.cancel_exit(&mut sc.w, &ta);
        sc.expect_ok("the owner cancels in a later slot", r);
        let s = e.snap(&sc.w);
        sc.expect_eq("exactly the escrowed shares are minted back, counters back to 0", (sc.w.tok_balance(&sam.s_tok), s.cfg.pend_s, s.cfg.open_tickets, s.s_total()), (sam_sh, 0, 0, snap0.s_total()));
        sc.expect_eq("ticket account closed", e.ticket_state(&sc.w, &ta.addr()).is_none(), true);
        sc.expect_eq("class state exactly as before the request and cancel", (s.cfg.senior_claim, s.cfg.hw_nav, s.nav), (snap0.cfg.senior_claim, snap0.cfg.hw_nav, snap0.nav));

        // ---- one live exit: A (sam, senior)
        let ta = e.request_exit(&mut sc.w, &sam, CLASS_SENIOR, sam_sh).unwrap();
        sc.w.warp(1);
        e.to_launch_window(&mut sc.w, 1);
        let ixs = e.launch_ixs(&sc.w, false);
        let r = sc.w.send_as(&ixs, &[]);
        sc.expect_err("LaunchBatch after a Sync without the spot flag (notAligned 1114)", r, Some(terr::NOT_ALIGNED));
        let r = e.launch(&mut sc.w);
        sc.expect_ok("LaunchBatch of A", r);
        let r = e.launch(&mut sc.w);
        sc.expect_err("a second LaunchBatch while the batch is open (batchBusy 1010)", r, Some(terr::BATCH_BUSY));
        sc.w.warp(1);
        let r = e.cancel_exit(&mut sc.w, &ta);
        sc.expect_err("CancelExit of a launched ticket (notCancelable 1108)", r, Some(terr::NOT_CANCELABLE));
        // B (jane, junior) requested after the launch: waits for the next one
        let tb = e.request_exit(&mut sc.w, &jane, CLASS_JUNIOR, 50_000_000).unwrap();
        let r = e.complete(&mut sc.w, &tb, true, None);
        sc.expect_err("CompleteExit of a ticket requested after the launch (notEligible 1101)", r, Some(terr::NOT_ELIGIBLE));
        let r = e.complete(&mut sc.w, &ta, false, None);
        sc.expect_err("CompleteExit before the unlock slot (delayActive 1012)", r, Some(DELAY_ACTIVE));
        let mut ix = e.complete_ix(&sc.w, &ta, false, None);
        ix.accounts[2].pubkey = sc.w.key(jane.u);
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect_err("CompleteExit naming another wallet as the ticket owner (ticketMismatch 1011)", r, Some(terr::TICKET_MISMATCH));
        let r = e.close_batch(&mut sc.w);
        sc.expect_err("CloseBatch while an eligible ticket is unpaid and the batch is not expired (batchOpen 1104)", r, Some(terr::BATCH_OPEN));
        e.to_unlock(&mut sc.w);
        e.to_outside_window(&mut sc.w);
        let ixs = e.deposit_ixs(&sc.w, &sam, CLASS_SENIOR, 1_000_000, 0);
        b.e.set_delay(&mut sc.w, 0); // v7 refuses a deposit on a vault with a delay first (1116)
        let r = sc.w.send_as(&ixs, &[&sam_kp]);
        b.e.set_delay(&mut sc.w, 6);
        sc.expect_err("Deposit outside the first launchWindow slots of a cycle (depositWindow 1100)", r, Some(terr::DEPOSIT_WINDOW));
        let w0 = sc.w.wallet_usdc(sam.u);
        let r = e.complete(&mut sc.w, &ta, false, None);
        sc.expect_ok("a stranger completes A at the unlock", r);
        sc.expect_eq("A is paid its launch value (price 1.0: 99_999_000)", sc.w.wallet_usdc(sam.u) - w0, 99_999_000);
        let r = e.cancel_exit(&mut sc.w, &tb);
        sc.expect_err("CancelExit of an unlaunched junior ticket no launch skipped (notCancelable 1108: a junior request holds cover)", r, Some(terr::NOT_CANCELABLE));
        let r = e.close_batch(&mut sc.w);
        sc.expect_ok("CloseBatch once every eligible ticket is paid", r);
        let c = e.cfg_state(&sc.w);
        sc.expect_eq("batch closed, one ticket (B) still escrowed", (c.batch_active, c.open_tickets, c.pend_j), (0, 1, 50_000_000));
        // B rides the next launch
        sc.w.warp(1);
        e.to_launch_window(&mut sc.w, 1);
        let r = e.launch(&mut sc.w);
        sc.expect_ok("LaunchBatch of B (junior group, cover still holds)", r);
        let w1 = sc.w.wallet_usdc(jane.u);
        e.to_unlock(&mut sc.w);
        let r = e.complete(&mut sc.w, &tb, false, None);
        sc.expect_ok("B completes (stranger)", r);
        sc.expect_eq("B is paid 50_000_000 (junior price 1.0 after A left at par)", sc.w.wallet_usdc(jane.u) - w1, 50_000_000);
        let r = e.close_batch(&mut sc.w);
        sc.expect_ok("close", r);
        sc.expect_eq("no open tickets, no escrow, no batch", {
            let c = e.cfg_state(&sc.w);
            (c.open_tickets, c.pend_s + c.pend_j, c.batch_active, c.tkt_pv)
        }, (0, 0, 0, 0));
        let _ = sam_kp;
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}
