//! #392 ("records must hold lamports") in OUR BufferTranche. A record written or bound from a 0-lamport account is deleted by the
//! runtime at the end of the transaction while its effect stays. Checked accounts (see the Lean diff):
//!   Op 0 InitTranche: `cfg`, the fresh IM receipt `imRec` (ghosted here by allocating it to the Insurance Module id), and the
//!   third-party `pool`, `mkt`, `mrec` -- UNBUILDABLE by construction (a ghost cannot carry the valid IM pool / Core market /
//!   launcher record data the earlier checks read), so they have no case here.
//!   Op 1 DepositSenior: the fresh receipt `rec_` (program-owned, signs).
//! Each ghost case has a control (same instruction, same addresses, account funded) that lands.
mod ghost_common;
use ghost_common::*;
use scenario_harness::addons::buffertranche::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "buffer_tranche"];
const USDC: u64 = 1_000_000;

/// InitTranche args for a cfg of our own choosing (cfg address -> tranche PDA -> staging token account owned by it).
fn init_args_for(sc: &mut Scenario, st: &BtStack, cfg: Address, im_rec: Address) -> InitTrancheArgs {
    let (pda, _) = derive_tranche_pda(&st.bt, &cfg);
    let staging = sc.w.token_account(&pda, 0);
    let mut a = st.init_args(&sc.w, TrParams::default());
    a.cfg = cfg;
    a.staging = staging;
    a.im_receipt = im_rec;
    a
}

fn bytes(sc: &Scenario, a: &Address) -> Option<Vec<u8>> {
    sc.w.svm.get_account(a).map(|x| x.data)
}

#[test]
fn addon_392_buffertranche_init_unfunded_imrec() {
    run("addon-392-buffertranche-init-imrec", file!(), Expect::Pass, NEEDS, |sc| {
        let st = BtStack::deploy(&mut sc.w);
        let creator = sc.w.users[st.creator.0].kp.insecure_clone();
        let (cfg_kp, rec_kp) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(cfg_kp.pubkey(), &st.bt, BT_CFG_SIZE);
        let args = init_args_for(sc, &st, cfg_kp.pubkey(), rec_kp.pubkey());
        let ix = ix_init_tranche(&args);
        expect_ghost_refused(sc, "InitTranche: unfunded IM receipt is refused (AccountNotRentExempt at InitTranche)", &[(&rec_kp, st.im, IM_RECEIPT_SIZE)], vec![ix.clone()], &[&cfg_kp, &creator]);
        sc.expect("InitTranche: the funded cfg stayed unwritten (magic 0)", bytes(sc, &cfg_kp.pubkey()).map(|d| d.iter().all(|b| *b == 0)).unwrap_or(false), String::new());
        sc.expect("InitTranche: the refused IM receipt does not exist", sc.w.svm.get_account(&rec_kp.pubkey()).is_none(), String::new());

        // control: the same instruction with a fresh cfg and a FUNDED IM receipt (fresh addresses: on a pre-fix ELF the ghost
        // attempt above has already bound `cfg_kp`, so its address cannot be reused)
        let (cfg_c, rec_c) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(cfg_c.pubkey(), &st.bt, BT_CFG_SIZE);
        sc.w.alloc_at(rec_c.pubkey(), &st.im, IM_RECEIPT_SIZE);
        let ix_c = ix_init_tranche(&init_args_for(sc, &st, cfg_c.pubkey(), rec_c.pubkey()));
        let r = sc.w.send_as(&[ix_c], &[&cfg_c, &rec_c, &creator]);
        sc.expect_ok("InitTranche control: funded IM receipt initialises", r);
        sc.expect("InitTranche control: cfg written", bytes(sc, &cfg_c.pubkey()).map(|d| d.iter().any(|b| *b != 0)).unwrap_or(false), String::new());
    });
}

#[test]
fn addon_392_buffertranche_init_unfunded_cfg() {
    run("addon-392-buffertranche-init-cfg", file!(), Expect::Pass, NEEDS, |sc| {
        let st = BtStack::deploy(&mut sc.w);
        let creator = sc.w.users[st.creator.0].kp.insecure_clone();
        let (cfg_kp, rec_kp) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(rec_kp.pubkey(), &st.im, IM_RECEIPT_SIZE);
        let args = init_args_for(sc, &st, cfg_kp.pubkey(), rec_kp.pubkey());
        let ix = ix_init_tranche(&args);
        expect_ghost_refused(sc, "InitTranche: unfunded cfg is refused (AccountNotRentExempt at InitTranche)", &[(&cfg_kp, st.bt, BT_CFG_SIZE)], vec![ix.clone()], &[&rec_kp, &creator]);
        sc.expect("InitTranche: the refused cfg does not exist", sc.w.svm.get_account(&cfg_kp.pubkey()).is_none(), String::new());
        sc.expect("InitTranche: the funded IM receipt stayed unwritten", bytes(sc, &rec_kp.pubkey()).map(|d| d.iter().all(|b| *b == 0)).unwrap_or(false), String::new());

        // control: same instruction, same addresses, cfg funded
        sc.w.alloc_at(cfg_kp.pubkey(), &st.bt, BT_CFG_SIZE);
        let r = sc.w.send_as(&[ix], &[&cfg_kp, &rec_kp, &creator]);
        sc.expect_ok("InitTranche control: funded cfg initialises", r);
    });
}

#[test]
fn addon_392_buffertranche_deposit_senior_unfunded_receipt() {
    run("addon-392-buffertranche-deposit-senior", file!(), Expect::Pass, NEEDS, |sc| {
        let mut st = BtStack::deploy(&mut sc.w);
        let r = st.init_tranche(&mut sc.w, TrParams::default());
        sc.expect_ok("InitTranche", r);
        let creator = st.creator;
        let r = st.deposit_junior(&mut sc.w, creator, 100 * USDC, true);
        sc.expect_ok("creator junior deposit 100 (cover for the senior)", r);
        let alice = sc.w.user("alice", 1_000);
        let alice_kp = sc.w.users[alice.0].kp.insecure_clone();
        let alice_tok = sc.w.users[alice.0].tok;
        let c = st.cfg(&sc.w);
        let kept = c.jv - c.j_pending;
        let env = st.env(&sc.w);
        let rec_kp = Keypair::new();
        let ix = ix_deposit_senior(&env, rec_kp.pubkey(), true, alice_kp.pubkey(), alice_tok, 50 * USDC, 0, kept, false);

        let (cfg0, wal0, buf0) = (bytes(sc, &st.tr_cfg), sc.w.wallet_usdc(alice), st.buffer(&sc.w));
        expect_ghost_refused(sc, "DepositSenior: unfunded fresh receipt is refused (AccountNotRentExempt at DepositSenior)", &[(&rec_kp, st.bt, BT_REC_SIZE)], vec![ix.clone()], &[&alice_kp]);
        sc.expect("DepositSenior: tranche cfg bytes unchanged", bytes(sc, &st.tr_cfg) == cfg0, String::new());
        sc.expect_eq("DepositSenior: depositor wallet unchanged", sc.w.wallet_usdc(alice), wal0);
        sc.expect_eq("DepositSenior: Core buffer unchanged", st.buffer(&sc.w), buf0);
        sc.expect("DepositSenior: the refused receipt does not exist", sc.w.svm.get_account(&rec_kp.pubkey()).is_none(), String::new());

        // control: same instruction with a fresh FUNDED receipt (on a pre-fix ELF the ghost attempt has already deposited)
        let rec_c = st.new_receipt(&mut sc.w);
        let sv0 = st.cfg(&sc.w).sv;
        let ix_c = ix_deposit_senior(&env, rec_c.pubkey(), true, alice_kp.pubkey(), alice_tok, 50 * USDC, 0, 0, false);
        let r = sc.w.send_as(&[ix_c], &[&alice_kp, &rec_c]);
        sc.expect_ok("DepositSenior control: funded receipt lands", r);
        let c1 = st.cfg(&sc.w);
        sc.expect_eq("DepositSenior control: senior value credited by the deposit", c1.sv - sv0, 50 * USDC);
        sc.expect("DepositSenior control: receipt written with shares", bytes(sc, &rec_c.pubkey()).and_then(|d| parse_tr_receipt(&d).ok()).map(|r| r.shares > 0).unwrap_or(false), String::new());
    });
}
