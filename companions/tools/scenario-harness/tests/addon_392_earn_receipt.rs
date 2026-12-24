//! #392 in OUR EarnTranche Deposit (op 1): the first-deposit PV receipt birth. The first Deposit passes the pinned PV receipt (cfg.pvReceipt)
//! as a SIGNER: PercolatorVault DepositVault writes the receipt (magic, vault, owner, shares) and the tranche records it (recExp). If that account
//! holds 0 lamports the runtime deletes it at the end of the transaction: the deposit is booked (shares minted to the user, NAV counts the
//! receipt) while the PV share receipt is gone. `requireFunded receipt` in handleDeposit refuses first.
//! How a ghost receipt can be pinned at all: the NEW InitTranche refuses an unfunded receipt, so no cfg created by the new ELF names a ghost. The
//! state is reachable on cfgs created by the pre-fix ELF (its InitTranche accepted a ghost receipt, which the runtime deleted). The test builds
//! that legacy state directly: a funded InitTranche, then the receipt account is deleted (`svm.set_account` with 0 lamports), then the receipt key
//! (the Init creator holds its keypair) is re-created in the Deposit transaction by System Allocate + Assign to PV and never funded.
//! Control (separate scenario, fresh stack): the same first deposit with the funded receipt lands.
//! Red-first: on the pre-fix ELF (release 1798d50e) the ghost deposit is accepted.
mod ghost_common;
use ghost_common::*;
use scenario_harness::addons::earn::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_account::Account;
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];
const DEP: u64 = 200_000_000;

struct Bed {
    tp: Address,
    pv: Address,
    cfg: Address,
    pda: Address,
    vault: Address,
    vault_pfl: Address,
    receipt_kp: Keypair,
    s_mint: Address,
    j_mint: Address,
    user: Keypair,
    user_tok: Address,
    j_tok: Address,
}

/// Copy of `EarnStack::deploy_on` that keeps the receipt keypair, plus one funded user with a junior share account.
fn bed(sc: &mut Scenario) -> Bed {
    let w = &mut sc.w;
    let market = w.market(MarketParams::default());
    let tp = w.load("earn_tranche");
    let pv = w.load("core_percolator_vault");
    let matcher = w.load("core_oracle_amm_matcher");
    let admin = w.admin.insecure_clone();
    set_upgrade_authority(w, &tp, &admin.pubkey());
    let core = w.core;
    let ix = ix_init_pins(tp, admin.pubkey(), core, pv);
    w.send_as(&[ix], &[&admin]).unwrap_or_else(|e| panic!("InitPins: {e} {:?}", e.logs));
    let pins = derive_pins(&tp).0;
    let market_id = w.markets[market.0].id;
    let (vault, vault_pfl, _auth, _fee) = make_pv_vault(w, &pv, &matcher, market_id, 0, 6);
    let mint = w.mint;
    let cfg_kp = Keypair::new();
    let cfg = cfg_kp.pubkey();
    w.alloc_at(cfg, &tp, TRANCHE_CFG_SIZE);
    let (pda, bump) = derive_tranche_pda(&tp, &cfg);
    let mk = |w: &mut scenario_harness::world::World| {
        let m = Keypair::new().pubkey();
        w.svm.set_account(m, Account { lamports: 10_000_000, data: spl_mint_data(6, &pda), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        m
    };
    let (s_mint, j_mint) = (mk(w), mk(w));
    let cash_tok = Keypair::new().pubkey();
    w.svm.set_account(cash_tok, Account { lamports: 10_000_000, data: spl_token_data(&mint, &pda, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let receipt_kp = Keypair::new();
    w.alloc_at(receipt_kp.pubkey(), &pv, PV_RECEIPT_SIZE);
    let ix = ix_init_tranche(tp, cfg, core, w.dex, mint, pv, vault, receipt_kp.pubkey(), s_mint, j_mint, pda, bump, vault_pfl, pins, cash_tok, &InitParams::default());
    w.send_as(&[ix], &[&cfg_kp]).unwrap_or_else(|e| panic!("InitTranche: {e} {:?}", e.logs));
    let u = w.user("jane", 1_000);
    let (user, user_tok) = (w.users[u.0].kp.insecure_clone(), w.users[u.0].tok);
    let j_tok = Keypair::new().pubkey();
    w.svm.set_account(j_tok, Account { lamports: 10_000_000, data: spl_token_data(&j_mint, &user.pubkey(), 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    Bed { tp, pv, cfg, pda, vault, vault_pfl, receipt_kp, s_mint, j_mint, user, user_tok, j_tok }
}

fn first_deposit(sc: &Scenario, b: &Bed) -> Vec<solana_instruction::Instruction> {
    let w = &sc.w;
    let tail = pv_deposit_tail(b.vault, b.receipt_kp.pubkey(), true, b.pda, b.user_tok, w.dex, b.vault_pfl, w.mint, w.vault, w.core);
    ix_deposit(b.tp, b.cfg, b.user.pubkey(), b.user_tok, b.j_mint, b.j_tok, b.pv, b.pda, tail, CLASS_JUNIOR, DEP, 0)
}

#[test]
fn addon_392_earn_deposit_receipt_control() {
    run("addon-392-earn-deposit-receipt-control", file!(), Expect::Pass, NEEDS, |sc| {
        let b = bed(sc);
        let ixs = first_deposit(sc, &b);
        let r = sc.w.send_as(&ixs, &[&b.user, &b.receipt_kp]);
        sc.expect_ok("Deposit control: first deposit with the funded PV receipt lands", r);
        let rec = sc.w.svm.get_account(&b.receipt_kp.pubkey());
        sc.expect("Deposit control: the receipt exists, holds lamports and is initialised", rec.map(|a| a.lamports > 0 && a.data[0..4] != [0, 0, 0, 0]).unwrap_or(false), String::new());
        let _ = b.s_mint;
    });
}

#[test]
fn addon_392_earn_deposit_ghost_receipt() {
    run("addon-392-earn-deposit-receipt-ghost", file!(), Expect::Pass, NEEDS, |sc| {
        let b = bed(sc);
        // legacy state: the receipt pinned by the cfg no longer exists (what a pre-fix ghost InitTranche leaves behind)
        sc.w.svm.set_account(b.receipt_kp.pubkey(), Account { lamports: 0, data: vec![], owner: SYSTEM_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        sc.expect("setup: the pinned receipt does not exist", sc.w.svm.get_account(&b.receipt_kp.pubkey()).map(|a| a.lamports == 0).unwrap_or(true), String::new());
        let ixs = first_deposit(sc, &b);
        let cfg0 = sc.w.svm.get_account(&b.cfg).unwrap().data;
        let (tok0, sh0) = (sc.w.tok_balance(&b.user_tok), sc.w.tok_balance(&b.j_tok));
        let f = expect_ghost_refused(sc, "Deposit: unfunded PV receipt is refused (AccountNotRentExempt at Deposit)", &[(&b.receipt_kp, b.pv, PV_RECEIPT_SIZE)], ixs, &[&b.user]);
        if let Some(f) = &f { sc.note(format!("refusal: {} ix {:?} logs {:?}", f.text, f.ix_index, f.logs)); }
        sc.expect("Deposit (ghost receipt): cfg bytes unchanged", sc.w.svm.get_account(&b.cfg).unwrap().data == cfg0, String::new());
        sc.expect_eq("Deposit (ghost receipt): the user's cash and shares unchanged", (sc.w.tok_balance(&b.user_tok), sc.w.tok_balance(&b.j_tok)), (tok0, sh0));
        sc.expect("Deposit (ghost receipt): the refused receipt does not exist", sc.w.svm.get_account(&b.receipt_kp.pubkey()).map(|a| a.lamports == 0).unwrap_or(true), String::new());
    });
}
