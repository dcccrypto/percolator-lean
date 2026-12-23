//! #392 ("records must hold lamports") in OUR EarnTranche. Checked accounts (see the Lean diff):
//!   Op 0 InitTranche: `cfg` and the fresh PV receipt `receipt` (PV-owned; ghosted here by allocating it to the PercolatorVault id);
//!   `vault` and `pfl` are third-party records the earlier checks read with valid data: UNBUILDABLE by construction (no case).
//!   Op 3 RequestExit: the fresh `ticket` (program-owned, signs): the user's shares must not be burned and no counter may move.
//! Each ghost case has a control (same instruction, same addresses, account funded) that lands.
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

fn bytes(sc: &Scenario, a: &Address) -> Option<Vec<u8>> {
    sc.w.svm.get_account(a).map(|x| x.data)
}

struct Base {
    tp: Address,
    pv: Address,
    matcher: Address,
    pins: Address,
    market_id: u64,
}

/// Programs, pins and a market (copy of `EarnStack::deploy_on` up to the per-vault part).
fn base(sc: &mut Scenario) -> Base {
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
    Base { tp, pv, matcher, pins: derive_pins(&tp).0, market_id: w.markets[market.0].id }
}

/// A fresh PV vault plus the per-tranche accounts for `cfg` (mints, cash token account); returns the InitTranche instruction for (cfg, receipt).
fn init_ix(sc: &mut Scenario, b: &Base, cfg: Address, receipt: Address) -> solana_instruction::Instruction {
    let w = &mut sc.w;
    let (vault, vault_pfl, _auth, _fee) = make_pv_vault(w, &b.pv, &b.matcher, b.market_id, 0, 6);
    let (pda, bump) = derive_tranche_pda(&b.tp, &cfg);
    let mint = w.mint;
    let mk = |w: &mut scenario_harness::world::World| {
        let m = Keypair::new().pubkey();
        w.svm.set_account(m, Account { lamports: 10_000_000, data: spl_mint_data(6, &pda), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        m
    };
    let s_mint = mk(w);
    let j_mint = mk(w);
    let cash_tok = Keypair::new().pubkey();
    w.svm.set_account(cash_tok, Account { lamports: 10_000_000, data: spl_token_data(&mint, &pda, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let core = w.core;
    ix_init_tranche(b.tp, cfg, core, w.dex, mint, b.pv, vault, receipt, s_mint, j_mint, pda, bump, vault_pfl, b.pins, cash_tok, &InitParams::default())
}

#[test]
fn addon_392_earn_init_unfunded_records() {
    run("addon-392-earn-init", file!(), Expect::Pass, NEEDS, |sc| {
        let b = base(sc);

        // --- ghost PV receipt, funded cfg
        let (cfg_kp, rec_kp) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(cfg_kp.pubkey(), &b.tp, TRANCHE_CFG_SIZE);
        let ix = init_ix(sc, &b, cfg_kp.pubkey(), rec_kp.pubkey());
        expect_ghost_refused(sc, "InitTranche: unfunded PV receipt is refused (AccountNotRentExempt at InitTranche)", &[(&rec_kp, b.pv, PV_RECEIPT_SIZE)], vec![ix], &[&cfg_kp]);
        sc.expect("InitTranche: the funded cfg stayed unwritten (magic 0)", bytes(sc, &cfg_kp.pubkey()).map(|d| d.iter().all(|x| *x == 0)).unwrap_or(false), String::new());
        sc.expect("InitTranche: the refused receipt does not exist", sc.w.svm.get_account(&rec_kp.pubkey()).is_none(), String::new());
        // control: fresh cfg + FUNDED receipt (on a pre-fix ELF the ghost attempt has already bound `cfg_kp`)
        let (cfg_c, rec_c) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(cfg_c.pubkey(), &b.tp, TRANCHE_CFG_SIZE);
        sc.w.alloc_at(rec_c.pubkey(), &b.pv, PV_RECEIPT_SIZE);
        let ix_c = init_ix(sc, &b, cfg_c.pubkey(), rec_c.pubkey());
        let r = sc.w.send_as(&[ix_c], &[&cfg_c]);
        sc.expect_ok("InitTranche control: funded receipt initialises", r);
        sc.expect("InitTranche control: cfg written (magic ETRN)", bytes(sc, &cfg_c.pubkey()).map(|d| d[0..4] == MAGIC_ETRN.to_le_bytes()).unwrap_or(false), String::new());

        // --- ghost cfg, funded PV receipt (a second vault, so the first tranche does not interfere)
        let (cfg2, rec2) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(rec2.pubkey(), &b.pv, PV_RECEIPT_SIZE);
        let ix2 = init_ix(sc, &b, cfg2.pubkey(), rec2.pubkey());
        expect_ghost_refused(sc, "InitTranche: unfunded cfg is refused (AccountNotRentExempt at InitTranche)", &[(&cfg2, b.tp, TRANCHE_CFG_SIZE)], vec![ix2.clone()], &[]);
        sc.expect("InitTranche: the refused cfg does not exist", sc.w.svm.get_account(&cfg2.pubkey()).is_none(), String::new());
        sc.expect("InitTranche: the funded receipt stayed unwritten", bytes(sc, &rec2.pubkey()).map(|d| d.iter().all(|x| *x == 0)).unwrap_or(false), String::new());
        sc.w.alloc_at(cfg2.pubkey(), &b.tp, TRANCHE_CFG_SIZE);
        let r = sc.w.send_as(&[ix2], &[&cfg2]);
        sc.expect_ok("InitTranche control: funded cfg initialises", r);
    });
}

#[test]
fn addon_392_earn_request_exit_unfunded_ticket() {
    run("addon-392-earn-request-exit", file!(), Expect::Pass, NEEDS, |sc| {
        let b = standard_bed(&mut sc.w);
        let e = &b.e;
        let sam = b.sam;
        let sam_kp = sc.w.users[sam.u.0].kp.insecure_clone();
        let sam_sh = sc.w.tok_balance(&sam.s_tok);
        let half = sam_sh / 2;
        sc.expect("bed: sam holds senior shares", sam_sh > 0, format!("{sam_sh}"));
        sc.w.warp(1);

        let ticket = Keypair::new();
        let ix = ix_request_exit(e.tp, e.cfg, ticket.pubkey(), sam_kp.pubkey(), sam.s_tok, e.s_mint, CLASS_SENIOR, half, None);
        let (cfg0, tok0, sup0) = (bytes(sc, &e.cfg), sc.w.tok_balance(&sam.s_tok), e.snap(&sc.w).s_supply);
        let c0 = e.cfg_state(&sc.w);
        expect_ghost_refused(sc, "RequestExit: unfunded ticket is refused (AccountNotRentExempt at RequestExit)", &[(&ticket, e.tp, TICKET_SIZE)], vec![ix], &[&sam_kp]);
        let c1 = e.cfg_state(&sc.w);
        sc.expect("RequestExit: cfg bytes unchanged", bytes(sc, &e.cfg) == cfg0, String::new());
        sc.expect_eq("RequestExit: user's shares not burned", sc.w.tok_balance(&sam.s_tok), tok0);
        sc.expect_eq("RequestExit: share supply unchanged", e.snap(&sc.w).s_supply, sup0);
        sc.expect_eq("RequestExit: pendS / pendCntS / openTickets / ticketSeq unchanged", (c1.pend_s, c1.pend_cnt_s, c1.open_tickets, c1.ticket_seq), (c0.pend_s, c0.pend_cnt_s, c0.open_tickets, c0.ticket_seq));
        sc.expect("RequestExit: the refused ticket does not exist", sc.w.svm.get_account(&ticket.pubkey()).is_none(), String::new());

        // control: same instruction (half the shares again) with a fresh FUNDED ticket (on a pre-fix ELF the ghost attempt
        // has already escrowed the first half)
        let t2 = Keypair::new();
        sc.w.alloc_at(t2.pubkey(), &e.tp, TICKET_SIZE);
        let c_before = e.cfg_state(&sc.w);
        let ix_c = ix_request_exit(e.tp, e.cfg, t2.pubkey(), sam_kp.pubkey(), sam.s_tok, e.s_mint, CLASS_SENIOR, half, None);
        let bal = sc.w.tok_balance(&sam.s_tok);
        let r = sc.w.send_as(&[ix_c], &[&sam_kp, &t2]);
        sc.expect_ok("RequestExit control: funded ticket lands", r);
        let c2 = e.cfg_state(&sc.w);
        sc.expect_eq("RequestExit control: half burned into escrow, counters +1", (bal - sc.w.tok_balance(&sam.s_tok), c2.pend_s - c_before.pend_s, c2.pend_cnt_s - c_before.pend_cnt_s, c2.open_tickets - c_before.open_tickets, c2.ticket_seq - c_before.ticket_seq), (half, half, 1, 1, 1));
        sc.expect("RequestExit control: ticket written", e.ticket_state(&sc.w, &t2.pubkey()).is_some(), String::new());
    });
}
