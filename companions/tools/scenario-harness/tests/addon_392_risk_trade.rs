//! #392 in OUR RiskController, taker side: a GHOST taker portfolio `takerPfl` (Core-owned, 0 lamports) on `Trade` (op 1) and `InitRec` (op 7).
//! In ONE transaction: System Allocate + Assign of the portfolio to Core (never funded), Core InitPortfolio (Core accepts a 0-lamport
//! account), Core DepositCollateral into it, then the RC instruction. Pre-fix the Trade lands (the LP takes the opposite leg, cfg
//! rcLong/rcShort rise, the taker record is created) and the runtime then deletes the portfolio at the end of the transaction: the LP leg
//! and the cfg aggregates stay raised with no holder behind them (and the deposited tokens stay in the vault). Post-fix the RC refuses
//! `takerPfl` with AccountNotRentExempt before any state is touched.
//! Controls: the identical transaction with the portfolio funded (one extra System Transfer) lands.
//! Red-first: on the pre-fix ELF (risk_controller_optb, 4ca9d061) every ghost expectation fails ("ACCEPTED"), controls pass.
mod ghost_common;
use ghost_common::*;
use scenario_harness::addons::risk::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::UserId;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const ELF: &str = "risk_controller_optb";
const X: u64 = 20 * POS_SCALE;
const DEPOSIT: u64 = 5_000 * 1_000_000;
const FUND: u64 = 1_000_000_000;

/// System Transfer (op 2) payer -> `to`.
fn transfer(from: Address, to: Address, lamports: u64) -> Instruction {
    let mut d = 2u32.to_le_bytes().to_vec();
    d.extend_from_slice(&lamports.to_le_bytes());
    Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &d, vec![AccountMeta::new(from, true), AccountMeta::new(to, false)])
}

/// Core InitPortfolio + DepositCollateral of `u`'s wallet into `pfl` (a portfolio that is NOT the user's own funded one).
fn init_and_deposit(sc: &Scenario, u: UserId, pfl: Address) -> Vec<Instruction> {
    let us = &sc.w.users[u.0];
    vec![
        ix_init_portfolio(sc.w.core, sc.w.dex, pfl, us.kp.pubkey()),
        ix_collateral(sc.w.core, sc.w.dex, pfl, us.kp.pubkey(), us.tok, sc.w.mint, sc.w.vault, DEPOSIT, false),
    ]
}

struct Snap {
    cfg_data: Vec<u8>,
    rc_long: u64,
    rc_short: u64,
    lp_leg: Option<(u8, u64)>,
    lp_capital: u64,
    vault: u64,
    taker_tok: u64,
}
fn snap(sc: &Scenario, rc: &RiskStack, u: UserId) -> Snap {
    let cfg_data = sc.w.svm.get_account(&rc.cfg).unwrap().data;
    let c = parse_risk_cfg(&cfg_data).unwrap();
    Snap {
        rc_long: c.rc_long,
        rc_short: c.rc_short,
        cfg_data,
        lp_leg: rc.lp_leg(&sc.w),
        lp_capital: sc.w.read_u64(&rc.lp, PFL_CAPITAL),
        vault: sc.w.tok_balance(&sc.w.vault),
        taker_tok: sc.w.tok_balance(&sc.w.users[u.0].tok),
    }
}

#[test]
fn addon_392_risk_ghost_taker() {
    run("addon-392-risk-trade", file!(), Expect::Pass, &["core_percolator", ELF], |sc| {
        let payer = sc.w.payer.pubkey();
        let core = sc.w.core;

        // ---- Trade: control (funded taker portfolio) on its own stack ----
        let rc_c = RiskStack::deploy(&mut sc.w, ELF, RiskParams::default());
        let taker_c = sc.w.user("taker-control", 10_000);
        let pfl_c = Keypair::new();
        let b = rc_c.book(&sc.w);
        let mut ixs = vec![transfer(payer, pfl_c.pubkey(), FUND)];
        ixs.extend(init_and_deposit(sc, taker_c, pfl_c.pubkey()));
        ixs.push(cu_limit(1_400_000));
        ixs.push(ix_trade_rc(&b, pfl_c.pubkey(), sc.w.key(taker_c), true, X, 0, false, &[]));
        let owner_c = sc.w.users[taker_c.0].kp.insecure_clone();
        let r = send_ghost_ok(sc, &[(&pfl_c, core, PFL_SIZE)], ixs, &[&owner_c]);
        sc.expect_ok("Trade control: funded taker portfolio (alloc+assign+transfer, InitPortfolio, deposit, RC Trade in one tx) lands", r);
        sc.w.extra_portfolios.push(pfl_c.pubkey());
        let c = rc_c.cfg(&sc.w);
        sc.expect("Trade control: cfg.rcLong raised, LP took the opposite (short) leg", c.rc_long > 0 && rc_c.lp_leg(&sc.w).map(|l| l.0) == Some(SIDE_SHORT), format!("rcLong {} lp {:?}", c.rc_long, rc_c.lp_leg(&sc.w)));
        let rec_c = derive_taker_rec(&rc_c.prog, &rc_c.cfg, &pfl_c.pubkey()).0;
        sc.expect("Trade control: taker record exists and the funded portfolio survives", sc.w.svm.get_account(&rec_c).is_some() && sc.w.svm.get_account(&pfl_c.pubkey()).is_some(), String::new());

        // ---- Trade: ghost taker portfolio on a fresh stack ----
        let rc = RiskStack::deploy(&mut sc.w, ELF, RiskParams::default());
        let taker = sc.w.user("taker-ghost", 10_000);
        let owner = sc.w.users[taker.0].kp.insecure_clone();
        let pfl_g = Keypair::new();
        let b = rc.book(&sc.w);
        let before = snap(sc, &rc, taker);
        let mut ixs = init_and_deposit(sc, taker, pfl_g.pubkey());
        ixs.push(cu_limit(1_400_000));
        ixs.push(ix_trade_rc(&b, pfl_g.pubkey(), sc.w.key(taker), true, X, 0, false, &[]));
        expect_ghost_refused_early(sc, "Trade: ghost takerPfl (alloc+assign, InitPortfolio, deposit, RC Trade in one tx) is refused (AccountNotRentExempt at RC Trade; with a Core that has the #392 fix already at InitPortfolio)", &[(&pfl_g, core, PFL_SIZE)], ixs, &[&owner], &[0]);
        let after = snap(sc, &rc, taker);
        sc.expect_eq("Trade (ghost): cfg rcLong / rcShort did not move", (after.rc_long, after.rc_short), (before.rc_long, before.rc_short));
        sc.expect("Trade (ghost): cfg bytes unchanged", after.cfg_data == before.cfg_data, String::new());
        sc.expect_eq("Trade (ghost): LP leg unchanged (still flat)", after.lp_leg, before.lp_leg);
        sc.expect_eq("Trade (ghost): LP capital unchanged", after.lp_capital, before.lp_capital);
        sc.expect_eq("Trade (ghost): vault balance and taker wallet unchanged (the deposit was rolled back)", (after.vault, after.taker_tok), (before.vault, before.taker_tok));
        let rec_g = derive_taker_rec(&rc.prog, &rc.cfg, &pfl_g.pubkey()).0;
        sc.expect("Trade (ghost): no taker record and no portfolio exist afterwards", sc.w.svm.get_account(&rec_g).is_none() && sc.w.svm.get_account(&pfl_g.pubkey()).is_none(), String::new());

        // ---- InitRec (op 7): ghost takerPfl refused, funded control lands (fresh stack, nothing traded) ----
        let rc2 = RiskStack::deploy(&mut sc.w, ELF, RiskParams::default());
        let b2 = rc2.book(&sc.w);
        let t2 = sc.w.user("taker-initrec", 10_000);
        let o2 = sc.w.users[t2.0].kp.insecure_clone();

        let pfl_ok = Keypair::new();
        let ixs = vec![transfer(payer, pfl_ok.pubkey(), FUND), ix_init_portfolio(core, sc.w.dex, pfl_ok.pubkey(), o2.pubkey()), ix_init_rec(&b2, payer, pfl_ok.pubkey())];
        let r = send_ghost_ok(sc, &[(&pfl_ok, core, PFL_SIZE)], ixs, &[&o2]);
        sc.expect_ok("InitRec control: funded takerPfl lands", r);
        sc.w.extra_portfolios.push(pfl_ok.pubkey());
        let rec_ok = derive_taker_rec(&rc2.prog, &rc2.cfg, &pfl_ok.pubkey()).0;
        let rec = sc.w.svm.get_account(&rec_ok).and_then(|a| parse_taker_rec(&a.data).ok());
        sc.expect("InitRec control: the record exists and is bound to cfg and the portfolio", rec.as_ref().map(|r| r.cfg == rc2.cfg && r.portfolio == pfl_ok.pubkey()).unwrap_or(false), format!("{rec:?}"));

        let pfl_ir = Keypair::new();
        let ixs = vec![ix_init_portfolio(core, sc.w.dex, pfl_ir.pubkey(), o2.pubkey()), ix_init_rec(&b2, payer, pfl_ir.pubkey())];
        expect_ghost_refused_early(sc, "InitRec: ghost takerPfl is refused (AccountNotRentExempt at InitRec; with a Core that has the #392 fix already at InitPortfolio)", &[(&pfl_ir, core, PFL_SIZE)], ixs, &[&o2], &[0]);
        let rec_ir = derive_taker_rec(&rc2.prog, &rc2.cfg, &pfl_ir.pubkey()).0;
        sc.expect("InitRec (ghost): no record was created for the ghost portfolio", sc.w.svm.get_account(&rec_ir).is_none(), String::new());
    });
}
