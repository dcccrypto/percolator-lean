//! #392 in OUR LongTailVault InitVault (Op 0): the accounts the vault BINDS (cfg, relay, rcfg, lpPfl, mkt) must hold lamports.
//! This file covers rcfg, lpPfl and mkt (cfg and relay: addon_392_ltv_relay.rs; DepositSenior holder: the last test of this file).
//! Each ghost is made in the SAME transaction by its owning program (System Allocate + Assign, then RC InitRisk / Core CreateMarket /
//! Core InitPortfolio-via-InitRisk, never funded), then InitVault binds it. The runtime deletes it at the end of the transaction and the vault cfg
//! would point at a vanished account (and its address could be re-created with other data by the owner program).
//! Which check refuses where:
//!   * release RC / Core refuse the ghost themselves at InitRisk / CreateMarket (early, index in `early`): the vault never sees it.
//!   * the LTV guard itself is isolated by ADDON392_STRICT=1 with the pre-392 Core (pre392/) AND the previous RC (pre392/risk_controller_prev.so,
//!     release 4ca9d061, which does not refuse an unfunded rcfg), see CI step "pre-fix Core (strict)".
//! Controls: the same transaction with the account funded (transfer after Allocate) lands.
//! Red-first: on the previous LTV ELF (release 202cdb29) every ghost is ACCEPTED when the earlier programs let it through.
mod ghost_common;
use ghost_common::*;
use scenario_harness::addons::feedrelay::{self as fr, derive_relay_pda, ix_init_relay, set_upgrade_authority, FeedRelayStack, InitRelayParams, RELAY_CFG_SIZE};
use scenario_harness::addons::risk::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const RC: &str = "risk_controller_optb";
const LTV_CFG: usize = 320;
const ROOT_SIZE: usize = 312;
const NEEDS: &[&str] = &["core_percolator", "long_tail_vault", RC, "feed_relay"];

fn transfer(from: Address, to: Address, lamports: u64) -> Instruction {
    let mut d = 2u32.to_le_bytes().to_vec();
    d.extend_from_slice(&lamports.to_le_bytes());
    Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &d, vec![AccountMeta::new(from, true), AccountMeta::new(to, false)])
}
fn ro(a: Address, s: bool) -> AccountMeta { AccountMeta::new_readonly(a, s) }

#[allow(clippy::too_many_arguments)]
fn ix_ltv_root(prog: Address, root: Address, auth: Address, perc: Address, rc: Address, relay: Address, guardian: Address, dial: Address, feed_owner: Address) -> Instruction {
    let mut d = vec![0u8; 176];
    d[0] = 7;
    d[8..40].copy_from_slice(guardian.as_ref());
    d[40..72].copy_from_slice(dial.as_ref());
    d[72..104].copy_from_slice(feed_owner.as_ref());
    Instruction { program_id: prog, data: d, accounts: vec![AccountMeta::new(root, true), ro(auth, true), ro(prog, false), ro(fr::program_data_of(&prog), false), ro(perc, false), ro(rc, false), ro(relay, false)] }
}

#[allow(clippy::too_many_arguments)]
fn ix_ltv_init(prog: Address, cfg: Address, payer: Address, perc: Address, dex: Address, mkt: Address, lp: Address, rc: Address, rcfg: Address, root: Address, relay: Address, junior: Address) -> Instruction {
    let (pda, bump) = Address::find_program_address(&[b"pltv", cfg.as_ref()], &prog);
    let mut d = vec![0u8; 64];
    d[1] = bump;
    d[8..16].copy_from_slice(&150u64.to_le_bytes());
    d[16..24].copy_from_slice(&2000u64.to_le_bytes());
    d[24..32].copy_from_slice(&1u64.to_le_bytes());
    d[32..64].copy_from_slice(junior.as_ref());
    Instruction { program_id: prog, data: d, accounts: vec![AccountMeta::new(cfg, true), ro(payer, true), ro(perc, false), ro(dex, false), ro(mkt, false), ro(lp, false), ro(rc, false), ro(rcfg, false), ro(pda, false), ro(root, false), ro(relay, false)] }
}

struct Fx { f: FeedRelayStack, prog: Address, root: Address, rc: Address, dial: Address, guardian: Address, payer: Address, core: Address, dex: Address }

fn fixture(sc: &mut Scenario) -> Fx {
    let payer = sc.w.payer.pubkey();
    let f = FeedRelayStack::deploy_with(sc.w_mut(), InitRelayParams::default(), MarketParams::default());
    let admin = sc.w.admin.insecure_clone();
    let prog = sc.w.load("long_tail_vault");
    let rc = sc.w.load(RC);
    set_upgrade_authority(&mut sc.w, &prog, &admin.pubkey());
    let (guardian, dial, core, dex) = (Keypair::new().pubkey(), Keypair::new().pubkey(), sc.w.core, sc.w.dex);
    let root = Keypair::new();
    sc.w.alloc_at(root.pubkey(), &prog, ROOT_SIZE);
    let ix = ix_ltv_root(prog, root.pubkey(), admin.pubkey(), core, rc, f.rp, guardian, dial, f.pyth_owner);
    let r = sc.w.send_as(&[ix], &[&root, &admin]);
    sc.expect_ok("setup: funded LTV root", r);
    Fx { f, prog, root: root.pubkey(), rc, dial, guardian, payer, core, dex }
}

fn good(fx: &Fx, k: &Address) -> InitRelayParams { InitRelayParams { ewma_alpha_bps: 1000, pda_bump: derive_relay_pda(&fx.f.rp, k).1, ..InitRelayParams::default() } }

/// A relay-priced market (oracleAuth = PDA of `relay`) with its funded relay cfg created in an earlier transaction.
fn market_with_relay(sc: &mut Scenario, fx: &Fx) -> (scenario_harness::world::MarketId, Keypair) {
    let relay = Keypair::new();
    let mut mp = RiskParams::default().market;
    mp.reward_recipient = Some(fx.payer);
    let m = sc.w.market_external(mp, derive_relay_pda(&fx.f.rp, &relay.pubkey()).0);
    sc.w.alloc_at(relay.pubkey(), &fx.f.rp, RELAY_CFG_SIZE);
    let ix = ix_init_relay(fx.f.rp, relay.pubkey(), fx.core, fx.f.source, fx.guardian, sc.w.mkt(m), &good(fx, &relay.pubkey()));
    let r = sc.w.send_as(&[ix], &[&relay]);
    sc.expect_ok("setup: funded relay cfg on the relay-priced market", r);
    (m, relay)
}

fn vault_magic(sc: &Scenario, vcfg: &Address) -> u32 {
    sc.w.svm.get_account(vcfg).map(|a| u32::from_le_bytes(a.data[0..4].try_into().unwrap())).unwrap_or(0)
}

#[derive(Clone, Copy, PartialEq)]
enum Ghost { Rcfg, LpPfl }

/// One InitRisk + InitVault transaction; `ghost` is the account left unfunded (None = control: all funded).
fn rc_lp_case(sc: &mut Scenario, fx: &Fx, ghost: Option<Ghost>, name: &str) {
    let (m, relay) = market_with_relay(sc, fx);
    let (rcfg, lp_kp, vcfg) = (Keypair::new(), Keypair::new(), Keypair::new());
    sc.w.alloc_at(vcfg.pubkey(), &fx.prog, LTV_CFG);
    let mkt = sc.w.mkt(m);
    let (pda, bump) = derive_rc_pda(&fx.rc, &rcfg.pubkey());
    let lp_auth = Address::find_program_address(&[b"pltv", vcfg.pubkey().as_ref()], &fx.prog).0;
    let init_risk = ix_init_risk(fx.rc, rcfg.pubkey(), fx.payer, fx.core, fx.dex, mkt, lp_kp.pubkey(), pda, bump, &Dials::default(), fx.dial, lp_auth, Keypair::new().pubkey());
    let init_vault = ix_ltv_init(fx.prog, vcfg.pubkey(), fx.payer, fx.core, fx.dex, mkt, lp_kp.pubkey(), fx.rc, rcfg.pubkey(), fx.root, relay.pubkey(), fx.payer);
    let ixs = vec![cu_limit(1_400_000), init_risk, init_vault];
    // allocation of both rcfg and lp (Allocate + Assign, 0 lamports); the control funds both with a transfer; a ghost case funds the other one
    let fund_rcfg = ghost != Some(Ghost::Rcfg);
    let fund_lp = ghost != Some(Ghost::LpPfl);
    let mut pre = vec![];
    if fund_rcfg { pre.push(transfer(fx.payer, rcfg.pubkey(), 1_000_000_000)); }
    if fund_lp { pre.push(transfer(fx.payer, lp_kp.pubkey(), 1_000_000_000)); }
    let mut all_ixs = pre.clone();
    all_ixs.extend(ixs.clone());
    let shift = pre.len();
    let ghosts: [(&Keypair, Address, usize); 2] = [(&rcfg, fx.rc, RC_CFG_SIZE), (&lp_kp, fx.core, PFL_SIZE)];
    match ghost {
        None => {
            let r = send_ghost_ok(sc, &ghosts, all_ixs, &[&vcfg]);
            sc.expect_ok(&format!("{name} control: rcfg + lpPfl funded, InitRisk + InitVault in one tx land"), r);
            sc.expect(&format!("{name} control: the vault cfg is written"), vault_magic(sc, &vcfg.pubkey()) != 0, String::new());
        }
        Some(_) => {
            let early = [1 + shift];
            expect_ghost_refused_early(sc, &format!("{name}: refused (AccountNotRentExempt at InitVault; at InitRisk when the release RC / Core already refuse it)"), &ghosts, all_ixs, &[&vcfg], &early);
            sc.expect(&format!("{name}: the vault cfg was not written"), vault_magic(sc, &vcfg.pubkey()) == 0, format!("magic {:#x}", vault_magic(sc, &vcfg.pubkey())));
        }
    }
}

#[test]
fn addon_392_ltv_initvault_rcfg() {
    run("addon-392-ltv-init-rcfg", file!(), Expect::Pass, NEEDS, |sc| {
        let fx = fixture(sc);
        rc_lp_case(sc, &fx, None, "InitVault (rcfg)");
        rc_lp_case(sc, &fx, Some(Ghost::Rcfg), "InitVault: ghost rcfg (made by InitRisk in the same tx)");
    });
}

#[test]
fn addon_392_ltv_initvault_lp_pfl() {
    run("addon-392-ltv-init-lp", file!(), Expect::Pass, NEEDS, |sc| {
        let fx = fixture(sc);
        rc_lp_case(sc, &fx, None, "InitVault (lpPfl)");
        rc_lp_case(sc, &fx, Some(Ghost::LpPfl), "InitVault: ghost lpPfl (made by InitRisk's Core CPI in the same tx)");
    });
}

/// Ghost `mkt`: the Core market is created by Core CreateMarket in the SAME transaction (Allocate + Assign to Core first, never funded), and its
/// FeedRelay cfg is created and funded in that transaction too (InitRelay reads the new market), then InitRisk and InitVault bind the market.
/// `funded = true` is the control (market funded by a transfer after Allocate).
fn mkt_case(sc: &mut Scenario, fx: &Fx, funded: bool, name: &str) {
    let (mkt_kp, relay, rcfg, vcfg, lp) = (Keypair::new(), Keypair::new(), Keypair::new(), Keypair::new(), Keypair::new());
    let admin = sc.w.admin.insecure_clone();
    let mkt = mkt_kp.pubkey();
    let mut mp = RiskParams::default().market;
    mp.reward_recipient = Some(fx.payer);
    let (relay_pda, _) = derive_relay_pda(&fx.f.rp, &relay.pubkey());
    sc.w.alloc_at(rcfg.pubkey(), &fx.rc, RC_CFG_SIZE);
    sc.w.alloc_at(vcfg.pubkey(), &fx.prog, LTV_CFG);
    let lp_addr = sc.w.alloc(&fx.core, PFL_SIZE);
    let _ = lp;
    let (pda, bump) = derive_rc_pda(&fx.rc, &rcfg.pubkey());
    let lp_auth = Address::find_program_address(&[b"pltv", vcfg.pubkey().as_ref()], &fx.prog).0;
    let mut ixs = vec![];
    if funded { ixs.push(transfer(fx.payer, mkt, 1_000_000_000)); }
    ixs.push(transfer(fx.payer, relay.pubkey(), 1_000_000_000));
    let first = ixs.len(); // index of CreateMarket in ixs
    ixs.push(ix_create_market(fx.core, fx.dex, mkt, sc.w.mint, relay_pda, admin.pubkey(), &mp));
    ixs.push(ix_init_relay(fx.f.rp, relay.pubkey(), fx.core, fx.f.source, fx.guardian, mkt, &good(fx, &relay.pubkey())));
    ixs.push(cu_limit(1_400_000));
    let risk_at = ixs.len();
    ixs.push(ix_init_risk(fx.rc, rcfg.pubkey(), fx.payer, fx.core, fx.dex, mkt, lp_addr, pda, bump, &Dials::default(), fx.dial, lp_auth, Keypair::new().pubkey()));
    ixs.push(ix_ltv_init(fx.prog, vcfg.pubkey(), fx.payer, fx.core, fx.dex, mkt, lp_addr, fx.rc, rcfg.pubkey(), fx.root, relay.pubkey(), fx.payer));
    let ghosts: [(&Keypair, Address, usize); 2] = [(&mkt_kp, fx.core, MKT_SIZE), (&relay, fx.f.rp, RELAY_CFG_SIZE)];
    let extra = [&rcfg, &vcfg, &admin];
    if funded {
        let r = send_ghost_ok(sc, &ghosts, ixs, &extra);
        sc.expect_ok(&format!("{name} control: funded market created by Core CreateMarket + InitRelay + InitRisk + InitVault in one tx lands"), r);
        sc.expect(&format!("{name} control: the vault cfg is written"), vault_magic(sc, &vcfg.pubkey()) != 0, String::new());
    } else {
        expect_ghost_refused_early(sc, &format!("{name}: refused (AccountNotRentExempt at InitVault; at CreateMarket / InitRelay / InitRisk when the release Core / RC already refuse it)"), &ghosts, ixs, &extra, &[first, first + 1, risk_at]);
        sc.expect(&format!("{name}: the vault cfg was not written"), vault_magic(sc, &vcfg.pubkey()) == 0, format!("magic {:#x}", vault_magic(sc, &vcfg.pubkey())));
    }
}

#[test]
fn addon_392_ltv_initvault_mkt() {
    run("addon-392-ltv-init-mkt", file!(), Expect::Pass, NEEDS, |sc| {
        let fx = fixture(sc);
        mkt_case(sc, &fx, true, "InitVault (mkt)");
        mkt_case(sc, &fx, false, "InitVault: ghost mkt (made by Core CreateMarket in the same tx)");
    });
}

// ---- DepositSenior: the holder receipt (ShareAcct) -------------------------------------------------------------------------------------
// The holder is a fresh program-owned account that signs; initHolder writes magic + cfg + owner into it and the same instruction credits it the
// shares. A ghost holder (Allocate + Assign to the LTV, never funded) would take the senior's money (Core Op 6 deposit into the LP) while the
// shares record is deleted at the end of the transaction: the deposit has no owner. `requireFunded holder` refuses first.
// The depositor must be the junior owner (outside money is closed in the beta), so the junior user funds both sides.

const SH_SIZE: usize = 128;

fn ix_deposit(prog: Address, op: u8, cfg: Address, holder: Option<Address>, who: Address, src: Address, fx: &Fx, lp: Address, mkt: Address, amount: u64, mint: Address, vault: Address) -> Instruction {
    let mut d = vec![0u8; 16];
    d[0] = op;
    d[8..16].copy_from_slice(&amount.to_le_bytes());
    let mut a = vec![AccountMeta::new(cfg, false)];
    if let Some(h) = holder { a.push(AccountMeta::new(h, true)); }
    a.extend([AccountMeta::new(who, true), AccountMeta::new(src, false), ro(fx.core, false), AccountMeta::new(fx.dex, false), AccountMeta::new(lp, false), ro(mint, false), AccountMeta::new(vault, false), ro(TOKEN_PROGRAM_ID, false)]);
    if holder.is_some() { a.push(ro(mkt, false)); }
    Instruction { program_id: prog, data: d, accounts: a }
}

#[test]
fn addon_392_ltv_deposit_senior_holder() {
    run("addon-392-ltv-deposit-holder", file!(), Expect::Pass, NEEDS, |sc| {
        let fx = fixture(sc);
        let jr = sc.w.user("junior", 50_000);
        let (jk, jtok) = (sc.w.users[jr.0].kp.insecure_clone(), sc.w.users[jr.0].tok);
        let (mint, vault) = (sc.w.mint, sc.w.vault);
        // a live vault (all funded): relay-priced market, RC cfg bound to the vault PDA, InitVault with junior = the user's wallet
        let (m, relay) = market_with_relay(sc, &fx);
        let (rcfg, vcfg) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(rcfg.pubkey(), &fx.rc, RC_CFG_SIZE);
        sc.w.alloc_at(vcfg.pubkey(), &fx.prog, LTV_CFG);
        let lp = sc.w.alloc(&fx.core, PFL_SIZE);
        let mkt = sc.w.mkt(m);
        let (pda, bump) = derive_rc_pda(&fx.rc, &rcfg.pubkey());
        let lp_auth = Address::find_program_address(&[b"pltv", vcfg.pubkey().as_ref()], &fx.prog).0;
        let ixs = vec![
            cu_limit(1_400_000),
            ix_init_risk(fx.rc, rcfg.pubkey(), fx.payer, fx.core, fx.dex, mkt, lp, pda, bump, &Dials::default(), fx.dial, lp_auth, Keypair::new().pubkey()),
            ix_ltv_init(fx.prog, vcfg.pubkey(), fx.payer, fx.core, fx.dex, mkt, lp, fx.rc, rcfg.pubkey(), fx.root, relay.pubkey(), jk.pubkey()),
        ];
        let r = sc.w.send_as(&ixs, &[&rcfg, &vcfg]);
        sc.expect_ok("setup: live vault (InitRisk + InitVault, junior = user wallet)", r);
        sc.w.extra_portfolios.push(lp);
        let one = 1_000_000u64;
        let r = sc.w.send_as(&[ix_deposit(fx.prog, 2, vcfg.pubkey(), None, jk.pubkey(), jtok, &fx, lp, mkt, 10_000 * one, mint, vault)], &[&jk]);
        sc.expect_ok("setup: DepositJunior 10000", r);
        let cap = |sc: &Scenario| sc.w.read_u64(&lp, PFL_CAPITAL);
        let cfg_bytes = |sc: &Scenario| sc.w.svm.get_account(&vcfg.pubkey()).unwrap().data;

        // control: a funded holder takes the senior deposit
        let h_ok = Keypair::new();
        sc.w.alloc_at(h_ok.pubkey(), &fx.prog, SH_SIZE);
        let r = sc.w.send_as(&[ix_deposit(fx.prog, 1, vcfg.pubkey(), Some(h_ok.pubkey()), jk.pubkey(), jtok, &fx, lp, mkt, 1_000 * one, mint, vault)], &[&jk, &h_ok]);
        sc.expect_ok("DepositSenior control: funded holder, senior 1000 lands", r);
        sc.expect("DepositSenior control: the holder carries the shares (magic + shares)", sc.w.svm.get_account(&h_ok.pubkey()).map(|a| a.data[0..4] != [0, 0, 0, 0] && a.data[72..80] != [0; 8]).unwrap_or(false), String::new());

        // ghost holder
        let h_g = Keypair::new();
        let (c0, cap0, tok0, cfg0) = (cap(sc), cap(sc), sc.w.tok_balance(&jtok), cfg_bytes(sc));
        let _ = c0;
        let ix = ix_deposit(fx.prog, 1, vcfg.pubkey(), Some(h_g.pubkey()), jk.pubkey(), jtok, &fx, lp, mkt, 1_000 * one, mint, vault);
        expect_ghost_refused(sc, "DepositSenior: unfunded holder is refused (AccountNotRentExempt at DepositSenior)", &[(&h_g, fx.prog, SH_SIZE)], vec![ix], &[&jk]);
        sc.expect("DepositSenior (ghost holder): LP capital, wallet and vault cfg unchanged", cap(sc) == cap0 && sc.w.tok_balance(&jtok) == tok0 && cfg_bytes(sc) == cfg0, format!("capital {cap0} -> {}", cap(sc)));
        sc.expect("DepositSenior (ghost holder): the refused holder does not exist", sc.w.svm.get_account(&h_g.pubkey()).is_none(), String::new());
    });
}
