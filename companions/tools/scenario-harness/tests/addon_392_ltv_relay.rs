//! #392 in OUR LongTailVault InitVault (found by the council attacker seat, round 1): the FeedRelay cfg that InitVault validates (terms: guardian,
//! smoothing alpha, source) must hold lamports. A ghost relay cfg created in the same tx is accepted, deleted at the end of the tx, and its key holder
//! writes ANOTHER cfg at that address (own guardian, alpha 0) that InitVault refuses when asked directly (1058). Control: a funded relay cfg is
//! accepted and cannot be rewritten. Ghost vault cfg: also refused. Red on the ELF before the fix (1ffababe): ghost relay cfg accepted.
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

struct Ltv { prog: Address, root: Address, rc: Address, dial: Address, guardian: Address }

/// Market whose oracleAuth is the PDA of `relay_key` (not created yet) + RC cfg whose lpAuth is the vault PDA of `ltv_cfg`.
fn market_and_rc(sc: &mut Scenario, f: &FeedRelayStack, l: &Ltv, relay_key: Address, ltv_cfg: Address) -> (scenario_harness::world::MarketId, Address, Address) {
    let payer = sc.w.payer.pubkey();
    let mut mp = RiskParams::default().market;
    mp.reward_recipient = Some(payer);
    let m = sc.w.market_external(mp, derive_relay_pda(&f.rp, &relay_key).0);
    let rcfg = Keypair::new();
    sc.w.alloc_at(rcfg.pubkey(), &l.rc, RC_CFG_SIZE);
    let core = sc.w.core;
    let lp = sc.w.alloc(&core, PFL_SIZE);
    let (pda, bump) = derive_rc_pda(&l.rc, &rcfg.pubkey());
    let lp_auth = Address::find_program_address(&[b"pltv", ltv_cfg.as_ref()], &l.prog).0;
    let ix = ix_init_risk(l.rc, rcfg.pubkey(), payer, core, sc.w.dex, sc.w.mkt(m), lp, pda, bump, &Dials::default(), l.dial, lp_auth, Keypair::new().pubkey());
    let r = sc.w.send_as(&[cu_limit(1_400_000), ix], &[&rcfg]);
    sc.expect_ok("setup: RC cfg on the relay-priced market, lpAuth = vault PDA", r);
    (m, rcfg.pubkey(), lp)
}

#[test]
fn addon_392_ltv_initvault_relay_cfg() {
    run("addon-392-ltv-initvault", file!(), Expect::Pass, &["core_percolator", "long_tail_vault", RC, "feed_relay"], |sc| {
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
        let l = Ltv { prog, root: root.pubkey(), rc, dial, guardian };
        let good = |k: &Address| InitRelayParams { ewma_alpha_bps: 1000, pda_bump: derive_relay_pda(&f.rp, k).1, ..InitRelayParams::default() };
        let bad = |k: &Address| InitRelayParams { ewma_alpha_bps: 0, max_conf_bps: 10_000, ..good(k) };
        let evil_guardian = Keypair::new().pubkey();

        // control: funded relay cfg (transfer after the ghost alloc) -> InitVault lands, the relay survives and cannot be rewritten
        {
            let (relay, vcfg) = (Keypair::new(), Keypair::new());
            sc.w.alloc_at(vcfg.pubkey(), &prog, LTV_CFG);
            let (m, rcfg, lp) = market_and_rc(sc, &f, &l, relay.pubkey(), vcfg.pubkey());
            let mkt = sc.w.mkt(m);
            let ixs = vec![
                transfer(payer, relay.pubkey(), 1_000_000_000),
                ix_init_relay(f.rp, relay.pubkey(), core, f.source, l.guardian, mkt, &good(&relay.pubkey())),
                ix_ltv_init(prog, vcfg.pubkey(), payer, core, dex, mkt, lp, rc, rcfg, l.root, relay.pubkey(), payer),
            ];
            let r = send_ghost_ok(sc, &[(&relay, f.rp, RELAY_CFG_SIZE)], ixs, &[&vcfg]);
            sc.expect_ok("InitVault control: funded relay cfg (alloc+assign+transfer, InitRelay, InitVault in one tx) lands", r);
            let vmagic = sc.w.svm.get_account(&vcfg.pubkey()).map(|a| u32::from_le_bytes(a.data[0..4].try_into().unwrap())).unwrap_or(0);
            sc.expect("InitVault control: the vault cfg is written and the relay cfg exists", vmagic != 0 && sc.w.svm.get_account(&relay.pubkey()).map(|a| a.lamports > 0).unwrap_or(false), format!("magic {vmagic:#x}"));
            let r2 = sc.w.send_raw(&[ix_init_relay(f.rp, relay.pubkey(), core, f.source, evil_guardian, mkt, &bad(&relay.pubkey()))], &[&relay]);
            sc.expect("InitVault control: a live relay cfg cannot be re-initialised", r2.is_err(), String::new());
        }

        // ghost relay cfg: InitVault refused (AccountNotRentExempt at the LTV instruction), nothing written, nothing left to rewrite
        {
            let (relay, vcfg) = (Keypair::new(), Keypair::new());
            sc.w.alloc_at(vcfg.pubkey(), &prog, LTV_CFG);
            let (m, rcfg, lp) = market_and_rc(sc, &f, &l, relay.pubkey(), vcfg.pubkey());
            let mkt = sc.w.mkt(m);
            let ixs = vec![
                ix_init_relay(f.rp, relay.pubkey(), core, f.source, l.guardian, mkt, &good(&relay.pubkey())),
                ix_ltv_init(prog, vcfg.pubkey(), payer, core, dex, mkt, lp, rc, rcfg, l.root, relay.pubkey(), payer),
            ];
            expect_ghost_refused_early(sc, "InitVault: ghost relay cfg (alloc+assign, InitRelay, InitVault in one tx) is refused (AccountNotRentExempt at InitVault; a relay with the #392 fix already at InitRelay)", &[(&relay, f.rp, RELAY_CFG_SIZE)], ixs, &[&vcfg], &[0]);
            let vmagic = sc.w.svm.get_account(&vcfg.pubkey()).map(|a| u32::from_le_bytes(a.data[0..4].try_into().unwrap())).unwrap_or(0);
            sc.expect("InitVault (ghost relay cfg): the vault cfg was not written", vmagic == 0, format!("magic {vmagic:#x}"));
        }

        // ghost vault cfg itself
        {
            let (relay, vcfg) = (Keypair::new(), Keypair::new());
            let (m, rcfg, lp) = market_and_rc(sc, &f, &l, relay.pubkey(), vcfg.pubkey());
            sc.w.alloc_at(relay.pubkey(), &f.rp, RELAY_CFG_SIZE);
            let mkt = sc.w.mkt(m);
            let ixs = vec![
                transfer(payer, relay.pubkey(), 1_000_000_000),
                ix_init_relay(f.rp, relay.pubkey(), core, f.source, l.guardian, mkt, &good(&relay.pubkey())),
                ix_ltv_init(prog, vcfg.pubkey(), payer, core, dex, mkt, lp, rc, rcfg, l.root, relay.pubkey(), payer),
            ];
            expect_ghost_refused(sc, "InitVault: ghost vault cfg is refused (AccountNotRentExempt at InitVault)", &[(&vcfg, prog, LTV_CFG)], ixs, &[&relay]);
        }
    });
}
