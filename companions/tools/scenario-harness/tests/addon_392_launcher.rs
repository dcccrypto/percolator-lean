//! #392 in OUR Launcher: InitLauncher (`cfg`, `registry`), LaunchMarket (`mrec`, Core-owned `mkt`) and Activate (`mkt`, adapter cfg,
//! IM buffer pool) must refuse an account that holds 0 lamports (AccountNotRentExempt) before any store / bind / CPI.
//! Red-first: on the pre-fix ELF every ghost case is accepted; every control (same instruction, funded account) lands.
mod ghost_common;
use ghost_common::*;
use scenario_harness::addons::feedrelay::derive_push_feed;
use scenario_harness::addons::launcher::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use scenario_harness::world::World;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault"];
const FEED_ID: [u8; 32] = [0xb7; 32];

/// A LaunchMarket on caller-chosen record / market / oracle-cfg keypairs (nothing pre-allocated here).
fn launch_ix(st: &LauncherStack, w: &World, creator: &Keypair, record: &Address, market: &Address, oracle_cfg: &Address) -> (Instruction, Address) {
    let (split, sbump) = derive_split_pda(&st.lp, record);
    let (buf_pool, bbump) = derive_buf_pool(&st.im, market, st.init.buf_cooldown, st.init.buf_delay);
    let (oauth, obump) = derive_oracle_auth(&st.oa, oracle_cfg);
    let ix = ix_launch_market(
        st.lp, st.cfg, *record, creator.pubkey(), w.core, w.dex, *market, w.mint, oauth, split, sbump, bbump, &LaunchParams::default(),
        Address::default(), buf_pool, *oracle_cfg, obump, 0,
    );
    (ix, buf_pool)
}

#[test]
fn addon_392_launcher_initlauncher() {
    run("addon-392-launcher-init", file!(), Expect::Pass, NEEDS, |sc| {
        let st = LauncherStack::deploy(&mut sc.w, InitParams::default());
        let admin = sc.w.admin.insecure_clone();
        let mk = |sc: &mut scenario_harness::scenario::Scenario, cfg: &Keypair, reg: &Keypair| {
            ix_init_launcher(st.lp, cfg.pubkey(), reg.pubkey(), sc.w.core, sc.w.dex, st.protocol_owner.pubkey(), st.im, st.oa, st.pv, admin.pubkey(), st.push_prog, &[st.pyth_owner], &st.init)
        };
        // ghost cfg (registry funded)
        let (cfg, reg) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(reg.pubkey(), &st.lp, REGISTRY_SIZE);
        let ix = mk(sc, &cfg, &reg);
        expect_ghost_refused(sc, "InitLauncher: unfunded cfg is refused (AccountNotRentExempt at InitLauncher)", &[(&cfg, st.lp, CFG_SIZE)], vec![ix], &[&reg, &admin]);
        sc.expect("InitLauncher ghost cfg: the registry stayed uninitialised", sc.w.svm.get_account(&reg.pubkey()).map(|a| a.data.iter().all(|b| *b == 0)).unwrap_or(true), String::new());
        // ghost registry (cfg funded)
        let (cfg, reg) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(cfg.pubkey(), &st.lp, CFG_SIZE);
        let ix = mk(sc, &cfg, &reg);
        expect_ghost_refused(sc, "InitLauncher: unfunded registry is refused (AccountNotRentExempt at InitLauncher)", &[(&reg, st.lp, REGISTRY_SIZE)], vec![ix], &[&cfg, &admin]);
        sc.expect("InitLauncher ghost registry: the cfg stayed uninitialised", sc.w.svm.get_account(&cfg.pubkey()).map(|a| a.data.iter().all(|b| *b == 0)).unwrap_or(true), String::new());
        // control: both funded
        let (cfg, reg) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(cfg.pubkey(), &st.lp, CFG_SIZE);
        sc.w.alloc_at(reg.pubkey(), &st.lp, REGISTRY_SIZE);
        let ix = mk(sc, &cfg, &reg);
        let r = sc.w.send_as(&[ix], &[&cfg, &reg, &admin]);
        sc.expect_ok("InitLauncher control: funded cfg + registry initialise", r);
    });
}

#[test]
fn addon_392_launcher_launchmarket() {
    run("addon-392-launcher-launch", file!(), Expect::Pass, NEEDS, |sc| {
        let st = LauncherStack::deploy(&mut sc.w, InitParams::default());
        let creator = Keypair::new();
        let core = sc.w.core;
        // ghost mrec (market funded)
        let (rec, mkt, ocfg) = (Keypair::new(), Keypair::new(), Keypair::new());
        sc.w.alloc_at(mkt.pubkey(), &core, MKT_SIZE);
        let (ix, _) = launch_ix(&st, &sc.w, &creator, &rec.pubkey(), &mkt.pubkey(), &ocfg.pubkey());
        expect_ghost_refused(sc, "LaunchMarket: unfunded market record is refused (AccountNotRentExempt at LaunchMarket)", &[(&rec, st.lp, RECORD_SIZE)], vec![ix], &[&creator]);
        sc.expect("LaunchMarket ghost mrec: the funded mkt was not initialised by Core", sc.w.svm.get_account(&mkt.pubkey()).map(|a| a.data.iter().all(|b| *b == 0)).unwrap_or(true), String::new());
        // ghost mkt (record funded)
        let (rec, mkt, ocfg) = (Keypair::new(), Keypair::new(), Keypair::new());
        sc.w.alloc_at(rec.pubkey(), &st.lp, RECORD_SIZE);
        let (ix, _) = launch_ix(&st, &sc.w, &creator, &rec.pubkey(), &mkt.pubkey(), &ocfg.pubkey());
        expect_ghost_refused(sc, "LaunchMarket: unfunded Core market account is refused (AccountNotRentExempt at LaunchMarket)", &[(&mkt, core, MKT_SIZE)], vec![ix], &[&rec, &creator]);
        sc.expect("LaunchMarket ghost mkt: the funded record was not written", sc.w.svm.get_account(&rec.pubkey()).map(|a| a.data.iter().all(|b| *b == 0)).unwrap_or(true), String::new());
        // control: both funded
        let (rec, mkt, ocfg) = (Keypair::new(), Keypair::new(), Keypair::new());
        sc.w.alloc_at(rec.pubkey(), &st.lp, RECORD_SIZE);
        sc.w.alloc_at(mkt.pubkey(), &core, MKT_SIZE);
        let (ix, _) = launch_ix(&st, &sc.w, &creator, &rec.pubkey(), &mkt.pubkey(), &ocfg.pubkey());
        let r = sc.w.send_as(&[ix], &[&rec, &creator]);
        if r.is_ok() {
            sc.w.extra_markets.push(mkt.pubkey());
        }
        sc.expect_ok("LaunchMarket control: funded record + funded market launch", r);
    });
}

/// One tx: [ghost adapter cfg alloc] + LaunchMarket (names the adapter cfg) + IM InitPool + Toly InitAdapter + Activate.
/// `ghost`: the adapter cfg is never funded; otherwise it is pre-funded (control).
fn compose(sc: &mut scenario_harness::scenario::Scenario, st: &LauncherStack, feed: Address, ghost: bool, name: &str) {
    let creator = Keypair::new();
    let core = sc.w.core;
    let (rec, mkt, adp) = (Keypair::new(), Keypair::new(), Keypair::new());
    sc.w.alloc_at(rec.pubkey(), &st.lp, RECORD_SIZE);
    sc.w.alloc_at(mkt.pubkey(), &core, MKT_SIZE);
    if !ghost {
        sc.w.alloc_at(adp.pubkey(), &st.oa, 312);
    }
    let (launch, buf_pool) = launch_ix(st, &sc.w, &creator, &rec.pubkey(), &mkt.pubkey(), &adp.pubkey());
    let payer = sc.w.payer.pubkey();
    let m = mkt.pubkey();
    sc.w.warp(2);
    post_feed(&mut sc.w, &st.pyth_owner, &feed, &FEED_ID, 100 * POS_SCALE);
    let pool = ix_ins_init_pool(st.im, payer, m, sc.w.dex, sc.w.mint, core, st.init.buf_cooldown, st.init.buf_delay);
    let init = ix_adapter_init(st.oa, adp.pubkey(), payer, core, m, feed, FEED_PYTH_V2, 60, 50, &FEED_ID);
    let act = ix_activate(st.lp, st.cfg, rec.pubkey(), m, adp.pubkey(), buf_pool, st.registry, &[(feed, 0)]);
    let ixs = vec![launch, pool, init, act];
    if ghost {
        expect_ghost_refused_early(sc, name, &[(&adp, st.oa, 312)], ixs, &[&rec, &creator], &[2]);
        sc.expect("composition: no record was left verified", sc.w.svm.get_account(&rec.pubkey()).map(|a| a.data.iter().all(|b| *b == 0)).unwrap_or(true), String::new());
    } else {
        let r = sc.w.send_as(&ixs, &[&adp, &rec, &creator]);
        if let Err(f) = &r {
            eprintln!("CONTROL FAIL {} logs {:#?}", f.text, f.logs);
        }
        let landed = r.is_ok();
        if landed {
            sc.w.extra_markets.push(m);
        }
        sc.expect_ok(name, r);
        let rd = parse_record(&sc.w.svm.get_account(&rec.pubkey()).expect("record").data);
        sc.expect("composition control: record verified == 1 and names the adapter cfg", landed && rd.as_ref().map(|r| r.verified == 1 && r.adapter_cfg == adp.pubkey()).unwrap_or(false), format!("{rd:?}"));
    }
}

#[test]
fn addon_392_launcher_activate_composition() {
    run("addon-392-launcher-activate", file!(), Expect::Pass, NEEDS, |sc| {
        let st = LauncherStack::deploy(&mut sc.w, InitParams::default());
        let (feed, fbump) = derive_push_feed(&st.push_prog, 0, &FEED_ID);
        post_feed(&mut sc.w, &st.pyth_owner, &feed, &FEED_ID, 100 * POS_SCALE);
        let po = st.protocol_owner.insecure_clone();
        let ix = ix_register_feed(st.lp, st.cfg, st.registry, po.pubkey(), feed, FEED_PYTH_V2, 0, fbump);
        let r = sc.w.send_as(&[ix], &[&po]);
        sc.expect_ok("registerFeed", r);
        compose(sc, &st, feed, false, "Activate composition control: funded adapter cfg, LaunchMarket + InitPool + InitAdapter + Activate in one tx");
        compose(sc, &st, feed, true, "Activate composition: ghost adapter cfg is refused (AccountNotRentExempt at Activate)");
    });
}

/// BindVault (op 4). The PV vault and the seed receipt are CRAFTED records (BindVault only reads them, no CPI into PV): a 304-byte (the certified PV layout)
/// PV-owned vault ("PVLT", pinned Core / Dex, vaultPortfolio = `lp_pfl`, lockup 150, cap 0, allowed market = the launched one,
/// totalShares 200_000) and a 152-byte seed receipt ("PVLR", shares = total - 1000 dead shares). `lp_pfl` is the Core-owned
/// portfolio the vault names: ghost (allocated to Core, 0 lamports) or funded (control).
fn bind_case(sc: &mut scenario_harness::scenario::Scenario, st: &LauncherStack, ghost: bool, name: &str) {
    let creator = Keypair::new();
    let l = st.launch(&mut sc.w, &creator, &LaunchParams::default());
    let core = sc.w.core;
    let market_id = mkt_u64(&sc.w, &l.market, MKT_MARKET_ID);
    let lp_pfl = Keypair::new();
    let (pv_acc, seed) = (Keypair::new().pubkey(), Keypair::new().pubkey());
    let total: u64 = 200_000;
    let mut v = vec![0u8; 304];
    v[0..4].copy_from_slice(&0x544C_5650u32.to_le_bytes());
    v[5] = 1;
    v[8..40].copy_from_slice(core.as_ref());
    v[40..72].copy_from_slice(sc.w.dex.as_ref());
    v[72..104].copy_from_slice(lp_pfl.pubkey().as_ref());
    v[136..144].copy_from_slice(&150u64.to_le_bytes());
    v[152..160].copy_from_slice(&total.to_le_bytes());
    v[200..208].copy_from_slice(&market_id.to_le_bytes());
    sc.w.set_data(&pv_acc, &st.pv, v);
    let mut s = vec![0u8; 152];
    s[0..4].copy_from_slice(&0x524C_5650u32.to_le_bytes());
    s[8..40].copy_from_slice(pv_acc.as_ref());
    s[72..80].copy_from_slice(&(total - 1_000).to_le_bytes());
    sc.w.set_data(&seed, &st.pv, s);
    let po = st.protocol_owner.insecure_clone();
    let ix = ix_bind_vault(st.lp, st.cfg, l.rec(), l.market, pv_acc, lp_pfl.pubkey(), po.pubkey(), seed);
    if ghost {
        expect_ghost_refused(sc, name, &[(&lp_pfl, core, PFL_SIZE)], vec![ix], &[&po]);
        let rd = st.record_of(&sc.w, &l);
        sc.expect("BindVault ghost lpPfl: the record was not bound to the ghost portfolio", rd.lp_portfolio == Address::default(), format!("{:?}", rd.lp_portfolio));
    } else {
        sc.w.alloc_at(lp_pfl.pubkey(), &core, PFL_SIZE);
        let r = sc.w.send_as(&[ix], &[&po]);
        if let Err(f) = &r {
            eprintln!("BIND CONTROL FAIL {} logs {:#?}", f.text, f.logs);
        }
        sc.expect_ok(name, r);
        let rd = st.record_of(&sc.w, &l);
        sc.expect("BindVault control: the record is bound to the portfolio", rd.lp_portfolio == lp_pfl.pubkey(), format!("{:?}", rd.lp_portfolio));
    }
}

#[test]
fn addon_392_launcher_bindvault() {
    run("addon-392-launcher-bind", file!(), Expect::Pass, NEEDS, |sc| {
        let st = LauncherStack::deploy(&mut sc.w, InitParams::default());
        bind_case(sc, &st, false, "BindVault control: funded lpPfl binds");
        bind_case(sc, &st, true, "BindVault: ghost lpPfl is refused (AccountNotRentExempt at BindVault)");
    });
}
