//! #392 ("records must hold lamports") in OUR FeedRelay: `InitRelay` must refuse a `cfg` (and, in mode 0, a `feed`) that holds 0
//! lamports. A zero-lamport record is deleted by the runtime at the end of the transaction while the market's `oracleAuth`
//! PDA and the launcher/vault bindings that name the cfg address stay, so the same address could be initialised again with
//! other parameters. Red-first: on the pre-fix ELF (`a9397645`) the ghost cfg is accepted and re-initialised.
mod ghost_common;
use ghost_common::*;
use scenario_harness::addons::feedrelay::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

struct Fx {
    rp: Address,
    source: Address,
    source2: Address,
    params: InitRelayParams,
    guardian: Address,
}

/// Root + two registered Pyth push-PDA sources (root entries 0 and 1) of a freshly loaded relay program.
fn fixture(sc: &mut scenario_harness::scenario::Scenario) -> Fx {
    let w = &mut sc.w;
    let rp = w.load("feed_relay");
    let admin = w.admin.insecure_clone();
    set_upgrade_authority(w, &rp, &admin.pubkey());
    let registrar = Keypair::new();
    let push_prog = Keypair::new().pubkey();
    let pyth_owner = Keypair::new().pubkey();
    let ix = ix_init_root(rp, admin.pubkey(), registrar.pubkey(), push_prog, pyth_owner, Address::default(), Address::default());
    w.send_as(&[ix], &[&admin]).unwrap();
    let mut srcs = vec![];
    for (i, fid) in [[0xb7u8; 32], [0xc8u8; 32]].iter().enumerate() {
        let (src, sb) = derive_push_feed(&push_prog, 0, fid);
        write_pyth_feed(w, &src, &pyth_owner, fid, 100 * POS_SCALE, 100 * POS_SCALE * 4 / 10_000);
        let ix = ix_register_source(rp, registrar.pubkey(), src, SOURCE_PYTH_V2, 0, sb);
        w.send_as(&[ix], &[&registrar]).unwrap_or_else(|e| panic!("RegisterSource {i}: {e}"));
        srcs.push(src);
    }
    Fx { rp, source: srcs[0], source2: srcs[1], params: InitRelayParams::default(), guardian: Keypair::new().pubkey() }
}

#[test]
fn addon_392_feedrelay_unfunded_records() {
    run("addon-392-feedrelay", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let fx = fixture(sc);
        let core = sc.w.core;

        // --- mode 1: cfg unfunded; the market (Core, funded) names PDA["frly", cfg] as its oracle authority ---
        let cfg = Keypair::new();
        let (pda, bump) = derive_relay_pda(&fx.rp, &cfg.pubkey());
        let m = sc.w.market_external(MarketParams::default(), pda);
        let mut p = fx.params.clone();
        p.mode = 1;
        p.pda_bump = bump;
        let ix = ix_init_relay(fx.rp, cfg.pubkey(), core, fx.source, fx.guardian, sc.w.mkt(m), &p);
        expect_ghost_refused(sc, "mode1: unfunded cfg is refused (AccountNotRentExempt at InitRelay)", &[(&cfg, fx.rp, RELAY_CFG_SIZE)], vec![ix.clone()], &[]);
        sc.expect("mode1: the refused cfg does not exist afterwards", sc.w.svm.get_account(&cfg.pubkey()).is_none(), String::new());

        // the #392 attack: the same cfg address initialised again with other source / guardian / params (second ghost tx)
        let mut p2 = p.clone();
        p2.feed_id = [0xc8; 32];
        p2.root_idx = 1;
        p2.max_source_age = 90;
        p2.max_conf_bps = 900;
        let ix2 = ix_init_relay(fx.rp, cfg.pubkey(), core, fx.source2, Keypair::new().pubkey(), sc.w.mkt(m), &p2);
        expect_ghost_refused(sc, "mode1: the same unfunded cfg address re-initialised with other parameters is refused too", &[(&cfg, fx.rp, RELAY_CFG_SIZE)], vec![ix2], &[]);

        // control: the SAME instruction with a funded cfg lands (the refusal is about lamports, not the parameters)
        let cfg_ok = Keypair::new();
        let (pda_ok, bump_ok) = derive_relay_pda(&fx.rp, &cfg_ok.pubkey());
        let m_ok = sc.w.market_external(MarketParams::default(), pda_ok);
        let mut p3 = p.clone();
        p3.pda_bump = bump_ok;
        sc.w.alloc_at(cfg_ok.pubkey(), &fx.rp, RELAY_CFG_SIZE);
        let ix3 = ix_init_relay(fx.rp, cfg_ok.pubkey(), core, fx.source, fx.guardian, sc.w.mkt(m_ok), &p3);
        let r = sc.w.send_as(&[ix3], &[&cfg_ok]);
        sc.expect_ok("mode1 control: funded cfg initialises", r);

        // --- mode 0: cfg funded, FEED unfunded ---
        let cfg0 = Keypair::new();
        sc.w.alloc_at(cfg0.pubkey(), &fx.rp, RELAY_CFG_SIZE);
        let feed = Keypair::new();
        let mut p0 = fx.params.clone();
        p0.mode = 0;
        let ix0 = ix_init_relay(fx.rp, cfg0.pubkey(), core, fx.source, fx.guardian, feed.pubkey(), &p0);
        expect_ghost_refused(sc, "mode0: unfunded FEED is refused (AccountNotRentExempt at InitRelay)", &[(&feed, fx.rp, FEED_SIZE)], vec![ix0.clone()], &[&cfg0]);
        sc.expect("mode0: no cfg was written (magic still 0)", sc.w.svm.get_account(&cfg0.pubkey()).map(|a| a.data.iter().all(|b| *b == 0)).unwrap_or(true), String::new());

        // control: same instruction with a funded feed lands
        let feed_ok = Keypair::new();
        sc.w.alloc_at(feed_ok.pubkey(), &fx.rp, FEED_SIZE);
        let ix0 = ix_init_relay(fx.rp, cfg0.pubkey(), core, fx.source, fx.guardian, feed_ok.pubkey(), &p0);
        let r = sc.w.send_as(&[ix0], &[&cfg0, &feed_ok]);
        sc.expect_ok("mode0 control: funded cfg + funded FEED initialise", r);
    });
}
