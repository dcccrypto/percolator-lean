//! #392 ("records must hold lamports") in OUR RiskController.
//!  * InitRisk (op 0): `rcfg` (program-owned record) and `lpPfl` (fresh Core portfolio initialised by the Core Op 5 CPI) must hold
//!    lamports. `mkt` is the existing Core market: UNBUILDABLE-by-construction (it must carry the Core MAGIC_MARKET record with
//!    valid bindings, so it is never a 0-lamport ghost; the `requireFunded mkt` line is defence in depth, reviewed only).
//!  * InitRx (op 12, permissionless): `rx` (fresh Core portfolio, Core Op 5 CPI) must hold lamports. Pre-fix a stranger could
//!    pass a ghost rx: cfg.rxLong/rxShort stored its key, the runtime deleted the account, every Trade then refused (1021): the
//!    "stranger bricks the RC" bug.
//! Red-first: on the pre-fix ELF (risk_controller_optb, release 4ca9d061) every ghost expectation fails ("ACCEPTED"), controls pass.
mod ghost_common;
use ghost_common::*;
use scenario_harness::addons::risk::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const ELF: &str = "risk_controller_optb";

struct Fx {
    prog: Address,
    core: Address,
    dex: Address,
    mkt: Address,
    params: RiskParams,
    risk_auth: Address,
    lp_auth: Address,
    risk_key: Address,
}

fn fixture(sc: &mut Scenario) -> Fx {
    let w = &mut sc.w;
    let prog = w.load(ELF);
    let params = RiskParams::default();
    let mut mp = params.market.clone();
    mp.reward_recipient = Some(w.payer.pubkey());
    let market = w.market(mp);
    let mkt = w.mkt(market);
    Fx { prog, core: w.core, dex: w.dex, mkt, params, risk_auth: Keypair::new().pubkey(), lp_auth: Keypair::new().pubkey(), risk_key: Keypair::new().pubkey() }
}

#[test]
fn addon_392_risk_unfunded_records() {
    run("addon-392-risk", file!(), Expect::Pass, &["core_percolator", ELF], |sc| {
        let fx = fixture(sc);

        // payer of InitRisk must be a signer: use the world payer (send_raw always signs with it)
        let payer = sc.w.payer.pubkey();
        let mk_init = |fx: &Fx, cfg: Address, lp: Address| {
            let (pda, bump) = derive_rc_pda(&fx.prog, &cfg);
            ix_init_risk(fx.prog, cfg, payer, fx.core, fx.dex, fx.mkt, lp, pda, bump, &fx.params.dials, fx.risk_auth, fx.lp_auth, fx.risk_key)
        };

        // --- InitRisk: ghost rcfg (lp funded) ---
        let cfg_g = Keypair::new();
        let lp = sc.w.alloc(&fx.core, PFL_SIZE);
        let ix = mk_init(&fx, cfg_g.pubkey(), lp);
        expect_ghost_refused(sc, "InitRisk: unfunded rcfg is refused (AccountNotRentExempt at InitRisk)", &[(&cfg_g, fx.prog, RC_CFG_SIZE)], vec![cu_limit(1_400_000), ix], &[]);
        sc.expect("InitRisk: the refused rcfg does not exist afterwards", sc.w.svm.get_account(&cfg_g.pubkey()).is_none(), String::new());
        sc.expect("InitRisk (ghost rcfg): the LP portfolio was not initialised (magic 0)", sc.w.svm.get_account(&lp).map(|a| a.data[0..4] == [0, 0, 0, 0]).unwrap_or(false), String::new());

        // --- InitRisk: ghost lpPfl (rcfg funded, program-owned, zeroed) ---
        let cfg_l = Keypair::new();
        sc.w.alloc_at(cfg_l.pubkey(), &fx.prog, RC_CFG_SIZE);
        let lp_g = Keypair::new();
        let ix = mk_init(&fx, cfg_l.pubkey(), lp_g.pubkey());
        expect_ghost_refused(sc, "InitRisk: unfunded lpPfl is refused (AccountNotRentExempt at InitRisk)", &[(&lp_g, fx.core, PFL_SIZE)], vec![cu_limit(1_400_000), ix], &[&cfg_l]);
        sc.expect("InitRisk (ghost lpPfl): the refused lpPfl does not exist afterwards", sc.w.svm.get_account(&lp_g.pubkey()).is_none(), String::new());
        sc.expect("InitRisk (ghost lpPfl): rcfg stays uninitialised (magic 0)", sc.w.svm.get_account(&cfg_l.pubkey()).map(|a| a.data[0..4] == [0, 0, 0, 0]).unwrap_or(false), String::new());

        // --- control: the SAME instruction with rcfg and lpPfl both funded (fresh pair) lands ---
        let (cfg_c, lp_c) = (Keypair::new(), sc.w.alloc(&fx.core, PFL_SIZE));
        sc.w.alloc_at(cfg_c.pubkey(), &fx.prog, RC_CFG_SIZE);
        let r = sc.w.send_raw(&[cu_limit(1_400_000), mk_init(&fx, cfg_c.pubkey(), lp_c)], &[&cfg_c]);
        sc.expect_ok("InitRisk control: funded rcfg + funded lpPfl initialise", r);
        sc.w.extra_portfolios.push(lp_c);
        let parsed = parse_risk_cfg(&sc.w.svm.get_account(&cfg_c.pubkey()).unwrap().data);
        sc.expect("InitRisk control: cfg parses and is bound to lp, rx still zero", parsed.as_ref().map(|c| c.lp_portfolio == lp_c && c.rx_long == Address::default() && c.rx_short == Address::default()).unwrap_or(false), format!("{parsed:?}"));

        // two fresh initialised RCs for InitRx: A = pure control, B = the ghost scenario
        let mk_rc = |sc: &mut Scenario| {
            let (c, l) = (Keypair::new(), sc.w.alloc(&fx.core, PFL_SIZE));
            sc.w.alloc_at(c.pubkey(), &fx.prog, RC_CFG_SIZE);
            sc.w.send_raw(&[cu_limit(1_400_000), mk_init(&fx, c.pubkey(), l)], &[&c]).unwrap_or_else(|e| panic!("InitRisk setup: {e:?}"));
            sc.w.extra_portfolios.push(l);
            let (pda, _) = derive_rc_pda(&fx.prog, &c.pubkey());
            Book { prog: fx.prog, cfg: c.pubkey(), core: fx.core, dex: fx.dex, market: fx.mkt, lp: l, rx_long: Address::default(), rx_short: Address::default(), pda }
        };
        let book_a = mk_rc(sc);
        for (long, side) in [(true, "long"), (false, "short")] {
            let rx = sc.w.alloc(&fx.core, PFL_SIZE);
            let r = sc.w.send_raw(&[cu_limit(1_400_000), ix_init_rx(&book_a, rx, long)], &[]);
            sc.expect_ok(&format!("InitRx control ({side}): funded rx initialises on a clean cfg"), r);
            sc.w.extra_portfolios.push(rx);
        }
        let book = mk_rc(sc);
        let cfg = book.cfg;

        // --- InitRx ghost scenario on cfg B ---
        let rx_zero = |sc: &Scenario| {
            let c = parse_risk_cfg(&sc.w.svm.get_account(&cfg).unwrap().data).unwrap();
            (c.rx_long == Address::default(), c.rx_short == Address::default())
        };
        for (long, side) in [(true, "long"), (false, "short")] {
            let rx_g = Keypair::new();
            let ix = ix_init_rx(&book, rx_g.pubkey(), long);
            expect_ghost_refused(sc, &format!("InitRx {side}: unfunded rx is refused (AccountNotRentExempt at InitRx)"), &[(&rx_g, fx.core, PFL_SIZE)], vec![cu_limit(1_400_000), ix], &[]);
            sc.expect(&format!("InitRx {side}: the refused rx does not exist afterwards"), sc.w.svm.get_account(&rx_g.pubkey()).is_none(), String::new());
            let z = rx_zero(sc);
            sc.expect(&format!("InitRx {side}: cfg.rxLong / cfg.rxShort stay zero after the refusal (stranger cannot brick the RC)"), z == (true, true), format!("(rxLong zero, rxShort zero) = {z:?}"));
        }

        // a later InitRx with a funded rx for the same side still works (and the cfg then names exactly that rx)
        let rxl = sc.w.alloc(&fx.core, PFL_SIZE);
        let r = sc.w.send_raw(&[cu_limit(1_400_000), ix_init_rx(&book, rxl, true)], &[]);
        sc.expect_ok("InitRx control (long): funded rx initialises after a refused ghost", r);
        let rxs = sc.w.alloc(&fx.core, PFL_SIZE);
        let r = sc.w.send_raw(&[cu_limit(1_400_000), ix_init_rx(&book, rxs, false)], &[]);
        sc.expect_ok("InitRx control (short): funded rx initialises after a refused ghost", r);
        sc.w.extra_portfolios.extend([rxl, rxs]);
        let c = parse_risk_cfg(&sc.w.svm.get_account(&cfg).unwrap().data).unwrap();
        sc.expect("InitRx: cfg.rxLong / cfg.rxShort name the funded receivers", c.rx_long == rxl && c.rx_short == rxs, format!("{} {}", c.rx_long, c.rx_short));
        sc.expect("InitRx: the named receivers exist (cfg does not point at a vanished account)", sc.w.svm.get_account(&c.rx_long).is_some() && sc.w.svm.get_account(&c.rx_short).is_some(), String::new());
    });
}
