//! C2 (composition, three add-ons on ONE market): a Launcher-created market + BufferTranche (first-loss capital in the market buffer)
//! + RiskController (LP side, taker records, exit lane). Core, Launcher, InsuranceModule, OracleAdapter, BufferTranche and the RC all talk
//! to the same market, Dex and vault; Core conservation (C+I+R+F+B == V, SPL == V, OI, per-portfolio margins) is checked after
//! every landed tx, plus the add-on books (tranche ledger vs live NAV, RC records vs legs, Launcher fee split vs Core reward bucket).
//!
//! Story. (1) A stranger cannot bind an RC to the creator's launched market (InitRisk 1039, with the creator's record or without),
//! the creator can (record route). (2) Takers trade through the RC, ordinary users trade peer to peer, fees accrue. (3) A bankruptcy
//! on the plain pair: the buffer (tranche capital) pays the shortfall first, the tranche books drop junior-first, and the takers'
//! effective sizes follow Core's ADL index (the long taker's does; the short taker's is untouched) while the RC records keep the raw
//! basis. (4) The takers exit through the RC lane; the Launcher fee split is distributed (buffer share feeds the tranche); a senior LP
//! of the tranche exits at the model value; the RC LP is left with a residual leg by the ADL step, so a full withdrawal is refused
//! (insufficient margin 107) and a partial one lands. The plain pair (carol / frank) is not unwound here.
use scenario_harness::addons::buffertranche::*;
use scenario_harness::addons::compose::*;
use scenario_harness::addons::launcher::ix_distribute;
use scenario_harness::addons::risk::{cu_limit, RiskParams};
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS_BASE: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "buffer_tranche"];
const USDC: u64 = 1_000_000;
macro_rules! ok {
    ($sc:ident, $name:expr, $e:expr) => {{
        let r = $e;
        $sc.expect_ok($name, r)
    }};
}

fn composition(sc: &mut Scenario, elf: &str) {
    let mut st = BtStack::deploy(&mut sc.w);
    ok!(sc, "InitTranche", st.init_tranche(&mut sc.w, TrParams::default()));
    let m = st.market;
    let mkt = sc.w.mkt(m);
    let creator = st.creator;
    let (alice, bob) = (sc.w.user("alice", 1_000), sc.w.user("bob", 1_000));
    ok!(sc, "junior 40", st.deposit_junior(&mut sc.w, creator, 40 * USDC, true));
    let (rec_a, rec_b) = (st.new_receipt(&mut sc.w), st.new_receipt(&mut sc.w));
    let kept = st.cfg(&sc.w).jv;
    ok!(sc, "alice senior 100", st.deposit_senior(&mut sc.w, alice, &rec_a, true, 100 * USDC, 0, kept));
    ok!(sc, "bob senior 60", st.deposit_senior(&mut sc.w, bob, &rec_b, true, 60 * USDC, 0, kept));
    let (c0, ra0) = (st.cfg(&sc.w), st.receipt(&sc.w, &rec_a.pubkey()));
    let alice_value0 = senior_redeem(ra0.shares, c0.senior_shares, c0.sv);

    // ---- (1) who may bind an RC to a launched market
    let prog = sc.w.load(elf);
    let mut rp = RiskParams::default();
    rp.market = scenario_harness::core::MarketParams::default();
    rp.lp_usdc = 2_000;
    rp.dials.pad_bps = 3_000;
    let stranger = sc.w.user("stranger", 10);
    let stranger_kp = sc.w.users[stranger.0].kp.insecure_clone();
    let creator_kp = sc.w.users[creator.0].kp.insecure_clone();
    for (name, payer, rec) in [("stranger with the creator's record", &stranger_kp, Some(st.record)), ("creator without the record", &creator_kp, None), ("stranger without a record", &stranger_kp, None)] {
        let keys = rc_keys(&mut sc.w, &prog);
        let ix = init_risk_ix(&sc.w, prog, &keys, m, payer.pubkey(), &rp.dials, rec);
        let r = sc.w.send_as(&[cu_limit(1_400_000), ix], &[&keys.cfg, payer]);
        sc.expect_err(&format!("InitRisk by {name} is refused (notAuthority 1039)"), r, Some(1039));
    }
    let rc = attach_rc_to_launched(&mut sc.w, elf, &st, &rp);
    sc.expect("the creator's InitRisk with the record landed; cfg bound to the launched market", rc.cfg(&sc.w).market == mkt, "cfg.market".to_string());

    // ---- (2) trading: two takers through the RC, three plain users peer to peer
    let (tom, tina) = (sc.w.user("tom", 1_000), sc.w.user("tina", 1_000));
    let (carol, dave, frank, keeper) = (sc.w.user("carol", 1_000), sc.w.user("dave", 200), sc.w.user("frank", 200), sc.w.user("keeper", 0));
    for (u, a) in [(tom, 400), (tina, 400), (carol, 900), (dave, 102), (frank, 102)] {
        ok!(sc, "deposit", sc.w.deposit(u, a));
    }
    let x = 10 * POS_SCALE;
    ok!(sc, "tom long 10 through the RC", rc.trade(&mut sc.w, tom, true, x));
    ok!(sc, "tina short 10 through the RC", rc.trade(&mut sc.w, tina, false, x));
    ok!(sc, "carol long / dave short 10", sc.w.trade(m, carol, dave, TRADE_OPEN, 10 * POS_SCALE));
    ok!(sc, "carol long / frank short 10", sc.w.trade(m, carol, frank, TRADE_OPEN, 10 * POS_SCALE));
    let cfg = rc.cfg(&sc.w);
    sc.expect_eq("RC aggregate records == the takers' legs", (cfg.rc_long, cfg.rc_short), (x, x));
    let accrued = sc.w.read_u64(&mkt, MKT_REWARD_ACCRUED);
    sc.expect("trade fees accrued in Market.rewardAccrued (10 bps of notional, both sides)", accrued > 0, format!("{accrued}"));

    // ---- (3) bankruptcy on the plain pair: the tranche capital pays first
    let (ins0, adl0) = (sc.w.read_u64(&mkt, MKT_INSURANCE), (sc.w.read_u64(&mkt, MKT_ADL_LONG), sc.w.read_u64(&mkt, MKT_ADL_SHORT)));
    st.price_to(&mut sc.w, 111 * POS_SCALE);
    sc.expect_eq("mark is 111", sc.w.mkt_u64(m, MKT_MARK_PRICE), 111 * POS_SCALE);
    let pre = st.cfg(&sc.w);
    let (v_pre, buf_pre, vault_pre) = (st.live_nav(&sc.w), st.buffer(&sc.w), sc.w.dex_u64(DEX_VAULT_BALANCE));
    let c_dave = sc.w.equity_in_core(dave);
    ok!(sc, "Liquidate mode 0 on dave (bankrupt)", sc.w.liquidate(m, dave, keeper, 0, 0));
    let (buf_mid, v_mid) = (st.buffer(&sc.w), st.live_nav(&sc.w));
    let debit = buf_pre - buf_mid;
    sc.expect_eq("the buffer paid the whole shortfall (loss 110 - equity)", debit, 110 * USDC - c_dave.min(110 * USDC));
    sc.expect_eq("insurance untouched", sc.w.read_u64(&mkt, MKT_INSURANCE), ins0);
    sc.expect_eq("vault total unchanged by a charge", sc.w.dex_u64(DEX_VAULT_BALANCE), vault_pre);
    sc.expect_eq("market still ACTIVE", sc.w.read_u8(&mkt, MKT_STATUS), STATUS_ACTIVE);
    sc.note(format!("ADL before {adl0:?} after ({}, {})", sc.w.read_u64(&mkt, MKT_ADL_LONG), sc.w.read_u64(&mkt, MKT_ADL_SHORT)));
    ok!(sc, "tranche Sync", st.sync(&mut sc.w));
    let c1 = st.cfg(&sc.w);
    sc.expect_eq("tranche ledger == model settle", c1.led(), settle(true, 8000, pre.led(), v_mid));
    sc.expect_eq("junior absorbed exactly the NAV drop", pre.jv - c1.jv, v_pre - v_mid);
    sc.expect_eq("senior value untouched", c1.sv, pre.sv);
    sc.expect_eq("books == live NAV", c1.sv + c1.jv, v_mid);

    // takers: raw basis vs effective size after the ADL index step
    let (tom_leg, tina_leg) = (sc.w.leg(tom, m), sc.w.leg(tina, m));
    sc.note(format!("tom leg {tom_leg:?} tina leg {tina_leg:?}"));
    let cfg = rc.cfg(&sc.w);
    sc.expect_eq("RC records still equal the takers' raw basis (they do not follow ADL)", (cfg.rc_long, cfg.rc_short), (x, x));
    let tom_eff = tom_leg.map(|l| l.effective).unwrap_or(0);
    sc.expect("tom (long) has been ADL-reduced: effective < raw (the long side lost the removed OI)", tom_eff < x && tom_eff > 0, format!("effective {tom_eff} raw {x}"));
    sc.expect_eq("tina (short) is untouched by the long-side ADL step: effective == raw", tina_leg.map(|l| l.effective), Some(x));

    // ---- (4) exits and distribution
    // Launcher fee split: the buffer share is paid into the IM pool, so the tranche NAV rises
    let acc = sc.w.read_u64(&mkt, MKT_REWARD_ACCRUED);
    let toks = (sc.w.token_account(&st.protocol_owner, 0), sc.w.token_account(&creator_kp.pubkey(), 0), sc.w.token_account(&st.split, 0));
    let nav0 = st.live_nav(&sc.w);
    let buf_before_dist = st.buffer(&sc.w);
    let dix = ix_distribute(st.lp, st.lcfg, st.record, sc.w.core, sc.w.dex, mkt, st.split, sc.w.mint, sc.w.vault, toks.0, toks.1, toks.2, Keypair::new().pubkey(), Keypair::new().pubkey());
    let r = sc.w.send_as(&[dix], &[]);
    sc.expect_ok("Launcher Distribute on the composed market (permissionless)", r);
    let (p, c, b) = (sc.w.tok_balance(&toks.0), sc.w.tok_balance(&toks.1), sc.w.tok_balance(&toks.2));
    sc.expect_eq("Core reward bucket drained by Distribute", sc.w.read_u64(&mkt, MKT_REWARD_ACCRUED), 0);
    sc.expect_eq("protocol 20% of the accrued fees", p, acc * 2000 / 10_000);
    sc.note(format!("distribute: accrued {acc} protocol {p} creator {c} buffer-transit {b}; buffer {} nav {} -> {}", st.buffer(&sc.w), nav0, st.live_nav(&sc.w)));
    let buf_share = st.buffer(&sc.w) - buf_before_dist;
    sc.expect_eq("buffer share is 12% of the accrued fees and went into the market buffer", buf_share, acc * 1200 / 10_000);
    sc.expect_eq("every fee atom is paid out or deposited (protocol + creator + buffer share == accrued, no dust lost)", p + c + b + buf_share, acc);
    ok!(sc, "tranche Sync after the fee deposit", st.sync(&mut sc.w));
    let c2 = st.cfg(&sc.w);
    sc.expect_eq("books == live NAV after the fee deposit", c2.sv + c2.jv, st.live_nav(&sc.w));
    sc.expect_eq("ledger == model settle after the fee deposit (the NAV rise is booked by the tranche rules)", c2.led(), settle(true, 8000, c1.led(), st.live_nav(&sc.w)));

    // takers leave through the RC exit lane
    for (n, u) in [("tom", tom), ("tina", tina)] {
        let r = rc.exit(&mut sc.w, u);
        sc.expect_ok(&format!("{n} exits through the RC lane"), r);
    }
    let cfg = rc.cfg(&sc.w);
    sc.expect_eq("RC records back to zero", (cfg.rc_long, cfg.rc_short), (0, 0));
    sc.expect("tom holds no leg", sc.w.leg(tom, m).is_none(), String::new());
    sc.expect("tina holds no leg", sc.w.leg(tina, m).is_none(), String::new());
    let oi = (sc.w.mkt_u64(m, MKT_OI_LONG), sc.w.mkt_u64(m, MKT_OI_SHORT));
    sc.note(format!("OI after takers left {oi:?}"));
    ok!(sc, "alice requests all", {
        let sh = st.receipt(&sc.w, &rec_a.pubkey()).shares;
        st.request_exit(&mut sc.w, alice, &rec_a.pubkey(), sh)
    });
    let ta = st.receipt(&sc.w, &rec_a.pubkey());
    sc.w.set_slot(ta.unlock);
    let (mdl, w0) = (st.exit_model(&sc.w, &rec_a.pubkey()), sc.w.wallet_usdc(alice));
    ok!(sc, "alice completes", st.complete_exit(&mut sc.w, alice, &rec_a.pubkey()));
    let paid = sc.w.wallet_usdc(alice) - w0;
    sc.expect_eq("alice's senior exit pays the model value", paid, mdl.im_pay);
    sc.expect("alice (senior) loses nothing to the bankruptcy: the junior covered it (paid >= her value right after the deposit, +-1 atom)", paid + 1 >= alice_value0, format!("paid {paid} value at deposit {alice_value0}"));
    sc.expect("her value right after the deposit is 100 minus the IM dead-share dilution (< 0.01%)", alice_value0 <= 100 * USDC && alice_value0 + 10_000 >= 100 * USDC, format!("{alice_value0}"));
    // the RC LP leaves once the records are gone (option B lock lifts when no record is open)
    let lpv = rc.lp_value(&sc.w);
    let lp_leg = rc.lp_leg(&sc.w);
    sc.note(format!("LP value {lpv}, LP leg {lp_leg:?}"));
    // the RC LP: Core's ADL left it net short (its long against tina is not scaled, its short against tom was): it still holds a real leg
    sc.expect("ADL left the RC LP with a residual leg (it was flat before the bankruptcy)", lp_leg.is_some(), format!("{lp_leg:?}"));
    let all_free = sc.w.read_u64(&rc.lp, PFL_CAPITAL);
    let r = rc.lp_withdraw(&mut sc.w, all_free, 0);
    sc.expect_err("withdrawing ALL free capital is refused (insufficient margin 107): the open residual leg is marked against the LP", r, Some(perr::INSUFFICIENT_MARGIN));
    let d0 = rc.lp_dest_balance(&sc.w);
    let r = rc.lp_withdraw(&mut sc.w, 1_000 * USDC, 0);
    sc.expect_ok("the RC LP withdraws 1000 USDC after the takers left (records == 0)", r);
    sc.expect_eq("exactly 1000 USDC reached the LP destination", rc.lp_dest_balance(&sc.w) - d0, 1_000 * USDC);
    let (cl, fl) = (sc.w.leg(carol, m), sc.w.leg(frank, m));
    sc.note(format!("plain pair left open: carol {cl:?} frank {fl:?}"));
    let inv = sc.w.invariant_violations();
    sc.expect("Core invariants clean at the end", inv.is_empty(), format!("{inv:?}"));
}

#[test]
fn c2_v8c() {
    let mut needs = NEEDS_BASE.to_vec();
    needs.push("risk_controller_v8c");
    run("c2-launcher-buffer-rc-v8c", file!(), Expect::Pass, &needs, |sc| composition(sc, "risk_controller_v8c"));
}

#[test]
fn c2_optb() {
    let mut needs = NEEDS_BASE.to_vec();
    needs.push("risk_controller_optb");
    run("c2-launcher-buffer-rc-optb", file!(), Expect::Pass, &needs, |sc| composition(sc, "risk_controller_optb"));
}
