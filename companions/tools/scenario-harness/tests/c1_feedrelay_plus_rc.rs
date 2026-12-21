//! C1 (pre-mainnet audit, add-on composition): TWO add-ons on ONE Core market.
//! FeedRelay owns the market's oracle authority (the relay PDA signs Core UpdateOracle); the RiskController owns the LP side
//! (LP portfolio, receivers, taker records, exit lane). Both talk to the same Core market, Dex and vault.
//!
//! Story. A long-tail market priced by FeedRelay, LP + hedged takers through the RC. (1) the price follows the source through the
//! relay's cranks and the RC's records stay equal to the takers' legs; (2) the guardian halts the relay while takers are open; the
//! mark freezes, takers can still close (reduce-only) through the RC; (3) with takers still open the mark goes stale, anyone
//! winds the market down (Core Op 14 through the RC's StartWindDown), holders leave via ClearDeadLeg + SyncRec after the exit window,
//! the LP leaves in full, and nothing is stuck: after every exit only the receivers' seed capital remains in Core.
//! Conservation (C+I+R+F+B == V, SPL == V, OI) is checked after every landed tx across both add-ons.
//!
//! c1_v8c: RC v8c (certified).  c1_optb: RC option B (draft, BLOCKED when its ELF is absent).
use scenario_harness::addons::feedrelay::{self, FeedRelayStack, InitRelayParams, logs_have_hold};
use scenario_harness::addons::risk::{RiskParams, RiskStack};
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use signer_ext::pk;

mod signer_ext {
    pub fn pk(k: &solana_keypair::Keypair) -> solana_address::Address {
        solana_signer::Signer::pubkey(k)
    }
}

const U: u64 = 1_000_000;
const MAX_STALE: u64 = 1_000;

fn composition(sc: &mut Scenario, elf: &str) {
    let mut rp = RiskParams::default();
    rp.market.max_staleness = MAX_STALE;
    rp.lp_usdc = 5_000;
    rp.dials.pad_bps = 3_000;
    // the relay creates the market (oracle authority = relay PDA); InitRisk needs reward_recipient == the world payer (M4b gate)
    let mut mp = rp.market.clone();
    mp.reward_recipient = Some(pk(&sc.w.payer));
    let fr = FeedRelayStack::deploy_with(sc.w_mut(), InitRelayParams::default(), mp);
    let market = fr.market;
    let rc = RiskStack::deploy_on(sc.w_mut(), elf, rp, Some(market));
    sc.expect("the RC is bound to the relay-priced market", rc.cfg(&sc.w).market == sc.w.mkt(market), "cfg.market".to_string());

    let alice = sc.w.user("alice", 10_000);
    let bob = sc.w.user("bob", 10_000);
    sc.w.deposit(alice, 4_000).unwrap();
    sc.w.deposit(bob, 4_000).unwrap();
    let x = 20 * POS_SCALE;
    let r = rc.trade(&mut sc.w, alice, true, x);
    sc.expect_ok("alice long 20 through the RC", r);
    let r = rc.trade(&mut sc.w, bob, false, x);
    sc.expect_ok("bob short 20 through the RC", r);

    // (1) the price follows the source, one clamp step per crank
    let mut fr = fr;
    let p0 = fr.mark(&sc.w);
    for _ in 0..5 {
        sc.w.warp(2);
        fr.set_feed_price(&mut sc.w, 103 * POS_SCALE, 103 * POS_SCALE / 2_500);
        let _ = fr.crank(&mut sc.w);
    }
    let p1 = fr.mark(&sc.w);
    sc.expect("the relay moved the mark toward the source (up, within 5 clamp steps)", p1 > p0 && p1 <= 103 * POS_SCALE, format!("{p0} -> {p1}"));
    let cfg = rc.cfg(&sc.w);
    sc.expect_eq("RC aggregate records == the takers' legs", (cfg.rc_long, cfg.rc_short), (x, x));
    let last = fr.last_oracle_slot(&sc.w);

    // (2) halt: the mark freezes; takers can still close through the RC
    sc.w.set_slot(last + 1);
    let r = fr.halt(&mut sc.w, true);
    sc.expect_ok("guardian halts the relay", r);
    sc.w.set_slot(last + 2);
    let r = fr.crank(&mut sc.w);
    sc.expect_err("crank is refused while halted (961)", r, Some(feedrelay::rerr::HALTED));
    let r = rc.exit(&mut sc.w, alice);
    sc.expect_ok("alice closes through the RC while the relay is halted", r);
    let cfg = rc.cfg(&sc.w);
    sc.expect_eq("only bob's record remains", (cfg.rc_long, cfg.rc_short), (0, x));

    // (3) stale -> wind-down -> holders and LP leave
    sc.w.set_slot(last + MAX_STALE + 5);
    let r = rc.start_wind_down(&mut sc.w);
    sc.expect_ok("StartWindDown through the RC once the mark is stale", r);
    sc.expect_eq("market is in wind-down", sc.w.read_u8(&sc.w.mkt(market), MKT_STATUS), STATUS_WINDDOWN);
    sc.w.warp(120); // exit window 100
    let r = rc.exit(&mut sc.w, bob);
    sc.expect_ok("bob leaves via ClearDeadLeg + SyncRec", r);
    let cfg = rc.cfg(&sc.w);
    sc.expect_eq("records back to zero", (cfg.rc_long, cfg.rc_short), (0, 0));
    // the LP portfolio carries the opposite (dead) leg: ClearDeadLeg (permissionless) releases its locked margin
    let ix = ix_dex_mkt_pfl(sc.w.core, 13, sc.w.dex, sc.w.mkt(market), rc.lp);
    let r = sc.w.send_as(&[ix], &[]);
    sc.expect_ok("ClearDeadLeg of the LP portfolio", r);
    sc.expect("LP leg gone", rc.lp_leg(&sc.w).is_none(), "lp_leg".to_string());
    let v = rc.lp_value(&sc.w);
    let r = rc.lp_withdraw(&mut sc.w, v, 0);
    sc.expect_ok("the LP withdraws in full", r);
    // un-halt cannot revive a wound-down market
    fr.halt(&mut sc.w, false).unwrap();
    fr.set_feed_price(&mut sc.w, 103 * POS_SCALE, 103 * POS_SCALE / 2_500);
    let m0 = fr.mark(&sc.w);
    let r = fr.crank(&mut sc.w);
    sc.expect("crank on the wound-down market only holds", r.map(|x| logs_have_hold(&x)).unwrap_or(false) && fr.mark(&sc.w) == m0, "hold".to_string());

    // nothing is stuck: both takers can pull their whole Core capital out
    for (n, u) in [("alice", alice), ("bob", bob)] {
        let cap = sc.w.capital(u);
        let r = sc.w.withdraw(u, cap);
        sc.expect_ok(&format!("{n} withdraws all capital"), r);
        sc.expect_eq(&format!("{n} holds no Core equity afterwards"), sc.w.equity_in_core(u), 0);
    }
    let c = sc.w.dex_u64(DEX_TOTAL_CAPITAL);
    let seeds = sc.w.read_u64(&rc.rx_long, PFL_CAPITAL) + sc.w.read_u64(&rc.rx_short, PFL_CAPITAL);
    sc.note(format!("Core C = {c}, receiver seed capital = {seeds}"));
    sc.expect("only the receivers' seed capital (plus dust) remains in C", c <= seeds + 10 * U, format!("C {c} seeds {seeds}"));
}

#[test]
fn c1_v8c() {
    run("c1-feedrelay-plus-rc-v8c", file!(), Expect::Pass, &["core_percolator", "feed_relay", "risk_controller_v8c"], |sc| composition(sc, "risk_controller_v8c"));
}

#[test]
fn c1_optb() {
    run("c1-feedrelay-plus-rc-optb", file!(), Expect::Pass, &["core_percolator", "feed_relay", "risk_controller_optb"], |sc| composition(sc, "risk_controller_optb"));
}
