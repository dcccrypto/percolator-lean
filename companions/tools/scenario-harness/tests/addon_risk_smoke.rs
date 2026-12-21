//! Smoke tests of the RiskController driver (`addons::risk`) on LiteSVM with the live mainnet feature set: Core + RC.
//! One #[test] per certified RC ELF.
//!   v8c  (risk_controller_v8c, 54f02ed6): init, LP deposit, hedged alice/bob open + close through the RC, LP withdraw.
//!   optB (risk_controller_optb, 4ca9d061): the same, plus the option-B lock: LP withdraw with a holder record open is refused,
//!        and the three escapes that let the LP out (holders close, SyncRec of a stale record, WINDDOWN).
//! Standard book of rc-optb-e2e.ts (variant S): im 30% / mm 15%, fee 10 bps, spread 20, LP 20,000 USDC, hedged pair of 20 units.
use scenario_harness::addons::risk::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::UserId;

const U: u64 = 1_000_000;
const X: u64 = 20 * POS_SCALE;

fn common_init(sc: &mut Scenario, elf: &str, params: RiskParams) -> RiskStack {
    let rc = RiskStack::deploy(&mut sc.w, elf, params.clone());
    let cfg = rc.cfg(&sc.w);
    let mkt = sc.w.mkt(rc.market);
    sc.expect_eq("cfg version", cfg.version, RC_CFG_VERSION);
    sc.expect("cfg bound to Core / dex / market / LP", cfg.percolator == sc.w.core && cfg.dex == sc.w.dex && cfg.market == mkt && cfg.lp_portfolio == rc.lp, "binding".to_string());
    sc.expect("cfg receivers", cfg.rx_long == rc.rx_long && cfg.rx_short == rc.rx_short, "rx".to_string());
    sc.expect("cfg authorities", cfg.lp_auth == rc.lp_auth_addr() && cfg.risk_auth == rc.risk_auth_addr(), "auth".to_string());
    sc.expect_eq("cfg market id", cfg.market_id, sc.w.markets[rc.market.0].id);
    sc.expect_eq("cfg spread / lambda", (cfg.spread_bps, cfg.lambda_bps), (params.dials.spread_bps, params.dials.lambda_bps));
    sc.expect_eq("no records at init", (cfg.rc_long, cfg.rc_short), (0, 0));
    sc.expect_eq("LP principal deposited at deploy", rc.lp_value(&sc.w), params.lp_usdc * U);
    sc.expect_eq("receivers seeded", (sc.w.read_u64(&rc.rx_long, PFL_CAPITAL), sc.w.read_u64(&rc.rx_short, PFL_CAPITAL)), (params.rx_usdc * U, params.rx_usdc * U));
    sc.expect_eq("LP flat at init", rc.lp_leg(&sc.w), None);
    rc
}

fn taker(sc: &mut Scenario, name: &str) -> UserId {
    let u = sc.w.user(name, 10_000);
    sc.w.deposit(u, 5_000).unwrap();
    u
}

/// alice long / bob short X through the RC; the record bookkeeping.
fn open_pair(sc: &mut Scenario, rc: &RiskStack, alice: UserId, bob: UserId) {
    let r = rc.trade(&mut sc.w, alice, true, X);
    sc.expect_ok("alice opens long 20 u through the RC", r);
    let r = rc.trade(&mut sc.w, bob, false, X);
    sc.expect_ok("bob opens short 20 u through the RC", r);
    let (ra, rb) = (rc.rec(&sc.w, alice), rc.rec(&sc.w, bob));
    sc.expect("alice record long", ra.as_ref().map(|x| x.is_long && x.cfg == rc.cfg && x.portfolio == sc.w.users[alice.0].pfl) == Some(true), format!("{ra:?}"));
    sc.expect("bob record short", rb.as_ref().map(|x| !x.is_long && x.cfg == rc.cfg && x.portfolio == sc.w.users[bob.0].pfl) == Some(true), format!("{rb:?}"));
    let cfg = rc.cfg(&sc.w);
    sc.expect("cfg aggregates equal the records", cfg.rc_long == ra.map(|x| x.mag).unwrap_or(0) && cfg.rc_short == rb.map(|x| x.mag).unwrap_or(0) && cfg.rc_long > 0 && cfg.rc_short > 0, format!("rcLong {} rcShort {}", cfg.rc_long, cfg.rc_short));
    sc.expect_eq("market OI long == short == 20 u", (sc.w.mkt_u64(rc.market, MKT_OI_LONG), sc.w.mkt_u64(rc.market, MKT_OI_SHORT)), (X, X));
    sc.expect_eq("hedged: LP flat after alice + bob", rc.lp_leg(&sc.w), None);
}

fn close_pair(sc: &mut Scenario, rc: &RiskStack, alice: UserId, bob: UserId) {
    let pa = rc.exit_plan(&sc.w, alice);
    let r = rc.exit(&mut sc.w, alice);
    sc.expect_ok("alice closes all through the RC", r);
    let r = rc.exit(&mut sc.w, bob);
    sc.expect_ok("bob closes all through the RC", r);
    sc.expect("alice and bob flat", sc.w.leg(alice, rc.market).is_none() && sc.w.leg(bob, rc.market).is_none(), format!("alice plan {pa:?}"));
    let cfg = rc.cfg(&sc.w);
    sc.expect_eq("records back to zero", (cfg.rc_long, cfg.rc_short), (0, 0));
    sc.expect_eq("market OI zero", (sc.w.mkt_u64(rc.market, MKT_OI_LONG), sc.w.mkt_u64(rc.market, MKT_OI_SHORT)), (0, 0));
    sc.expect_eq("LP flat after the holders closed", rc.lp_leg(&sc.w), None);
}

fn full_exit(sc: &mut Scenario, rc: &RiskStack) {
    let v = rc.lp_value(&sc.w);
    let t0 = rc.lp_dest_balance(&sc.w);
    let r = rc.lp_withdraw(&mut sc.w, v, 0);
    sc.expect_ok("LP withdraws everything once flat", r);
    sc.expect_eq("LP received V", rc.lp_dest_balance(&sc.w) - t0, v);
    sc.expect_eq("LP portfolio empty", rc.lp_value(&sc.w), 0);
}

#[test]
fn addon_risk_smoke_v8c() {
    run("addon-risk-smoke-v8c", file!(), Expect::Pass, &["core_percolator", "risk_controller_v8c"], |sc| {
        let rc = common_init(sc, "risk_controller_v8c", RiskParams::default());
        let before = rc.lp_value(&sc.w);
        let r = rc.lp_deposit(&mut sc.w, 1_000 * U);
        sc.expect_ok("LP deposits 1,000 USDC more", r);
        sc.expect_eq("LP principal grew", rc.lp_value(&sc.w), before + 1_000 * U);
        let alice = taker(sc, "alice");
        let bob = taker(sc, "bob");
        open_pair(sc, &rc, alice, bob);
        sc.expect("v8c: the lock guard is not part of this build (client lpWithdrawLocked is option B only)", rc.variant == Variant::V8c, "variant".to_string());
        // v8c: a withdrawal inside the live stress-lock headroom lands with records open; the whole V does not (oiLock 1029)
        let v = rc.lp_value(&sc.w);
        let r = rc.lp_withdraw(&mut sc.w, v, 0);
        sc.expect_err("v8c: withdrawing all of V with records open is refused by the stress lock (oiLock)", r, Some(rerr::OI_LOCK));
        let t0 = rc.lp_dest_balance(&sc.w);
        let r = rc.lp_withdraw(&mut sc.w, 1_000 * U, 0);
        sc.expect_ok("v8c: 1,000 USDC withdrawal with records open lands (inside the headroom)", r);
        sc.expect_eq("v8c: 1,000 USDC arrived", rc.lp_dest_balance(&sc.w) - t0, 1_000 * U);
        close_pair(sc, &rc, alice, bob);
        full_exit(sc, &rc);
    });
}

#[test]
fn addon_risk_smoke_optb() {
    run("addon-risk-smoke-optb", file!(), Expect::Pass, &["core_percolator", "risk_controller_optb"], |sc| {
        let mut p = RiskParams::default();
        p.dials.pad_bps = 3_000;
        let rc = common_init(sc, "risk_controller_optb", p);
        sc.expect_eq("sigma set at InitRisk", rc.cfg(&sc.w).pad_bps, 3_000);
        let before = rc.lp_value(&sc.w);
        let r = rc.lp_deposit(&mut sc.w, 1_000 * U);
        sc.expect_ok("LP deposits 1,000 USDC more", r);
        sc.expect_eq("LP principal grew", rc.lp_value(&sc.w), before + 1_000 * U);
        sc.expect("no records: guard open", !rc.lp_withdraw_locked(&sc.w), "lpWithdrawLocked".to_string());
        // a withdrawal with no record open lands (the guard is only about open records)
        let t0 = rc.lp_dest_balance(&sc.w);
        let r = rc.lp_withdraw(&mut sc.w, 1_000 * U, 0);
        sc.expect_ok("flat book: 1,000 USDC LP withdrawal lands", r);
        sc.expect_eq("flat book: 1,000 USDC arrived", rc.lp_dest_balance(&sc.w) - t0, 1_000 * U);
        let alice = taker(sc, "alice");
        let bob = taker(sc, "bob");
        open_pair(sc, &rc, alice, bob);
        // option B: while records are open every LP-side withdrawal (src 0) is refused 1036, whatever the size
        sc.expect("records open: client guard says locked", rc.lp_withdraw_locked(&sc.w), "lpWithdrawLocked".to_string());
        let v = rc.lp_value(&sc.w);
        let cap0 = sc.w.read_u64(&rc.lp, PFL_CAPITAL);
        for (name, amt) in [("1 atom", 1), ("1,000 USDC", 1_000 * U), ("V/2", v / 2), ("V", v)] {
            let r = rc.lp_withdraw(&mut sc.w, amt, 0);
            sc.expect_err(&format!("optB: LP withdraw {name} with records open is refused recordsOpen"), r, Some(rerr::RECORDS_OPEN));
        }
        sc.expect_eq("optB: LP capital untouched by the refused attempts", sc.w.read_u64(&rc.lp, PFL_CAPITAL), cap0);
        // receivers keep their own gate (not 1036)
        let r = rc.lp_withdraw(&mut sc.w, 1, 1);
        sc.expect("optB: receiver src 1 is not refused with 1036", r.as_ref().err().and_then(|f| f.code) != Some(rerr::RECORDS_OPEN), format!("{:?}", r.as_ref().err().map(|f| f.code)));
        // sigma lowering is refused with 1036 too while records are open; the unchanged sigma lands
        let r = rc.set_pad(&mut sc.w, 3_000, false);
        sc.expect_ok("optB: SetDials with the same sigma lands with records open", r);
        let r = rc.set_pad(&mut sc.w, PAD_DEFAULT, false);
        sc.expect_err("optB: SetDials lowering sigma 3000 -> 2000 with records open is refused recordsOpen", r, Some(rerr::RECORDS_OPEN));
        sc.expect_eq("optB: sigma stays 3000", rc.cfg(&sc.w).pad_bps, 3_000);
        // escape 1: the holders close, the lock lifts, the LP leaves in full
        close_pair(sc, &rc, alice, bob);
        sc.expect("holders closed: guard open", !rc.lp_withdraw_locked(&sc.w), "lpWithdrawLocked".to_string());
        let r = rc.set_pad(&mut sc.w, PAD_DEFAULT, false);
        sc.expect_ok("optB: the sigma lowering lands once the holders are flat", r);
        sc.expect_eq("optB: sigma now 2000", rc.cfg(&sc.w).pad_bps, PAD_DEFAULT);
        full_exit(sc, &rc);
    });
}

#[test]
fn addon_risk_smoke_optb_escapes() {
    run("addon-risk-smoke-optb-escapes", file!(), Expect::Pass, &["core_percolator", "risk_controller_optb"], |sc| {
        // ---- escape 2: SyncRec of a stale record (OBY1) ----
        let rc = common_init(sc, "risk_controller_optb", RiskParams { lp_usdc: 3_000, ..RiskParams::default() });
        let bob = taker(sc, "bob");
        let zed = taker(sc, "zed");
        let r = rc.trade(&mut sc.w, bob, false, X);
        sc.expect_ok("bob opens short 20 u through the RC", r);
        let r = sc.w.trade(rc.market, bob, zed, TRADE_NETTED, X);
        sc.expect_ok("bob buys it back peer-to-peer from zed (Core mode 4)", r);
        sc.expect("bob is flat in Core", sc.w.leg(bob, rc.market).is_none(), "leg".to_string());
        let cfg = rc.cfg(&sc.w);
        sc.expect("the record is stale: rcShort still open", cfg.rc_short > 0, format!("rcShort {}", cfg.rc_short));
        let r = rc.lp_withdraw(&mut sc.w, 1, 0);
        sc.expect_err("stale record locks the LP (recordsOpen)", r, Some(rerr::RECORDS_OPEN));
        let r = rc.sync_rec(&mut sc.w, bob);
        sc.expect_ok("anyone SyncRecs bob's record", r);
        let cfg = rc.cfg(&sc.w);
        sc.expect_eq("record clamped to zero", (cfg.rc_long, cfg.rc_short), (0, 0));
        // zed now holds the long leg of the LP's former counterparty: the LP is short 20 u, so exit only what the stress lock admits
        let t0 = rc.lp_dest_balance(&sc.w);
        let r = rc.lp_withdraw(&mut sc.w, 100 * U, 0);
        sc.expect_ok("after SyncRec the LP withdraws 100 USDC", r);
        sc.expect_eq("100 USDC arrived", rc.lp_dest_balance(&sc.w) - t0, 100 * U);
    });
}

#[test]
fn addon_risk_smoke_optb_winddown() {
    run("addon-risk-smoke-optb-winddown", file!(), Expect::Pass, &["core_percolator", "risk_controller_optb"], |sc| {
        // ---- escape 3: WINDDOWN releases the guard (OBW1) ----
        let mut p = RiskParams::default();
        p.market.max_staleness = 100;
        p.lp_usdc = 2_000;
        let rc = common_init(sc, "risk_controller_optb", p);
        let alice = taker(sc, "alice");
        let bob = taker(sc, "bob");
        open_pair(sc, &rc, alice, bob);
        let r = rc.lp_withdraw(&mut sc.w, 1, 0);
        sc.expect_err("ACTIVE with records open: refused recordsOpen", r, Some(rerr::RECORDS_OPEN));
        sc.w.warp(130);
        let r = rc.start_wind_down(&mut sc.w);
        sc.expect_ok("StartWindDown (oracle stale)", r);
        sc.expect_eq("market status WINDDOWN", sc.w.read_u8(&sc.w.mkt(rc.market), MKT_STATUS), STATUS_WINDDOWN);
        sc.expect("guard released in WINDDOWN (client model)", !rc.lp_withdraw_locked(&sc.w), "lpWithdrawLocked".to_string());
        let r = rc.lp_withdraw(&mut sc.w, 1, 0);
        sc.expect_ok("WINDDOWN with records open: a 1 atom LP withdrawal lands (no recordsOpen)", r);
        // the holders leave through Core ClearDeadLeg + SyncRec once the exit window has passed
        sc.w.warp(101);
        let r = rc.exit(&mut sc.w, alice);
        sc.expect_ok("WINDDOWN: alice ClearDeadLeg + SyncRec", r);
        let r = rc.exit(&mut sc.w, bob);
        sc.expect_ok("WINDDOWN: bob ClearDeadLeg + SyncRec", r);
        let cfg = rc.cfg(&sc.w);
        sc.expect_eq("WINDDOWN: records back to zero", (cfg.rc_long, cfg.rc_short), (0, 0));
        sc.expect("WINDDOWN: alice and bob flat", sc.w.leg(alice, rc.market).is_none() && sc.w.leg(bob, rc.market).is_none(), "legs".to_string());
    });
}
