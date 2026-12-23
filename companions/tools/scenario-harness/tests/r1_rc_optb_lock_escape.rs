//! R1 (pre-mainnet audit, RC option B lock / escape paths) on the real ELFs: v8c 54f02ed6 (certified) vs option B 39b530a4
//! (PR #31, draft; not committed, supply with SCENARIO_ELF_DIRS, BLOCKED when absent).
//!
//! The escape paths themselves (holders close, SyncRec of a stale record, WINDDOWN) are the three scenarios of
//! `addon_risk_smoke.rs` (`addon_risk_smoke_optb`, `_optb_escapes`, `_optb_winddown`): PASS. This file asks the adversarial
//! questions about the lock:
//!
//! r1a  PROPERTY "while the oracle is live an LP can always take most of its principal out, whatever one holder does".
//!      Setup: LP 2,000 USDC; eve opens ONE ATOM (1e-6 unit) through the RC and never closes. The oracle stays fresh for
//!      50,000 slots (about 5.5 hours at 400 ms).
//!      v8c: PASS (the live stress lock holds back a few cents).  option B: FAIL (expected): every LP withdrawal, 1 atom
//!      to all of V, is refused 1036 for as long as eve keeps the atom open. This is the A6 cost of B in rc-option-b/RESULT.md
//!      ("any open record locks 100% of the LP principal, with no time limit; 1 atom is enough"), reproduced on LiteSVM.
//! r1b  PROPERTY "a stranger's SyncRec on a LIVE record changes nothing and does not unlock the LP". Expected PASS on B.
use scenario_harness::addons::risk::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};

const U: u64 = 1_000_000;

fn keep_oracle_fresh(sc: &mut Scenario, rc: &RiskStack, slots: u64) {
    let px = sc.w.mkt_u64(rc.market, MKT_MARK_PRICE);
    let mut done = 0;
    while done < slots {
        sc.w.warp(1_000);
        sc.w.try_set_price(rc.market, px).expect("oracle refresh");
        done += 1_000;
    }
}

fn dust_pin(sc: &mut Scenario, elf: &str) {
    let mut p = RiskParams::default();
    p.lp_usdc = 2_000;
    p.dials.pad_bps = 3_000;
    let rc = RiskStack::deploy(&mut sc.w, elf, p);
    let eve = sc.w.user("eve", 1_000);
    sc.w.deposit(eve, 500).unwrap();
    let r = rc.trade(&mut sc.w, eve, true, 1); // one atom, long, against the LP
    sc.expect_ok("eve opens a 1-atom long through the RC", r);
    let cfg = rc.cfg(&sc.w);
    sc.note(format!("records: rcLong {} rcShort {}", cfg.rc_long, cfg.rc_short));
    keep_oracle_fresh(sc, &rc, 50_000);
    let v = rc.lp_value(&sc.w);
    let t0 = rc.lp_dest_balance(&sc.w);
    // the LP tries to take out 99% of its principal, then 50%
    let mut got = 0u64;
    for (name, amt) in [("99% of V", v / 100 * 99), ("50% of V", v / 2), ("1% of V", v / 100)] {
        let r = rc.lp_withdraw(&mut sc.w, amt, 0);
        match r {
            Ok(_) => {
                let now = rc.lp_dest_balance(&sc.w) - t0;
                sc.note(format!("LP withdraw {name}: landed (total out {now})"));
                got = now;
                break;
            }
            Err(f) => sc.note(format!("LP withdraw {name}: refused {:?}", f.code)),
        }
    }
    sc.note(format!("LP principal V = {} atoms, taken out after 50,000 live slots with a 1-atom holder open: {}", v, got));
    sc.expect(
        "PROPERTY an LP can take at least 1% of its principal out while one 1-atom holder is open and the oracle is live",
        got >= v / 100,
        format!("took {got} of {v}"),
    );
    sc.w.trace_state("dust pin end", rc.market, &[eve]);
}

#[test]
fn r1a_dust_pin_v8c() {
    run("r1a-rc-v8c-dust-holder-lp-exit", file!(), Expect::Pass, &["core_percolator", "risk_controller_v8c"], |sc| dust_pin(sc, "risk_controller_v8c"));
}

#[test]
fn r1a_dust_pin_optb() {
    run("r1a-rc-optb-dust-holder-lp-exit", file!(), Expect::FailOn(&["PROPERTY an LP can take at least 1% of its principal out while one 1-atom holder is open and the oracle is live"]), &["core_percolator", "risk_controller_optb"], |sc| dust_pin(sc, "risk_controller_optb"));
}

#[test]
fn r1b_sync_rec_on_live_record_does_not_unlock() {
    run("r1b-rc-optb-syncrec-live-record", file!(), Expect::Pass, &["core_percolator", "risk_controller_optb"], |sc| {
        let rc = RiskStack::deploy(&mut sc.w, "risk_controller_optb", RiskParams::default());
        let eve = sc.w.user("eve", 1_000);
        sc.w.deposit(eve, 500).unwrap();
        let r = rc.trade(&mut sc.w, eve, true, 5 * POS_SCALE);
        sc.expect_ok("eve opens long 5 through the RC", r);
        let before = rc.cfg(&sc.w);
        let rec_before = rc.rec(&sc.w, eve);
        let r = rc.sync_rec(&mut sc.w, eve);
        sc.note(format!("SyncRec on a live record: {:?}", r.as_ref().map(|_| "landed").map_err(|e| e.code)));
        let after = rc.cfg(&sc.w);
        sc.expect_eq("the aggregate records are unchanged", (after.rc_long, after.rc_short), (before.rc_long, before.rc_short));
        sc.expect_eq("eve's record is unchanged", rc.rec(&sc.w, eve).map(|x| x.mag), rec_before.map(|x| x.mag));
        let r = rc.lp_withdraw(&mut sc.w, 1, 0);
        sc.expect_err("the LP is still locked (recordsOpen 1036)", r, Some(rerr::RECORDS_OPEN));
        let _ = U;
    });
}
