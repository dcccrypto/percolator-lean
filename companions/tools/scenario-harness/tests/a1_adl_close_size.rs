//! A-1 (pre-mainnet audit, MEDIUM-high): what does the chain do when a client closes a position after ADL using the
//! RAW basis instead of the effective size?
//!
//! Story. Alice long 40 (thin collateral), Dave long 60, Bob short 100 at $100; the market has a funded bad-debt buffer.
//! The price falls to $88 and nobody liquidates Alice in time. Her loss (40 x 12 = $480) exceeds her $250, so the
//! liquidation is a bankruptcy: the buffer pays $230 of the $480 and Core runs ADL on the short side:
//! oiLong = oiShort = 60 but rawBasisShort stays 100, so Bob's raw basis is 100 and his EFFECTIVE size is 60.
//! The SDK "Close" button sends `qty = rawBasis` (100) in netted mode (client.ts:203-206, :181-193).
//!
//! Property under test, for each way of closing: "after the close Bob holds no position on the market".
//!  * a1a: netted (mode 4), qty = raw basis 100  (what the SDK sends today)
//!  * a1b: netted (mode 4), qty = effective size 60  (the proposed fix: legCloseCap)
//!  * a1c: close (mode 1), qty = raw basis 100  (the other candidate fix; "not analysed" in the audit)
//!
//! Observed on the certified Core a653dcf (live mainnet feature set), see the trace of each test:
//!  * a1a FAILS (defect reproduced, PROVEN on chain): the tx lands and Bob ends LONG 40 at $88 (Dave ends short 40):
//!    Core closes min(qty, closeB, closeS) = 60 and opens the surplus 40 as a fresh opposite position. Equity is
//!    conserved (no funds lost) but the user pressed "Close" and holds a new position. With too little free capital for the
//!    surplus's initial margin the same call reverts, so the user cannot exit with the SDK's qty.
//!  * a1b PASSES: qty = effective size closes both sides flat.
//!  * a1c FAILS: mode 1 with qty above the cap reverts with Custom(103) (invalidParams) and changes nothing, so
//!    switching the client to TRADE_CLOSE without also capping qty would make Close revert after ADL.
//! The expectations are the observed outcomes: a1a and a1c go red when the behaviour changes, and the audit fix in the
//! client (send the effective size) is what a1b already shows to work.
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::{MarketId, UserId};

struct Adl {
    m: MarketId,
    dave: UserId,
    bob: UserId,
}

/// Build the post-ADL state. Returns handles; asserts the preconditions of the story.
fn adl_state(sc: &mut Scenario) -> Adl {
    let auth = sc.w.admin_key();
    let m = sc.w.market(MarketParams { buffer_auth: Some(auth), ..Default::default() });
    let alice = sc.w.user("alice", 10_000);
    let dave = sc.w.user("dave", 10_000);
    let bob = sc.w.user("bob", 10_000);
    let keeper = sc.w.user("keeper", 0);
    let lp = sc.w.user("buffer-lp", 5_000);
    sc.w.fund_buffer(m, lp, 1_000).unwrap();
    sc.w.deposit(alice, 250).unwrap();
    sc.w.deposit(dave, 3_000).unwrap();
    sc.w.deposit(bob, 8_000).unwrap();
    sc.w.trade(m, alice, bob, TRADE_OPEN, 40 * POS_SCALE).unwrap();
    sc.w.trade(m, dave, bob, TRADE_OPEN, 60 * POS_SCALE).unwrap();
    sc.w.set_price(m, 88 * POS_SCALE);
    let r = sc.w.liquidate(m, alice, keeper, 0, 0);
    sc.expect_ok("bankrupt liquidation of alice (mode 0)", r);
    sc.w.trace_state("post-ADL", m, &[alice, dave, bob]);
    let bob_leg = sc.w.leg(bob, m).expect("bob has a leg");
    sc.expect_eq("market stays Active", sc.w.mkt_u64(m, MKT_STATUS) & 0xff, 0);
    sc.expect_eq("bob raw basis", bob_leg.raw_basis, 100 * POS_SCALE);
    sc.expect_eq("bob effective size (ADL 0.6)", bob_leg.effective, 60 * POS_SCALE);
    Adl { m, dave, bob }
}

fn position_after(sc: &mut Scenario, a: &Adl, label: &str) {
    sc.w.trace_state(label, a.m, &[a.dave, a.bob]);
    let leg = sc.w.leg(a.bob, a.m);
    sc.expect("bob holds no position after the close", leg.is_none(), format!("bob leg after close: {:?}", leg));
}

#[test]
fn a1a_netted_close_with_raw_basis() {
    run("a1a-netted-close-raw-basis", file!(), Expect::FailOn(&["bob holds no position after the close"]), &["core_percolator"], |sc| {
        let a = adl_state(sc);
        // Bob buys 100 back from Dave (Dave is the long that is closing against him).
        let r = sc.w.trade(a.m, a.bob, a.dave, TRADE_NETTED, 100 * POS_SCALE);
        match &r {
            Ok(_) => sc.note("tx landed"),
            Err(f) => sc.note(format!("tx reverted: {:?}", f.code)),
        }
        sc.expect_ok("the close lands", r);
        // what the user is left with (informational, recorded in the trace): an opposite position of rawBasis - effective
        let left = sc.w.leg(a.bob, a.m);
        sc.note(format!("bob after the raw-basis close: {:?}", left));
        position_after(sc, &a, "after netted close, qty=raw");
    });
}

#[test]
fn a1b_netted_close_with_effective_size() {
    run("a1b-netted-close-effective", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let a = adl_state(sc);
        let eff = sc.w.leg(a.bob, a.m).unwrap().effective;
        let r = sc.w.trade(a.m, a.bob, a.dave, TRADE_NETTED, eff);
        sc.expect_ok("the close lands", r);
        position_after(sc, &a, "after netted close, qty=effective");
    });
}

#[test]
fn a1c_mode1_close_with_raw_basis() {
    run("a1c-mode1-close-raw-basis", file!(), Expect::FailOn(&["bob holds no position after the close"]), &["core_percolator"], |sc| {
        let a = adl_state(sc);
        // mode 1 takes (long holder, short holder)
        let r = sc.w.trade(a.m, a.dave, a.bob, TRADE_CLOSE, 100 * POS_SCALE);
        match &r {
            Ok(_) => sc.note("tx landed"),
            Err(f) => sc.note(format!("tx reverted: {:?}", f.code)),
        }
        // the defect on this path is a revert: Core caps a mode-1 close at the effective size (103)
        sc.expect_err("mode-1 close with qty = raw basis reverts 103 (closeCap)", r, Some(103));
        position_after(sc, &a, "after mode-1 close, qty=raw");
    });
}
