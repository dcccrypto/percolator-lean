//! F1 (pre-mainnet audit, FeedRelay "halt vs open timing"): what does the guardian's SetHalt(1) do to trading on the
//! relay-priced Core market, and when?
//!
//! Story. A long-tail market is priced by FeedRelay (mode 1: the relay PDA is the Core oracle authority). maxStaleness is 1000
//! slots. The last crank landed at slot L. At L+1 the guardian halts the relay because the source looks wrong. From then on
//! the Core mark is frozen at the last cranked price while the real price moves. Alice knows the real price is 20% higher.
//!
//! f1a  PROPERTY "after SetHalt(1) no new position can be opened at the frozen mark".
//!      OBSERVED: FAILS. The halt blocks Crank (961) only; Core refuses opens only when the mark is older than maxStaleness
//!      (106). The window in which opens still land at the frozen mark is maxStaleness - age(mark at halt) slots.
//!      Closes (mode 1) still land after the mark is stale. The edge is real only against a counterparty that quotes from
//!      the Core mark (a bilateral Trade needs the maker's own signature, and OracleAmmMatcher / PercolatorVault refuse Custom
//!      feeds), so the finding is "the halt lever is not an immediate stop for opens", not a drain by itself.
//! f1b  PROPERTY "SetHalt(0) before the mark is stale resumes pricing; the mark catches up by clamp steps". Expected PASS.
//! f1c  PROPERTY (spec feed-relay-spec.md:66) "after maxStaleness Op 14 lands and the market winds down"; and the
//!      consequence "a halt held past maxStaleness cannot be undone: un-halt + crank only holds". Expected PASS (spec claim true).
use scenario_harness::addons::feedrelay::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::UserId;

const MAX_STALE: u64 = 1_000;

struct S {
    fr: FeedRelayStack,
    alice: UserId,
    bob: UserId,
    last: u64,
}

fn setup(sc: &mut Scenario) -> S {
    let mp = MarketParams { max_staleness: MAX_STALE, ..Default::default() };
    let mut fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams::default(), mp);
    let alice = sc.w.user("alice-informed", 10_000);
    let bob = sc.w.user("bob-maker", 10_000);
    sc.w.deposit(alice, 4_000).unwrap();
    sc.w.deposit(bob, 4_000).unwrap();
    // an existing position keeps the 5 bps clamp active (an empty market would snap freely)
    sc.w.trade(fr.market, alice, bob, TRADE_OPEN, POS_SCALE).unwrap();
    sc.w.warp(5);
    fr.set_feed_price(&mut sc.w, 100 * POS_SCALE + 500_000, 100 * POS_SCALE / 2_500);
    fr.crank(&mut sc.w).expect("crank");
    let last = fr.last_oracle_slot(&sc.w);
    S { fr, alice, bob, last }
}

#[test]
fn f1a_open_after_halt_window() {
    run("f1a-feedrelay-open-after-halt", file!(), Expect::FailOn(&["PROPERTY no new position can be opened after SetHalt(1)"]), &["core_percolator", "feed_relay"], |sc| {
        let mut s = setup(sc);
        let l = s.last;
        let mark = s.fr.mark(&sc.w);
        sc.w.set_slot(l + 1);
        let r = s.fr.halt(&mut sc.w, true);
        sc.expect_ok("guardian halts at L+1", r);
        // the real price moves up 20% (the source account is live, the relay is halted)
        s.fr.set_feed_price(&mut sc.w, 120 * POS_SCALE, 120 * POS_SCALE / 2_500);
        let r = s.fr.crank(&mut sc.w);
        sc.expect_err("crank is refused while halted (961)", r, Some(rerr::HALTED));
        sc.expect_eq("mark frozen", s.fr.mark(&sc.w), mark);

        // Alice (informed) opens a long right after the halt, against Bob, at the frozen mark
        sc.w.set_slot(l + 2);
        let r = sc.w.trade(s.fr.market, s.alice, s.bob, TRADE_OPEN, 10 * POS_SCALE);
        sc.note(format!("open at L+2 (halted): {:?}", r.as_ref().map(|_| "landed").map_err(|e| e.code)));
        let landed_after_halt = r.is_ok();
        sc.expect("PROPERTY no new position can be opened after SetHalt(1)", !landed_after_halt, "an open landed one slot after the halt".to_string());

        // the last slot at which Core still accepts an open, and the first at which it refuses
        sc.w.set_slot(l + MAX_STALE);
        let r = sc.w.trade(s.fr.market, s.alice, s.bob, TRADE_OPEN, POS_SCALE);
        sc.expect_ok("open at L+maxStaleness (age == maxStaleness) still lands", r);
        sc.w.set_slot(l + MAX_STALE + 1);
        let r = sc.w.trade(s.fr.market, s.alice, s.bob, TRADE_OPEN, POS_SCALE);
        sc.expect_err("open at L+maxStaleness+1 is refused (oracleStale 106)", r, Some(perr::ORACLE_STALE));
        sc.note(format!("window in which a halted market still opens at the frozen mark: {} slots (~{} s at 400 ms)", MAX_STALE - 1, (MAX_STALE - 1) * 2 / 5));
        // closing is not blocked by staleness
        let r = sc.w.trade(s.fr.market, s.bob, s.alice, TRADE_NETTED, POS_SCALE);
        sc.expect_ok("a close (netted, reduce) on the stale mark lands", r);
        sc.w.trace_state("f1a end", s.fr.market, &[s.alice, s.bob]);
    });
}

#[test]
fn f1b_unhalt_before_stale_resumes() {
    run("f1b-feedrelay-unhalt-resumes", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let mut s = setup(sc);
        let l = s.last;
        sc.w.set_slot(l + 1);
        s.fr.halt(&mut sc.w, true).unwrap();
        sc.w.set_slot(l + 400);
        s.fr.set_feed_price(&mut sc.w, 120 * POS_SCALE, 120 * POS_SCALE / 2_500);
        let before = s.fr.mark(&sc.w);
        let r = s.fr.halt(&mut sc.w, false);
        sc.expect_ok("guardian un-halts at L+400 (mark not stale)", r);
        let r = s.fr.crank(&mut sc.w);
        sc.expect_ok("crank lands again", r);
        let after = s.fr.mark(&sc.w);
        let step = (before as u128 * sc.w.mkt_u64(s.fr.market, MKT_MAX_MOVE_BPS) as u128 / 10_000) as u64;
        sc.expect_eq("the mark moves exactly one clamp step toward the real price", after, before + step);
        let r = sc.w.trade(s.fr.market, s.alice, s.bob, TRADE_OPEN, POS_SCALE);
        sc.expect_ok("trading is open again", r);
    });
}

#[test]
fn f1c_halt_past_staleness_winds_down() {
    run("f1c-feedrelay-halt-past-stale-winddown", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let mut s = setup(sc);
        let l = s.last;
        sc.w.set_slot(l + 1);
        s.fr.halt(&mut sc.w, true).unwrap();
        let keeper = sc.w.user("keeper", 0);
        sc.w.set_slot(l + MAX_STALE);
        let r = sc.w.start_wind_down(s.fr.market, keeper);
        sc.expect_err("Op 14 before the mark is stale is refused (oracleNotStale 105)", r, Some(perr::ORACLE_NOT_STALE));
        sc.w.set_slot(l + MAX_STALE + 1);
        let r = sc.w.start_wind_down(s.fr.market, keeper);
        sc.expect_ok("Op 14 after maxStaleness lands", r);
        sc.expect_eq("market is in wind-down", sc.w.read_u8(&sc.w.mkt(s.fr.market), MKT_STATUS), STATUS_WINDDOWN);
        let mark = s.fr.mark(&sc.w);
        s.fr.halt(&mut sc.w, false).unwrap();
        s.fr.set_feed_price(&mut sc.w, 120 * POS_SCALE, 120 * POS_SCALE / 2_500);
        let r = s.fr.crank(&mut sc.w);
        sc.note(format!("crank after un-halt on a wound-down market: {:?}", r.as_ref().map(|s| logs_have_hold(s))));
        sc.expect("un-halt + crank only holds: the market cannot be revived", r.map(|x| logs_have_hold(&x)).unwrap_or(false) && s.fr.mark(&sc.w) == mark, format!("mark {}", s.fr.mark(&sc.w)));
    });
}
