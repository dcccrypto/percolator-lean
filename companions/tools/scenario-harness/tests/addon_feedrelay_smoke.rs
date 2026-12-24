//! FeedRelay driver smoke: a Core market priced by the relay (mode 1). Relay PDA is the oracle authority; cranks move the
//! mark through Core's per-slot clamp; the guardian's halt stops the crank and un-halt resumes it.
use scenario_harness::addons::feedrelay::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn addon_feedrelay_smoke() {
    run("addon-feedrelay-smoke", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let mut fr = FeedRelayStack::deploy(&mut sc.w, InitRelayParams::default());
        let m = fr.market;
        let max_move = sc.w.mkt_u64(m, MKT_MAX_MOVE_BPS);
        let cfg = fr.cfg_state(&sc.w);
        sc.expect("cfg is mode 1, version 3, not halted, pinned to market + guardian", cfg.mode == 1 && cfg.version == RELAY_VERSION && cfg.halt == 0
            && cfg.market == sc.w.mkt(m) && cfg.guardian == solana_signer::Signer::pubkey(&fr.guardian), format!("{cfg:?}"));
        const MKT_ORACLE_AUTH: usize = 48; // Layout.lean MktOff.oracleAuth
        let auth = sc.w.svm.get_account(&sc.w.mkt(m)).unwrap().data[MKT_ORACLE_AUTH..MKT_ORACLE_AUTH + 32].to_vec();
        sc.expect("market oracle authority is the relay PDA", auth == fr.pda.as_ref(), format!("pda {}", fr.pda));
        let p0 = fr.mark(&sc.w);
        sc.expect_eq("initial mark is the market init price", p0, 100 * POS_SCALE);

        // two users with a position so conservation covers something real
        let alice = sc.w.user("alice", 1_000);
        let bob = sc.w.user("bob", 1_000);
        sc.w.deposit(alice, 500).unwrap();
        sc.w.deposit(bob, 500).unwrap();
        let r = sc.w.trade(m, alice, bob, TRADE_OPEN, 10 * POS_SCALE);
        sc.expect_ok("open 10 @ mark", r);

        // push (set_feed_price) + crank, 10 slots later: the mark moves toward the source but within the clamp
        sc.w.warp(10);
        fr.set_feed_price(&mut sc.w, 110 * POS_SCALE, 110 * POS_SCALE / 2_500);
        let (c0, s0) = (fr.cfg_state(&sc.w), fr.last_oracle_slot(&sc.w));
        let r = fr.crank(&mut sc.w);
        sc.note(format!("crank 1: {:?}", r.as_ref().map(|s| s.logs.clone()).map_err(|e| (e.code, e.text.clone()))));
        sc.expect_ok("crank toward 110", r);
        let (c1, p1) = (fr.cfg_state(&sc.w), fr.mark(&sc.w));
        sc.expect("crank landed (crankCount grew)", crank_landed(&c0, &c1), format!("{} -> {}", c0.crank_count, c1.crank_count));
        sc.expect("mark rose", p1 > p0, format!("{p0} -> {p1}"));
        let cap1 = (p0 as u128 * max_move as u128 / 10_000) as u64;
        sc.expect_eq("mark moved by exactly Core's per-update clamp (maxMoveBps of the old mark; target was +10%)", p1, p0 + cap1);
        sc.expect("Core lastOracleSlot advanced", fr.last_oracle_slot(&sc.w) > s0, format!("{s0} -> {}", fr.last_oracle_slot(&sc.w)));

        // same-slot second crank: Core refuses a second update in one slot
        let r = fr.crank(&mut sc.w);
        let held = r.as_ref().map(logs_have_hold).unwrap_or(false);
        sc.note(format!("crank same slot: {:?}", r.as_ref().map(|s| s.logs.clone()).map_err(|e| (e.code, e.text.clone()))));
        sc.expect("same-slot crank does not move the mark", fr.mark(&sc.w) == p1 && fr.cfg_state(&sc.w).crank_count == c1.crank_count, format!("{}", fr.mark(&sc.w)));
        sc.expect("same-slot crank is a hold (tx lands, EVT_HOLD logged, no Core call)", held, format!("{:?}", r.as_ref().map(|s| s.logs.len())));

        // halt: crank is refused (record the code) and the mark does not move
        sc.w.warp(10);
        fr.set_feed_price(&mut sc.w, 110 * POS_SCALE, 110 * POS_SCALE / 2_500);
        let stranger = solana_keypair::Keypair::new();
        let r = fr.halt_as(&mut sc.w, &stranger, true);
        sc.expect_err("non-guardian halt is refused (notGuardian 962)", r, Some(rerr::NOT_GUARDIAN));
        let r = fr.halt(&mut sc.w, true);
        sc.expect_ok("guardian halts", r);
        sc.expect("cfg.halt == 1", fr.is_halted(&sc.w), String::new());
        let (c2, p2) = (fr.cfg_state(&sc.w), fr.mark(&sc.w));
        let r = fr.crank(&mut sc.w);
        sc.note(format!("crank while halted: {:?}", r.as_ref().map(|s| s.logs.clone()).map_err(|e| (e.code, e.text.clone()))));
        sc.expect_err("crank while halted is refused (halted 961)", r, Some(rerr::HALTED));
        let c3 = fr.cfg_state(&sc.w);
        sc.expect("mark and crankCount unchanged while halted", fr.mark(&sc.w) == p2 && c3.crank_count == c2.crank_count, format!("mark {p2}"));

        // un-halt: crank resumes
        let r = fr.halt(&mut sc.w, false);
        sc.expect_ok("guardian un-halts", r);
        let r = fr.crank(&mut sc.w);
        sc.expect_ok("crank after un-halt", r);
        let (c4, p4) = (fr.cfg_state(&sc.w), fr.mark(&sc.w));
        sc.expect("crank landed and mark rose again", crank_landed(&c3, &c4) && p4 > p2, format!("{p2} -> {p4}"));
        let cap2 = (p2 as u128 * max_move as u128 / 10_000) as u64;
        sc.expect_eq("move is again exactly one clamp step", p4, p2 + cap2);
    });
}

/// The relay keeps funding in price units (`cumFundE6`) and Core takes K units (1/10,000 of a price unit). A flat market with a 1%/8h base
/// rate: every relay price unit of funding must move Core's kLong down and kShort up by exactly K_SCALE.
#[test]
fn feedrelay_funding_reaches_core_in_k_units() {
    run("feedrelay-funding-k-units", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        const K_SCALE: i128 = 10_000;
        // base 10,000 (1% per 8h, 1e6 scale), no deadband, cap 1,000 x 100 (10% per 8h), premium window 0
        let mp = MarketParams { funding_cfg: 10_000 | (1_000 << 32), ..Default::default() };
        let mut fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams::default(), mp);
        let m = fr.market;
        let alice = sc.w.user("alice", 1_000);
        let bob = sc.w.user("bob", 1_000);
        sc.w.deposit(alice, 500).unwrap();
        sc.w.deposit(bob, 500).unwrap();
        let r = sc.w.trade(m, alice, bob, TRADE_OPEN, 10 * POS_SCALE);
        sc.expect_ok("alice long 10, bob short 10 @ mark", r);
        let k = |sc: &scenario_harness::scenario::Scenario| (sc.w.mkt_u64(m, MKT_K_LONG) as i64 as i128, sc.w.mkt_u64(m, MKT_K_SHORT) as i64 as i128);
        let (k0, p0, f0) = (k(sc), fr.mark(&sc.w), fr.cfg_state(&sc.w).cum_fund_e6);
        for _ in 0..5 {
            sc.w.warp(100);
            fr.set_feed_price(&mut sc.w, p0, p0 / 2_500);
            let r = fr.crank(&mut sc.w);
            sc.expect_ok("flat crank", r);
        }
        let (k1, p1) = (k(sc), fr.mark(&sc.w));
        let paid = (fr.cfg_state(&sc.w).cum_fund_e6 - f0) as i128;
        sc.expect_eq("price unchanged", p1, p0);
        // 5 cranks x 100 slots x $100 x 1% / 72,000 slots = 6,944 price units
        sc.expect("relay accounted the 500-slot funding", (6_940..=6_945).contains(&paid), format!("{paid} price units"));
        sc.expect_eq("alice's side paid it: kLong moved by -funding x K_SCALE", k1.0 - k0.0, -paid * K_SCALE);
        sc.expect_eq("bob's side received it: kShort moved by +funding x K_SCALE", k1.1 - k0.1, paid * K_SCALE);
    });
}
