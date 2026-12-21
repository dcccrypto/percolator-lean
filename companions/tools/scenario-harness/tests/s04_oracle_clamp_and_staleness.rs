//! S04: the oracle rules. A move larger than maxMoveBps per slot is refused (104), a second update in the same slot is
//! refused (126), and once the mark is older than maxStaleness trades are refused (106) until a fresh update lands.
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn s04_oracle_clamp_and_staleness() {
    run("s04-oracle-clamp-staleness", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let m = sc.w.market(MarketParams::default());
        let alice = sc.w.user("alice", 1_000);
        let bob = sc.w.user("bob", 1_000);
        sc.w.deposit(alice, 500).unwrap();
        sc.w.deposit(bob, 500).unwrap();
        // an EMPTY market snaps its mark to any price in one update (OI == 0 fast-snap); the clamp applies once OI exists
        let r = sc.w.try_set_price(m, 120 * POS_SCALE);
        sc.expect_ok("empty market: a +20% snap is accepted", r);
        let r = sc.w.try_set_price(m, 100 * POS_SCALE);
        sc.expect_ok("empty market: snap back", r);
        sc.w.trade(m, alice, bob, TRADE_OPEN, POS_SCALE).unwrap();
        let r = sc.w.try_set_price(m, 110 * POS_SCALE);
        sc.expect_err("with OI: a +10% jump in one slot is refused", r, Some(perr::ORACLE_CLAMP));
        let r = sc.w.try_set_price(m, 100 * POS_SCALE + 40_000); // +4 bps is inside the clamp (5 bps; 2.5 bps when the previous update was the slot before)
        sc.expect_ok("a 4 bps move lands", r);
        // same slot again (do not advance the slot): refused
        let kp_pub = match &sc.w.markets[m.0].oracle { scenario_harness::world::Oracle::Key(k) => k.insecure_clone(), _ => unreachable!() };
        let ix = ix_update_oracle(sc.w.core, sc.w.mkt(m), solana_signer::Signer::pubkey(&kp_pub), 100 * POS_SCALE + 50_000, 0, 0);
        let r = sc.w.send_as(&[ix], &[&kp_pub]);
        sc.expect_err("a second update in the same slot is refused", r, Some(perr::ORACLE_SAME_SLOT));
        sc.w.warp(2_500); // maxStaleness is 2000 slots
        let r = sc.w.trade(m, alice, bob, TRADE_OPEN, POS_SCALE);
        sc.expect_err("trading on a stale mark is refused", r, Some(perr::ORACLE_STALE));
        let r = sc.w.try_set_price(m, 100 * POS_SCALE + 40_000);
        sc.expect_ok("a fresh update (same price) lands", r);
        let r = sc.w.trade(m, alice, bob, TRADE_OPEN, POS_SCALE);
        sc.expect_ok("trading works again", r);
    });
}
