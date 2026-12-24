//! Core Op 4 with a price move and funding in one update: the funding field is in K units (1/10,000 of a price unit) and the two are netted
//! into one payment. Every combination of price up / down / flat, longs or shorts paying, funding smaller or larger than the move.
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use solana_signer::Signer;

#[test]
fn core_nets_price_and_funding_in_k_units() {
    run("core-funding-k-units", file!(), Expect::Pass, &["core_percolator"], |sc| {
        // 5 bps per 8 h: 100 slots at $100 allow 100e6 * 500 * 100 / 7_200_000 = 694_444 K (69.4 price units)
        const CAP: i128 = 694_444;
        let m = sc.w.market(MarketParams { funding_cfg: 5 << 32, ..Default::default() });
        let (alice, bob) = (sc.w.user("alice", 1_000), sc.w.user("bob", 1_000));
        sc.w.deposit(alice, 500).unwrap();
        sc.w.deposit(bob, 500).unwrap();
        let r = sc.w.trade(m, alice, bob, TRADE_OPEN, 10 * POS_SCALE);
        sc.expect_ok("alice long 10, bob short 10", r);
        let kp = match &sc.w.markets[m.0].oracle { scenario_harness::world::Oracle::Key(k) => k.insecure_clone(), _ => unreachable!() };
        let k = |sc: &scenario_harness::scenario::Scenario| (sc.w.mkt_u64(m, MKT_K_LONG) as i64 as i128, sc.w.mkt_u64(m, MKT_K_SHORT) as i64 as i128);
        let start = 100 * POS_SCALE;
        for (name, dp, sign, fund) in [
            ("up 10, longs pay less than the move", 10i128, 0u8, 34_567i128),
            ("up 10, longs pay more than the move", 10, 0, CAP),
            ("up 10, shorts pay", 10, 1, CAP),
            ("down 10, longs pay", -10, 0, CAP),
            ("down 10, shorts pay less than the move", -10, 1, 34_567),
            ("down 10, shorts pay more than the move", -10, 1, CAP),
            ("flat, longs pay", 0, 0, CAP),
            ("flat, shorts pay", 0, 1, CAP),
            ("flat, one K unit", 0, 1, 1),
        ] {
            // back to $100 first, so every case has the same cap
            sc.w.warp(10);
            let r = sc.w.try_set_price(m, start);
            sc.expect_ok("back to $100", r);
            sc.w.warp(100);
            let (core, mkt) = (sc.w.core, sc.w.mkt(m));
            if fund == CAP {
                let r = sc.w.send_as(&[ix_update_oracle(core, mkt, kp.pubkey(), (start as i128 + dp) as u64, sign, fund as u64 + 1)], &[&kp]);
                sc.expect_err("one K unit over the cap is refused", r, Some(perr::ORACLE_CLAMP));
            }
            let k0 = k(sc);
            let r = sc.w.send_as(&[ix_update_oracle(core, mkt, kp.pubkey(), (start as i128 + dp) as u64, sign, fund as u64)], &[&kp]);
            sc.expect_ok(name, r);
            let k1 = k(sc);
            let long = dp * 10_000 + if sign == 1 { fund } else { -fund };
            sc.expect_eq(&format!("{name}: longs"), k1.0 - k0.0, long);
            sc.expect_eq(&format!("{name}: shorts"), k1.1 - k0.1, -long);
        }
    });
}
