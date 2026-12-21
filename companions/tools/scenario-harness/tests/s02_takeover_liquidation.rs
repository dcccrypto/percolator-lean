//! S02: a solvent leg below maintenance margin can only be liquidated by takeover (mode 1), never by the pure
//! bankruptcy path (mode 0 reverts with invalidParams 103). The takeover moves the leg bit-for-bit to the liquidator: no ADL,
//! no loss to anybody.
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn s02_takeover_liquidation() {
    run("s02-takeover-liquidation", file!(), Expect::Pass, &["core_percolator"], |sc| {
        let m = sc.w.market(MarketParams::default());
        let alice = sc.w.user("alice", 1_000);
        let bob = sc.w.user("bob", 10_000);
        let liq = sc.w.user("liquidator", 10_000);
        sc.w.deposit(alice, 230).unwrap();
        sc.w.deposit(bob, 5_000).unwrap();
        sc.w.deposit(liq, 2_000).unwrap();
        sc.w.trade(m, alice, bob, TRADE_OPEN, 40 * POS_SCALE).unwrap();
        sc.w.set_price(m, 96 * POS_SCALE); // loss $160 of her $230: equity $70 < MM 2.5% x $3,840 = $96, still solvent
        let r = sc.w.liquidate(m, alice, liq, 0, 0);
        sc.expect_err("mode 0 on a solvent leg is refused (invalidParams)", r, Some(perr::INVALID_PARAMS));
        let r = sc.w.liquidate_takeover(m, alice, liq, 0);
        sc.expect_ok("mode 1 takeover lands", r);
        sc.expect("alice is flat", sc.w.leg(alice, m).is_none(), format!("{:?}", sc.w.leg(alice, m)));
        let l = sc.w.leg(liq, m);
        sc.expect("liquidator holds alice's long 40", matches!(l, Some(x) if x.side == SIDE_LONG && x.raw_basis == 40 * POS_SCALE), format!("{l:?}"));
        sc.expect_eq("no ADL on either side", (sc.w.mkt_u64(m, MKT_ADL_LONG), sc.w.mkt_u64(m, MKT_ADL_SHORT)), (ADL_ONE, ADL_ONE));
        sc.expect_eq("market stays Active", sc.w.read_u8(&sc.w.mkt(m), MKT_STATUS), STATUS_ACTIVE);
        sc.w.trace_state("after takeover", m, &[alice, bob, liq]);
    });
}
