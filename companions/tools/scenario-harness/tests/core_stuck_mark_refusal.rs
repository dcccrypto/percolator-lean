//! ours-405: what a crank does when the mark has somewhere to go but no room to move, on oracle_adapter and FeedRelay markets, and what that does to the market.
//! 5 bps a step throughout, so the full step is 0 below 2,000 price units and the half step (one slot after an update) is 0 below 4,000.
//! deploy/backports/ours-405/README.md quotes these rows; change both together.
use scenario_harness::addons::feedrelay::*;
use scenario_harness::addons::pushfeed::{derive_oracle_auth, ix_adapter_crank, ix_adapter_init};
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::{MarketId, UserId};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "core_oracle_adapter", "feed_relay"];

enum Src {
    Adapter { oa: Address, cfg: Address, feed: Address },
    Relay(Box<FeedRelayStack>),
}
struct Mk {
    m: MarketId,
    src: Src,
}

fn write_feed(sc: &mut Scenario, feed: Address, price: u64) {
    let slot = sc.w.slot();
    let mut a = sc.w.svm.get_account(&feed).unwrap();
    a.data[0..4].copy_from_slice(&0x4445_4546u32.to_le_bytes()); // "FEED"
    a.data[8..16].copy_from_slice(&price.to_le_bytes());
    a.data[24..32].copy_from_slice(&slot.to_le_bytes());
    sc.w.svm.set_account(feed, a).unwrap();
}

/// An empty market at `mark`, updated in this slot. `alpha` = smoothing weight of the adapter in bps (0 = off).
fn market(sc: &mut Scenario, relay: bool, mark: u64, stale: u64, alpha: u64) -> Mk {
    let mp = MarketParams { init_price: mark, funding_cfg: 5 << 32, max_oi: 10_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: 5, max_staleness: stale, ..Default::default() };
    if relay {
        let fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams { min_fund_dt: 1, ..Default::default() }, mp);
        return Mk { m: fr.market, src: Src::Relay(Box::new(fr)) };
    }
    let (oa, cfg, feed) = (sc.w.load("core_oracle_adapter"), Keypair::new(), Keypair::new().pubkey());
    sc.w.alloc_at(cfg.pubkey(), &oa, 312);
    sc.w.alloc_at(feed, &Keypair::new().pubkey(), 32);
    write_feed(sc, feed, mark);
    let (auth, _) = derive_oracle_auth(&oa, &cfg.pubkey());
    let m = sc.w.market_external(mp, auth);
    let mut init = ix_adapter_init(oa, cfg.pubkey(), sc.w.payer.pubkey(), sc.w.core, sc.w.mkt(m), feed, 0, 9_000, 500);
    if alpha > 0 {
        init.data.resize(117, 0); // no quote feed, no pinned ids; alpha, deviation limit (off), seed
        init.data[93..101].copy_from_slice(&alpha.to_le_bytes());
        init.data[109..117].copy_from_slice(&mark.to_le_bytes());
    }
    sc.w.send_as(&[init], &[&cfg]).unwrap();
    Mk { m, src: Src::Adapter { oa, cfg: cfg.pubkey(), feed } }
}

/// Feed at `price`, one crank: refused (always 104), held (lands without an update), confirmed (update, same mark) or moved by n units.
fn crank(sc: &mut Scenario, k: &mut Mk, price: u64) -> String {
    let (mark, last) = (sc.w.mkt_u64(k.m, MKT_MARK_PRICE), sc.w.mkt_u64(k.m, MKT_LAST_ORACLE_SLOT));
    let r = match &mut k.src {
        Src::Adapter { oa, cfg, feed } => {
            let (ix, f) = (ix_adapter_crank(*oa, *cfg, sc.w.mkt(k.m), *feed, sc.w.core), *feed);
            write_feed(sc, f, price);
            sc.w.send_as(&[ix], &[])
        }
        Src::Relay(fr) => {
            fr.set_feed_price(&mut sc.w, price, 0);
            fr.crank(&mut sc.w)
        }
    };
    let renewed = sc.w.mkt_u64(k.m, MKT_LAST_ORACLE_SLOT) == sc.w.slot() && sc.w.slot() > last;
    match r {
        Err(e) => {
            assert!(!renewed && e.to_string().contains("104"), "{e}");
            "refused".into()
        }
        Ok(_) if !renewed => "held".into(),
        Ok(_) => match sc.w.mkt_u64(k.m, MKT_MARK_PRICE).abs_diff(mark) {
            0 => "confirmed".into(),
            n => format!("moved {n}"),
        },
    }
}

/// A position of one unit of size between two accounts of one outsider.
fn dust(sc: &mut Scenario, m: MarketId, tag: &str) -> UserId {
    let (a, b) = (sc.w.user(&format!("a{tag}"), 1_000), sc.w.user(&format!("b{tag}"), 1_000));
    sc.w.deposit(a, 500).unwrap();
    sc.w.deposit(b, 500).unwrap();
    sc.w.trade(m, a, b, TRADE_OPEN, POS_SCALE).unwrap();
    a
}

#[test]
fn stuck_mark_1_one_crank() {
    run("stuck-mark-one-crank", file!(), Expect::Pass, NEEDS, |sc| {
        // columns: mark 1,000 / 1,998 / 1,999 / 2,000 / 3,999 / 4,000. 1,999 is the first price without a full step.
        let (r, h, c, m1, m2) = ("refused", "held", "confirmed", "moved 1", "moved 2");
        for (relay, stale, gap, want) in [
            (false, 1u64, 1u64, [c, c, c, c, c, m1]), // maxStaleness 1: the next slot would be too late, so nothing is refused
            (false, 2, 1, [c, c, r, r, r, m1]),
            (false, 3, 1, [c, c, r, r, r, m1]),
            (false, 300, 1, [c, c, r, r, r, m1]),
            (false, 2, 2, [c, c, r, m1, m1, m2]),
            (false, 300, 2, [c, c, r, m1, m1, m2]),
            (true, 2, 1, [h, h, h, h, h, m1]),
            (true, 300, 1, [h, h, h, h, h, m1]),
            (true, 2, 2, [c, c, r, m1, m1, m2]),
            (true, 300, 2, [c, c, r, m1, m1, m2]),
        ] {
            for (mark, want) in [1_000u64, 1_998, 1_999, 2_000, 3_999, 4_000].into_iter().zip(want) {
                let mut k = market(sc, relay, mark, stale, 0);
                dust(sc, k.m, &format!("{relay}{stale}{gap}{mark}"));
                sc.w.warp(gap);
                let got = crank(sc, &mut k, 2 * mark);
                sc.expect_eq(&format!("relay {relay}, maxStaleness {stale}, {gap} slot(s) after the update, mark {mark}"), got, want.to_string());
                // an empty market takes the feed price at once, at every mark
                if gap == 1 {
                    let mut e = market(sc, relay, mark, stale, 0);
                    sc.w.warp(1);
                    let got = crank(sc, &mut e, 2 * mark);
                    sc.expect_eq(&format!("empty: relay {relay}, maxStaleness {stale}, mark {mark}"), got, format!("moved {mark}"));
                }
            }
        }
    });
}

/// An outsider opens a tiny position against himself in an EMPTY market and the feed then rises; the keeper cranks in every slot. The market ends only where the
/// position was opened at the first frozen price. A feed that FALLS through the floor afterwards is `stuck_mark_5`.
#[test]
fn stuck_mark_2_dust_in_an_empty_market() {
    run("stuck-mark-dust", file!(), Expect::Pass, NEEDS, |sc| {
        for relay in [false, true] {
            for (mark, ends) in [(1_000u64, false), (1_998, false), (1_999, true), (2_000, false), (3_999, false)] {
                let mut k = market(sc, relay, mark, 20, 0);
                let u = dust(sc, k.m, &format!("d{relay}{mark}"));
                let mut ended = None;
                for i in 1..=60u64 {
                    sc.w.warp(1);
                    if sc.w.start_wind_down(k.m, u).is_ok() { ended = Some(i); break }
                    crank(sc, &mut k, 2 * mark);
                }
                sc.expect_eq(&format!("relay {relay}, empty at {mark}, dust: slot in which the wind-down starts"), ended, ends.then_some(21));
            }
        }
    });
}

/// maxStaleness 10. The keeper cranks every `every` slots, an outsider cranks ONCE, one slot before the keeper's first crank. `off`: how far the source
/// stays above the current mark, in units (0 = at 4 times the first mark). Near the mark the relay's hold gate also stops the crank one slot after an update at prices with room to move.
#[test]
fn stuck_mark_3_keeper_gap() {
    run("stuck-mark-keeper-gap", file!(), Expect::Pass, NEEDS, |sc| {
        for (relay, mark, every, off, ends) in [
            (false, 1_000u64, 10u64, 0u64, false), (false, 1_998, 10, 0, false), (false, 3_000, 10, 0, true), (false, 3_000, 9, 0, false), (false, 4_000, 10, 0, false),
            (true, 1_000, 10, 0, true), (true, 1_998, 10, 0, true), (true, 3_000, 10, 0, true), (true, 1_000, 9, 0, false), (true, 1_998, 9, 0, false), (true, 3_000, 9, 0, false), (true, 4_000, 10, 0, false),
            (true, 4_000, 10, 1, true), (true, 4_000, 10, 2, true), (true, 4_000, 9, 1, false), (true, 100_000_000, 10, 30_000, true), (true, 100_000_000, 9, 30_000, false),
        ] {
            let mut k = market(sc, relay, mark, 10, 0);
            let u = dust(sc, k.m, &format!("k{relay}{mark}{every}{off}"));
            let mut ended = false;
            for i in 1..=60u64 {
                sc.w.warp(1);
                ended = sc.w.start_wind_down(k.m, u).is_ok();
                if ended { break }
                if i % every == 0 || i == every - 1 { let now = sc.w.mkt_u64(k.m, MKT_MARK_PRICE); crank(sc, &mut k, if off == 0 { 4 * mark } else { now + off }); }
            }
            sc.expect_eq(&format!("relay {relay}, mark {mark}, keeper every {every} slots, source +{off}: an outsider can end the market"), ended, ends);
        }
    });
}

/// At the first frozen price with smoothing on, a feed that returns to the mark after a CRASH does not help: the refused crank also undoes the stored average.
/// After a slow fall the stored average is at the mark and the cranks land again.
#[test]
fn stuck_mark_4_smoothing() {
    run("stuck-mark-smoothing", file!(), Expect::Pass, NEEDS, |sc| {
        for (alpha, low, want) in [(0u64, 1_000u64, 20u64), (10_000, 1_000, 20), (5_000, 1_000, 0), (100, 1_000, 0), (100, 1_998, 20), (1_000, 1_998, 20), (5_000, 1_998, 20), (9_000, 1_998, 20)] {
            let mut k = market(sc, false, 2_001, 200, alpha);
            dust(sc, k.m, &format!("s{alpha}-{low}"));
            for _ in 0..200 {
                if sc.w.mkt_u64(k.m, MKT_MARK_PRICE) == 1_999 { break }
                sc.w.warp(2);
                crank(sc, &mut k, low);
            }
            sc.expect_eq(&format!("alpha {alpha}, feed {low}: the mark fell to the first frozen price"), sc.w.mkt_u64(k.m, MKT_MARK_PRICE), 1_999);
            let mut landed = 0;
            for _ in 0..20 {
                sc.w.warp(2);
                landed += (crank(sc, &mut k, 1_999) == "confirmed") as u64;
            }
            sc.expect_eq(&format!("alpha {alpha}, feed {low}: cranks that land in 40 slots with the feed back at 1,999"), landed, want);
        }
    });
}

/// maxStaleness 300, a crank in every slot, the feed drops to 999. A tiny position opened while the market was empty at a WORKING price makes the mark walk down and stop
/// at the first frozen price: the outsider starts the wind-down there. Without the position the empty market follows the feed and lives.
#[test]
fn stuck_mark_5_dust_before_the_fall() {
    run("stuck-mark-dust-before-fall", file!(), Expect::Pass, NEEDS, |sc| {
        for (relay, mark, with_dust, ends) in [
            (false, 2_100u64, true, Some(503u64)), (false, 4_000, true, Some(4_302)), (false, 4_000, false, None),
            (true, 2_100, true, Some(503)), (true, 4_000, true, Some(4_302)), (true, 4_000, false, None),
        ] {
            let mut k = market(sc, relay, mark, 300, 0);
            let u = if with_dust { dust(sc, k.m, &format!("f{relay}{mark}")) } else { sc.w.user(&format!("f{relay}{mark}-none"), 1) };
            let mut ended = None;
            for i in 1..=4_400u64 {
                sc.w.warp(1);
                if sc.w.start_wind_down(k.m, u).is_ok() { ended = Some(i); break }
                crank(sc, &mut k, 999);
            }
            sc.expect_eq(&format!("relay {relay}, empty at {mark}, dust {with_dust}, feed 999: slot in which the wind-down starts"), ended, ends);
            sc.expect_eq("the mark", sc.w.mkt_u64(k.m, MKT_MARK_PRICE), if with_dust { 1_999 } else { 999 });
        }
    });
}

/// A quiet market: open positions, mark and source both at the first frozen price. The mark has nowhere to go, so the crank confirms it and nobody can end the market.
#[test]
fn stuck_mark_6_quiet_at_the_first_frozen_price() {
    run("stuck-mark-quiet", file!(), Expect::Pass, NEEDS, |sc| {
        for relay in [false, true] {
            let mut k = market(sc, relay, 1_999, 60, 0);
            let u = dust(sc, k.m, &format!("q{relay}"));
            let (mut confirmed, mut ended) = (0, false);
            for _ in 0..300 {
                sc.w.warp(1);
                ended |= sc.w.start_wind_down(k.m, u).is_ok();
                let got = crank(sc, &mut k, 1_999);
                sc.expect(&format!("relay {relay}: never refused"), got != "refused", got.clone());
                confirmed += (got == "confirmed") as u64;
            }
            sc.expect(&format!("relay {relay}: confirmed, never stale"), confirmed >= 5 && !ended, format!("{confirmed} confirmed in 300 slots, ended {ended}"));
        }
    });
}
