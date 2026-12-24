//! Known limits: where funding still depends on how often a market is cranked (docs/funding-known-limits.md). These tests PIN the size of each
//! limit on the release ELFs. A change of any number here is a change of behaviour: update the document with it.
use scenario_harness::addons::feedrelay::*;
use scenario_harness::addons::pushfeed::{derive_oracle_auth, ix_adapter_crank, ix_adapter_init, Rng};
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const SLOTS: u64 = 1_800;
const SOL: u64 = 58_000_000;

fn write_feed(sc: &mut Scenario, feed: Address, price: u64) {
    let slot = sc.w.slot();
    let mut a = sc.w.svm.get_account(&feed).unwrap();
    a.data[0..4].copy_from_slice(&0x4445_4546u32.to_le_bytes()); // "FEED"
    a.data[8..16].copy_from_slice(&price.to_le_bytes());
    a.data[24..32].copy_from_slice(&slot.to_le_bytes());
    sc.w.svm.set_account(feed, a).unwrap();
}

/// K units the longs pay over `SLOTS` slots on an oracle_adapter market at $58, cap 5 bps per 8 h, trade premium +900 (above the cap). The feed falls 580 price units a slot plus
/// uniform noise of up to `noise` units either way; the crank runs every `every` slots.
fn adapter_paid(sc: &mut Scenario, noise: u64, every: u64, seed: u64) -> i128 {
    let (oa, cfg, feed) = (sc.w.load("core_oracle_adapter"), Keypair::new(), Keypair::new().pubkey());
    sc.w.alloc_at(cfg.pubkey(), &oa, 312);
    sc.w.alloc_at(feed, &Keypair::new().pubkey(), 32);
    write_feed(sc, feed, SOL);
    let (auth, _) = derive_oracle_auth(&oa, &cfg.pubkey());
    let m = sc.w.market_external(MarketParams { init_price: SOL, funding_cfg: 5 << 32, max_oi: 10_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600,
        max_move_bps: 100, max_staleness: 9_000, ..Default::default() }, auth);
    let (payer, core, mkt) = (sc.w.payer.pubkey(), sc.w.core, sc.w.mkt(m));
    let mut init = ix_adapter_init(oa, cfg.pubkey(), payer, core, mkt, feed, 0, 9_000, 500);
    init.data[20..28].copy_from_slice(&1u64.to_le_bytes()); // fundingBpsPerStep 1: the 8 h cap binds
    sc.w.send_as(&[init], &[&cfg]).unwrap();
    let n = format!("{noise}-{every}-{seed}");
    let (a, b) = (sc.w.user(&format!("a{n}"), 100_000), sc.w.user(&format!("b{n}"), 100_000));
    sc.w.deposit(a, 50_000).unwrap();
    sc.w.deposit(b, 50_000).unwrap();
    sc.w.trade(m, a, b, TRADE_OPEN, 10 * POS_SCALE).unwrap();
    let mut acc = sc.w.svm.get_account(&mkt).unwrap();
    acc.data[352..360].copy_from_slice(&((1u64 << 62) + 900).to_le_bytes()); // Market.premiumEwma, as fills would leave it
    sc.w.svm.set_account(mkt, acc).unwrap();
    let (k0, p0) = (sc.w.mkt_u64(m, MKT_K_LONG) as i64 as i128, sc.w.mkt_u64(m, MKT_MARK_PRICE) as i128);
    let (mut r, mut f) = (Rng(seed), SOL);
    for i in 1..=SLOTS {
        f = f + r.range(0, 2 * noise) - noise - 580;
        sc.w.warp(1);
        if i % every == 0 {
            write_feed(sc, feed, f);
            sc.w.send_as(&[ix_adapter_crank(oa, cfg.pubkey(), mkt, feed, core)], &[]).unwrap();
        }
    }
    let moved = (sc.w.mkt_u64(m, MKT_MARK_PRICE) as i128 - p0) * 10_000;
    moved - (sc.w.mkt_u64(m, MKT_K_LONG) as i64 as i128 - k0)
}

/// Was a limit until percolator-lean#412: noise on the feed made charges cancel, more with frequent cranks. Now it changes nothing.
#[test]
fn adapter_noisy_feed_pays_in_full() {
    run("adapter-noisy-feed", file!(), Expect::Pass, &["core_percolator", "core_oracle_adapter"], |sc| {
        let cap = SOL as i128 * 5 * SLOTS as i128 / 72_000;
        for (noise, want) in [(0u64, (7_183_887i128, 7_185_810i128)), (580, (7_184_910, 7_186_813)), (2_900, (7_180_183, 7_182_123)), (11_600, (7_187_318, 7_189_327))] {
            let paid = |sc: &mut Scenario, every| (1..=4).map(|s| adapter_paid(sc, noise, every, s)).sum::<i128>() / 4;
            let got = (paid(sc, 1), paid(sc, 30));
            println!("[noise] {noise}: longs pay {} K ({}% of the cap) cranked every slot, {} K ({}%) every 30 slots", got.0, got.0 * 100 / cap, got.1, got.1 * 100 / cap);
            sc.expect_eq(&format!("noise {noise}: (every slot, every 30 slots)"), got, want);
        }
    });
}

/// Limit 6. A relay market whose source moves faster than the per-update limit: the price takes the whole limit and nothing is left for funding.
#[test]
fn limit_relay_fast_source() {
    run("limit-relay-fast-source", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for (jump, every, want) in [(0u64, 1u64, 720u64), (0, 30, 712), (6, 1, 0), (6, 30, 720)] {
            let mp = MarketParams { init_price: SOL, funding_cfg: 500 | (5 << 32), max_oi: 10_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: 100, ..Default::default() };
            let mut fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams::default(), mp);
            let m = fr.market;
            let (a, b) = (sc.w.user(&format!("a{jump}{every}"), 100_000), sc.w.user(&format!("b{jump}{every}"), 100_000));
            sc.w.deposit(a, 50_000).unwrap();
            sc.w.deposit(b, 50_000).unwrap();
            sc.w.trade(m, a, b, TRADE_OPEN, POS_SCALE).unwrap();
            let c0 = fr.cfg_state(&sc.w).cum_fund_e6;
            for i in 1..=SLOTS / every {
                sc.w.warp(every);
                let f = if i % 2 == 1 { SOL + SOL * jump / 10_000 } else { SOL };
                fr.set_feed_price(&mut sc.w, f, f / 2_500);
                fr.crank(&mut sc.w).unwrap();
            }
            let got = fr.cfg_state(&sc.w).cum_fund_e6 - c0;
            println!("[limit 6] source jumps {jump} bp each crank, cranked every {every}: paid {got} of 725 units");
            sc.expect_eq(&format!("jump {jump} bp, every {every}"), got, want);
        }
    });
}

/// Limit 1. Fills between two accounts of one owner move the trade premium for the price of the fee, and with `decaySlots` 0 it stays there.
/// $58, largest step 100 bps, funding cap 5 bps per 8 h, fee 5 bps, $100,000 a side; the attacker is long and owes the cap. One own hand-off
/// of 10% of the open interest, 1% below the mark, then 8 hours of cranks every 150 slots. With `decaySlots` 9,000 the premium fades instead.
#[test]
fn limit_own_fills_set_the_premium() {
    run("limit-own-fills-premium", file!(), Expect::Pass, &["core_percolator", "core_oracle_adapter"], |sc| {
        for (decay, want) in [(0u64, (-550i64, -550i64, 45_00, -50_00)), (9_000, (-550, 0, 72, -5_72))] {
            let (oa, cfg, feed) = (sc.w.load("core_oracle_adapter"), Keypair::new(), Keypair::new().pubkey());
            sc.w.alloc_at(cfg.pubkey(), &oa, 312);
            sc.w.alloc_at(feed, &Keypair::new().pubkey(), 32);
            write_feed(sc, feed, SOL);
            let (auth, _) = derive_oracle_auth(&oa, &cfg.pubkey());
            let m = sc.w.market_external(MarketParams { init_price: SOL, funding_cfg: 5 << 32 | decay << 48, max_oi: 10_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600,
                max_move_bps: 100, max_staleness: 9_000, trade_fee_bps: 5, reward_recipient: Some(sc.w.payer.pubkey()), ..Default::default() }, auth);
            let (payer, core, mkt) = (sc.w.payer.pubkey(), sc.w.core, sc.w.mkt(m));
            let mut init = ix_adapter_init(oa, cfg.pubkey(), payer, core, mkt, feed, 0, 9_000, 500);
            init.data[20..28].copy_from_slice(&1u64.to_le_bytes());
            sc.w.send_as(&[init], &[&cfg]).unwrap();
            let u = ["x", "y", "h"].map(|n| { let u = sc.w.user(&format!("{n}{decay}"), 100_000); sc.w.deposit(u, 50_000).unwrap(); u });
            let q = 100_000 * POS_SCALE / 58;
            sc.w.trade(m, u[0], u[2], TRADE_OPEN, q).unwrap();
            let mut acc = sc.w.svm.get_account(&mkt).unwrap();
            acc.data[352..360].copy_from_slice(&((1u64 << 62) + 500).to_le_bytes());
            sc.w.svm.set_account(mkt, acc).unwrap();
            let prem = |sc: &Scenario| sc.w.mkt_u64(m, 352) as i64 - (1i64 << 62);
            let worth = |sc: &mut Scenario| u.map(|u| { let _ = sc.w.refresh_leg(m, u, false); /* y has no position before the fill */ (sc.w.equity_in_core(u) + sc.w.pos_pnl(u, m)) as i128 });
            let v0 = worth(sc);
            // Hand-off of a long (mode 2): x sells 10% of the open interest to y, both the attacker's.
            let (x, y) = (&sc.w.users[u[0].0], &sc.w.users[u[1].0]);
            let ix = ix_trade(core, sc.w.dex, mkt, x.pfl, x.kp.pubkey(), y.pfl, y.kp.pubkey(), 2, q / 10 + 1, SOL - SOL / 100 - 1);
            sc.w.send_users(&[ix], &[u[0], u[1]]).unwrap();
            let after = prem(sc);
            for _ in 0..72_000 / 150 {
                sc.w.warp(150);
                write_feed(sc, feed, SOL);
                sc.w.send_as(&[ix_adapter_crank(oa, cfg.pubkey(), mkt, feed, core)], &[]).unwrap();
            }
            let v = worth(sc);
            let cents = |v: i128| (v as f64 / 1e4).round() as i64;
            let (attacker, honest) = (v[0] + v[1] - v0[0] - v0[1], v[2] - v0[2]);
            println!("[limit 1] decaySlots {decay}: one own fill: premium 500 -> {after}, 8 h later {}; attacker {:+.2}, honest short {:+.2}", prem(sc), attacker as f64 / 1e6, honest as f64 / 1e6);
            sc.expect_eq(&format!("decay {decay}: (premium after the fill, 8 h later, attacker in cents, honest in cents)"), (after, prem(sc), cents(attacker), cents(honest)), (want.0, want.1, want.2, want.3));
        }
    });
}

/// Limit 6, cheap tokens: K units the long side pays on a FeedRelay market with a base rate at the cap (5 bps per 8 h), cranked every `every` slots.
fn relay_base_rate_paid(sc: &mut Scenario, price: u64, jump_bp: u64, slots: u64, every: u64) -> i128 {
    let mp = MarketParams { init_price: price, funding_cfg: 500 | (5 << 32), max_oi: 10_000_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: 100, max_staleness: 1_500, ..Default::default() };
    let mut fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams { min_fund_dt: 30, ..Default::default() }, mp);
    let (a, b) = (sc.w.user("lo", 10_000), sc.w.user("sh", 10_000));
    sc.w.deposit(a, 5_000).unwrap();
    sc.w.deposit(b, 5_000).unwrap();
    sc.w.trade(fr.market, a, b, TRADE_OPEN, 1_000 * POS_SCALE).unwrap();
    let k0 = sc.w.mkt_u64(fr.market, MKT_K_LONG) as i64 as i128;
    let (mut t, mut i) = (0, 0u64);
    while t < slots {
        let step = every.min(slots - t);
        sc.w.warp(step);
        t += step;
        i += 1;
        let p = price + if i % 2 == 1 { price * jump_bp / 10_000 } else { 0 };
        fr.set_feed_price(&mut sc.w, p, p / 2_500);
        fr.crank(&mut sc.w).unwrap();
    }
    let moved = sc.w.mkt_u64(fr.market, MKT_MARK_PRICE) as i128 - price as i128;
    k0 - sc.w.mkt_u64(fr.market, MKT_K_LONG) as i64 as i128 + moved * 10_000
}

#[test]
fn feedrelay_cheap_token_pays_nothing_when_cranked_often() {
    run("feedrelay-cheap-token-funding", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        for (price, jump, slots, every, want) in [(100_000, 0, 7_200, 1_450, 40_000), (100_000, 0, 7_200, 30, 0), (1_000_000, 6, 18_000, 200, 900_000), (1_000_000, 6, 18_000, 100, 0)] {
            let got = relay_base_rate_paid(sc, price, jump, slots, every);
            println!("[limit 6] price {price}, jumps {jump} bp, cranked every {every}: paid {got} K units in {slots} slots");
            sc.expect("limit 6 as documented", got == want, format!("price {price} every {every}: {got}, documented {want}"));
        }
    });
}
