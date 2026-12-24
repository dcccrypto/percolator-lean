//! Known limits: own fills, and where funding still depends on how often a market is cranked (docs/funding-known-limits.md). These tests PIN the size of each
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

const DOC: &str = include_str!("../../../docs/funding-known-limits.md");

/// The document states what was just measured: `text` is built from the measured numbers and must be in it word for word.
fn doc_says(sc: &mut Scenario, text: &str) {
    println!("[says] {text}");
    let flat = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    sc.expect(&format!("docs/funding-known-limits.md says: {text}"), flat(DOC).contains(&flat(text)), "looked up word for word");
}

/// The table of the document whose first line is `lines[0]` has exactly these lines (printed as `[tag] line`), written from what was just measured.
fn table_is(sc: &mut Scenario, tag: &str, lines: &[String]) {
    for l in lines { println!("[{tag}] {l}"); }
    let doc: Vec<&str> = DOC.lines().map(str::trim).collect();
    let at = doc.iter().position(|l| *l == lines[0]).unwrap_or(0);
    let from = doc[..at].iter().rposition(|l| !l.starts_with('|')).map_or(0, |i| i + 1);
    let table: Vec<&str> = doc[from..].iter().take_while(|l| l.starts_with('|')).skip(2).copied().collect();
    let missing = lines.iter().filter(|l| !table.contains(&l.as_str())).count();
    sc.expect(&format!("docs/funding-known-limits.md: table of {tag}"), table == lines, format!("{missing} of {} lines missing, {} in the document", lines.len(), table.len()));
}

fn dollars(v: f64) -> String { if (v - v.round()).abs() < 0.005 { format!("${}", v.round()) } else { format!("${v:.2}") } }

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

/// Limit 6. A fast source on a relay market: whole price units only, no waiting when the source is far from the mark, and nothing at all in an update whose price takes the whole step.
/// Writes the table of limit 6: the source goes up and down by `bp10` tenths of a bp, or one way by that much at every crank.
#[test]
fn limit_relay_fast_source() {
    run("limit-relay-fast-source", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let mut lines = vec![];
        for (max_move, bp10, one_way, every, want) in [(100u64, 0u64, false, 1u64, 720u64), (100, 0, false, 30, 712), (100, 60, false, 1, 0), (100, 60, false, 30, 720), (100, 1_500, false, 1, 0), (100, 1_500, false, 30, 360),
            (5, 60, false, 1, 651), (5, 60, false, 30, 720), (5, 100, false, 30, 360), (5, 300, false, 30, 60), (5, 50, true, 30, 720), (5, 60, true, 30, 24)] {
            let mp = MarketParams { init_price: SOL, funding_cfg: 500 | (5 << 32), max_oi: 10_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: max_move, ..Default::default() };
            let mut fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams::default(), mp);
            let m = fr.market;
            let n = format!("{max_move}-{bp10}-{one_way}-{every}");
            let (a, b) = (sc.w.user(&format!("a{n}"), 100_000), sc.w.user(&format!("b{n}"), 100_000));
            sc.w.deposit(a, 50_000).unwrap();
            sc.w.deposit(b, 50_000).unwrap();
            sc.w.trade(m, a, b, TRADE_OPEN, POS_SCALE).unwrap();
            let c0 = fr.cfg_state(&sc.w).cum_fund_e6;
            let (mut f, mut due) = (SOL, 0u128);
            for i in 1..=SLOTS / every {
                due += sc.w.mkt_u64(m, MKT_MARK_PRICE) as u128 * 500 * every as u128;
                sc.w.warp(every);
                f = if one_way { f + f * bp10 / 100_000 } else if i % 2 == 1 { SOL + SOL * bp10 / 100_000 } else { SOL };
                fr.set_feed_price(&mut sc.w, f, f / 2_500);
                fr.crank(&mut sc.w).unwrap();
            }
            let got = fr.cfg_state(&sc.w).cum_fund_e6 - c0;
            sc.expect_eq(&format!("largest step {max_move} bps, source {} bp, one way {one_way}, every {every}", bp10 as f64 / 10.0), got, want);
            let source = if bp10 == 0 { "still".to_string() } else { format!("{} bp {}", bp10 as f64 / 10.0, if one_way { "up" } else { "up and down" }) };
            let line = format!("| {max_move} | {source} | {every} | {got} | {} |", due / 72_000_000_000);
            lines.push(line);
        }
        table_is(sc, "limit 6 table", &lines);
    });
}

/// Limit 7 on a relay market with a steady source, cranked every slot: it waits for a whole price unit, but not longer than part of `maxStaleness`.
#[test]
fn limit_relay_low_prices() {
    run("limit-relay-low-prices", file!(), Expect::Pass, &["core_percolator", "feed_relay"], |sc| {
        let mut at = vec![];
        for (stale, first) in [(300u64, 960_000u64), (600, 480_000), (1_500, 120_000)] {
            let paid = [first - 1, first].map(|price| {
                let mp = MarketParams { init_price: price, funding_cfg: 500 | (5 << 32), max_oi: 10_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600, max_move_bps: 100, max_staleness: stale, ..Default::default() };
                let mut fr = FeedRelayStack::deploy_with(&mut sc.w, InitRelayParams::default(), mp);
                let (a, b) = (sc.w.user(&format!("a{price}"), 100_000), sc.w.user(&format!("b{price}"), 100_000));
                sc.w.deposit(a, 50_000).unwrap();
                sc.w.deposit(b, 50_000).unwrap();
                sc.w.trade(fr.market, a, b, TRADE_OPEN, POS_SCALE).unwrap();
                let c0 = fr.cfg_state(&sc.w).cum_fund_e6;
                for _ in 0..4 * stale {
                    sc.w.warp(1);
                    fr.set_feed_price(&mut sc.w, price, price / 2_500);
                    fr.crank(&mut sc.w).unwrap();
                }
                fr.cfg_state(&sc.w).cum_fund_e6 - c0
            });
            sc.expect(&format!("maxStaleness {stale}: nothing at {} and something at {first}", first - 1), paid[0] == 0 && paid[1] > 0, format!("{paid:?}"));
            at.push(format!("${:.2}", first as f64 / 1e6));
        }
        doc_says(sc, &format!("with a still source and a crank every slot nothing below {} at `maxStaleness` 300, {} at 600 and {} at 1,500.", at[0], at[1], at[2]));
    });
}

/// Own fills of `1/part` of the open interest against a premium of +500, then 8 hours: (premium after the fills, 8 hours later, what the attacker, the honest side and the fee recipient gain).
fn own_fills(sc: &mut Scenario, cap: u64, max_move: u64, decay: u64, fills: u64, part: u64) -> (i64, i64, i128, i128, u64) {
    let (oa, cfg, feed) = (sc.w.load("core_oracle_adapter"), Keypair::new(), Keypair::new().pubkey());
    sc.w.alloc_at(cfg.pubkey(), &oa, 312);
    sc.w.alloc_at(feed, &Keypair::new().pubkey(), 32);
    write_feed(sc, feed, SOL);
    let (auth, _) = derive_oracle_auth(&oa, &cfg.pubkey());
    let m = sc.w.market_external(MarketParams { init_price: SOL, funding_cfg: cap << 32 | decay << 48, max_oi: 10_000 * POS_SCALE, im_bps: 1_000, mm_bps: 600,
        max_move_bps: max_move, max_staleness: 9_000, trade_fee_bps: 5, reward_recipient: Some(sc.w.payer.pubkey()), ..Default::default() }, auth);
    let (payer, core, mkt) = (sc.w.payer.pubkey(), sc.w.core, sc.w.mkt(m));
    let mut init = ix_adapter_init(oa, cfg.pubkey(), payer, core, mkt, feed, 0, 9_000, 500);
    init.data[20..28].copy_from_slice(&1u64.to_le_bytes());
    sc.w.send_as(&[init], &[&cfg]).unwrap();
    let u = ["x", "y", "h"].map(|n| { let u = sc.w.user(&format!("{n}{cap}-{max_move}-{decay}-{fills}"), 100_000); sc.w.deposit(u, 50_000).unwrap(); u });
    let q = 100_000 * POS_SCALE / 58;
    sc.w.trade(m, u[0], u[2], TRADE_OPEN, q).unwrap();
    let mut acc = sc.w.svm.get_account(&mkt).unwrap();
    acc.data[352..360].copy_from_slice(&((1u64 << 62) + 500).to_le_bytes());
    sc.w.svm.set_account(mkt, acc).unwrap();
    let prem = |sc: &Scenario| sc.w.mkt_u64(m, 352) as i64 - (1i64 << 62);
    let worth = |sc: &mut Scenario| u.map(|u| { let _ = sc.w.refresh_leg(m, u, false); /* y has no position before the fill */ (sc.w.equity_in_core(u) + sc.w.pos_pnl(u, m)) as i128 });
    let v0 = worth(sc);
    let fees0 = sc.w.mkt_u64(m, MKT_REWARD_ACCRUED);
    // Hand-off of a long (mode 2): x sells 10% (or 25%) of the open interest to y, both the attacker's.
    for i in 0..fills {
        let (a, b) = if i / 4 % 2 == 0 { (u[0], u[1]) } else { (u[1], u[0]) }; // after four quarters the other account holds it all
        let (x, y) = (&sc.w.users[a.0], &sc.w.users[b.0]);
        let ix = ix_trade(core, sc.w.dex, mkt, x.pfl, x.kp.pubkey(), y.pfl, y.kp.pubkey(), 2, q / part + u64::from(part == 10), SOL - SOL / 100 * max_move / 100 - 1);
        sc.w.send_users(&[ix], &[a, b]).unwrap();
    }
    let fees = sc.w.mkt_u64(m, MKT_REWARD_ACCRUED) - fees0;
    let after = prem(sc);
    for _ in 0..72_000 / 150 {
        sc.w.warp(150);
        write_feed(sc, feed, SOL);
        sc.w.send_as(&[ix_adapter_crank(oa, cfg.pubkey(), mkt, feed, core)], &[]).unwrap();
    }
    let v = worth(sc);
    let (attacker, honest) = (v[0] + v[1] - v0[0] - v0[1], v[2] - v0[2]);
    println!("[limit 1] cap {cap} bps, maxMoveBps {max_move}, decaySlots {decay}: {fills} own fill(s): premium 500 -> {after}, 8 h later {}; attacker {:+.2}, honest short {:+.2}; fees to the recipient {:.2}", prem(sc), attacker as f64 / 1e6, honest as f64 / 1e6, fees as f64 / 1e6);
    (after, prem(sc), attacker, honest, fees)
}

/// Limit 1. Fills between two accounts of one owner move the trade premium for the price of the fee, and with `decaySlots` 0 it stays there.
/// $58, largest step 100 bps, funding cap 5 bps per 8 h, fee 5 bps, $100,000 a side; the attacker is long and owes the cap. One own hand-off
/// of 10% of the open interest, 1% below the mark, then 8 hours of cranks every 150 slots. With `decaySlots` 9,000 the premium fades instead.
/// With a largest step of 5 bps three hand-offs of 25% turn it and four take it to -181. The fees go to the market's `rewardRecipient`: when that is the attacker, the fills are free.
#[test]
fn limit_own_fills_set_the_premium() {
    run("limit-own-fills-premium", file!(), Expect::Pass, &["core_percolator", "core_oracle_adapter"], |sc| {
        for (max_move, decay, fills, part, want) in [(100u64, 0u64, 1, 10u64, (-550i64, -550i64, 45_00, -50_00, 5_00)), (100, 9_000, 1, 10, (-550, 0, 72, -5_72, 5_00)), (5, 0, 3, 4, (-76, -76, -29_90, -7_60, 37_50)), (5, 0, 4, 4, (-181, -181, -31_90, -18_10, 50_00)), (5, 0, 20, 4, (-494, -494, -200_60, -49_40, 250_00))] {
            let (after, later, attacker, honest, fees) = own_fills(sc, 5, max_move, decay, fills, part);
            let cents = |v: i128| (v as f64 / 1e4).round() as i64;
            sc.expect_eq(&format!("max move {max_move}, decay {decay}: (premium after the fills, 8 h later, attacker in cents, honest in cents, fees in cents)"), (after, later, cents(attacker), cents(honest), cents(fees as i128)), want);
            let [won, lost, fee, cap] = [attacker, -honest, fees as i128, 50_000_000].map(|v| v as f64 / 1e6);
            doc_says(sc, &match (max_move, decay, fills) {
                (100, 0, _) => format!("$100,000 a side, trading fee 5 bps, over 8 hours: - `maxMoveBps` 100, `decaySlots` 0: one own fill of 10% of the open interest costs {} and takes the premium from +500 to {after}. The trader gains {} after the fee; without the fill they pay {}. The other side pays {} instead of receiving {}.",
                    dollars(fee), dollars(won), dollars(cap), dollars(lost), dollars(cap)),
                (100, ..) => format!("the same with `decaySlots` 9,000 and a crank every 150 slots: the premium fades, the trader gains {} and the other side pays {}.", dollars(won), dollars(lost)),
                (_, _, 3) => format!("`maxMoveBps` 5, `decaySlots` 0: three own fills of 25% ({} of fees) turn it,", dollars(fee)),
                (_, _, 4) => format!("four ({}) take it to {after}. After four the trader is down {} after 8 hours (without the fills: {}).", dollars(fee), dollars(-won), dollars(cap)),
                _ => format!("and with 20 such fills up {}.", dollars(won + fee)),
            });
            if fills == 4 { doc_says(sc, &format!("they are up {} after the same four fills,", dollars(won + fee))); }
        }
    });
}

/// Limit 1: the cap and `maxMoveBps` bound what own fills can do, however many: 60 of them, 25% of the open interest each.
#[test]
fn limit_1_cap_and_max_move() {
    run("limit-1-cap-and-max-move", file!(), Expect::Pass, &["core_percolator", "core_oracle_adapter"], |sc| {
        let mut lines = vec![];
        for (cap, max_move) in [(100u64, 2u64), (100, 5), (100, 100), (5, 100)] {
            let (.., honest, _) = own_fills(sc, cap, max_move, 0, 60, 4);
            let pays = -honest as f64 / 1e6;
            sc.expect(&format!("cap {cap}, maxMoveBps {max_move}: at most the smaller of the two"), pays <= 10.0 * cap.min(max_move) as f64 + 0.005, format!("{pays}"));
            lines.push(format!("| {cap} | {max_move} | ${pays:.2} |"));
        }
        table_is(sc, "limit 1 table", &lines);
        doc_says(sc, "After 60 own fills of 25% the other side pays, per $100,000 in 8 hours:");
    });
}
