//! `companions/docs/funding-known-limits.md` on an oracle_adapter market (release programs). The tests build its sentences and tables with numbers from what they measure and look them up
//! in the document (`doc_says`, `table_is`). The tests with random settings check its general sentences.
use scenario_harness::addons::pushfeed::{derive_oracle_auth, ix_adapter_crank, ix_adapter_init, Rng};
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::{MarketId, UserId};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "core_oracle_adapter"];
const SOL: u64 = 58_000_000;
const PREM: usize = 352; // Market.premiumEwma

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

struct Mk { m: MarketId, oa: Address, cfg: Address, feed: Address, price: u64 }

fn pack(base: u64, dead: u64, cap: u64, decay: u64) -> u64 { base | dead << 16 | cap << 32 | decay << 48 }

fn write_feed(sc: &mut Scenario, k: &Mk) {
    let slot = sc.w.slot();
    let mut a = sc.w.svm.get_account(&k.feed).unwrap();
    a.data[0..4].copy_from_slice(&0x4445_4546u32.to_le_bytes()); // "FEED"
    a.data[8..16].copy_from_slice(&k.price.to_le_bytes());
    a.data[24..32].copy_from_slice(&slot.to_le_bytes());
    sc.w.svm.set_account(k.feed, a).unwrap();
}

fn market(sc: &mut Scenario, price: u64, max_move: u64, fund: u64, fee: u64) -> Mk {
    let (oa, cfg, feed) = (sc.w.load("core_oracle_adapter"), Keypair::new(), Keypair::new().pubkey());
    sc.w.alloc_at(cfg.pubkey(), &oa, 312);
    sc.w.alloc_at(feed, &Keypair::new().pubkey(), 32);
    let (auth, _) = derive_oracle_auth(&oa, &cfg.pubkey());
    let reward_recipient = if fee > 0 { Some(sc.w.payer.pubkey()) } else { None };
    let m = sc.w.market_external(MarketParams { init_price: price, funding_cfg: fund, max_oi: (10_000 * POS_SCALE).max(10_000 * POS_SCALE * POS_SCALE / price), im_bps: 1_000, mm_bps: 600, max_move_bps: max_move, max_staleness: 9_000,
        trade_fee_bps: fee, reward_recipient, ..Default::default() }, auth);
    let k = Mk { m, oa, cfg: cfg.pubkey(), feed, price };
    write_feed(sc, &k);
    let mut init = ix_adapter_init(oa, k.cfg, sc.w.payer.pubkey(), sc.w.core, sc.w.mkt(m), feed, 0, 9_000, 500);
    init.data[20..28].copy_from_slice(&1u64.to_le_bytes()); // funding on
    sc.w.send_as(&[init], &[&cfg]).unwrap();
    k
}

fn user(sc: &mut Scenario, name: String) -> UserId {
    let u = sc.w.user(&name, 100_000);
    sc.w.deposit(u, 50_000).unwrap();
    u
}

fn premium(sc: &Scenario, k: &Mk) -> i64 { sc.w.mkt_u64(k.m, PREM) as i64 - (1i64 << 62) }

fn set_premium(sc: &mut Scenario, k: &Mk, p: i64) {
    let mkt = sc.w.mkt(k.m);
    let mut a = sc.w.svm.get_account(&mkt).unwrap();
    a.data[PREM..PREM + 8].copy_from_slice(&((1i64 << 62) + p).to_le_bytes());
    sc.w.svm.set_account(mkt, a).unwrap();
}

fn crank(sc: &mut Scenario, k: &Mk) {
    write_feed(sc, k);
    let ix = ix_adapter_crank(k.oa, k.cfg, sc.w.mkt(k.m), k.feed, sc.w.core);
    sc.w.send_as(&[ix], &[]).unwrap();
}

/// What the longs pay in K units (1/10,000 price unit) over `slots` slots at an unchanged price, with a crank every `every` slots.
fn paid(sc: &mut Scenario, price: u64, max_move: u64, fund: u64, prem: i64, slots: u64, every: u64) -> i64 {
    let k = market(sc, price, max_move, fund, 0);
    let n = format!("{}", k.m.0);
    let (a, b) = (user(sc, format!("a{n}")), user(sc, format!("b{n}")));
    sc.w.trade(k.m, a, b, TRADE_OPEN, POS_SCALE).unwrap();
    set_premium(sc, &k, prem);
    let k0 = sc.w.mkt_u64(k.m, MKT_K_LONG) as i64;
    for _ in 0..slots / every {
        sc.w.warp(every);
        crank(sc, &k);
    }
    k0 - sc.w.mkt_u64(k.m, MKT_K_LONG) as i64
}

/// Limit 1. One trade that takes over a position and then opens a new one (mode 4, what the SDK sends) counts as two fills: 1 - (3/4)^2 = 7/16 of the way to its price.
#[test]
fn limit_1_one_trade_can_count_as_two_fills() {
    run("limit-1-two-fills", file!(), Expect::Pass, NEEDS, |sc| {
        for (qty, want) in [(100u64, -250i64), (140, -63), (40, -250)] {
            let k = market(sc, SOL, 5, pack(0, 0, 5, 0), 5);
            let u = ["l", "s", "c"].map(|n| user(sc, format!("{n}{qty}")));
            sc.w.trade(k.m, u[0], u[1], TRADE_OPEN, 100 * POS_SCALE).unwrap();
            set_premium(sc, &k, -500);
            let (c, l) = (&sc.w.users[u[2].0], &sc.w.users[u[0].0]);
            let ix = ix_trade(sc.w.core, sc.w.dex, sc.w.mkt(k.m), c.pfl, c.kp.pubkey(), l.pfl, l.kp.pubkey(), TRADE_NETTED, qty * POS_SCALE, SOL + 29_000);
            sc.w.send_users(&[ix], &[u[2], u[0]]).unwrap();
            sc.expect_eq(&format!("the long sells {qty} of its 100 to a new long, price +500: premium after, from -500"), premium(sc, &k), want);
        }
        // random fills: a new pair (mode 0), a long or a short handed over (2, 3), a position taken over and more (4)
        let (mut r, mut n, mut most) = (Rng(412), [0u32; 5], [0f64; 5]);
        for i in 0..240u64 {
            let mode = [0u8, 2, 3, 4][i as usize % 4];
            let (price, max_move) = (10u64.pow(r.range(4, 8) as u32) * r.range(1, 9), [2u64, 5, 20, 100][r.range(0, 3) as usize]);
            let k = market(sc, price, max_move, pack(0, 0, 5, 0), 5);
            let u = ["l", "s", "c", "d"].map(|n| user(sc, format!("{n}r{i}")));
            let oi = 1_000 * POS_SCALE * POS_SCALE / price; // $1,000
            sc.w.trade(k.m, u[0], u[1], TRADE_OPEN, oi).unwrap();
            let p0 = r.range(0, 200 * max_move) as i64 - 100 * max_move as i64;
            set_premium(sc, &k, p0);
            let d = price * r.range(0, 2 * max_move) / 10_000;
            let exec = if r.chance(50) { price + d } else { price - d };
            let qty = (oi * if mode == 0 || mode == 4 { r.range(1, 250) } else { r.range(1, 100) } / 100).max(1);
            let (a, b) = match mode { 0 => (u[2], u[3]), 2 => (u[0], u[2]), 3 => (u[2], u[1]), _ => (u[2], u[0]) };
            let send = |sc: &mut Scenario, a: UserId, b: UserId| {
                let (x, y) = (&sc.w.users[a.0], &sc.w.users[b.0]);
                let ix = ix_trade(sc.w.core, sc.w.dex, sc.w.mkt(k.m), x.pfl, x.kp.pubkey(), y.pfl, y.kp.pubkey(), mode, qty, exec);
                sc.w.send_users(&[ix], &[a, b]).is_ok()
            };
            if !send(sc, a, b) && !send(sc, b, a) { continue; }
            let own = ((exec as f64 - price as f64) * 1e6 / price as f64).clamp(-100.0 * max_move as f64, 100.0 * max_move as f64);
            let (way, went) = (own - p0 as f64, (premium(sc, &k) - p0) as f64);
            n[mode as usize] += 1;
            sc.expect(&format!("fill {i}, mode {mode}: towards its own price"), went == 0.0 || went * way > 0.0, format!("{went} of {way}"));
            if way.abs() > 100.0 { most[mode as usize] = most[mode as usize].max(went / way); }
        }
        println!("[limit 1] landed per mode {n:?}, largest share of the way {most:?}");
        sc.expect("each mode landed at least 40 times", [0, 2, 3, 4].iter().all(|m| n[*m] >= 40), format!("{n:?}"));
        sc.expect("one fill: at most a quarter of the way, and that is reached", most[0].max(most[2]).max(most[3]) <= 0.25 && most[0] > 0.245, format!("{most:?}"));
        sc.expect("mode 4: at most 7/16 of the way, and that is reached", most[4] <= 0.4375 && most[4] > 0.43, format!("{most:?}"));
        doc_says(sc, "One fill moves the premium by at most a quarter of the way to its own price; one trade that takes over a position and then opens a new one (mode 4) counts as two fills: at most 7/16 of the way.");
    });
}

/// Limit 2. With `decaySlots` above 0, both very frequent cranks and very long waits lower the funding. With 0 the schedule does not matter.
#[test]
fn limit_2_premium_decay() {
    run("limit-2-premium-decay", file!(), Expect::Pass, NEEDS, |sc| {
        let mut lines = vec![];
        for (decay, want) in [(9_000u64, [25_393_255i64, 32_900_500, 18_125_000]), (0, [289_999_200, 290_000_000, 290_000_000])] {
            let got = [60u64, 900, 9_000].map(|every| paid(sc, SOL, 100, pack(0, 0, 5, decay), 500, 72_000, every));
            sc.expect_eq(&format!("decaySlots {decay}, premium 500, 8 hours: paid with a crank every 60, 900, 9,000 slots"), got, want);
            for (every, p) in [60u64, 900, 9_000].iter().zip(got) { lines.push(format!("| {decay} | {every} | {}.{}% |", p / 2_900_000, p / 290_000 % 10)); }
        }
        table_is(sc, "limit 2 table", &lines);
        doc_says(sc, "Premium 500, 8 hours, no trades, still price:");
        // base rate +100, premium -300, decaySlots 9,000, 18,000 slots: above 0 the longs pay
        let got = [900u64, 60, 18_000].map(|every| paid(sc, SOL, 100, pack(100, 0, 5, 9_000), -300, 18_000, every));
        sc.expect("base rate against the premium: the longs receive with a crank every 900 slots and pay with one every 60 or one wait", got[0] < 0 && got[1] > 0 && got[2] > 0, format!("{got:?}"));
        // decaySlots 0: cranks leave the premium alone, the first one after everybody has closed resets it
        let k = market(sc, SOL, 100, pack(0, 0, 5, 0), 5);
        let u = [user(sc, "ea".into()), user(sc, "eb".into())];
        sc.w.trade(k.m, u[0], u[1], TRADE_OPEN, POS_SCALE).unwrap();
        set_premium(sc, &k, 500);
        let mut seen = vec![];
        for _ in 0..500 { sc.w.warp(30); crank(sc, &k); }
        seen.push(premium(sc, &k));
        sc.w.trade(k.m, u[0], u[1], TRADE_CLOSE, POS_SCALE).unwrap();
        seen.push(premium(sc, &k));
        sc.w.warp(30);
        crank(sc, &k);
        seen.push(premium(sc, &k));
        sc.expect_eq("decaySlots 0, premium 500: after 500 cranks, after both sides close, after one crank of the empty market", seen, vec![500, 500, 0]);
        doc_says(sc, "the premium then stays until others trade against it or the market is cranked while it is empty.");
        doc_says(sc, "With `decaySlots` above 0 the crank timing changes what the premium pays.");
        doc_says(sc, "With a base rate against the premium the timing can even change which side pays.");
        let got = [1_000u64, 500, 60].map(|every| paid(sc, SOL, 100, pack(0, 200, 5, 1_000), 400, 1_000, every));
        sc.expect_eq("deadband 200, premium 400, decaySlots 1,000: 1,000 slots in one wait, two, or every 60", got, [0, 402_777, 468_828]);
        let k = market(sc, SOL, 100, pack(0, 0, 5, 9_000), 0);
        let (a, b) = (user(sc, "da".into()), user(sc, "db".into()));
        sc.w.trade(k.m, a, b, TRADE_OPEN, POS_SCALE).unwrap();
        for (every, n, want) in [(60u64, 15u64, 442i64), (1, 499, 1), (1, 500, 0)] {
            set_premium(sc, &k, 500);
            for _ in 0..n { sc.w.warp(every); crank(sc, &k); }
            sc.expect_eq(&format!("premium 500 after {n} updates, {every} slot(s) apart"), premium(sc, &k), want);
        }
        doc_says(sc, "With `decaySlots` 9,000 a premium of 500 units is gone after 500 updates in a row.");
    });
}

/// Limit 3. Which trades move the premium: 25% of the open interest changes hands, premium 500 before.
#[test]
fn limit_3_fills_at_the_mark() {
    run("limit-3-fills-at-the-mark", file!(), Expect::Pass, NEEDS, |sc| {
        for (fee, exec, want) in [(5u64, 0u64, 500i64), (5, SOL, 375), (0, SOL, 500), (0, SOL + 29_000, 500), (5, SOL + 29_000, 500), (5, SOL - 29_000, 250)] {
            let k = market(sc, SOL, 5, pack(0, 0, 5, 0), fee);
            let u = ["x", "h", "y"].map(|n| user(sc, format!("{n}{fee}{exec}")));
            sc.w.trade(k.m, u[0], u[1], TRADE_OPEN, 100 * POS_SCALE).unwrap();
            set_premium(sc, &k, 500);
            let (x, y) = (&sc.w.users[u[0].0], &sc.w.users[u[2].0]);
            let ix = ix_trade(sc.w.core, sc.w.dex, sc.w.mkt(k.m), x.pfl, x.kp.pubkey(), y.pfl, y.kp.pubkey(), 2, 25 * POS_SCALE, exec);
            sc.w.send_users(&[ix], &[u[0], u[2]]).unwrap();
            sc.expect_eq(&format!("fee {fee} bps, named price {exec}: premium after"), premium(sc, &k), want);
        }
        // no price named, or no fee: the same for a new pair (mode 0), a close (1), a hand-over (2, 3) and mode 4
        for (fee, exec) in [(5u64, 0u64), (0, SOL + 29_000)] {
            for mode in [0u8, 1, 2, 3, 4] {
                let k = market(sc, SOL, 5, pack(0, 0, 5, 0), fee);
                let u = ["x", "h", "y", "z"].map(|n| user(sc, format!("{n}m{mode}{fee}")));
                sc.w.trade(k.m, u[0], u[1], TRADE_OPEN, 100 * POS_SCALE).unwrap();
                set_premium(sc, &k, 500);
                let (a, b) = match mode { 0 => (u[2], u[3]), 1 => (u[0], u[1]), 2 => (u[0], u[2]), 3 => (u[1], u[2]), _ => (u[2], u[0]) };
                let (x, y) = (&sc.w.users[a.0], &sc.w.users[b.0]);
                let ix = ix_trade(sc.w.core, sc.w.dex, sc.w.mkt(k.m), x.pfl, x.kp.pubkey(), y.pfl, y.kp.pubkey(), mode, 25 * POS_SCALE, exec);
                sc.w.send_users(&[ix], &[a, b]).unwrap();
                sc.expect_eq(&format!("mode {mode}, fee {fee} bps, named price {exec}: premium after"), premium(sc, &k), 500);
            }
        }
        doc_says(sc, "A `Trade` that names no price or pays no trading fee leaves the premium as it is; one at the mark pulls it towards 0.");
        // nobody trades away from the mark: only the base rate is paid
        let got = [0u64, 300].map(|base| paid(sc, SOL, 100, pack(base, 0, 5, 0), 0, 1_800, 30));
        sc.expect_eq("premium 0, base rate 0 and 300: paid over 1,800 slots", got, [0, 4_350_000]);
    });
}

/// Limit 4. An update charges the whole gap to whoever holds a position then. $100,000, cap 5 bps, the long owes for `gap` slots. In cents.
#[test]
fn limit_4_whole_gap_at_the_crank() {
    run("limit-4-whole-gap", file!(), Expect::Pass, NEEDS, |sc| {
        let q = 100_000 * POS_SCALE / 58;
        let mut change = vec![];
        for (gap, leave, prem, want) in [(1_500u64, false, 500i64, (-104i64, 104i64)), (1_500, false, -500, (104, -104)), (1_500, true, 500, (0, 0)), (30, false, 500, (-2, 2)), (30, false, -500, (2, -2))] {
            let k = market(sc, SOL, 100, pack(0, 0, 5, 0), 0);
            let u = ["a", "h", "c", "d"].map(|n| user(sc, format!("{n}{gap}{leave}{prem}")));
            sc.w.trade(k.m, u[0], u[1], TRADE_OPEN, q).unwrap();
            sc.w.trade(k.m, u[2], u[3], TRADE_OPEN, q).unwrap(); // the market stays open when the first pair closes
            let worth = |sc: &mut Scenario, x: UserId| { let _ = sc.w.refresh_leg(k.m, x, false); (sc.w.equity_in_core(x) + sc.w.pos_pnl(x, k.m)) as i64 };
            let v0 = [worth(sc, u[0]), worth(sc, u[1])];
            sc.w.warp(gap);
            set_premium(sc, &k, prem); // as the last fill before the crank leaves it
            if leave { sc.w.trade(k.m, u[0], u[1], TRADE_CLOSE, q).unwrap(); }
            crank(sc, &k);
            let d = [worth(sc, u[0]) - v0[0], worth(sc, u[1]) - v0[1]].map(|v| (v as f64 / 1e4).round() as i64);
            sc.expect_eq(&format!("gap {gap}, premium {prem} at the crank, closes before it: {leave}: (long, short) in cents"), (d[0], d[1]), want);
            if !leave { change.push(d[1]); }
        }
        // with decay the premium does not count for the whole gap
        let got = [0u64, 9_000, 100].map(|decay| paid(sc, SOL, 100, pack(0, 0, 5, decay), 500, 18_000, 18_000));
        sc.expect("one gap of 18,000 slots with decaySlots 0, 9,000, 100: the whole gap only with 0", got[0] == 72_500_000 && got[1] < got[0] / 2 && got[2] < got[1], format!("{got:?}"));
        doc_says(sc, "With `decaySlots` 0 whoever holds a position at the crank pays or receives for the whole gap since the last one** (limit 5 caps one update), at the premium the crank finds.");
        let [long, short] = [change[0] - change[1], change[2] - change[3]].map(|c| c as f64 / 100.0);
        doc_says(sc, &format!("A fill just before the crank can change what $100,000 pays by ${short:.2} at a gap of 30 slots and by ${long:.2} at 1,500 (from paying to receiving); who closes before the crank pays no funding for it."));
    });
}

/// Limit 5. One update pays at most half of the largest price step, and nothing where that step is under 2 price units. Base rate at the cap of 100 bps, largest step 2 bps.
#[test]
fn limit_5_long_waits_and_no_room() {
    run("limit-5-long-waits", file!(), Expect::Pass, NEEDS, |sc| {
        let half = (SOL * 2 / 10_000 / 2 * 10_000) as i64;
        let f = pack(10_000, 0, 100, 0);
        let got = [719u64, 720, 1_440].map(|gap| paid(sc, SOL, 2, f, 0, gap, gap));
        sc.expect_eq("one wait of 719, 720, 1,440 slots", got, [(SOL * 10_000 * 719 / 7_200_000) as i64, half, half]);
        let got = [35_999u64, 36_000, 40_000].map(|gap| paid(sc, SOL, 5, pack(0, 0, 5, 0), 500, gap, gap));
        sc.expect_eq("cap 5 bps, largest step 5 bps: one wait of 35,999, 36,000, 40,000 slots", got, [144_995_972, 145_000_000, 145_000_000]);
        doc_says(sc, "At `maxMoveBps` 5 and a rate of 5 bps that starts at a gap of 36,000 slots (4 hours), at `maxMoveBps` 2 and a base rate of 100 bps at 720 slots.");
        // one update counts at most 720,000 slots: 80 hours at 1 bps per 8 h is 10 bps, far under half of the step
        let got = [720_000u64, 1_440_000].map(|gap| paid(sc, SOL, 100, pack(100, 0, 1, 0), 0, gap, gap));
        sc.expect_eq("base rate 1 bps per 8 h: one wait of 720,000 and of 1,440,000 slots", got, [(SOL * 10) as i64; 2]);
        doc_says(sc, "One update pays at most half of the largest price step and counts at most 720,000 slots;");
        // half a step rounds down to a whole price unit: at 5 bps and a largest step of 5 bps the cut starts after 18,000 slots just below $0.008 and after 36,000 at $0.008
        for (mark, want) in [(7_999u64, [9_998i64, 10_000, 10_000]), (8_000, [10_000, 20_000, 20_000])] {
            let got = [18_000u64, 36_000, 45_000].map(|gap| paid(sc, mark, 5, pack(0, 0, 5, 0), 500, gap, gap));
            sc.expect_eq(&format!("mark {mark}: one wait of 18,000, 36,000, 45,000 slots"), got, want);
        }
        let got = [3_999u64, 4_000].map(|mark| paid(sc, mark, 5, pack(0, 0, 5, 0), 500, 9_000, 9_000));
        sc.expect_eq("largest step 5 bps, marks 3,999 and 4,000: one wait of 9,000 slots", got, [0, 2_500]);
        for (mark, want) in [(9_999u64, [0i64, 0]), (10_000, [0, 24_300]), (19_999, [0, 49_500]), (20_000, [48_600, 49_500])] {
            let got = [1u64, 2].map(|every| paid(sc, mark, 2, f, 0, 1_800, every));
            sc.expect_eq(&format!("mark {mark}, base rate: paid over 1,800 slots with a crank every slot, every second slot"), got, want);
        }
        let got = [7_999u64, 8_000].map(|mark| paid(sc, mark, 5, f, 0, 1_800, 1));
        sc.expect("largest step 5 bps, marks 7,999 and 8,000, base rate: paid over 1,800 slots with a crank every slot", got[0] == 0 && got[1] > 0, format!("{got:?}"));
        doc_says(sc, "Where the largest step is under 2 price units nothing is paid at all: below $0.004 at `maxMoveBps` 5 and below $0.01 at 2, and below twice that when every slot is cranked.");
    });
}

/// Limit 7. A charge under 1/10,000 of a price unit rounds down to 0: at 5 bps per 8 h a crank in every slot pays nothing below $0.0144.
#[test]
fn limit_7_very_low_prices() {
    run("limit-7-very-low-prices", file!(), Expect::Pass, NEEDS, |sc| {
        doc_says(sc, &format!("cranked every slot, it charges nothing below ${}", 7_200_000.0 / 500.0 / 1e6));
        for (mark, want) in [(14_399u64, 0i64), (14_400, 100), (28_799, 100), (28_800, 200)] {
            let got = paid(sc, mark, 100, pack(0, 0, 5, 0), 500, 100, 1);
            sc.expect_eq(&format!("mark {mark}: paid over 100 slots cranked in every slot"), got, want);
        }
    });
}

/// Limit 8. Each settlement rounds against the trader by up to one unit of the quote token: 1 SOL, settled after every one of 1,000 cranks.
#[test]
fn limit_8_settlement_rounding() {
    run("limit-8-settlement-rounding", file!(), Expect::Pass, NEEDS, |sc| {
        let k = market(sc, SOL, 100, pack(0, 0, 5, 0), 0);
        let u = [user(sc, "l".into()), user(sc, "s".into())];
        sc.w.trade(k.m, u[0], u[1], TRADE_OPEN, POS_SCALE).unwrap();
        set_premium(sc, &k, 500);
        let worth = |sc: &Scenario, x: UserId| (sc.w.equity_in_core(x) + sc.w.pos_pnl(x, k.m)) as i64;
        let v0 = u.map(|x| worth(sc, x));
        for _ in 0..1_000 {
            sc.w.warp(1);
            crank(sc, &k);
            for x in u { sc.w.refresh_leg(k.m, x, false).unwrap(); }
        }
        let d = [worth(sc, u[0]) - v0[0], worth(sc, u[1]) - v0[1]];
        let cap = SOL as f64 * 5e-4 * 1_000.0 / 72_000.0;
        sc.expect_eq("1 SOL settled 1,000 times: (long, short) in quote units", (d[0], d[1]), (-1_000, 0));
        // one settlement, random price, size, time and side that pays: against the trader, by less than one quote unit
        let (mut r, mut worst, mut best) = (Rng(8), 0f64, 1f64);
        for i in 0..150u64 {
            let price = 10u64.pow(r.range(4, 8) as u32) * r.range(1, 9);
            let k = market(sc, price, 100, pack(0, 0, 5, 0), 0);
            let u = [user(sc, format!("p{i}")), user(sc, format!("q{i}"))];
            let q = r.range(1, 1_000_000) * r.range(1, 1_000) * POS_SCALE / price + 1;
            sc.w.trade(k.m, u[0], u[1], TRADE_OPEN, q).unwrap();
            set_premium(sc, &k, r.range(0, 1_000) as i64 - 500);
            let (m, v0) = (k.m, u.map(|x| (sc.w.equity_in_core(x) + sc.w.pos_pnl(x, k.m)) as i64));
            let k0 = [MKT_K_LONG, MKT_K_SHORT].map(|o| sc.w.mkt_u64(m, o) as i64);
            sc.w.warp(r.range(1, 3_000));
            crank(sc, &k);
            for (j, o) in [MKT_K_LONG, MKT_K_SHORT].into_iter().enumerate() {
                sc.w.refresh_leg(m, u[j], false).unwrap();
                let exact = (sc.w.mkt_u64(m, o) as i64 - k0[j]) as f64 * q as f64 / 1e4 / POS_SCALE as f64;
                let got = ((sc.w.equity_in_core(u[j]) + sc.w.pos_pnl(u[j], m)) as i64 - v0[j]) as f64;
                worst = worst.max(exact - got); best = best.min(exact - got);
            }
        }
        sc.expect("300 random settlements: each rounds against the trader, by less than one unit", best > -1e-6 && worst < 1.0 && worst > 0.9, format!("{best} to {worst}"));
        doc_says(sc, "Each settlement rounds against the trader by less than one unit of the quote token ($0.000001)");
        doc_says(sc, &format!("1 SOL settled 1,000 times in 1,000 slots pays ${} where the cap is ${:.4}, and the other side gets nothing.", -d[0] as f64 / 1e6, cap / 1e6));
    });
}

/// Limit 9. The longs were reduced to 1/10, 1/100 or 1/1000 by a bankruptcy (state words injected: more raw basis than open interest). Core rounds per raw unit, so the adapter
/// cuts each charge to a whole number of K units per raw unit: nobody pays more than the cap, what one side pays the other gets, and on a cheap token cranked every slot nothing is paid.
/// Each row is `slots / every * floor(charge of one update / r) * r`, in K units per unit of open interest, as (longs, shorts).
/// The cap over 900 slots is price / 16 in these units: 1,109 at $0.017742, 1,875 at $0.03, 1,407 at $0.022518, 55,400 at $0.886401, 3,625,000 at $58.
#[test]
fn limit_9_a_side_reduced_by_a_bankruptcy() {
    run("limit-9-reduced-side", file!(), Expect::Pass, NEEDS, |sc| {
        sc.w.auto_check = false;
        for (price, r, prem, slots, every, want) in [
            (30_000u64, 10u64, 500i64, 900u64, 1u64, (0i64, 0i64)), (30_000, 10, 500, 900, 30, (-1_800, 1_800)), (SOL, 10, 500, 900, 1, (-3_618_000, 3_618_000)),
            (17_742, 10, 500, 900, 1, (0, 0)), (17_742, 10, 500, 900, 30, (-900, 900)), (886_401, 10, 500, 900, 1, (-54_000, 54_000)),
            (22_518, 100, 500, 900, 1, (0, 0)), (SOL, 1_000, 500, 900, 1, (-3_600_000, 3_600_000)), (50_000, 10, -500, 720, 1, (0, 0)),
            (50_000, 10, -500, 720, 30, (2_400, -2_400)),
        ] {
            let k = market(sc, price, 100, pack(0, 0, 5, 0), 0);
            set_premium(sc, &k, prem);
            let mkt = sc.w.mkt(k.m);
            let mut a = sc.w.svm.get_account(&mkt).unwrap();
            for (off, v) in [(MKT_OI_LONG, POS_SCALE), (MKT_OI_SHORT, POS_SCALE), (MKT_RAW_BASIS_LONG, r * POS_SCALE), (MKT_RAW_BASIS_SHORT, POS_SCALE)] {
                a.data[off..off + 8].copy_from_slice(&v.to_le_bytes());
            }
            sc.w.svm.set_account(mkt, a).unwrap();
            let k0 = [MKT_K_LONG, MKT_K_SHORT].map(|o| sc.w.mkt_u64(k.m, o) as i64);
            for _ in 0..slots / every { sc.w.warp(every); crank(sc, &k); }
            let d = [MKT_K_LONG, MKT_K_SHORT].map(|o| sc.w.mkt_u64(k.m, o) as i64);
            sc.expect_eq(&format!("price {price}, premium {prem}, {slots} slots, a crank every {every}: longs (1/{r} left), shorts"), ((d[0] - k0[0]) * r as i64, d[1] - k0[1]), want);
        }
    });
}

/// Limit 9, sides that do not divide evenly: 19 paper units on 10 is a side cut to 10/19. The longs never pay more than what is due, nothing is charged while the shorts get nothing,
/// and what Core's rounding keeps stays in the pool. K units per 10 units of open interest over 900 slots, rate at the cap: (price, long and short paper units per 10, crank spacing, longs pay, shorts get).
#[test]
fn limit_9_uneven_sides() {
    run("limit-9-uneven", file!(), Expect::Pass, NEEDS, |sc| {
        sc.w.auto_check = false;
        for (price, rl, rs, every, pay, get) in [
            (17_742, 19, 10, 5, 10_260, 9_000),
            (17_742, 19, 10, 30, 10_260, 10_200),
            (1_000_000, 19, 10, 1, 615_600, 612_000),
            (17_742, 10, 19, 5, 10_800, 10_260),
            (95_000, 19, 33, 1, 51_300, 29_700), (1_000_000, 1_000, 1_010, 1, 0, 0),
            (1_000_000, 1_000, 1_010, 30, 600_000, 575_700),
            (58_000_000, 19, 10, 1, 36_234_900, 36_234_000),
            (58_000_000, 1_000, 1_010, 1, 36_000_000, 35_451_000),
            (58_000_000, 9_990, 9_990, 1, 35_964_000, 35_964_000),
        ] {
            let k = market(sc, price, 100, pack(0, 0, 5, 0), 0);
            set_premium(sc, &k, 500);
            let mkt = sc.w.mkt(k.m);
            let mut a = sc.w.svm.get_account(&mkt).unwrap();
            for (off, v) in [(MKT_OI_LONG, 10), (MKT_OI_SHORT, 10), (MKT_RAW_BASIS_LONG, rl), (MKT_RAW_BASIS_SHORT, rs)] {
                a.data[off..off + 8].copy_from_slice(&(v * POS_SCALE).to_le_bytes());
            }
            sc.w.svm.set_account(mkt, a).unwrap();
            let k0 = [MKT_K_LONG, MKT_K_SHORT].map(|o| sc.w.mkt_u64(k.m, o) as i64);
            for _ in 0..900 / every { sc.w.warp(every); crank(sc, &k); }
            let d = [MKT_K_LONG, MKT_K_SHORT].map(|o| sc.w.mkt_u64(k.m, o) as i64);
            let (p, g, due) = ((k0[0] - d[0]) * rl as i64, (d[1] - k0[1]) * rs as i64, (price * 500 * 900 * 10 / 7_200_000) as i64);
            println!("limit 9 price {price}, {rl}:{rs} on 10, a crank every {every}: longs pay {p}, shorts get {g}, due {due}");
            sc.expect_eq(&format!("price {price}, {rl}:{rs} on 10, a crank every {every}: longs pay, shorts get"), (p, g), (pay, get));
            sc.expect("never more than what is due, and never charged for nothing", p <= due && (p == 0 || g > 0) && g <= p, format!("{p}, {g} of {due}"));
        }
    });
}

/// Limit 9, the rest of its numbers (council round 2). In one update Core rounds the price move and the funding of a side together, so a moving price changes what a reduced side is charged.
/// Per 900 slots, rate at the cap, a crank every slot, K units times open interest: (price, open interest, long and short paper units, jump in bp, longs pay, shorts get).
/// The longs never pay more than what is due. Per update less than one K unit per paper unit of each reduced side and two per unit of open interest is not charged, and one more per paper unit of
/// the payer when the price moves; of what is charged, less than one per paper unit of the receiver and per unit of open interest stays in the pool.
#[test]
fn limit_9_deep_uneven_and_moving() {
    run("limit-9-deep", file!(), Expect::Pass, NEEDS, |sc| {
        sc.w.auto_check = false;
        for (price, oi, rl, rs, jump, pay, get) in [
            (SOL, 1u64, 806u64, 1u64, 0u64, 2_901_600i64, 2_901_600i64), (SOL, 1, 1, 806, 0, 2_901_600, 2_901_600),
            (18_000, 10_000, 10_000, 10_000, 0, 9_000_000, 9_000_000), (18_000, 10_000, 10_001, 10_000, 0, 0, 0),
            (50_000, 10, 29, 11, 0, 26_100, 9_900), (45_000, 1_000_000, 2_990_000, 1_000_001, 0, 2_691_000_000, 900_000_900),
            (50_000, 10, 19, 10, 0, 17_100, 9_000), (50_000, 10, 19, 10, 6, 8_550, 9_000), (100_000, 10, 18, 10, 6, 48_600, 45_000), (1_000_000, 10, 19, 10, 6, 615_600, 612_000),
            (SOL, 10, 19, 10, 6, 36_252_000, 36_247_500), (1_000_000, 10, 10, 19, 6, 621_000, 624_150),
            (57_500, 1_000, 1_510, 1_001, 0, 0, 0), // council round 3: more is lost here than one per paper unit and one per unit of open interest
        ] {
            let mut k = market(sc, price, 100, pack(0, 0, 5, 0), 0);
            set_premium(sc, &k, 500);
            let mkt = sc.w.mkt(k.m);
            let mut a = sc.w.svm.get_account(&mkt).unwrap();
            let unit = if oi > 1_000 { POS_SCALE / 1_000 } else { POS_SCALE };
            for (off, v) in [(MKT_OI_LONG, oi), (MKT_OI_SHORT, oi), (MKT_RAW_BASIS_LONG, rl), (MKT_RAW_BASIS_SHORT, rs)] {
                a.data[off..off + 8].copy_from_slice(&(v * unit).to_le_bytes());
            }
            sc.w.svm.set_account(mkt, a).unwrap();
            // what a side with `raw` paper units gains in one update that moves it by `x` K units: down is rounded up, up is rounded down
            let side = |raw: u64, x: i128| { let (o, r) = (oi as i128, raw as i128); if raw <= oi { x } else if x >= 0 { x * o / r } else { -((-x * o + r - 1) / r) } };
            let w = |sc: &Scenario, o: usize| sc.w.mkt_u64(k.m, o) as i64 as i128;
            let (mut p, mut g, mut due, mut cut, mut kept, mut n) = (0i128, 0i128, 0f64, 0f64, 0f64, 0);
            let (l, s, o) = (rl as i128, rs as i128, oi as i128);
            for i in 0..900 {
                let (p0, l0, s0) = (w(sc, MKT_MARK_PRICE), w(sc, MKT_K_LONG), w(sc, MKT_K_SHORT));
                k.price = if jump > 0 && i % 2 == 0 { price + price * jump / 10_000 } else { price };
                sc.w.warp(1);
                crank(sc, &k);
                let mv = (w(sc, MKT_MARK_PRICE) - p0) * 10_000;
                let (dp, dg) = ((side(rl, mv) - (w(sc, MKT_K_LONG) - l0)) * l, ((w(sc, MKT_K_SHORT) - s0) - side(rs, -mv)) * s);
                let d = (p0 * 500 * o) as f64 / 7_200_000.0; // what is due, not rounded
                let red = |r: i128| if r > o { r } else { 0 };
                cut = cut.max((d - dp as f64) / (red(l) * (1 + (mv != 0) as i128) + red(s) + 2 * o) as f64);
                kept = kept.max((dp - dg) as f64 / (s + o) as f64);
                if dp as f64 > d || (dp > 0 && dg <= 0) { n += 1; }
                p += dp; g += dg; due += d;
            }
            println!("limit 9 price {price}, {rl}:{rs} on {oi}, jump {jump} bp: longs pay {p}, shorts get {g}, due {due:.0}: {:.1}%, {:.1}% of it arrives", p as f64 / due * 100.0, g as f64 / p as f64 * 100.0);
            let name = format!("price {price}, {rl}:{rs} on {oi}, jump {jump} bp");
            sc.expect_eq(&format!("{name}: updates that charge more than is due, or for nothing"), n, 0);
            sc.expect(&format!("{name}: within the bounds of limit 9"), cut < 1.0 && kept < 1.0, format!("not charged {cut:.3}, kept {kept:.3} of the bound"));
            sc.expect_eq(&format!("{name}: longs pay, shorts get"), (p as i64, g as i64), (pay, get));
        }
    });
}

/// The general sentences of limit 9 (and the first of limit 5) on random updates: price, open interest, paper units of each side, rate and its sign, largest step, time and price move.
/// `payer`: the side that owes funding. What a side gains is compared with the price move times its open interest, which is what a side without paper loses or gains.
#[test]
fn limit_9_random_updates() {
    run("limit-9-random", file!(), Expect::Pass, NEEDS, |sc| {
        sc.w.auto_check = false;
        let mut r = Rng(0x412);
        let (mut n, mut paid_n, mut moved, mut half, mut bad) = (0u64, 0u64, 0u64, 0u64, [0u64; 6]);
        let (mut cut, mut kept, mut slip, mut first) = (0f64, 0f64, 0f64, String::new());
        for i in 0..400u64 {
            let price = 10u64.pow(r.range(3, 8) as u32) * r.range(10, 99);
            let max_move = [2u64, 5, 20, 100][r.range(0, 3) as usize];
            let mut k = market(sc, price, max_move, pack(0, 0, 5, 0), 0);
            let oi = r.range(1, 1_000_000);
            let m = k.m;
            let paper = |r: &mut Rng| match r.range(0, 4) { 0 => oi, 1 => oi + r.range(1, 1 + oi / 100), 2 => oi * r.range(1, 10) + r.range(0, oi), 3 => oi * r.range(10, 1_000) + r.range(0, oi), _ => oi + r.range(0, oi) };
            let (rl, rs) = (paper(&mut r), paper(&mut r));
            let rate = if i % 5 == 0 { 0 } else { r.range(0, 1_000) as i64 - 500 };
            let mkt = sc.w.mkt(k.m);
            set_premium(sc, &k, rate);
            let mut a = sc.w.svm.get_account(&mkt).unwrap();
            for (off, v) in [(MKT_OI_LONG, oi), (MKT_OI_SHORT, oi), (MKT_RAW_BASIS_LONG, rl), (MKT_RAW_BASIS_SHORT, rs)] { a.data[off..off + 8].copy_from_slice(&v.to_le_bytes()); }
            sc.w.svm.set_account(mkt, a).unwrap();
            let w = |sc: &Scenario, o: usize| sc.w.mkt_u64(m, o) as i64 as i128;
            let o = oi as i128;
            // what a side with `raw` paper units gains from `x` K units in one update: down is rounded up, up is rounded down
            let side = |raw: i128, x: i128| if raw <= o { x * o } else if x >= 0 { x * o / raw * raw } else { -((-x * o + raw - 1) / raw * raw) };
            for _ in 0..12 {
                let (p0, l0, s0) = (w(sc, MKT_MARK_PRICE), w(sc, MKT_K_LONG), w(sc, MKT_K_SHORT));
                let gap = match r.range(0, 3) { 0 => 1, 1 => r.range(2, 60), 2 => r.range(60, 3_000), _ => r.range(3_000, 60_000) };
                k.price = match r.range(0, 2) { 0 => p0 as u64, 1 => (p0 as u64 + r.range(0, p0 as u64 / 500)).saturating_sub(p0 as u64 / 1_000), _ => price * r.range(9_800, 10_200) / 10_000 };
                sc.w.warp(gap);
                crank(sc, &k);
                let mv = (w(sc, MKT_MARK_PRICE) - p0) * 10_000;
                let up = [(w(sc, MKT_K_LONG) - l0) * (rl as i128).max(o), (w(sc, MKT_K_SHORT) - s0) * (rs as i128).max(o)]; // gains, times open interest
                let (rl, rs) = (rl as i128, rs as i128);
                n += 1; moved += (mv != 0) as u64;
                let mut fail = |b: usize, t: String| { bad[b] += 1; if first.is_empty() { first = format!("setting {i}, ${}, {rl}:{rs} on {oi}, rate {rate}, step {max_move}, gap {gap}, move {}: {t}", price as f64 / 1e6, mv / 10_000); } };
                if rate == 0 {
                    for (raw, exact, got) in [(rl, mv * o, up[0]), (rs, -mv * o, up[1])] {
                        let lost = exact - got;
                        if raw > o { slip = slip.max(lost as f64 / raw as f64); }
                        if lost < 0 || (raw <= o && lost != 0) || (raw > o && lost >= raw) { fail(0, format!("price rounding {lost}")); }
                    }
                    continue;
                }
                let (pr, rr, pm, pu, ru) = if rate > 0 { (rl, rs, mv, up[0], up[1]) } else { (rs, rl, -mv, up[1], up[0]) };
                let (dp, dg) = (side(pr, pm) - pu, ru - side(rr, -pm));
                let step = p0 * max_move as i128 / if gap == 1 { 20_000 } else { 10_000 };
                let due = (p0 * rate.abs() as i128 * gap as i128 * o) as f64 / 7_200_000.0;
                let room = (step / 2 * 10_000 * o) as f64; // half of the largest step, in whole price units: 0 where the step is under 2
                let owed = due.min(room);
                let red = |x: i128| if x > o { x } else { 0 };
                paid_n += (dp > 0) as u64; half += (due > room) as u64;
                if dp as f64 > due * (1.0 + 1e-12) { fail(1, format!("{dp} charged, {due} due")); }
                if dp > 0 && dg <= 0 { fail(2, format!("{dp} charged, {dg} arrives")); }
                if dp as f64 > room { fail(3, format!("{dp} charged, half of the step is {room}")); }
                let c = (owed - dp as f64) / (red(pr) * (1 + (mv != 0) as i128) + red(rr) + 2 * o) as f64;
                let g = (dp - dg) as f64 / (rr.max(o) + o) as f64;
                cut = cut.max(c); kept = kept.max(g);
                if c >= 1.0 { fail(4, format!("{dp} charged of {owed}, {c:.3} of the bound")); }
                if g >= 1.0 { fail(5, format!("{dp} charged, {dg} arrives, {g:.3} of the bound")); }
            }
        }
        println!("[limit 9] {n} random updates, {moved} move the price, {paid_n} charge, {half} are cut to half of the step; not charged at most {cut:.3} of the bound, kept at most {kept:.3}, price rounding at most {slip:.3} per paper unit; first failure: {first}");
        sc.expect("the settings reach every case", n == 4_800 && moved > 1_500 && paid_n > 1_500 && half > 100, format!("{n}, {moved}, {paid_n}, {half}"));
        sc.expect_eq("updates outside limit 9: (price rounding, more than due, charged for nothing, over half of the step, charged too little, kept too much)", bad, [0; 6]);
        doc_says(sc, "no side pays more than what is due because of it, and nothing is charged while the other side gets nothing.");
        doc_says(sc, "the payer is charged less than what is due (after limit 5) by up to one per paper unit of each reduced side plus two per unit of open interest, and one more per paper unit of the payer when the price moves; the other side gets less than what is paid by up to one per paper unit it holds plus one per unit of its open interest.");
        doc_says(sc, "Core also rounds each price move against a reduced side, by less than one per paper unit, with or without funding.");
    });
}

/// Limit 9, the table of the document: rate at the cap of 5 bps, 900 slots. Each line is written here from the run and must be in the document. Shares are rounded down.
#[test]
fn limit_9_table() {
    run("limit-9-table", file!(), Expect::Pass, NEEDS, |sc| {
        sc.w.auto_check = false;
        let mut lines = vec![];
        for (price, name, oi, rl, rs, pays, gets, every, jump) in [
            (SOL, "$58", 1u64, 10u64, 1u64, "1/10", "whole", 1u64, 0u64), (SOL, "$58", 1, 1_000, 1, "1/1,000", "whole", 1, 0), (SOL, "$58", 1, 806, 1, "1/806", "whole", 1, 0),
            (SOL, "$58", 1, 100, 100, "1/100", "1/100", 1, 0), (SOL, "$58", 1, 99, 100, "1/99", "1/100", 1, 0), (SOL, "$58", 1, 999, 1_000, "1/999", "1/1,000", 1, 0), (SOL, "$58", 10, 19, 10, "10/19", "whole", 1, 0),
            (1_000_000, "$1", 10, 19, 10, "10/19", "whole", 1, 0), (1_000_000, "$1", 10, 10, 19, "whole", "10/19", 1, 0),
            (890_000, "$0.89", 1, 10, 1, "1/10", "whole", 1, 0), (143_999, "$0.143999", 1, 10, 1, "1/10", "whole", 1, 0), (95_000, "$0.095", 10, 19, 33, "10/19", "10/33", 1, 0),
            (50_000, "$0.05", 10, 19, 10, "10/19", "whole", 1, 0), (50_000, "$0.05", 10, 19, 10, "10/19", "whole", 1, 6), (50_000, "$0.05", 10, 29, 11, "10/29", "10/11", 1, 0),
            (18_000, "$0.018", 10_000, 10_000, 10_000, "whole", "whole", 1, 0), (18_000, "$0.018", 10_000, 10_001, 10_000, "10,000/10,001", "whole", 1, 0),
            (17_700, "$0.0177", 1, 10, 1, "1/10", "whole", 30, 0), (17_700, "$0.0177", 10, 19, 10, "10/19", "whole", 5, 0), (17_700, "$0.0177", 10, 10, 19, "whole", "10/19", 5, 0),
            (17_700, "$0.0177", 10, 19, 10, "10/19", "whole", 30, 0), (17_700, "$0.0177", 10, 10, 19, "whole", "10/19", 30, 0),
        ] {
            let mut k = market(sc, price, 100, pack(0, 0, 5, 0), 0);
            set_premium(sc, &k, 500);
            let mkt = sc.w.mkt(k.m);
            let mut a = sc.w.svm.get_account(&mkt).unwrap();
            let unit = if oi > 1_000 { POS_SCALE / 1_000 } else { POS_SCALE };
            for (off, v) in [(MKT_OI_LONG, oi), (MKT_OI_SHORT, oi), (MKT_RAW_BASIS_LONG, rl), (MKT_RAW_BASIS_SHORT, rs)] {
                a.data[off..off + 8].copy_from_slice(&(v * unit).to_le_bytes());
            }
            sc.w.svm.set_account(mkt, a).unwrap();
            // what a side with `raw` paper units gains from a price move of `x` K units alone: Core rounds it down per paper unit
            let side = |raw: u64, x: i128| if raw <= oi { x * oi as i128 } else { (x * oi as i128).div_euclid(raw as i128) * raw as i128 };
            let w = |sc: &Scenario, o: usize| sc.w.mkt_u64(k.m, o) as i64 as i128;
            let (mut p, mut g, mut cap) = (0i128, 0i128, 0i128); // cap: times 7,200,000, not rounded
            for i in 0..900 / every {
                let (p0, l0, s0) = (w(sc, MKT_MARK_PRICE), w(sc, MKT_K_LONG), w(sc, MKT_K_SHORT));
                k.price = if jump > 0 && i % 2 == 0 { price + price * jump / 10_000 } else { price };
                sc.w.warp(every);
                crank(sc, &k);
                let mv = (w(sc, MKT_MARK_PRICE) - p0) * 10_000;
                p += side(rl, mv) - (w(sc, MKT_K_LONG) - l0) * rl as i128;
                g += (w(sc, MKT_K_SHORT) - s0) * rs as i128 - side(rs, -mv);
                cap += p0 * 500 * oi as i128 * every as i128;
            }
            let share = |a: i128, b: i128| if b == 0 { "-".to_string() } else { format!("{}.{}%", a * 1_000 / b / 10, a * 1_000 / b % 10) };
            let line = format!("| {name} | {pays} | {gets} | {every} | {} | {} | {} |", if jump > 0 { format!("{jump} bp") } else { "no".into() }, share(p * 7_200_000, cap), share(g, p));
            lines.push(line);
        }
        table_is(sc, "limit 9 table", &lines);
    });
}

/// Open interest 0 with positions left on paper, as after a bankruptcy that took all of it: the crank still lands, the price moves on and nobody is charged.
#[test]
fn a_wiped_out_market_keeps_its_price() {
    run("adapter-wiped-out", file!(), Expect::Pass, NEEDS, |sc| {
        sc.w.auto_check = false;
        for (prem, rl, rs) in [(500i64, 10u64, 0u64), (500, 0, 10), (500, 19, 10), (-500, 10, 0), (-500, 0, 10), (-500, 10, 19)] {
            let mut k = market(sc, SOL, 100, pack(0, 0, 5, 0), 0);
            set_premium(sc, &k, prem);
            let mkt = sc.w.mkt(k.m);
            let mut a = sc.w.svm.get_account(&mkt).unwrap();
            for (off, v) in [(MKT_OI_LONG, 0), (MKT_OI_SHORT, 0), (MKT_RAW_BASIS_LONG, rl), (MKT_RAW_BASIS_SHORT, rs)] {
                a.data[off..off + 8].copy_from_slice(&(v * POS_SCALE).to_le_bytes());
            }
            sc.w.svm.set_account(mkt, a).unwrap();
            let m = k.m;
            let sides = |sc: &Scenario| [(rl, MKT_K_LONG), (rs, MKT_K_SHORT)].map(|(r, o)| if r > 0 { sc.w.mkt_u64(m, o) } else { 0 });
            let before = sides(sc);
            for i in 1..=300u64 {
                k.price = SOL + 58_000 * i;
                sc.w.warp(30);
                crank(sc, &k);
            }
            sc.expect_eq(&format!("premium {prem}, {rl}:{rs} on 0: the mark follows"), sc.w.mkt_u64(m, MKT_MARK_PRICE), k.price);
            sc.expect_eq(&format!("premium {prem}, {rl}:{rs} on 0: no position gains or loses"), sides(sc), before);
        }
    });
}
