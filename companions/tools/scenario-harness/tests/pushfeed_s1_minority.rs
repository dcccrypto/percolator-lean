//! S1 dishonest minority: N=5, k=3, keys 3 and 4 post far-off prices and band-edge prices with the maximum allowed conf for
//! 300 rounds while keys 0..2 post honest prices (random order every round). After every write: with all three honest posts
//! counted (2f < |F|) the record lies between the honest prices (PF2); otherwise it is within the band of an honest counted
//! price (PF3); always conf*1e8 <= confCap*(1e4+band)*price (PF13), Toly's adapter with maxConfBps 101 accepts it (PF13b),
//! and the record equals the model mirror. S1b pins the PF3 case explicitly (one honest key missing): the record can be
//! outside the honest range, which the brief's S1 wording ("always between honest prices") does not allow.
use scenario_harness::addons::pushfeed::*;
use scenario_harness::core::MarketParams;
use scenario_harness::scenario::{run, Expect};

const P: u64 = 1_000_000;
pub const S1_SEED: u64 = 0x5331_2026_1222_0001;

#[test]
fn pushfeed_s1_dishonest_minority() {
    require_elf();
    run("pushfeed-s1-minority", file!(), Expect::Pass, NEEDS_ADAPTER, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(50);
        let tag = tag_of(&pol);
        let p = Params::with_k(3); // band 50, cap 50
        let set = s.new_set(&mut sc.w, &p, 5);
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        let am = AdapterMarket::deploy(&mut sc.w, f, MarketParams::default(), 150, 101);
        let mut rng = Rng(S1_SEED);
        let mut base: u64 = 100 * P;
        let (mut writes, mut pf2_rows, mut pf3_rows, mut cranks) = (0u64, 0u64, 0u64, 0u64);
        let mut bad: Vec<String> = vec![];
        let mut outside_band_attacks = 0u64;
        for round in 0..300u64 {
            let sl = 50_000 + 3 * round;
            sc.w.set_slot(sl);
            // base walks by up to 5 bps per round
            let step = base * rng.range(0, 5) / 10_000;
            base = if rng.chance(50) { base + step } else { base - step };
            let mut order: Vec<usize> = (0..5).collect();
            for i in (1..5).rev() {
                let j = rng.range(0, i as u64) as usize;
                order.swap(i, j);
            }
            let wrote_before = s.feed_state(&sc.w, &f).agg_count;
            for ki in order {
                let price = if ki < 3 {
                    let n = base * rng.range(0, 5) / 10_000; // honest noise up to 5 bps
                    if rng.chance(50) { base + n } else { base - n }
                } else {
                    match rng.range(0, 5) {
                        0 => base * 3 / 2,
                        1 => base * 6 / 10,
                        2 => base + base * 49 / 10_000,
                        3 => base - base * 49 / 10_000,
                        4 => MAX_PRICE,
                        _ => 1,
                    }
                };
                if ki >= 3 && !within(p.band_bps, base, price) {
                    outside_band_attacks += 1;
                }
                let conf = if ki >= 3 { price * p.conf_cap_bps / 10_000 } else { rng.range(0, price * p.conf_cap_bps / 10_000) };
                let before = s.feed_state(&sc.w, &f);
                let ss = s.set_state(&sc.w, &set.set);
                let (nsl, ts) = now(&sc.w);
                let e = Entry { feed: f, price, conf, pub_time: ts, tag };
                let r = s.post(&mut sc.w, &set, ki, &[e]);
                if let Err(x) = r {
                    bad.push(format!("round {round} k{ki}: post reverted {:?}", x.code));
                    continue;
                }
                let mut posts = before.posts.clone();
                posts[ki] = PostRec { price, conf, pub_time: ts, post_slot: nsl, gen: 1 };
                let want = aggregate(&ss.params, nsl, ts, &ss.keys, &posts, before.publish_slot);
                let after = s.feed_state(&sc.w, &f);
                let got = if after.agg_count > before.agg_count { Some((after.price, after.conf, after.publish_slot)) } else { None };
                if got != want {
                    bad.push(format!("round {round} k{ki} price {price}: mirror {want:?} chain {got:?}"));
                }
                if let Some((pr, cf, _)) = got {
                    writes += 1;
                    let honest: Vec<u64> = (0..3).filter(|i| counts(&ss.params, nsl, ts, &ss.keys[*i], &posts[*i])).map(|i| posts[i].price).collect();
                    let n_f = (0..5).filter(|i| counts(&ss.params, nsl, ts, &ss.keys[*i], &posts[*i])).count();
                    if honest.len() == 3 && 2 * 2 < n_f {
                        pf2_rows += 1;
                        let (lo, hi) = (*honest.iter().min().unwrap(), *honest.iter().max().unwrap());
                        if pr < lo || pr > hi {
                            bad.push(format!("PF2 round {round}: price {pr} outside honest [{lo}, {hi}]"));
                        }
                    } else {
                        pf3_rows += 1;
                        if !honest.iter().any(|h| within(p.band_bps, pr, *h)) {
                            bad.push(format!("PF3 round {round}: price {pr} not within band of an honest price {honest:?}"));
                        }
                    }
                    let lhs = cf as u128 * 100_000_000;
                    let rhs = p.conf_cap_bps as u128 * (10_000 + p.band_bps as u128) * pr as u128;
                    if lhs > rhs {
                        bad.push(format!("PF13 round {round}: conf {cf} price {pr}"));
                    }
                }
            }
            if s.feed_state(&sc.w, &f).agg_count > wrote_before {
                sc.w.set_slot(sl + 1);
                cranks += 1;
                if let Err(x) = am.crank(&mut sc.w) {
                    bad.push(format!("round {round}: adapter (maxConfBps 101) refused the record: {:?}", x.code));
                }
            }
        }
        sc.note(format!("S1 seed {S1_SEED:#x}: 300 rounds, {writes} writes ({pf2_rows} with all honest counted, {pf3_rows} warm-up/partial), {cranks} adapter cranks, {outside_band_attacks} attacker posts outside the band"));
        println!("PUSHFEED-S1 seed={S1_SEED:#x} writes={writes} pf2={pf2_rows} pf3={pf3_rows} cranks={cranks} attacks_outside_band={outside_band_attacks}");
        sc.expect_eq("S1a every write: mirror == chain, PF2 (all honest counted) / PF3 (otherwise), PF13 conf bound, adapter maxConfBps 101 accepts", bad.clone(), vec![]);
        sc.expect("S1a non-vacuous: >= 250 PF2 writes and >= 250 adapter cranks", pf2_rows >= 250 && cranks >= 250, format!("pf2 {pf2_rows} cranks {cranks}"));

        // S1b: one honest key missing (|F| = 4 = 2f): the record may leave the honest range, within the band (PF3)
        let set_b = s.new_set(&mut sc.w, &p, 5);
        let fb = s.new_feed(&mut sc.w, &set_b.set, &pol);
        sc.w.set_slot(60_000);
        for (ki, price) in [(0usize, 100 * P), (1, 100_200_000), (3, 99_700_000), (4, 99_700_000)] {
            let e = s.entry(&sc.w, fb, price, 0, &pol);
            let _ = s.post(&mut sc.w, &set_b, ki, &[e]);
        }
        let fs = s.feed_state(&sc.w, &fb);
        sc.expect_eq("S1b honest 100.0 / 100.2 (key 2 silent), attackers 99.7 x2: record 99.7e6, below the honest range", fs.record(), (MAGIC_FEED, 99_700_000, 0, 60_000));
        sc.expect("S1b PF3 holds: 99.7 within 50 bps of honest 100.0", within(p.band_bps, 99_700_000, 100 * P), String::new());
    });
}
