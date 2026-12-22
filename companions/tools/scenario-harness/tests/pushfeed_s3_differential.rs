//! S3 differential: 300 seeds (fixed base seed, recorded below and in the report) of random sets (N 3..8, every valid k,
//! random canon params), random batches (valid, outlier, zero / too-high price, over-cap conf, old / future pubTime, wrong
//! tag, same-slot reposts, replays), a clock whose slot and unix time advance independently, RemoveKey and pause / unpause.
//! After every action the whole on-chain feed state (record, posts, aggCount, lastAggSlot, paused) and the set's keys must
//! equal the Rust mirror (model `aggregate` + the SPEC §4 entry checks), and the EVT_SKIP codes must equal the mirror's.
use scenario_harness::addons::pushfeed::*;
use scenario_harness::scenario::{run, Expect};
use solana_address::Address;
use solana_signer::Signer;

pub const S3_SEED: u64 = 0x5046_5333_2026_1222;
const SEEDS: u64 = 300;
const STEPS: usize = 40;

#[derive(Default, Debug)]
struct Stats {
    posts: u64,
    entries: u64,
    stored: u64,
    skip: [u64; 8],
    writes: u64,
    removed_posts: u64,
    removes: u64,
    pauses: u64,
    unpauses: u64,
    multi_fault: u64,
}

#[test]
fn pushfeed_s3_differential() {
    require_elf();
    run("pushfeed-s3-differential", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let mut st = Stats::default();
        let mut mismatches: Vec<String> = vec![];
        let (mut slot, mut ts) = (1_000u64, 1_900_000_000u64);
        for seed in 0..SEEDS {
            let mut rng = Rng(S3_SEED ^ seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let n = rng.range(3, 8) as usize;
            let ks: Vec<u64> = (2..n as u64).filter(|k| 2 * k > n as u64).collect();
            let k = ks[rng.range(0, ks.len() as u64 - 1) as usize];
            let p = Params {
                k,
                max_age_slots: rng.range(50, 100),
                max_age_secs: rng.range(20, 60),
                max_future_secs: rng.range(0, 30),
                band_bps: rng.range(10, 100),
                conf_cap_bps: rng.range(10, 100),
            };
            slot += 10;
            ts += 10;
            set_clock(&mut sc.w, slot, ts as i64);
            let set = s.new_set(&mut sc.w, &p, n);
            let pols = [policy(seed as u8), policy(seed as u8 ^ 0x5a)];
            let feeds: Vec<Address> = pols.iter().map(|pl| s.new_feed(&mut sc.w, &set.set, pl)).collect();
            let mut exp: Vec<FeedState> = feeds.iter().map(|f| s.feed_state(&sc.w, f)).collect();
            let mut keys = s.set_state(&sc.w, &set.set).keys;
            let base = rng.range(1_000_000, 100_000_000_000);
            let mut seed_bad = false;
            for step in 0..STEPS {
                let ds = match rng.range(0, 9) {
                    0 | 1 => 0,
                    2..=7 => rng.range(1, 5),
                    _ => rng.range(6, 120),
                };
                slot += ds;
                ts += rng.range(0, ds / 2 + 3);
                set_clock(&mut sc.w, slot, ts as i64);
                let act = rng.range(0, 99);
                if act < 94 {
                    let ki = rng.range(0, n as u64 - 1) as usize;
                    let nb = rng.range(1, 2) as usize;
                    let first = rng.range(0, 1) as usize;
                    let idxs: Vec<usize> = if nb == 1 { vec![first] } else { vec![first, 1 - first] };
                    let mut entries = vec![];
                    for &fi in &idxs {
                        let band = p.band_bps;
                        let mut price = match rng.range(0, 99) {
                            0..=2 => 0,
                            3..=4 => MAX_PRICE + 1,
                            5..=14 => if rng.chance(50) { base + base * 5 / 100 } else { base - base * 5 / 100 },
                            15..=24 => {
                                let d = base * rng.range(band, band * 2) / 10_000;
                                if rng.chance(50) { base + d } else { base - d }
                            }
                            _ => {
                                let d = base * rng.range(0, band / 2) / 10_000;
                                if rng.chance(50) { base + d } else { base - d }
                            }
                        };
                        if price > MAX_PRICE + 1 {
                            price = MAX_PRICE;
                        }
                        let capc = ((price as u128 * p.conf_cap_bps as u128) / 10_000) as u64;
                        let conf = rng.range(0, capc + capc / 10 + 1);
                        let pub_time = if rng.chance(8) { ts + rng.range(0, p.max_future_secs + 5) } else { ts.saturating_sub(rng.range(0, p.max_age_secs + 5)) };
                        let tag = if rng.chance(95) { tag_of(&pols[fi]) } else { tag_of(&pols[fi]) ^ 0x100 };
                        entries.push(Entry { feed: feeds[fi], price, conf, pub_time, tag });
                    }
                    let r = s.post(&mut sc.w, &set, ki, &entries);
                    if keys[ki].live == 0 {
                        st.removed_posts += 1;
                        match r {
                            Err(e) if e.code == Some(pferr::NOT_PUSHER) => {}
                            other => {
                                mismatches.push(format!("seed {seed} step {step}: removed key {ki} post: want 1306, got {:?}", other.map(|_| ()).map_err(|e| e.code)));
                                seed_bad = true;
                            }
                        }
                    } else {
                        st.posts += 1;
                        let t = match r {
                            Ok(t) => t,
                            Err(e) => {
                                mismatches.push(format!("seed {seed} step {step}: post reverted {:?} {} entries {entries:?}", e.code, e.text));
                                break;
                            }
                        };
                        let mut want_skips = vec![];
                        for (j, e) in entries.iter().enumerate() {
                            st.entries += 1;
                            let fi = idxs[j];
                            let fs = &mut exp[fi];
                            let faults = entry_faults(&p, slot, ts, keys[ki].gen, &fs.posts[ki], e.price, e.conf, e.pub_time, e.tag, tag_of(&fs.policy));
                            if let Some(c) = faults.first() {
                                st.skip[*c as usize] += 1;
                                if faults.len() > 1 {
                                    st.multi_fault += 1;
                                }
                                want_skips.push((ki as u64, *c));
                                continue;
                            }
                            st.stored += 1;
                            fs.posts[ki] = PostRec { price: e.price, conf: e.conf, pub_time: e.pub_time, post_slot: slot, gen: keys[ki].gen };
                            if fs.paused == 0 {
                                if let Some((pr, cf, ps)) = aggregate(&p, slot, ts, &keys, &fs.posts, fs.publish_slot) {
                                    st.writes += 1;
                                    fs.price = pr;
                                    fs.conf = cf;
                                    fs.publish_slot = ps;
                                    fs.last_agg_slot = slot;
                                    fs.agg_count += 1;
                                }
                            }
                        }
                        let got_skips: Vec<(u64, u64)> = skips(&t).iter().map(|x| (x.0, x.1)).collect();
                        if got_skips != want_skips {
                            mismatches.push(format!("seed {seed} step {step}: skips chain {got_skips:?} mirror {want_skips:?} entries {entries:?} clock ({slot}, {ts})"));
                            seed_bad = true;
                        }
                    }
                } else if act < 96 {
                    let live: Vec<usize> = (0..n).filter(|i| keys[*i].live == 1).collect();
                    if live.is_empty() {
                        continue;
                    }
                    let ki = live[rng.range(0, live.len() as u64 - 1) as usize];
                    let r = s.send_guardian(&mut sc.w, ix_remove_key(s.prog, set.set, s.guardian.pubkey(), ki as u8));
                    if r.is_err() {
                        mismatches.push(format!("seed {seed} step {step}: RemoveKey {ki} refused"));
                        seed_bad = true;
                    }
                    st.removes += 1;
                    keys[ki].live = 0;
                    keys[ki].gen += 1;
                } else {
                    let fi = rng.range(0, 1) as usize;
                    let on = if exp[fi].paused == 0 { 1u8 } else { 0u8 };
                    let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &[feeds[fi]], on));
                    if r.is_err() {
                        mismatches.push(format!("seed {seed} step {step}: SetPause refused"));
                        seed_bad = true;
                    }
                    exp[fi].paused = on;
                    if on == 1 {
                        exp[fi].price = 0;
                        exp[fi].publish_slot = 0;
                        st.pauses += 1;
                    } else {
                        st.unpauses += 1;
                    }
                }
                for (fi, f) in feeds.iter().enumerate() {
                    let got = s.feed_state(&sc.w, f);
                    if got != exp[fi] {
                        mismatches.push(format!("seed {seed} step {step} feed {fi}: chain {:?} posts {:?} / mirror {:?} posts {:?} (params {p:?}, clock ({slot}, {ts}))",
                            (got.record(), got.agg_count, got.last_agg_slot, got.paused), got.posts, (exp[fi].record(), exp[fi].agg_count, exp[fi].last_agg_slot, exp[fi].paused), exp[fi].posts));
                        seed_bad = true;
                    }
                }
                let ck = s.set_state(&sc.w, &set.set).keys;
                if ck != keys {
                    mismatches.push(format!("seed {seed} step {step}: set keys differ"));
                    seed_bad = true;
                }
                if seed_bad {
                    break;
                }
            }
        }
        println!("PUSHFEED-S3 base_seed={S3_SEED:#x} seeds={SEEDS} steps={STEPS} {st:?}");
        sc.note(format!("S3 base seed {S3_SEED:#x}, {SEEDS} seeds x {STEPS} steps: {st:?}"));
        mismatches.truncate(5);
        sc.expect_eq("S3a on-chain feed state, set keys and EVT_SKIP codes == mirror after every action of every seed", mismatches, vec![]);
        let every_skip = (1..=7).all(|c| st.skip[c] > 0);
        sc.expect("S3b non-vacuous: every skip code 1..7 seen, writes, no-writes, removed-key refusals, pauses", every_skip && st.writes > 500 && st.stored > st.writes && st.removed_posts > 0 && st.pauses > 0,
            format!("{st:?}"));
    });
}
