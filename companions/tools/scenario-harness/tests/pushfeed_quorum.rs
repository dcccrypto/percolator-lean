//! PushFeed aggregation (I1): quorum, lower median, band set, conf = lower median of the agreeing confs, publishSlot =
//! max(prev, min postSlot of the agreeing posts). SPEC §15 Q1 Q2 Q3 Q12. Each row asserts the exact record words and that
//! the Rust model mirror (`aggregate`) predicts the same.
use scenario_harness::addons::pushfeed::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;

const P: u64 = 1_000_000; // 1e6 = $1 at E6

/// Post one entry (pubTime = now, tag of `pol`) for `feed` as key `ki`, check the mirror agrees with the record after it.
fn post1(sc: &mut Scenario, s: &PfStack, set: &PfSet, ki: usize, feed: Address, pol: &[u8; 32], price: u64, conf: u64, row: &str) -> Option<Sent> {
    let e = s.entry(&sc.w, feed, price, conf, pol);
    let before = s.feed_state(&sc.w, &feed);
    let r = s.post(&mut sc.w, set, ki, &[e]);
    let sent = landed(sc, &format!("{row} post k{ki} {price}"), r)?;
    // model: the post is stored, then aggregate over the stored posts with prev = the record's publishSlot before
    let ss = s.set_state(&sc.w, &set.set);
    let mut posts = before.posts.clone();
    let (sl, ts) = now(&sc.w);
    posts[ki] = PostRec { price, conf, pub_time: e.pub_time, post_slot: sl, gen: ss.keys[ki].gen };
    let want = aggregate(&ss.params, sl, ts, &ss.keys, &posts, before.publish_slot);
    let after = s.feed_state(&sc.w, &feed);
    let got = if after.agg_count > before.agg_count { Some((after.price, after.conf, after.publish_slot)) } else { None };
    sc.expect_eq(&format!("{row} mirror == chain (k{ki})"), got, want);
    Some(sent)
}

#[test]
fn pushfeed_q1_quorum() {
    require_elf();
    run("pushfeed-q1-quorum", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(1);
        // N=3, k=2
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(1_000);
        let sent = post1(sc, &s, &set, 0, feed, &pol, 100 * P, 10_000, "Q1a");
        if let Some(t) = sent {
            sc.expect_eq("Q1a EVT_POST (k0, B 1, written 0, slot 1000)", post_evt(&t), Some((0, 1, 0, 1_000)));
            sc.expect_eq("Q1a no EVT_AGG", aggs(&t).len(), 0);
        }
        let fs = s.feed_state(&sc.w, &feed);
        sc.expect_eq("Q1a k-1 = 1 post: record unchanged (FEED, 0, 0, 0), aggCount 0", (fs.record(), fs.agg_count), ((MAGIC_FEED, 0, 0, 0), 0));
        let ts0 = now(&sc.w).1;
        sc.expect_eq("Q1a post stored at index 0 with gen 1 and the landing slot", fs.posts[0], PostRec { price: 100 * P, conf: 10_000, pub_time: ts0, post_slot: 1_000, gen: 1 });
        sc.w.set_slot(1_001);
        let sent = post1(sc, &s, &set, 1, feed, &pol, 100_200_000, 20_000, "Q1b");
        let fs = s.feed_state(&sc.w, &feed);
        sc.expect_eq("Q1b k = 2 agreeing posts: record = (FEED, lower median 100.0, conf 10000, publishSlot min 1000)", fs.record(), (MAGIC_FEED, 100 * P, 10_000, 1_000));
        sc.expect_eq("Q1b aggCount 1, lastAggSlot 1001", (fs.agg_count, fs.last_agg_slot), (1, 1_001));
        if let Some(t) = sent {
            sc.expect_eq("Q1b EVT_AGG (price, conf, publishSlot, aggCount)", aggs(&t), vec![(100 * P, 10_000, 1_000, 1)]);
            sc.expect_eq("Q1b EVT_POST written 1", post_evt(&t).map(|e| e.2), Some(1));
        }

        // N=5, k=3: two posts no write, the third writes
        let set5 = s.new_set(&mut sc.w, &Params::with_k(3), 5);
        let f5 = s.new_feed(&mut sc.w, &set5.set, &pol);
        sc.w.set_slot(1_100);
        post1(sc, &s, &set5, 3, f5, &pol, 50 * P, 0, "Q1c");
        post1(sc, &s, &set5, 1, f5, &pol, 50_100_000, 0, "Q1c");
        sc.expect_eq("Q1c N=5 k=3: 2 posts, no write", s.feed_state(&sc.w, &f5).record(), (MAGIC_FEED, 0, 0, 0));
        sc.w.set_slot(1_101);
        post1(sc, &s, &set5, 4, f5, &pol, 49_900_000, 4_000, "Q1d");
        let fs = s.feed_state(&sc.w, &f5);
        sc.expect_eq("Q1d third post writes: lower median 50.0, conf median of (0,0,4000) = 0, publishSlot 1100", fs.record(), (MAGIC_FEED, 50 * P, 0, 1_100));
    });
}

#[test]
fn pushfeed_q2_outlier_band() {
    require_elf();
    run("pushfeed-q2-outlier", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(2);
        let set = s.new_set(&mut sc.w, &Params::with_k(3), 5); // band 50 bps
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(2_000);
        post1(sc, &s, &set, 4, feed, &pol, 101 * P, 1_000, "Q2a"); // outlier, 100 bps above, earliest slot
        sc.w.set_slot(2_001);
        post1(sc, &s, &set, 0, feed, &pol, 100 * P, 5_000, "Q2a");
        post1(sc, &s, &set, 1, feed, &pol, 100_100_000, 3_000, "Q2a");
        sc.expect_eq("Q2a 3 posts (outlier among them): F=3, A=2 < k, no write", s.feed_state(&sc.w, &feed).agg_count, 0);
        sc.w.set_slot(2_002);
        post1(sc, &s, &set, 2, feed, &pol, 99_900_000, 4_000, "Q2b");
        let fs = s.feed_state(&sc.w, &feed);
        sc.expect_eq("Q2b F=4: m = 100.0, outlier 101.0 outside the band, A = 3: conf = median(5000,3000,4000) = 4000, publishSlot = 2001 (outlier's 2000 not counted)",
            fs.record(), (MAGIC_FEED, 100 * P, 4_000, 2_001));
        sc.w.set_slot(2_003);
        post1(sc, &s, &set, 3, feed, &pol, 100_050_000, 2_000, "Q2c");
        let fs = s.feed_state(&sc.w, &feed);
        sc.expect_eq("Q2c F=5: m = 100.05, outlier still out, A = 4: conf = lower median(5000,3000,4000,2000) = 3000, publishSlot max(2001, 2001)",
            fs.record(), (MAGIC_FEED, 100_050_000, 3_000, 2_001));
        sc.expect_eq("Q2c aggCount 2", fs.agg_count, 2);
    });
}

#[test]
fn pushfeed_q3_disagreement() {
    require_elf();
    run("pushfeed-q3-disagreement", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(3);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(3_000);
        post1(sc, &s, &set, 0, feed, &pol, 100 * P, 0, "Q3a");
        post1(sc, &s, &set, 1, feed, &pol, 101 * P, 0, "Q3a");
        sc.expect_eq("Q3a 100 vs 101 (100 bps > band 50): no write", s.feed_state(&sc.w, &feed).record(), (MAGIC_FEED, 0, 0, 0));
        sc.w.set_slot(3_001);
        post1(sc, &s, &set, 2, feed, &pol, 102 * P, 0, "Q3b");
        let fs = s.feed_state(&sc.w, &feed);
        sc.expect_eq("Q3b 100/101/102: m = 101, A = {101} < k: no write, aggCount 0", (fs.record(), fs.agg_count), ((MAGIC_FEED, 0, 0, 0), 0));
        // agreement restored: the record is written once two agree again, and a later disagreement leaves it unchanged
        sc.w.set_slot(3_002);
        post1(sc, &s, &set, 0, feed, &pol, 101_200_000, 0, "Q3c");
        let fs = s.feed_state(&sc.w, &feed);
        sc.expect_eq("Q3c 101.2/101/102: m = 101.2, A = {101.2, 101} -> write (101.2, 0, min slot 3000)", fs.record(), (MAGIC_FEED, 101_200_000, 0, 3_000));
        sc.w.set_slot(3_003);
        post1(sc, &s, &set, 1, feed, &pol, 90 * P, 0, "Q3d");
        post1(sc, &s, &set, 2, feed, &pol, 110 * P, 0, "Q3d");
        let fs2 = s.feed_state(&sc.w, &feed);
        sc.expect_eq("Q3d 101.2/90/110: m = 101.2, A = 1: record and aggCount unchanged", (fs2.record(), fs2.agg_count), (fs.record(), fs.agg_count));
    });
}

#[test]
fn pushfeed_q12_publish_slot_monotone() {
    require_elf();
    run("pushfeed-q12-m7", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(12);
        let set = s.new_set(&mut sc.w, &Params::with_k(3), 5);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(3_000);
        post1(sc, &s, &set, 0, feed, &pol, 110 * P, 0, "Q12a");
        sc.w.set_slot(3_010);
        post1(sc, &s, &set, 1, feed, &pol, 100 * P, 0, "Q12a");
        post1(sc, &s, &set, 2, feed, &pol, 100 * P, 0, "Q12a");
        sc.w.set_slot(3_012);
        post1(sc, &s, &set, 3, feed, &pol, 100 * P, 0, "Q12a");
        sc.expect_eq("Q12a 110@3000, 100@3010 x2, 100@3012: m 100, A excludes the 3000 post -> publishSlot 3010", s.feed_state(&sc.w, &feed).record(), (MAGIC_FEED, 100 * P, 0, 3_010));
        sc.w.set_slot(3_020);
        post1(sc, &s, &set, 1, feed, &pol, 110 * P, 0, "Q12b");
        sc.expect_eq("Q12b k1 -> 110: m 100, A = 2: no write", s.feed_state(&sc.w, &feed).record(), (MAGIC_FEED, 100 * P, 0, 3_010));
        post1(sc, &s, &set, 2, feed, &pol, 110 * P, 0, "Q12c");
        let fs = s.feed_state(&sc.w, &feed);
        sc.expect_eq("Q12c k2 -> 110: m 110, A = {110@3000, 110@3020, 110@3020}: min slot 3000 < prev 3010 -> publishSlot stays 3010 (M7)",
            fs.record(), (MAGIC_FEED, 110 * P, 0, 3_010));
        sc.expect("Q12d without M7 the slot would have gone back to 3000", aggregate(&s.set_state(&sc.w, &set.set).params, 3_020, now(&sc.w).1, &s.set_state(&sc.w, &set.set).keys, &fs.posts, 0).map(|a| a.2) == Some(3_000), String::new());
    });
}
