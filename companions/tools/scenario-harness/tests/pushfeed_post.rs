//! PushFeed Post (I2, I3): per-entry skips (tx lands, EVT_SKIP with the code, the stored post unchanged), counting at
//! aggregation time (age by slots / by seconds), whole-tx failures (exact code, feed bytes unchanged), one bad entry among
//! good ones, a 28-entry batch with CU per entry. SPEC §15 Q7 Q8 Q9 Q10 Q19 + Batch.
use scenario_harness::addons::pushfeed::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const P: u64 = 1_000_000;
const T0: i64 = 1_900_000_000;

/// Post `e` as key `ki`; expect it to land with exactly one EVT_SKIP (ki, code) and the stored post unchanged.
fn expect_skip(sc: &mut Scenario, s: &PfStack, set: &PfSet, ki: usize, e: Entry, code: u64, row: &str) {
    let before = s.feed_state(&sc.w, &e.feed);
    let r = s.post(&mut sc.w, set, ki, &[e]);
    match r {
        Ok(t) => {
            let sk: Vec<(u64, u64)> = skips(&t).iter().map(|x| (x.0, x.1)).collect();
            sc.expect_eq(&format!("{row}: EVT_SKIP (k{ki}, code {code})"), sk, vec![(ki as u64, code)]);
            let after = s.feed_state(&sc.w, &e.feed);
            sc.expect(&format!("{row}: feed unchanged (post, record, aggCount)"), after == before, format!("{:?} -> {:?}", before.posts[ki], after.posts[ki]));
            sc.expect_eq(&format!("{row}: EVT_POST written 0"), post_evt(&t).map(|x| x.2), Some(0));
        }
        Err(f) => sc.expect(&format!("{row}: lands"), false, format!("reverted {:?} {}", f.code, f.text)),
    }
}
/// Post `e` as key `ki`; expect it stored (no skip) with the landing slot.
fn expect_store(sc: &mut Scenario, s: &PfStack, set: &PfSet, ki: usize, e: Entry, row: &str) {
    let r = s.post(&mut sc.w, set, ki, &[e]);
    match r {
        Ok(t) => {
            sc.expect_eq(&format!("{row}: no EVT_SKIP"), skips(&t).len(), 0);
            let st = s.feed_state(&sc.w, &e.feed).posts[ki];
            let sl = now(&sc.w).0;
            let gen = s.set_state(&sc.w, &set.set).keys[ki].gen;
            sc.expect_eq(&format!("{row}: stored"), st, PostRec { price: e.price, conf: e.conf, pub_time: e.pub_time, post_slot: sl, gen });
        }
        Err(f) => sc.expect(&format!("{row}: lands"), false, format!("reverted {:?} {}", f.code, f.text)),
    }
}

#[test]
fn pushfeed_q7_q8_entry_skips() {
    require_elf();
    run("pushfeed-q7-q8-skips", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(7);
        let tag = tag_of(&pol);
        let p = Params::with_k(2); // ages 75 slots / 30 s, future 10 s, band 50, cap 50
        let set = s.new_set(&mut sc.w, &p, 3);
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        set_clock(&mut sc.w, 10_000, T0);
        let ts = T0 as u64;
        let e = |price: u64, conf: u64, pt: u64, tag: u32| Entry { feed: f, price, conf, pub_time: pt, tag };
        expect_skip(sc, &s, &set, 0, e(0, 0, ts, tag), skip::PRICE, "I3a price 0");
        expect_skip(sc, &s, &set, 0, e(MAX_PRICE + 1, 0, ts, tag), skip::PRICE, "I3b price 1e12 + 1");
        expect_skip(sc, &s, &set, 0, e(100 * P, 500_001, ts, tag), skip::CONF, "I3c conf 500001 > 50 bps of 100e6");
        expect_skip(sc, &s, &set, 0, e(100 * P, 0, ts + 11, tag), skip::FUTURE, "Q7a pubTime = ts + maxFutureSecs + 1");
        expect_skip(sc, &s, &set, 0, e(100 * P, 0, ts - 31, tag), skip::OLD, "Q7b pubTime = ts - maxAgeSecs - 1");
        expect_skip(sc, &s, &set, 0, e(100 * P, 0, ts, tag ^ 1), skip::POLICY, "I3d policyTag mismatch");
        expect_skip(sc, &s, &set, 0, e(0, 0, ts + 11, tag ^ 1), skip::PRICE, "I3e several faults: first code logged (price)");
        // boundaries accepted
        expect_store(sc, &s, &set, 0, e(100 * P, 500_000, ts - 30, tag), "I3f conf = cap exactly, pubTime = ts - maxAgeSecs: accepted");
        set_clock(&mut sc.w, 10_001, T0);
        expect_store(sc, &s, &set, 1, e(MAX_PRICE, 0, ts + 10, tag), "I3g price = 1e12, pubTime = ts + maxFutureSecs: accepted");
        // Q8 replay / same slot (same key generation)
        set_clock(&mut sc.w, 10_002, T0 + 1);
        expect_store(sc, &s, &set, 2, e(100 * P, 0, ts, tag), "Q8a k2 first post (pubTime T0)");
        expect_skip(sc, &s, &set, 2, e(100 * P, 0, ts + 1, tag), skip::SAME_SLOT, "Q8b same key, same slot, newer pubTime");
        set_clock(&mut sc.w, 10_003, T0 + 1);
        expect_skip(sc, &s, &set, 2, e(100 * P, 0, ts - 1, tag), skip::REPLAY, "Q8c same key, next slot, older pubTime (replay)");
        expect_store(sc, &s, &set, 2, e(100_100_000, 0, ts, tag), "Q8d same key, next slot, equal pubTime: accepted");
    });
}

#[test]
fn pushfeed_q7_counting_age() {
    require_elf();
    run("pushfeed-q7-age", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(8);
        let tag = tag_of(&pol);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let fa = s.new_feed(&mut sc.w, &set.set, &pol);
        let fb = s.new_feed(&mut sc.w, &set.set, &pol);
        let fc = s.new_feed(&mut sc.w, &set.set, &pol);
        let fd = s.new_feed(&mut sc.w, &set.set, &pol);
        let ent = |f: Address, pt: i64| Entry { feed: f, price: 100 * P, conf: 0, pub_time: pt as u64, tag };
        // by slots (unix time held still)
        set_clock(&mut sc.w, 20_000, T0);
        let _ = s.post(&mut sc.w, &set, 0, &[ent(fa, T0), ent(fb, T0)]);
        set_clock(&mut sc.w, 20_075, T0);
        let _ = s.post(&mut sc.w, &set, 1, &[ent(fa, T0)]);
        sc.expect_eq("Q7c k0's post is exactly maxAgeSlots (75) old: counts, record written", s.feed_state(&sc.w, &fa).record(), (MAGIC_FEED, 100 * P, 0, 20_000));
        set_clock(&mut sc.w, 20_076, T0);
        let _ = s.post(&mut sc.w, &set, 1, &[ent(fb, T0)]);
        sc.expect_eq("Q7d 76 slots old: does not count, no write", s.feed_state(&sc.w, &fb).record(), (MAGIC_FEED, 0, 0, 0));
        sc.expect_eq("Q7d mirror agrees (None)", s.mirror(&sc.w, &set.set, &fb), None);
        // by seconds (slot advances by 1)
        set_clock(&mut sc.w, 21_000, T0);
        let _ = s.post(&mut sc.w, &set, 0, &[ent(fc, T0), ent(fd, T0)]);
        set_clock(&mut sc.w, 21_001, T0 + 30);
        let _ = s.post(&mut sc.w, &set, 1, &[ent(fc, T0 + 30)]);
        sc.expect_eq("Q7e k0's pubTime exactly maxAgeSecs (30 s) old: counts", s.feed_state(&sc.w, &fc).record(), (MAGIC_FEED, 100 * P, 0, 21_000));
        set_clock(&mut sc.w, 21_001, T0 + 31);
        let _ = s.post(&mut sc.w, &set, 1, &[ent(fd, T0 + 31)]);
        sc.expect_eq("Q7f 31 s old: does not count, no write", s.feed_state(&sc.w, &fd).record(), (MAGIC_FEED, 0, 0, 0));
        // a post with pubTime in the (allowed) future counts at aggregation
        set_clock(&mut sc.w, 22_000, T0 + 100);
        let fe = s.new_feed(&mut sc.w, &set.set, &pol);
        let _ = s.post(&mut sc.w, &set, 0, &[ent(fe, T0 + 110)]);
        let _ = s.post(&mut sc.w, &set, 1, &[ent(fe, T0 + 100)]);
        sc.expect_eq("Q7g future pubTime (+10 s) counts", s.feed_state(&sc.w, &fe).agg_count, 1);
    });
}

#[test]
fn pushfeed_q9_q19_whole_tx_failures() {
    require_elf();
    run("pushfeed-q9-q19-tx", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(9);
        let tag = tag_of(&pol);
        sc.w.set_slot(30_000);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let other = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        let f2 = s.new_feed(&mut sc.w, &set.set, &pol);
        let f_other = s.new_feed(&mut sc.w, &other.set, &pol);
        sc.w.set_slot(30_010);
        let e = s.entry(&sc.w, f, 100 * P, 0, &pol);
        let snap = |sc: &Scenario| (s.feed_bytes(&sc.w, &f), s.feed_bytes(&sc.w, &f_other));
        let before = snap(sc);
        let stranger = Keypair::new();
        let r = s.post_as(&mut sc.w, &set.set, &stranger, 0, &[e]);
        sc.expect_err("Q9a signer not in the set -> notPusher 1306", r, Some(pferr::NOT_PUSHER));
        let k1 = set.pushers[1].insecure_clone();
        let r = s.post_as(&mut sc.w, &set.set, &k1, 0, &[e]);
        sc.expect_err("Q9b key 1 signs as keyIdx 0 -> 1306", r, Some(pferr::NOT_PUSHER));
        let r = s.post_as(&mut sc.w, &set.set, &k1, 8, &[e]);
        sc.expect_err("Q9c keyIdx 8 -> 1306", r, Some(pferr::NOT_PUSHER));
        let r = s.post_as(&mut sc.w, &set.set, &k1, 5, &[e]);
        sc.expect_err("Q9d keyIdx 5 (empty slot, N=3) -> 1306", r, Some(pferr::NOT_PUSHER));
        let mut ix = ix_post(s.prog, set.pushers[0].pubkey(), set.set, 0, &[e]);
        ix.accounts[0].is_signer = false;
        let r = sc.w.send_as(&[ix], &[]);
        expect_builtin(sc, "Q9e pusher does not sign -> MissingRequiredSignature", r, "MissingRequiredSignature");
        let k0 = other.pushers[0].insecure_clone();
        let r = s.post_as(&mut sc.w, &other.set, &k0, 0, &[e]);
        sc.expect_err("Q19a key of set B posts a feed of set A (with set B) -> setMismatch 1303", r, Some(pferr::SET_MISMATCH));
        let en = s.entry(&sc.w, f_other, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 0, &[en]);
        sc.expect_err("Q19b key of set A posts a feed of set B (with set A) -> 1303", r, Some(pferr::SET_MISMATCH));
        let en = s.entry(&sc.w, f_other, 100 * P, 0, &pol);
        let r = s.post_as(&mut sc.w, &other.set, &set.pushers[0].insecure_clone(), 0, &[en]);
        sc.expect_err("Q19c key of set A with set B -> 1306", r, Some(pferr::NOT_PUSHER));
        // not our feed / set
        let fb = s.feed_bytes(&sc.w, &f);
        let foreign_owner = Keypair::new().pubkey();
        let ff = Keypair::new().pubkey();
        sc.w.set_data(&ff, &foreign_owner, fb.clone());
        let en = s.entry(&sc.w, ff, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 0, &[en]);
        sc.expect_err("I3g feed bytes under another owner -> badFeed 1302", r, Some(pferr::BAD_FEED));
        let mut long = fb.clone();
        long.extend_from_slice(&[0u8; 8]);
        let fl = Keypair::new().pubkey();
        sc.w.set_data(&fl, &s.prog, long);
        let en = s.entry(&sc.w, fl, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 0, &[en]);
        sc.expect_err("I3h feed of 520 B -> 1302", r, Some(pferr::BAD_FEED));
        let fz = sc.w.alloc(&s.prog, FEED_SIZE);
        let en = s.entry(&sc.w, fz, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 0, &[en]);
        sc.expect_err("I3i uninitialised feed (magics 0) -> 1302", r, Some(pferr::BAD_FEED));
        let mut nofeed = fb.clone();
        nofeed[0..4].copy_from_slice(&0x4453_4c43u32.to_le_bytes()); // "CLSD"
        let fc = Keypair::new().pubkey();
        sc.w.set_data(&fc, &s.prog, nofeed);
        let en = s.entry(&sc.w, fc, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 0, &[en]);
        sc.expect_err("I3j tombstoned feed (magic CLSD) -> 1302", r, Some(pferr::BAD_FEED));
        let sb = sc.w.svm.get_account(&set.set).unwrap().data;
        let sf = Keypair::new().pubkey();
        sc.w.set_data(&sf, &foreign_owner, sb.clone());
        let r = s.post_as(&mut sc.w, &sf, &set.pushers[0].insecure_clone(), 0, &[e]);
        sc.expect_err("I3k set bytes under another owner -> badSet 1301", r, Some(pferr::BAD_SET));
        let r = s.post(&mut sc.w, &set, 0, &[e, e]);
        sc.expect_err("I3l the same feed twice in one batch -> aliasedAccounts 109", r, Some(pferr::ALIASED));
        let mut ix = ix_post(s.prog, set.pushers[0].pubkey(), set.set, 0, &[e]);
        ix.accounts[2] = AccountMeta::new_readonly(f, false);
        let r = sc.w.send_as(&[ix], &[&set.pushers[0].insecure_clone()]);
        expect_builtin(sc, "I3m feed passed read-only -> InvalidAccountData", r, "InvalidAccountData");
        // bad batch shapes
        let k0a = set.pushers[0].insecure_clone();
        let bad = |sc: &mut Scenario, name: &str, data: Vec<u8>, feeds: Vec<Address>| {
            let mut accounts = vec![AccountMeta::new_readonly(k0a.pubkey(), true), AccountMeta::new_readonly(set.set, false)];
            accounts.extend(feeds.iter().map(|x| AccountMeta::new(*x, false)));
            let r = sc.w.send_as(&[Instruction { program_id: s.prog, accounts, data }], &[&k0a]);
            sc.expect_err(name, r, Some(pferr::BAD_BATCH));
        };
        bad(sc, "I3n B = 0 -> badBatch 1317", post_data(0, 0, &[]), vec![f]);
        let many: Vec<Entry> = (0..29).map(|_| e).collect();
        bad(sc, "I3o B = 29 -> 1317", post_data(0, 29, &many), vec![f]);
        bad(sc, "I3p B = 2 with one feed account -> 1317", post_data(0, 2, &[e, e]), vec![f]);
        let mut short = post_data(0, 1, &[e]);
        short.truncate(40 + 31);
        bad(sc, "I3q entry data 1 byte short -> 1317", short, vec![f]);
        bad(sc, "I3r data shorter than the 40 B header -> 1317", vec![3, 0, 1, 0, 0, 0, 0, 0], vec![f]);
        let after = snap(sc);
        sc.expect("I3s every refused Post left both feeds byte-identical", after == before, String::new());

        // removed key (I3, Q4 in the admin file covers counting) and a key that is not active yet (clock regression)
        let r = s.send_guardian(&mut sc.w, ix_remove_key(s.prog, set.set, s.guardian.pubkey(), 2));
        landed(sc, "I3t guardian removes key 2", r);
        let en = s.entry(&sc.w, f2, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 2, &[en]);
        sc.expect_err("I3u removed key posts -> 1306", r, Some(pferr::NOT_PUSHER));
        let (sl, ts) = now(&sc.w);
        set_clock(&mut sc.w, 29_999, ts as i64);
        let r = s.post(&mut sc.w, &set, 0, &[Entry { feed: f2, price: 100 * P, conf: 0, pub_time: ts, tag }]);
        sc.expect_err("I3v key activeFrom 30000 > clock slot 29999 (ARTIFICIAL: clock moved back) -> 1306", r, Some(pferr::NOT_PUSHER));
        set_clock(&mut sc.w, sl, ts as i64);
    });
}

#[test]
fn pushfeed_q10_batch() {
    require_elf();
    run("pushfeed-q10-batch", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(10);
        let tag = tag_of(&pol);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        // Q10: 5 feeds, entry 2 bad
        let feeds: Vec<Address> = (0..5).map(|_| s.new_feed(&mut sc.w, &set.set, &pol)).collect();
        sc.w.set_slot(40_000);
        let es: Vec<Entry> = feeds.iter().enumerate().map(|(i, f)| s.entry(&sc.w, *f, (100 + i as u64) * P, 0, &pol)).collect();
        let _ = s.post(&mut sc.w, &set, 0, &es);
        sc.w.set_slot(40_001);
        let mut es1: Vec<Entry> = feeds.iter().enumerate().map(|(i, f)| s.entry(&sc.w, *f, (100 + i as u64) * P, 0, &pol)).collect();
        es1[2].price = 0;
        let r = s.post(&mut sc.w, &set, 1, &es1);
        if let Some(t) = landed(sc, "Q10a batch of 5 with entry 2 price 0 lands", r) {
            sc.expect_eq("Q10b exactly one EVT_SKIP (k1, price code 1, price 0)", skips(&t).iter().map(|x| (x.0, x.1, x.2)).collect::<Vec<_>>(), vec![(1, skip::PRICE, 0)]);
            sc.expect_eq("Q10c EVT_POST (k1, B 5, written 4, slot 40001)", post_evt(&t), Some((1, 5, 4, 40_001)));
        }
        for (i, f) in feeds.iter().enumerate() {
            let fs = s.feed_state(&sc.w, f);
            if i == 2 {
                sc.expect_eq("Q10d the bad entry's feed: no record, post 1 not stored", (fs.record(), fs.posts[1]), ((MAGIC_FEED, 0, 0, 0), PostRec::default()));
            } else {
                sc.expect_eq(&format!("Q10e feed {i} written ({} e6, slot 40000)", 100 + i), fs.record(), (MAGIC_FEED, (100 + i as u64) * P, 0, 40_000));
            }
        }

        // Batch 28 (CU per entry)
        let set3 = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let fs28: Vec<Address> = (0..28).map(|_| s.new_feed(&mut sc.w, &set3.set, &pol)).collect();
        let single = s.new_feed(&mut sc.w, &set3.set, &pol);
        sc.w.set_slot(41_000);
        let mk = |w: &scenario_harness::world::World, f: Address| Entry { feed: f, price: 100 * P, conf: 1_000, pub_time: now(w).1, tag };
        let en = mk(&sc.w, single);
        let cu1a = s.post(&mut sc.w, &set3, 0, &[en]).map(|t| t.cu);
        let ents: Vec<Entry> = fs28.iter().map(|f| mk(&sc.w, *f)).collect();
        let r = s.post(&mut sc.w, &set3, 0, &ents);
        let cu28a = r.as_ref().map(|t| t.cu).ok();
        landed(sc, "B1 28 entries (first post on each feed, no quorum) land in one tx", r);
        sc.w.set_slot(41_001);
        let en = mk(&sc.w, single);
        let cu1b = s.post(&mut sc.w, &set3, 1, &[en]).map(|t| t.cu);
        let ents: Vec<Entry> = fs28.iter().map(|f| mk(&sc.w, *f)).collect();
        let r = s.post(&mut sc.w, &set3, 1, &ents);
        let cu28b = r.as_ref().map(|t| t.cu).ok();
        if let Some(t) = landed(sc, "B2 28 entries, each completing a quorum (28 writes) land in one tx", r) {
            sc.expect_eq("B2 EVT_POST written 28", post_evt(&t).map(|x| x.2), Some(28));
        }
        let all = fs28.iter().all(|f| s.feed_state(&sc.w, f).record() == (MAGIC_FEED, 100 * P, 1_000, 41_000));
        sc.expect("B3 every one of the 28 records = (100e6, 1000, 41000)", all, String::new());
        sc.w.set_slot(41_002);
        let mut ents: Vec<Entry> = fs28.iter().map(|f| mk(&sc.w, *f)).collect();
        ents[13].tag ^= 0xffff;
        let r = s.post(&mut sc.w, &set3, 2, &ents);
        let cu28c = r.as_ref().map(|t| t.cu).ok();
        if let Some(t) = landed(sc, "B4 28 entries with entry 13 wrong policy tag land", r) {
            sc.expect_eq("B4 one EVT_SKIP (k2, policy 7)", skips(&t).iter().map(|x| (x.0, x.1)).collect::<Vec<_>>(), vec![(2, skip::POLICY)]);
            sc.expect_eq("B4 EVT_POST written 27", post_evt(&t).map(|x| x.2), Some(27));
        }
        sc.expect("B5 feed 13: k2 post not stored; the other 27 hold k2's post", (0..28).all(|i| (s.feed_state(&sc.w, &fs28[i]).posts[2].gen == 1) == (i != 13)), String::new());
        let (a1, b1) = (cu1a.unwrap_or(0), cu1b.unwrap_or(0));
        let (a28, b28, c28) = (cu28a.unwrap_or(0), cu28b.unwrap_or(0), cu28c.unwrap_or(0));
        // SPEC v2 wire size: with the build's 32 B entries a v0 tx (pusher = fee payer, feeds in a lookup table, SetComputeUnitLimit)
        // is 320 + 34 B bytes; legacy (no table) is the ~33-account message LiteSVM accepted here.
        let v0 = |b: u64, extra: u64| 312 + extra + 34 * b;
        sc.note(format!(
            "CU: B=1 no-quorum {a1}, B=1 quorum {b1}; B=28 no-quorum {a28} ({:.0}/entry incl. tx base), B=28 quorum {b28} ({:.0}/entry), B=28 quorum on 27 + 1 skip {c28}; marginal per entry (28-1)/27: no-quorum {:.0}, quorum {:.0}. \
             v0+ALT size estimate: B=28 {} B (+CU limit ix {} B, +CU price ix {} B), limit 1232",
            a28 as f64 / 28.0, b28 as f64 / 28.0, (a28 as f64 - a1 as f64) / 27.0, (b28 as f64 - b1 as f64) / 27.0, v0(28, 0), v0(28, 8), v0(28, 20)
        ));
        println!("PUSHFEED-CU b1_noq={a1} b1_q={b1} b28_noq={a28} b28_q={b28} b28_skip1={c28} v0_b28={} v0_b28_culimit={} v0_b28_culimit_price={} max_b_v0_culimit_price={}",
            v0(28, 0), v0(28, 8), v0(28, 20), (1232 - 332) / 34);
        sc.expect("B6 a 28-entry quorum batch stays under 1.4 M CU", b28 > 0 && b28 < 1_400_000, format!("{b28}"));
    });
}
