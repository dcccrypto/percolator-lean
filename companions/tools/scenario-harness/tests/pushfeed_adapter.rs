//! PushFeed read by Toly's Core OracleAdapter (certified `core_oracle_adapter`, feed type 0 Custom, owner pinned at
//! InitAdapter to the feed's owner = the PushFeed program): I6, SPEC §15 Q11 (pause -> parser stale), Q13 (two attackers at
//! the band edge with max conf: maxConfBps 101 lands, 100 does not), Q18 (the adapter reads the record exactly), S2 (stale
//! quorum), S4 (end to end with a Core market, pause / unpause).
use scenario_harness::addons::pushfeed::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_signer::Signer;

const P: u64 = 1_000_000;

fn post_at(sc: &mut Scenario, s: &PfStack, set: &PfSet, ki: usize, f: Address, pol: &[u8; 32], price: u64, conf: u64) {
    let e = s.entry(&sc.w, f, price, conf, pol);
    let r = s.post(&mut sc.w, set, ki, &[e]);
    if let Err(e) = r {
        sc.expect(&format!("post k{ki} {price} lands"), false, format!("{:?} {}", e.code, e.text));
    }
}

/// Core's clamp step (Toly `computeCrankStep`, funding 0) for a non-empty market.
fn clamp_step(old: u64, target: u64, max_move: u64, cur: u64, last: u64) -> u64 {
    let eff = if cur == last + 1 && max_move > 1 { max_move >> 1 } else { max_move };
    let allowed = (old as u128 * eff as u128 / 10_000) as u64;
    if target >= old { old + (target - old).min(allowed) } else { old - (old - target).min(allowed) }
}

#[test]
fn pushfeed_s4_adapter_end_to_end() {
    require_elf();
    run("pushfeed-s4-adapter", file!(), Expect::Pass, NEEDS_ADAPTER, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(40);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        let am = AdapterMarket::deploy(&mut sc.w, f, MarketParams::default(), 150, 101);
        let cfg = sc.w.svm.get_account(&am.cfg).unwrap().data;
        sc.expect("I6a adapter cfg: feedType 0 (Custom), feedAccount = the PushFeed feed, pinned owner = the PushFeed program id",
            cfg[5] == 0 && cfg[72..104] == *f.as_ref() && cfg[128..160] == *s.prog.as_ref(), format!("type {} owner {:?}", cfg[5], &cfg[128..136]));
        sc.w.set_slot(10_000);
        let r = am.crank(&mut sc.w);
        sc.expect_err("Q18a before any quorum the record (price 0, publishSlot 0) is stale for Toly's parser -> feedStale 300", r, Some(oerr::FEED_STALE));
        post_at(sc, &s, &set, 0, f, &pol, 105 * P, 10_000);
        post_at(sc, &s, &set, 1, f, &pol, 105 * P, 20_000);
        sc.expect_eq("S4a quorum record (105e6, 10000, 10000)", s.feed_state(&sc.w, &f).record(), (MAGIC_FEED, 105 * P, 10_000, 10_000));
        sc.w.set_slot(10_001);
        let r = am.crank(&mut sc.w);
        landed(sc, "Q18b adapter crank on the PushFeed record lands", r);
        sc.expect_eq("Q18c empty market snaps: Core mark = record price exactly, lastOracleSlot 10001", (am.mark(&sc.w), am.last_oracle_slot(&sc.w)), (105 * P, 10_001));
        // open positions so the mark moves through Core's clamp
        let alice = sc.w.user("alice", 2_000);
        let bob = sc.w.user("bob", 2_000);
        sc.w.deposit(alice, 1_000).unwrap();
        sc.w.deposit(bob, 1_000).unwrap();
        let r = sc.w.trade(am.market, alice, bob, TRADE_OPEN, 5 * POS_SCALE);
        sc.expect_ok("S4b alice long 5 / bob short 5 at the PushFeed mark", r);
        sc.w.set_slot(10_010);
        post_at(sc, &s, &set, 0, f, &pol, 110 * P, 0);
        post_at(sc, &s, &set, 1, f, &pol, 110 * P, 0);
        sc.w.set_slot(10_011);
        let (m0, l0) = (am.mark(&sc.w), am.last_oracle_slot(&sc.w));
        let r = am.crank(&mut sc.w);
        landed(sc, "S4c crank toward 110", r);
        let want = clamp_step(m0, 110 * P, 5, 10_011, l0);
        sc.expect_eq("S4d mark moved exactly one Core clamp step (5 bps of 105e6 = 52,500)", am.mark(&sc.w), want);
        // pause -> refused, unpause -> refused until a new quorum -> accepted
        sc.w.set_slot(10_012);
        let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &[f], 1));
        landed(sc, "S4e guardian pauses the feed", r);
        sc.w.set_slot(10_013);
        let m1 = am.mark(&sc.w);
        let r = am.crank(&mut sc.w);
        sc.expect_err("Q11/S4f crank the slot after the pause -> feedStale 300 (publishSlot 0)", r, Some(oerr::FEED_STALE));
        post_at(sc, &s, &set, 0, f, &pol, 110 * P, 0);
        post_at(sc, &s, &set, 1, f, &pol, 110 * P, 0);
        sc.w.set_slot(10_014);
        let r = am.crank(&mut sc.w);
        sc.expect_err("S4g posts while paused do not revive the record -> 300", r, Some(oerr::FEED_STALE));
        sc.w.set_slot(10_020);
        let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &[f], 0));
        landed(sc, "S4h guardian unpauses", r);
        let r = am.crank(&mut sc.w);
        sc.expect_err("S4i unpaused but no new quorum yet -> 300", r, Some(oerr::FEED_STALE));
        sc.expect_eq("S4i mark unchanged through the pause", am.mark(&sc.w), m1);
        sc.w.set_slot(10_021);
        post_at(sc, &s, &set, 0, f, &pol, 110 * P, 0);
        let rec = s.feed_state(&sc.w, &f).record();
        sc.expect_eq("S4j next quorum after unpause: (110e6, 0, publishSlot = k1's paused-time post 10013)", rec, (MAGIC_FEED, 110 * P, 0, 10_013));
        sc.w.set_slot(10_022);
        let (m2, l2) = (am.mark(&sc.w), am.last_oracle_slot(&sc.w));
        let r = am.crank(&mut sc.w);
        landed(sc, "S4k crank accepted again", r);
        sc.expect_eq("S4l mark moved one clamp step", am.mark(&sc.w), clamp_step(m2, 110 * P, 5, 10_022, l2));
        // stale by the adapter's maxFeedAge (150 slots)
        sc.w.set_slot(10_013 + 150);
        let r = am.crank(&mut sc.w);
        landed(sc, "S4m crank at publishSlot + 150 (adapter maxAge) lands", r);
        sc.w.set_slot(10_013 + 151);
        let r = am.crank(&mut sc.w);
        sc.expect_err("S4n crank at publishSlot + 151 -> 300", r, Some(oerr::FEED_STALE));
        // CRAFTED: the same bytes under another owner are refused by the adapter's owner pin
        let mut acc = sc.w.svm.get_account(&f).unwrap();
        let real_owner = acc.owner;
        acc.owner = solana_keypair::Keypair::new().pubkey();
        sc.w.svm.set_account(f, acc.clone()).unwrap();
        sc.w.set_slot(10_200);
        let r = am.crank(&mut sc.w);
        expect_builtin(sc, "I6b CRAFTED: feed bytes under another owner -> adapter IllegalOwner", r, "IllegalOwner");
        acc.owner = real_owner;
        sc.w.svm.set_account(f, acc).unwrap();
    });
}

#[test]
fn pushfeed_q13_band_edge_conf() {
    require_elf();
    run("pushfeed-q13-h3", file!(), Expect::Pass, NEEDS_ADAPTER, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(41);
        let p = Params { k: 3, max_age_slots: 75, max_age_secs: 30, max_future_secs: 10, band_bps: 100, conf_cap_bps: 100 };
        let set = s.new_set(&mut sc.w, &p, 5);
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        let a101 = AdapterMarket::deploy(&mut sc.w, f, MarketParams::default(), 150, 101);
        let a100 = AdapterMarket::deploy(&mut sc.w, f, MarketParams::default(), 150, 100);
        sc.w.set_slot(20_000);
        post_at(sc, &s, &set, 1, f, &pol, 98 * P, 0); // honest key with a diverging source (2 % low)
        post_at(sc, &s, &set, 0, f, &pol, 100 * P, 1_000_000); // honest, max conf (100 bps)
        post_at(sc, &s, &set, 3, f, &pol, 101 * P, 1_010_000); // attacker at the band edge, max conf
        sc.expect_eq("Q13a 98/100/101: m 100, A = {100, 101} < k: no write", s.feed_state(&sc.w, &f).agg_count, 0);
        post_at(sc, &s, &set, 4, f, &pol, 101 * P, 1_010_000); // second attacker
        let fs = s.feed_state(&sc.w, &f);
        sc.expect_eq("Q13b write: price 100e6, conf = lower median(1.00e6, 1.01e6, 1.01e6) = 1,010,000 (101 bps of the price)", fs.record(), (MAGIC_FEED, 100 * P, 1_010_000, 20_000));
        let lhs = fs.conf as u128 * 100_000_000;
        let rhs = p.conf_cap_bps as u128 * (10_000 + p.band_bps as u128) * fs.price as u128;
        sc.expect("Q13c PF13 conf*1e8 <= confCap*(1e4+band)*price holds with equality", lhs == rhs, format!("{lhs} vs {rhs}"));
        sc.w.set_slot(20_001);
        let r = a101.crank(&mut sc.w);
        landed(sc, "Q13d adapter with maxConfBps 101 (= confCap*(1e4+band)/1e4) lands", r);
        sc.expect_eq("Q13d mark = 100e6", a101.mark(&sc.w), 100 * P);
        let r = a100.crank(&mut sc.w);
        sc.expect_err("Q13e adapter with maxConfBps 100 refuses the same record -> feedWideConf 301 (101 is the tight bound)", r, Some(oerr::FEED_WIDE_CONF));
    });
}

#[test]
fn pushfeed_s2_stale_quorum() {
    require_elf();
    run("pushfeed-s2-stale", file!(), Expect::Pass, NEEDS_ADAPTER, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(42);
        let set = s.new_set(&mut sc.w, &Params::with_k(3), 5); // maxAgeSlots 75
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        let am = AdapterMarket::deploy(&mut sc.w, f, MarketParams::default(), 150, 101);
        let mut last_pub = 0u64;
        let mut mono = true;
        let mut mirror_ok = true;
        let mut crank_fail: Vec<String> = vec![];
        // phase 1: all five post every 5 slots
        for r in 0..10u64 {
            let sl = 30_000 + 5 * r;
            sc.w.set_slot(sl);
            for ki in 0..5 {
                let want_before = s.feed_state(&sc.w, &f).posts.clone();
                let _ = want_before;
                post_at(sc, &s, &set, ki, f, &pol, 100 * P + r * 1_000, 0);
            }
            let pubs = s.feed_state(&sc.w, &f).publish_slot;
            mono &= pubs >= last_pub;
            last_pub = pubs;
            sc.w.set_slot(sl + 1);
            if let Err(e) = am.crank(&mut sc.w) {
                crank_fail.push(format!("slot {}: {:?}", sl + 1, e.code));
            }
        }
        sc.expect_eq("S2a phase 1: every crank lands", crank_fail.clone(), vec![]);
        // phase 2: keys 2..4 stop after slot 30045; keys 0, 1 keep posting every 5 slots; the adapter cranks every round
        let mut last_write = 0u64;
        let mut crank_bad: Vec<String> = vec![];
        for r in 0..50u64 {
            let sl = 30_050 + 5 * r;
            sc.w.set_slot(sl);
            for ki in 0..2 {
                let before = s.feed_state(&sc.w, &f).agg_count;
                let want = {
                    let ss = s.set_state(&sc.w, &set.set);
                    let mut posts = s.feed_state(&sc.w, &f).posts.clone();
                    let (nsl, ts) = now(&sc.w);
                    posts[ki] = PostRec { price: 100 * P, conf: 0, pub_time: ts, post_slot: nsl, gen: 1 };
                    aggregate(&ss.params, nsl, ts, &ss.keys, &posts, s.feed_state(&sc.w, &f).publish_slot)
                };
                post_at(sc, &s, &set, ki, f, &pol, 100 * P, 0);
                let fs = s.feed_state(&sc.w, &f);
                let got = if fs.agg_count > before { Some((fs.price, fs.conf, fs.publish_slot)) } else { None };
                mirror_ok &= got == want;
                if got.is_some() {
                    last_write = sl;
                }
                mono &= fs.publish_slot >= last_pub;
                last_pub = fs.publish_slot;
            }
            sc.w.set_slot(sl + 1);
            let fresh = sl + 1 - s.feed_state(&sc.w, &f).publish_slot <= 150;
            let r = am.crank(&mut sc.w);
            let ok = match (&r, fresh) {
                (Ok(_), true) => true,
                (Err(e), false) => e.code == Some(oerr::FEED_STALE),
                _ => false,
            };
            if !ok {
                crank_bad.push(format!("slot {} fresh {fresh}: {:?}", sl + 1, r.map(|_| ()).map_err(|e| e.code)));
            }
        }
        sc.expect_eq("S2b the last write is at slot 30120 = last post of keys 2..4 (30045) + maxAgeSlots (75)", last_write, 30_120);
        let fs = s.feed_state(&sc.w, &f);
        sc.expect_eq("S2c the record froze with publishSlot 30045 (oldest agreeing post) and lastAggSlot 30120", (fs.publish_slot, fs.last_agg_slot), (30_045, 30_120));
        sc.expect("S2d mirror == chain on every phase-2 post", mirror_ok, String::new());
        sc.expect_eq("S2e adapter cranks land through slot 30191 (<= publishSlot + 150) and fail feedStale 300 from 30196 on (each round checked)", crank_bad, vec![]);
        // phase 3: keys 2 and 3 come back
        sc.w.set_slot(30_300);
        post_at(sc, &s, &set, 0, f, &pol, 100 * P, 0);
        post_at(sc, &s, &set, 1, f, &pol, 100 * P, 0);
        let before = s.feed_state(&sc.w, &f).agg_count;
        post_at(sc, &s, &set, 2, f, &pol, 100 * P, 0);
        let fs = s.feed_state(&sc.w, &f);
        sc.expect_eq("S2g one key back gives 3 fresh agreeing posts: write, publishSlot 30300 (> 30045)", (fs.agg_count, fs.publish_slot), (before + 1, 30_300));
        mono &= fs.publish_slot >= last_pub;
        post_at(sc, &s, &set, 3, f, &pol, 100 * P, 0);
        mono &= s.feed_state(&sc.w, &f).publish_slot >= fs.publish_slot;
        sc.expect("S2h publishSlot never went backwards over all three phases", mono, String::new());
        sc.w.set_slot(30_301);
        let r = am.crank(&mut sc.w);
        landed(sc, "S2i adapter crank accepted again", r);
    });
}
