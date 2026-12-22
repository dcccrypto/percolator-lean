//! PushFeed SetPause / SetPausers (I5, SPEC §15 Q11 Q16, BUILD-NOTES 2 and 3): pause zeroes price and publishSlot of every
//! listed feed, posts while paused are stored but never aggregated, a pauser pauses once per call and is then disarmed until
//! the guardian re-arms it, pausers can never unpause, guardian and admin pause and unpause.
use scenario_harness::addons::pushfeed::*;
use scenario_harness::scenario::{run, Expect};
use solana_address::Address;
use solana_instruction::AccountMeta;
use solana_keypair::Keypair;
use solana_signer::Signer;

const P: u64 = 1_000_000;

#[test]
fn pushfeed_q11_q16_pause() {
    require_elf();
    run("pushfeed-q11-q16-pause", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(11);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feeds: Vec<Address> = (0..3).map(|_| s.new_feed(&mut sc.w, &set.set, &pol)).collect();
        sc.w.set_slot(8_000);
        for ki in 0..2 {
            let es: Vec<Entry> = feeds.iter().map(|f| s.entry(&sc.w, *f, 100 * P, 7_000, &pol)).collect();
            let _ = s.post(&mut sc.w, &set, ki, &es);
        }
        sc.expect("P0 three feeds written (100e6, 7000, 8000)", feeds.iter().all(|f| s.feed_state(&sc.w, f).record() == (MAGIC_FEED, 100 * P, 7_000, 8_000)), String::new());
        sc.w.set_slot(8_001);
        let p0 = s.pauser0.insecure_clone();
        let r = s.send_signed(&mut sc.w, ix_set_pause(s.prog, p0.pubkey(), &feeds, 1), &p0);
        if let Some(t) = landed(sc, "Q11a armed pauser0 pauses 3 feeds in one call", r) {
            sc.expect_eq("Q11a EVT_PAUSE (on 1, 3 feeds)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::PAUSE).collect::<Vec<_>>(), vec![[evt::PAUSE, 1, 3, 0, 0]]);
        }
        for (i, f) in feeds.iter().enumerate() {
            let fs = s.feed_state(&sc.w, f);
            sc.expect_eq(&format!("Q11b feed {i}: paused 1, record (FEED, price 0, conf kept, publishSlot 0)"), (fs.paused, fs.record()), (1, (MAGIC_FEED, 0, 7_000, 0)));
        }
        let rs = s.root_state(&sc.w);
        sc.expect_eq("Q16a pauser0 disarmed, pauser1 still armed", (rs.armed0, rs.armed1), (0, 1));
        // posts while paused: stored, never aggregated
        sc.w.set_slot(8_002);
        for ki in 0..2 {
            let e = s.entry(&sc.w, feeds[0], 101 * P, 0, &pol);
            let r = s.post(&mut sc.w, &set, ki, &[e]);
            if let Some(t) = landed(sc, &format!("Q11c k{ki} posts to the paused feed"), r) {
                sc.expect_eq(&format!("Q11c k{ki}: no EVT_AGG, written 0"), (aggs(&t).len(), post_evt(&t).map(|x| x.2)), (0, Some(0)));
            }
        }
        let fs = s.feed_state(&sc.w, &feeds[0]);
        sc.expect_eq("Q11d paused feed: posts stored at 8002, record still zeroed, aggCount 1", (fs.posts[0].post_slot, fs.posts[1].post_slot, fs.record(), fs.agg_count), (8_002, 8_002, (MAGIC_FEED, 0, 7_000, 0), 1));
        // one shot, no unpause for pausers
        let r = s.send_signed(&mut sc.w, ix_set_pause(s.prog, p0.pubkey(), &feeds[..1], 1), &p0);
        sc.expect_err("Q16b pauser0's second pause -> notPauser 1314", r, Some(pferr::NOT_PAUSER));
        let p1 = s.pauser1.insecure_clone();
        let r = s.send_signed(&mut sc.w, ix_set_pause(s.prog, p1.pubkey(), &feeds[..1], 0), &p1);
        sc.expect_err("Q16c armed pauser1 tries to unpause -> 1314", r, Some(pferr::NOT_PAUSER));
        sc.expect_eq("Q16c pauser1 still armed, feed still paused", (s.root_state(&sc.w).armed1, s.feed_state(&sc.w, &feeds[0]).paused), (1, 1));
        let stranger = Keypair::new();
        let r = s.send_signed(&mut sc.w, ix_set_pause(s.prog, stranger.pubkey(), &feeds[..1], 1), &stranger);
        sc.expect_err("Q16d stranger pause -> 1314", r, Some(pferr::NOT_PAUSER));
        let mut ix = ix_set_pause(s.prog, p1.pubkey(), &feeds[..1], 1);
        ix.accounts[0] = AccountMeta::new_readonly(s.root, false);
        let r = s.send_signed(&mut sc.w, ix, &p1);
        expect_builtin(sc, "Q16e pauser with the root read-only (cannot disarm) -> InvalidAccountData", r, "InvalidAccountData");
        let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &feeds[..1], 2));
        sc.expect_err("Q16f on = 2 -> badParams 1307", r, Some(pferr::BAD_PARAMS));
        let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &[], 1));
        expect_builtin(sc, "Q16g no feed listed -> InvalidInstructionData", r, "InvalidInstructionData");
        let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &[set.set], 1));
        sc.expect_err("Q16h a set account listed as a feed -> badFeed 1302", r, Some(pferr::BAD_FEED));
        // guardian unpause, next quorum writes again
        sc.w.set_slot(8_003);
        let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &feeds[..1], 0));
        if let Some(t) = landed(sc, "Q11e guardian unpauses feed 0", r) {
            sc.expect_eq("Q11e EVT_PAUSE (on 0, 1 feed)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::PAUSE).collect::<Vec<_>>(), vec![[evt::PAUSE, 0, 1, 0, 0]]);
        }
        let fs = s.feed_state(&sc.w, &feeds[0]);
        sc.expect_eq("Q11f unpaused: record stays zeroed until the next quorum", (fs.paused, fs.record()), (0, (MAGIC_FEED, 0, 7_000, 0)));
        sc.w.set_slot(8_004);
        let e = s.entry(&sc.w, feeds[0], 101 * P, 0, &pol);
        let _ = s.post(&mut sc.w, &set, 0, &[e]);
        sc.expect_eq("Q11g next quorum writes (101e6, 0, publishSlot = k1's paused-time post 8002 = max(0, 8002))", s.feed_state(&sc.w, &feeds[0]).record(), (MAGIC_FEED, 101 * P, 0, 8_002));
        // admin pause / unpause
        let r = s.send_admin(&mut sc.w, ix_set_pause(s.prog, s.admin.pubkey(), &feeds[..1], 1));
        landed(sc, "Q11h admin pauses", r);
        let r = s.send_admin(&mut sc.w, ix_set_pause(s.prog, s.admin.pubkey(), &feeds, 0));
        landed(sc, "Q11i admin unpauses all three", r);
        sc.expect("Q11i all unpaused", feeds.iter().all(|f| s.feed_state(&sc.w, f).paused == 0), String::new());
        // SetPausers
        let (q0, q1) = (Keypair::new(), Keypair::new());
        let r = s.send_admin(&mut sc.w, ix_set_pausers(s.prog, s.admin.pubkey(), q0.pubkey(), q1.pubkey()));
        sc.expect_err("Q16i admin SetPausers -> notGuardian 1305", r, Some(pferr::NOT_GUARDIAN));
        let r = s.send_guardian(&mut sc.w, ix_set_pausers(s.prog, s.guardian.pubkey(), q0.pubkey(), q0.pubkey()));
        sc.expect_err("Q16i2 guardian SetPausers with pauser0 = pauser1 -> badParams 1307", r, Some(pferr::BAD_PARAMS));
        let r = s.send_guardian(&mut sc.w, ix_set_pausers(s.prog, s.guardian.pubkey(), q0.pubkey(), q1.pubkey()));
        if let Some(t) = landed(sc, "Q16j guardian replaces both pausers", r) {
            sc.expect_eq("Q16j EVT_PAUSERS", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::PAUSERS).count(), 1);
        }
        let rs = s.root_state(&sc.w);
        sc.expect_eq("Q16k root pausers = (q0, q1), both armed", (rs.pauser0, rs.pauser1, rs.armed0, rs.armed1), (q0.pubkey(), q1.pubkey(), 1, 1));
        let r = s.send_signed(&mut sc.w, ix_set_pause(s.prog, p1.pubkey(), &feeds[..1], 1), &p1);
        sc.expect_err("Q16l the replaced pauser1 key -> 1314", r, Some(pferr::NOT_PAUSER));
        let r = s.send_signed(&mut sc.w, ix_set_pause(s.prog, q0.pubkey(), &feeds[..1], 1), &q0);
        landed(sc, "Q16m new pauser q0 pauses", r);
        let r = s.send_signed(&mut sc.w, ix_set_pause(s.prog, q0.pubkey(), &feeds[1..2], 1), &q0);
        sc.expect_err("Q16n q0 second pause -> 1314", r, Some(pferr::NOT_PAUSER));
        let r = s.send_guardian(&mut sc.w, ix_set_pausers(s.prog, s.guardian.pubkey(), q0.pubkey(), q1.pubkey()));
        landed(sc, "Q16o guardian re-arms (same keys)", r);
        let r = s.send_signed(&mut sc.w, ix_set_pause(s.prog, q0.pubkey(), &feeds[1..2], 1), &q0);
        landed(sc, "Q16p re-armed q0 pauses again", r);
        // BUILD-NOTES 3: one shot covers a whole list (25 feeds)
        let many: Vec<Address> = (0..25).map(|_| s.new_feed(&mut sc.w, &set.set, &pol)).collect();
        let r = s.send_signed(&mut sc.w, ix_set_pause(s.prog, q1.pubkey(), &many, 1), &q1);
        landed(sc, "Q16q pauser q1 pauses 25 feeds in one call", r);
        sc.expect("Q16r all 25 paused, q1 disarmed", many.iter().all(|f| s.feed_state(&sc.w, f).paused == 1) && s.root_state(&sc.w).armed1 == 0, String::new());
    });
}
