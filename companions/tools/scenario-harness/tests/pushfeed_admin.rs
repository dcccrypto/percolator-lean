//! PushFeed key and parameter management (I4, I5): RemoveKey at once (Q4), AddKey only after the delay (Q5, rotation),
//! Apply window (Q6), duplicate / majority checks (Q14, Q15), SetParams incl. lower k, Tighten / RevertTighten (Q17),
//! SetPolicy and CloseFeed, Cancel. Exact codes and exact set / feed words.
use scenario_harness::addons::pushfeed::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const P: u64 = 1_000_000;
const D: u64 = DELAY_MIN;

fn post(sc: &mut Scenario, s: &PfStack, set: &PfSet, ki: usize, feed: Address, pol: &[u8; 32], price: u64) -> Result<Sent, scenario_harness::world::Fail> {
    let e = s.entry(&sc.w, feed, price, 0, pol);
    s.post(&mut sc.w, set, ki, &[e])
}

#[test]
fn pushfeed_q4_remove_key() {
    require_elf();
    run("pushfeed-q4-remove", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(4);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(1_000);
        let _ = post(sc, &s, &set, 0, f, &pol, 100 * P);
        let _ = post(sc, &s, &set, 1, f, &pol, 100 * P);
        sc.w.set_slot(1_001);
        let _ = post(sc, &s, &set, 0, f, &pol, 100_100_000);
        let fs = s.feed_state(&sc.w, &f);
        sc.expect_eq("Q4a control: with k1 live, k0's repost writes again (aggCount 2, price 100, slot 1000)", (fs.agg_count, fs.record()), (2, (MAGIC_FEED, 100 * P, 0, 1_000)));
        let r = s.send_admin(&mut sc.w, ix_remove_key(s.prog, set.set, s.admin.pubkey(), 1));
        if let Some(t) = landed(sc, "Q4b admin removes key 1", r) {
            sc.expect_eq("Q4b EVT_REMOVE (1, nLive 2)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::REMOVE).collect::<Vec<_>>(), vec![[evt::REMOVE, 1, 2, 0, 0]]);
        }
        let st = s.set_state(&sc.w, &set.set);
        sc.expect_eq("Q4c key 1: live 0, gen 2; nLive 2", (st.keys[1].live, st.keys[1].gen, st.n_live), (0, 2, 2));
        sc.w.set_slot(1_002);
        let _ = post(sc, &s, &set, 0, f, &pol, 100_200_000);
        let fs2 = s.feed_state(&sc.w, &f);
        sc.expect_eq("Q4d k1's stored post (1 slot old) no longer counts: no write, record unchanged", (fs2.agg_count, fs2.record()), (2, fs.record()));
        sc.expect_eq("Q4d mirror agrees", s.mirror(&sc.w, &set.set, &f), None);
        let r = post(sc, &s, &set, 1, f, &pol, 100 * P);
        sc.expect_err("Q4e removed key posts -> 1306", r, Some(pferr::NOT_PUSHER));
        let stranger = Keypair::new();
        let r = s.send_signed(&mut sc.w, ix_remove_key(s.prog, set.set, stranger.pubkey(), 0), &stranger);
        sc.expect_err("Q4f stranger RemoveKey -> notGuardian 1305", r, Some(pferr::NOT_GUARDIAN));
        let r = s.send_admin(&mut sc.w, ix_remove_key(s.prog, set.set, s.admin.pubkey(), 1));
        sc.expect_err("Q4g remove a key that is not live -> badKeys 1308", r, Some(pferr::BAD_KEYS));
        let r = s.send_admin(&mut sc.w, ix_remove_key(s.prog, set.set, s.admin.pubkey(), 8));
        sc.expect_err("Q4h idx 8 -> 1308", r, Some(pferr::BAD_KEYS));
        let r = s.send_guardian(&mut sc.w, ix_remove_key(s.prog, set.set, s.guardian.pubkey(), 2));
        landed(sc, "Q4i guardian removes key 2 even though k=2 > nLive=1 afterwards (stale beats wrong)", r);
        sc.expect_eq("Q4i nLive 1", s.set_state(&sc.w, &set.set).n_live, 1);
    });
}

#[test]
fn pushfeed_q5_q6_add_key_delay() {
    require_elf();
    run("pushfeed-q5-q6-addkey", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(5);
        let tag = tag_of(&pol);
        let mut set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(2_000);
        let ts2000 = now(&sc.w).1;
        for ki in 0..3 {
            let _ = post(sc, &s, &set, ki, f, &pol, 100 * P);
        }
        // rotation: remove key 2, propose its replacement x
        let r = s.send_guardian(&mut sc.w, ix_remove_key(s.prog, set.set, s.guardian.pubkey(), 2));
        landed(sc, "Q5a guardian removes key 2", r);
        sc.w.set_slot(2_001);
        let x = Keypair::new();
        let r = s.send_signed(&mut sc.w, ix_propose_add_key(s.prog, set.set, s.guardian.pubkey(), 2, x.pubkey()), &s.guardian.insecure_clone());
        sc.expect_err("Q5b guardian cannot Propose -> notAdmin 1304", r, Some(pferr::NOT_ADMIN));
        let r = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, set.set, s.admin.pubkey(), 2, x.pubkey()));
        let eff = 2_001 + D;
        if let Some(t) = landed(sc, "Q5c admin proposes AddKey(idx 2, x)", r) {
            sc.expect_eq("Q5c EVT_PROPOSE (kind 1, 2001, 2001 + delay, set scope 0)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::PROPOSE).collect::<Vec<_>>(), vec![[evt::PROPOSE, 1, 2_001, eff, 0]]);
        }
        let st = s.set_state(&sc.w, &set.set);
        let mut want_payload = vec![0u8; 48];
        want_payload[..32].copy_from_slice(x.pubkey().as_ref());
        sc.expect_eq("Q5d pending (kind 1, idx 2, propose 2001, effective 2001 + 216000, payload = x)", (st.p_kind, st.p_idx, st.p_propose, st.p_effective, st.p_payload.clone()), (1, 2, 2_001, eff, want_payload));
        let e = s.entry(&sc.w, f, 100 * P, 0, &pol);
        let r = s.post_as(&mut sc.w, &set.set, &x, 2, &[e]);
        sc.expect_err("Q5e x posts before Apply -> 1306 (index 2 not live)", r, Some(pferr::NOT_PUSHER));
        let r = s.send_admin(&mut sc.w, ix_propose_set_params(s.prog, set.set, s.admin.pubkey(), &Params::with_k(2)));
        sc.expect_err("Q5f second Propose while one is pending -> pendingBusy 1309", r, Some(pferr::PENDING_BUSY));
        sc.w.set_slot(eff - 1);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        sc.expect_err("Q6a Apply at effectiveSlot - 1 -> tooEarly 1311", r, Some(pferr::TOO_EARLY));
        let e = s.entry(&sc.w, f, 100 * P, 0, &pol);
        let r = s.post_as(&mut sc.w, &set.set, &x, 2, &[e]);
        sc.expect_err("Q5g x still refused one slot before the delay ends -> 1306", r, Some(pferr::NOT_PUSHER));
        sc.w.set_slot(eff);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        if let Some(t) = landed(sc, "Q6b Apply at effectiveSlot by anyone", r) {
            sc.expect_eq("Q6b EVT_APPLY (kind 1, slot)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::APPLY).collect::<Vec<_>>(), vec![[evt::APPLY, 1, eff, 0, 0]]);
        }
        let st = s.set_state(&sc.w, &set.set);
        sc.expect_eq("Q5h key 2 = x, live, gen 3 (removed +1, added +1), activeFrom = Apply slot; nLive 3; nothing pending",
            (st.keys[2], st.n_live, st.p_kind), (KeyEnt { key: x.pubkey(), active_from: eff, gen: 3, live: 1 }, 3, 0));
        set.pushers[2] = x.insecure_clone();
        let _ = post(sc, &s, &set, 2, f, &pol, 100 * P);
        let _ = post(sc, &s, &set, 0, f, &pol, 100_100_000);
        sc.expect_eq("Q5i after Apply x's post counts: k0 + x write (100.0, slot eff)", s.feed_state(&sc.w, &f).record(), (MAGIC_FEED, 100 * P, 0, eff));
        // control for Q5k: against its OWN stored post (same generation) x's older pubTime is a replay (clock set back, ARTIFICIAL)
        set_clock(&mut sc.w, eff + 2, ts2000 as i64 - 5);
        let r = s.post_as(&mut sc.w, &set.set, &x, 2, &[Entry { feed: f, price: 100 * P, conf: 0, pub_time: ts2000 - 6, tag }]);
        match r {
            Ok(t) => sc.expect_eq("Q5j same generation (x's own stored post newer): replay skip 5", skips(&t).iter().map(|v| v.1).collect::<Vec<_>>(), vec![skip::REPLAY]),
            Err(e) => sc.expect("Q5j lands", false, e.text),
        }
    });
}

#[test]
fn pushfeed_q5k_replacement_not_blocked() {
    require_elf();
    run("pushfeed-q5k-gen", file!(), Expect::Pass, NEEDS, |sc| {
        // BUILD-NOTES 4: the replay / same-slot checks apply only against a stored post of the same key generation.
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(55);
        let tag = tag_of(&pol);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        set_clock(&mut sc.w, 3_000, 1_900_000_000);
        let r = s.post(&mut sc.w, &set, 2, &[Entry { feed: f, price: 100 * P, conf: 0, pub_time: 1_900_000_010, tag }]);
        landed(sc, "Q5k old key 2 posts pubTime T+10 (future, allowed)", r);
        let _ = s.send_guardian(&mut sc.w, ix_remove_key(s.prog, set.set, s.guardian.pubkey(), 2));
        sc.w.set_slot(3_001);
        let x = Keypair::new();
        let _ = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, set.set, s.admin.pubkey(), 2, x.pubkey()));
        // Apply after the delay with unix time held at T (ARTIFICIAL: the cluster clock would have moved ~24 h)
        set_clock(&mut sc.w, 3_001 + D, 1_900_000_000);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        landed(sc, "Q5k Apply", r);
        let r = s.post_as(&mut sc.w, &set.set, &x, 2, &[Entry { feed: f, price: 100 * P, conf: 0, pub_time: 1_900_000_000, tag }]);
        match r {
            Ok(t) => {
                sc.expect_eq("Q5k x posts pubTime T < old gen's stored T+10: no skip (different generation)", skips(&t).len(), 0);
                sc.expect_eq("Q5k stored with gen 3", s.feed_state(&sc.w, &f).posts[2].gen, 3);
            }
            Err(e) => sc.expect("Q5k lands", false, e.text),
        }
    });
}

#[test]
fn pushfeed_q6_window_q14_q15() {
    require_elf();
    run("pushfeed-q6-q14-q15", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let a = s.new_set(&mut sc.w, &Params::with_k(3), 4);
        let b = s.new_set(&mut sc.w, &Params::with_k(3), 4);
        sc.w.set_slot(3_000);
        let (ya, yb) = (Keypair::new().pubkey(), Keypair::new().pubkey());
        let _ = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, a.set, s.admin.pubkey(), 4, ya));
        let _ = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, b.set, s.admin.pubkey(), 4, yb));
        let eff = 3_000 + D;
        sc.w.set_slot(eff + 7 * D - 1);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, a.set));
        landed(sc, "Q6c Apply at effectiveSlot + 7*delay - 1 (last slot of the TTL) lands", r);
        sc.expect_eq("Q6c set A nLive 5", s.set_state(&sc.w, &a.set).n_live, 5);
        sc.w.set_slot(eff + 7 * D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, b.set));
        sc.expect_err("Q6d Apply at effectiveSlot + 7*delay -> expired 1312", r, Some(pferr::EXPIRED));
        sc.expect_eq("Q6d set B unchanged (nLive 4, still pending)", (s.set_state(&sc.w, &b.set).n_live, s.set_state(&sc.w, &b.set).p_kind), (4, 1));
        let stranger = Keypair::new();
        let r = s.send_signed(&mut sc.w, ix_cancel_set(s.prog, b.set, stranger.pubkey()), &stranger);
        sc.expect_err("Q6e stranger Cancel -> 1305", r, Some(pferr::NOT_GUARDIAN));
        let r = s.send_guardian(&mut sc.w, ix_cancel_set(s.prog, b.set, s.guardian.pubkey()));
        if let Some(t) = landed(sc, "Q6f guardian cancels the expired pending change", r) {
            sc.expect_eq("Q6f EVT_CANCEL (set scope 0)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::CANCEL).collect::<Vec<_>>(), vec![[evt::CANCEL, 0, 0, 0, 0]]);
        }
        sc.expect_eq("Q6f pending kind 0", s.set_state(&sc.w, &b.set).p_kind, 0);
        let r = s.send_guardian(&mut sc.w, ix_cancel_set(s.prog, b.set, s.guardian.pubkey()));
        sc.expect_err("Q6g Cancel with nothing pending -> noPending 1310", r, Some(pferr::NO_PENDING));
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, b.set));
        sc.expect_err("Q6h Apply with nothing pending -> 1310", r, Some(pferr::NO_PENDING));
        let r = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, b.set, s.admin.pubkey(), 4, yb));
        landed(sc, "Q6i admin re-proposes", r);
        let r = s.send_admin(&mut sc.w, ix_cancel_set(s.prog, b.set, s.admin.pubkey()));
        landed(sc, "Q6j admin cancels", r);

        // Q14: duplicate / live index / zero key / bad index refused at Propose
        let c = s.new_set(&mut sc.w, &Params::with_k(3), 4);
        let live0 = c.pushers[0].pubkey();
        let r = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, c.set, s.admin.pubkey(), 5, live0));
        sc.expect_err("Q14a AddKey of a live key at a free index -> badKeys 1308", r, Some(pferr::BAD_KEYS));
        let r = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, c.set, s.admin.pubkey(), 1, Keypair::new().pubkey()));
        sc.expect_err("Q14b AddKey at a live index -> 1308", r, Some(pferr::BAD_KEYS));
        let r = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, c.set, s.admin.pubkey(), 5, Address::default()));
        sc.expect_err("Q14c AddKey of the zero key -> 1308", r, Some(pferr::BAD_KEYS));
        let r = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, c.set, s.admin.pubkey(), 8, Keypair::new().pubkey()));
        sc.expect_err("Q14d AddKey at index 8 -> 1308", r, Some(pferr::BAD_KEYS));
        sc.expect_eq("Q14e nothing pending after the refusals", s.set_state(&sc.w, &c.set).p_kind, 0);
        // Q14 at Apply (CRAFTED state: through the 12 ops a key cannot become live while an AddKey is pending, so the Apply
        // re-check is defense in depth; set D is the control without the craft)
        let d = s.new_set(&mut sc.w, &Params::with_k(3), 4);
        let z = Keypair::new().pubkey();
        let s0 = now(&sc.w).0;
        let _ = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, c.set, s.admin.pubkey(), 5, z));
        let _ = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, d.set, s.admin.pubkey(), 5, z));
        let mut cb = sc.w.svm.get_account(&c.set).unwrap();
        let o = 200 + 48 * 6;
        cb.data[o..o + 32].copy_from_slice(z.as_ref());
        cb.data[o + 44] = 1;
        let prog = s.prog;
        sc.w.set_data(&c.set, &prog, cb.data.clone());
        sc.w.set_slot(s0 + D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, c.set));
        sc.expect_err("Q14f CRAFTED: the proposed key became live at index 6 before Apply -> 1308", r, Some(pferr::BAD_KEYS));
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, d.set));
        landed(sc, "Q14g control set (no craft) applies the same AddKey", r);
        let mut cb = sc.w.svm.get_account(&c.set).unwrap();
        cb.data[o + 44] = 0;
        let o5 = 200 + 48 * 5;
        cb.data[o5 + 44] = 1;
        sc.w.set_data(&c.set, &prog, cb.data);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, c.set));
        sc.expect_err("Q14h CRAFTED: the target index became live before Apply -> 1308", r, Some(pferr::BAD_KEYS));

        // Q15: an add that would make 2k <= nLive is accepted at Propose and refused at Apply
        let e = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let s1 = now(&sc.w).0;
        let r = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, e.set, s.admin.pubkey(), 3, Keypair::new().pubkey()));
        landed(sc, "Q15a N=3, k=2: Propose AddKey (would give nLive 4 = 2k) lands", r);
        sc.w.set_slot(s1 + D);
        let before = sc.w.svm.get_account(&e.set).unwrap().data;
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, e.set));
        sc.expect_err("Q15b Apply -> badKeys 1308 (2k > nLive + 1 fails)", r, Some(pferr::BAD_KEYS));
        sc.expect("Q15c set byte-identical after the refused Apply", sc.w.svm.get_account(&e.set).unwrap().data == before, String::new());
    });
}

#[test]
fn pushfeed_set_params_lower_k() {
    require_elf();
    run("pushfeed-setparams", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(6);
        let set = s.new_set(&mut sc.w, &Params::with_k(4), 5);
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(5_000);
        let p3 = Params::with_k(3);
        let stranger = Keypair::new();
        let r = s.send_signed(&mut sc.w, ix_propose_set_params(s.prog, set.set, stranger.pubkey(), &p3), &stranger);
        sc.expect_err("P0a stranger Propose -> 1304", r, Some(pferr::NOT_ADMIN));
        let mut wide = p3;
        wide.band_bps = 101;
        let r = s.send_admin(&mut sc.w, ix_propose_set_params(s.prog, set.set, s.admin.pubkey(), &wide));
        sc.expect_err("P0b SetParams outside the canon (band 101) -> 1307 at Propose", r, Some(pferr::BAD_PARAMS));
        let mut ix = ix_propose_set_params(s.prog, set.set, s.admin.pubkey(), &p3);
        ix.data[1] = 5;
        let r = s.send_admin(&mut sc.w, ix);
        sc.expect_err("P0c unknown Propose kind 5 -> 1307", r, Some(pferr::BAD_PARAMS));
        let r = s.send_admin(&mut sc.w, ix_propose_set_params(s.prog, set.set, s.admin.pubkey(), &p3));
        landed(sc, "P1a Propose SetParams(k 4 -> 3)", r);
        let mut pay = vec![0u8; 48];
        p3.write(&mut pay, 0);
        sc.expect_eq("P1a pending kind 2 with the param block", (s.set_state(&sc.w, &set.set).p_kind, s.set_state(&sc.w, &set.set).p_payload.clone()), (2, pay));
        sc.w.set_slot(5_000 + D - 1);
        for ki in 0..3 {
            let _ = post(sc, &s, &set, ki, f, &pol, 100 * P);
        }
        sc.expect_eq("P1b k=4 still in force one slot before the delay: 3 posts, no write", s.feed_state(&sc.w, &f).agg_count, 0);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        sc.expect_err("P1c Apply one slot early -> 1311", r, Some(pferr::TOO_EARLY));
        sc.w.set_slot(5_000 + D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        landed(sc, "P1d Apply SetParams", r);
        let st = s.set_state(&sc.w, &set.set);
        sc.expect_eq("P1e params = prev = k 3 block, nothing pending", (st.params, st.prev, st.p_kind), (p3, p3, 0));
        let _ = post(sc, &s, &set, 0, f, &pol, 100 * P);
        sc.expect_eq("P1f with k=3 the next post writes (3 fresh agreeing posts)", s.feed_state(&sc.w, &f).agg_count, 1);
        let r = s.send_admin(&mut sc.w, ix_propose_set_params(s.prog, set.set, s.admin.pubkey(), &Params::with_k(2)));
        landed(sc, "P2a Propose SetParams(k 2) with nLive 5 (2k <= nLive) lands", r);
        sc.w.set_slot(5_000 + 2 * D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        sc.expect_err("P2b Apply -> 1308 (keysOk re-checked)", r, Some(pferr::BAD_KEYS));
        // the InitSet / Tighten liveness margin holds for SetParams too: k = nLive (5) is refused at Apply
        let r = s.send_admin(&mut sc.w, ix_cancel_set(s.prog, set.set, s.admin.pubkey()));
        landed(sc, "P2c admin cancels the k 2 change", r);
        let st = s.set_state(&sc.w, &set.set);
        sc.expect_eq("P2c Cancel zeroed the whole pending block (kind, idx, propose, effective, payload)",
            (st.p_kind, st.p_idx, st.p_propose, st.p_effective, st.p_payload.iter().all(|b| *b == 0)), (0, 0, 0, 0, true));
        let r = s.send_admin(&mut sc.w, ix_propose_set_params(s.prog, set.set, s.admin.pubkey(), &Params::with_k(5)));
        landed(sc, "P2d Propose SetParams(k 5) with nLive 5 lands", r);
        sc.w.set_slot(5_000 + 4 * D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        sc.expect_err("P2e Apply k = nLive -> 1308 (k <= nLive - 1)", r, Some(pferr::BAD_KEYS));
        let r = s.send_admin(&mut sc.w, ix_cancel_set(s.prog, set.set, s.admin.pubkey()));
        landed(sc, "P2f cancel", r);
        let r = s.send_admin(&mut sc.w, ix_propose_set_params(s.prog, set.set, s.admin.pubkey(), &Params::with_k(4)));
        landed(sc, "P2g Propose SetParams(k 4 = nLive - 1)", r);
        sc.w.set_slot(5_000 + 6 * D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        landed(sc, "P2h Apply k = nLive - 1 lands", r);
        let st = s.set_state(&sc.w, &set.set);
        sc.expect_eq("P2h k 4 in force, pending block zero", (st.params.k, st.p_kind, st.p_propose, st.p_effective, st.p_payload.iter().all(|b| *b == 0)), (4, 0, 0, 0, true));
    });
}

#[test]
fn pushfeed_q17_tighten_revert() {
    require_elf();
    run("pushfeed-q17-tighten", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let base = Params::with_k(3); // 75 / 30 / 10 / 50 / 50
        let set = s.new_set(&mut sc.w, &base, 5);
        sc.w.set_slot(6_000);
        let tight = |sc: &mut Scenario, p: Params| s.send_admin(&mut sc.w, ix_tighten(s.prog, set.set, s.admin.pubkey(), &p));
        let r = tight(sc, Params { k: 5, ..base });
        sc.expect_err("Q17a Tighten to k = nLive (5) -> badKeys 1308", r, Some(pferr::BAD_KEYS));
        let p4 = Params { k: 4, ..base };
        let r = tight(sc, p4);
        if let Some(t) = landed(sc, "Q17b Tighten to k = 4 = nLive - 1 lands", r) {
            sc.expect_eq("Q17b EVT_TIGHTEN (4)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::TIGHTEN).collect::<Vec<_>>(), vec![[evt::TIGHTEN, 4, 0, 0, 0]]);
        }
        let st = s.set_state(&sc.w, &set.set);
        sc.expect_eq("Q17c params k 4, prev = the old block", (st.params, st.prev), (p4, base));
        let loosen: Vec<(&str, Params)> = vec![
            ("Q17d k 4 -> 3 -> notTighter 1313", Params { k: 3, ..p4 }),
            ("Q17e maxAgeSlots 75 -> 76 -> 1313", Params { max_age_slots: 76, ..p4 }),
            ("Q17f maxAgeSecs 30 -> 31 -> 1313", Params { max_age_secs: 31, ..p4 }),
            ("Q17g maxFutureSecs 10 -> 11 -> 1313", Params { max_future_secs: 11, ..p4 }),
            ("Q17h bandBps 50 -> 51 -> 1313", Params { band_bps: 51, ..p4 }),
            ("Q17i confCapBps 50 -> 51 -> 1313", Params { conf_cap_bps: 51, ..p4 }),
        ];
        for (name, p) in loosen {
            let r = tight(sc, p);
            sc.expect_err(name, r, Some(pferr::NOT_TIGHTER));
        }
        let r = tight(sc, Params { band_bps: 9, ..p4 });
        sc.expect_err("Q17j tighter but below the canon floor (band 9) -> 1307", r, Some(pferr::BAD_PARAMS));
        let r = s.send_guardian(&mut sc.w, ix_tighten(s.prog, set.set, s.guardian.pubkey(), &p4));
        sc.expect_err("Q17k guardian Tighten -> 1304", r, Some(pferr::NOT_ADMIN));
        let r = s.send_admin(&mut sc.w, ix_revert_tighten(s.prog, set.set, s.admin.pubkey()));
        sc.expect_err("Q17l admin RevertTighten -> notGuardian 1305", r, Some(pferr::NOT_GUARDIAN));
        let r = s.send_guardian(&mut sc.w, ix_revert_tighten(s.prog, set.set, s.guardian.pubkey()));
        if let Some(t) = landed(sc, "Q17m guardian RevertTighten", r) {
            sc.expect_eq("Q17m EVT_REVERT (3)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::REVERT).collect::<Vec<_>>(), vec![[evt::REVERT, 3, 0, 0, 0]]);
        }
        sc.expect_eq("Q17n params back to the k 3 block", s.set_state(&sc.w, &set.set).params, base);
        // Tighten clears a pending change
        let z = Keypair::new().pubkey();
        let _ = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, set.set, s.admin.pubkey(), 5, z));
        let r = tight(sc, p4);
        landed(sc, "Q17o Tighten k 4 with an AddKey pending", r);
        sc.expect_eq("Q17o pending cleared", s.set_state(&sc.w, &set.set).p_kind, 0);
        let s0 = now(&sc.w).0;
        sc.w.set_slot(s0 + D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        sc.expect_err("Q17p the cleared AddKey cannot be applied -> 1310", r, Some(pferr::NO_PENDING));
        // RevertTighten re-checks keysOk: k 4 (prev 3), add a 6th key, revert to k 3 would give 2k = nLive
        let _ = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, set.set, s.admin.pubkey(), 5, z));
        let s1 = now(&sc.w).0;
        sc.w.set_slot(s1 + D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        landed(sc, "Q17q AddKey applies under k 4 (nLive 6)", r);
        let r = s.send_guardian(&mut sc.w, ix_revert_tighten(s.prog, set.set, s.guardian.pubkey()));
        sc.expect_err("Q17r RevertTighten to k 3 with nLive 6 -> 1308", r, Some(pferr::BAD_KEYS));
        // Tighten needs nLive >= 3
        let small = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let _ = s.send_guardian(&mut sc.w, ix_remove_key(s.prog, small.set, s.guardian.pubkey(), 0));
        let r = s.send_admin(&mut sc.w, ix_tighten(s.prog, small.set, s.admin.pubkey(), &Params::with_k(2)));
        sc.expect_err("Q17s Tighten with nLive 2 -> 1308", r, Some(pferr::BAD_KEYS));
        // RevertTighten never goes back past an applied SetParams
        let g = s.new_set(&mut sc.w, &base, 5);
        let _ = s.send_admin(&mut sc.w, ix_tighten(s.prog, g.set, s.admin.pubkey(), &Params { band_bps: 40, ..base }));
        let p45 = Params { band_bps: 45, ..base };
        let _ = s.send_admin(&mut sc.w, ix_propose_set_params(s.prog, g.set, s.admin.pubkey(), &p45));
        let s2 = now(&sc.w).0;
        sc.w.set_slot(s2 + D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, g.set));
        landed(sc, "Q17t Tighten band 40, then SetParams band 45 applied", r);
        let r = s.send_guardian(&mut sc.w, ix_revert_tighten(s.prog, g.set, s.guardian.pubkey()));
        landed(sc, "Q17u RevertTighten lands", r);
        let st = s.set_state(&sc.w, &g.set);
        sc.expect_eq("Q17v params stay the applied SetParams (band 45), not the pre-Tighten band 50", (st.params, st.prev), (p45, p45));
    });
}

#[test]
fn pushfeed_set_policy_close_feed() {
    require_elf();
    run("pushfeed-policy-close", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let (p1, p2, p3) = (policy(31), policy(32), policy(33));
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let f = s.new_feed(&mut sc.w, &set.set, &p1);
        sc.w.set_slot(7_000);
        let stranger = Keypair::new();
        let r = s.send_signed(&mut sc.w, ix_propose_set_policy(s.prog, f, set.set, stranger.pubkey(), &p2), &stranger);
        sc.expect_err("C0a stranger SetPolicy -> 1304", r, Some(pferr::NOT_ADMIN));
        let r = s.send_admin(&mut sc.w, ix_propose_set_policy(s.prog, f, set.set, s.admin.pubkey(), &p2));
        let eff = 7_000 + D;
        if let Some(t) = landed(sc, "C1a Propose SetPolicy(p2)", r) {
            sc.expect_eq("C1a EVT_PROPOSE (kind 3, 7000, eff, feed scope 1)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::PROPOSE).collect::<Vec<_>>(), vec![[evt::PROPOSE, 3, 7_000, eff, 1]]);
        }
        let fs = s.feed_state(&sc.w, &f);
        sc.expect_eq("C1b feed pending (kind 3, 7000, eff, p2); policy still p1", (fs.p_kind, fs.p_propose, fs.p_effective, fs.p_policy, fs.policy), (3, 7_000, eff, p2, p1));
        let r = s.send_admin(&mut sc.w, ix_propose_close_feed(s.prog, f, set.set, s.admin.pubkey()));
        sc.expect_err("C1c second feed Propose -> 1309", r, Some(pferr::PENDING_BUSY));
        let e2 = s.entry(&sc.w, f, 100 * P, 0, &p2);
        let r = s.post(&mut sc.w, &set, 0, &[e2]);
        sc.expect_eq("C1d before Apply a post tagged p2 is skipped (policy 7)", r.map(|t| skips(&t).iter().map(|x| x.1).collect::<Vec<_>>()).ok(), Some(vec![skip::POLICY]));
        sc.w.set_slot(eff - 1);
        let r = s.send_anyone(&mut sc.w, ix_apply_feed(s.prog, f, set.set, s.admin.pubkey()));
        sc.expect_err("C1e Apply one slot early -> 1311", r, Some(pferr::TOO_EARLY));
        sc.w.set_slot(eff);
        let r = s.send_anyone(&mut sc.w, ix_apply_feed(s.prog, f, set.set, s.admin.pubkey()));
        landed(sc, "C1f Apply SetPolicy", r);
        let fs = s.feed_state(&sc.w, &f);
        sc.expect_eq("C1g policy = p2, nothing pending", (fs.policy, fs.p_kind), (p2, 0));
        let e1 = s.entry(&sc.w, f, 100 * P, 0, &p1);
        let r = s.post(&mut sc.w, &set, 0, &[e1]);
        sc.expect_eq("C1h after Apply the p1 tag is skipped", r.map(|t| skips(&t).iter().map(|x| x.1).collect::<Vec<_>>()).ok(), Some(vec![skip::POLICY]));
        let e2 = s.entry(&sc.w, f, 100 * P, 0, &p2);
        let r = s.post(&mut sc.w, &set, 0, &[e2]);
        sc.expect_eq("C1i and the p2 tag is stored", r.map(|t| skips(&t).len()).ok(), Some(0));
        let r = s.send_admin(&mut sc.w, ix_propose_set_policy(s.prog, f, set.set, s.admin.pubkey(), &p3));
        landed(sc, "C2a Propose SetPolicy(p3)", r);
        let r = s.send_guardian(&mut sc.w, ix_cancel_feed(s.prog, f, set.set, s.guardian.pubkey()));
        if let Some(t) = landed(sc, "C2b guardian cancels the feed change", r) {
            sc.expect_eq("C2b EVT_CANCEL (feed scope 1)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::CANCEL).collect::<Vec<_>>(), vec![[evt::CANCEL, 1, 0, 0, 0]]);
        }
        let r = s.send_guardian(&mut sc.w, ix_cancel_feed(s.prog, f, set.set, s.guardian.pubkey()));
        sc.expect_err("C2c feed Cancel with nothing pending -> 1310", r, Some(pferr::NO_PENDING));
        let r = s.send_anyone(&mut sc.w, ix_apply_feed(s.prog, f, set.set, s.admin.pubkey()));
        sc.expect_err("C2d feed Apply with nothing pending -> 1310", r, Some(pferr::NO_PENDING));
        // CloseFeed
        let s0 = now(&sc.w).0;
        let r = s.send_admin(&mut sc.w, ix_propose_close_feed(s.prog, f, set.set, s.admin.pubkey()));
        landed(sc, "C3a Propose CloseFeed", r);
        sc.w.set_slot(s0 + D);
        let r = s.send_anyone(&mut sc.w, ix_apply_feed(s.prog, f, set.set, s.guardian.pubkey()));
        sc.expect_err("C3b Apply CloseFeed with recipient != admin -> badRecipient 1318", r, Some(pferr::BAD_RECIPIENT));
        let feed_lam = sc.w.svm.get_account(&f).unwrap().lamports;
        let admin_lam = sc.w.svm.get_account(&s.admin.pubkey()).unwrap().lamports;
        let r = s.send_anyone(&mut sc.w, ix_apply_feed(s.prog, f, set.set, s.admin.pubkey()));
        if let Some(t) = landed(sc, "C3c Apply CloseFeed to the admin", r) {
            sc.expect_eq("C3c EVT_APPLY (kind 4, slot, feed scope 1, lamports)", log64s(&t.logs).into_iter().filter(|e| e[0] == evt::APPLY).collect::<Vec<_>>(), vec![[evt::APPLY, 4, s0 + D, 1, feed_lam]]);
        }
        sc.expect_eq("C3d admin received the feed's lamports", sc.w.svm.get_account(&s.admin.pubkey()).unwrap().lamports, admin_lam + feed_lam);
        let gone = sc.w.svm.get_account(&f).map(|a| (a.lamports, a.data.len())).unwrap_or((0, 0));
        sc.expect_eq("C3e feed account closed (0 lamports, no data after the tx)", gone, (0, 0));
        let e2 = s.entry(&sc.w, f, 100 * P, 0, &p2);
        let r = s.post(&mut sc.w, &set, 0, &[e2]);
        sc.expect_err("C3f Post to the closed feed -> badFeed 1302", r, Some(pferr::BAD_FEED));
    });
}
