//! PushFeed mutant-survivor rows (ADDON-SAFETY-CHECKLIST item 4): one row per money-path guard that no earlier row pinned.
//! M1 the k = 8 edge of the canon, M2 re-adding a removed key at the quorum edge, M3 forged root accounts (owner / size /
//! magic), M4 forged set (size), M5 forged feed (second magic), M6 a stored post with price 0, M7 params k = 8 / 9 / 0 in
//! the aggregation. The forged accounts cannot exist on chain (only the program writes accounts it owns); the rows inject them
//! so the guard that refuses them is what the row measures. Each row names the mutants it kills (Gm<id> of gen_pushfeed_mutants.py).
use scenario_harness::addons::pushfeed::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

const P: u64 = 1_000_000;
const D: u64 = DELAY_MIN;

fn bytes(sc: &Scenario, a: &Address) -> Vec<u8> {
    sc.w.svm.get_account(a).expect("account").data
}
/// Replace the root account (accounts[1] of every set-scope ix builder) by `fake`.
fn with_root(mut ix: Instruction, fake: Address) -> Instruction {
    ix.accounts[1].pubkey = fake;
    ix
}
fn put_params(d: &mut [u8], p: &Params) {
    p.write(d, 8);
}

/// Kills Gm013CMP (paramsCanon k <= 8 -> k < 8): k = 8 is inside the canon, so InitSet refuses it only through the liveness
/// margin (k + 1 <= nKeys -> badKeys 1308), and ProposeSetParams stores it.
#[test]
fn pushfeed_ms_m1_canon_k8() {
    require_elf();
    run("pushfeed-ms-m1-k8", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let set = s.new_set(&mut sc.w, &Params::with_k(5), 8);
        let fresh = s.alloc_set(&mut sc.w);
        let keys: Vec<Address> = (0..8).map(|_| Keypair::new().pubkey()).collect();
        let r = s.init_set(&mut sc.w, &fresh, &Params::with_k(8), &keys);
        sc.expect_err("M1a InitSet k=8, N=8: canon ok, k+1 <= nKeys fails -> badKeys 1308 (not badParams 1307)", r, Some(pferr::BAD_KEYS));
        let r = s.init_set(&mut sc.w, &fresh, &Params::with_k(9), &keys);
        sc.expect_err("M1b InitSet k=9 -> badParams 1307 (the canon upper edge)", r, Some(pferr::BAD_PARAMS));
        sc.w.set_slot(1_000);
        let r = s.send_admin(&mut sc.w, ix_propose_set_params(s.prog, set.set, s.admin.pubkey(), &Params::with_k(8)));
        landed(sc, "M1c Propose SetParams k=8 is in the canon and is stored", r);
        let st = s.set_state(&sc.w, &set.set);
        sc.expect_eq("M1c pending kind 2, payload k = 8", (st.p_kind, u64_at(&st.p_payload, 0)), (2, 8));
        sc.w.set_slot(1_000 + D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        sc.expect_err("M1d Apply of k=8 with nLive 8 -> badKeys 1308 (liveness margin)", r, Some(pferr::BAD_KEYS));
    });
}

/// Kills Gm024CMP (keysOk k <= nLive -> k < nLive) and Gm045IT (the duplicate scan also looks at dead keys): remove down to
/// nLive = 1 < k, re-add the removed key (its bytes stay in the dead entry) and apply: nLive = k is allowed.
#[test]
fn pushfeed_ms_m2_readd_removed_key() {
    require_elf();
    run("pushfeed-ms-m2-readd", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        sc.w.set_slot(5_000);
        for idx in [1u8, 2] {
            let r = s.send_admin(&mut sc.w, ix_remove_key(s.prog, set.set, s.admin.pubkey(), idx));
            landed(sc, &format!("M2a admin removes key {idx}"), r);
        }
        sc.expect_eq("M2a nLive 1 (k = 2 unreachable, allowed: stale beats wrong)", s.set_state(&sc.w, &set.set).n_live, 1);
        let k1 = set.pushers[1].pubkey();
        let r = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, set.set, s.admin.pubkey(), 1, k1));
        landed(sc, "M2b Propose AddKey(idx 1, the removed key 1 again): a dead entry is not a duplicate", r);
        let eff = 5_000 + D;
        sc.w.set_slot(eff);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        landed(sc, "M2c Apply: nLive 2 = k is allowed (keysOk 2 2)", r);
        let st = s.set_state(&sc.w, &set.set);
        sc.expect_eq("M2c key 1 live again with gen 3, nLive 2, nothing pending", (st.keys[1].key, st.keys[1].live, st.keys[1].gen, st.n_live, st.p_kind), (k1, 1, 3, 2, 0));
    });
}

/// Kills Gm025GD (checkRoot owner), Gm026GD (size) and Gm027GD (magic): the root slot holds an account that is not THE root but
/// names the attacker as admin. Every set-scope handler must refuse it with badRoot 1300 and leave the set untouched.
#[test]
fn pushfeed_ms_m3_forged_root() {
    require_elf();
    run("pushfeed-ms-m3-forged-root", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        sc.w.set_slot(2_000);
        let attacker = Keypair::new();
        let real = bytes(sc, &s.root);
        let mut forged = real.clone();
        forged[8..40].copy_from_slice(attacker.pubkey().as_ref()); // admin and guardian = attacker
        forged[40..72].copy_from_slice(attacker.pubkey().as_ref());
        let set_before = bytes(sc, &set.set);
        let newkey = Keypair::new().pubkey();
        let other_prog = Keypair::new().pubkey();
        let variants: Vec<(&str, Address, Vec<u8>, Address)> = vec![
            ("M3a owner = another program (attacker's own program wrote it)", Keypair::new().pubkey(), forged.clone(), other_prog),
            ("M3b program-owned, 200 B (size != 192)", Keypair::new().pubkey(), { let mut d = forged.clone(); d.extend_from_slice(&[0u8; 8]); d }, s.prog),
            ("M3c program-owned, 192 B, magic 0", Keypair::new().pubkey(), { let mut d = forged.clone(); d[0..4].copy_from_slice(&[0u8; 4]); d }, s.prog),
            ("M3d program-owned zeroed 192 B (creatable by anyone with CreateAccount)", Keypair::new().pubkey(), vec![0u8; 192], s.prog),
        ];
        for (name, addr, data, owner) in variants {
            sc.w.set_data(&addr, &owner, data);
            let r = s.send_signed(&mut sc.w, with_root(ix_propose_add_key(s.prog, set.set, attacker.pubkey(), 5, newkey), addr), &attacker);
            sc.expect_err(&format!("{name}: Propose AddKey by its 'admin' -> badRoot 1300"), r, Some(pferr::BAD_ROOT));
            let r = s.send_signed(&mut sc.w, with_root(ix_remove_key(s.prog, set.set, attacker.pubkey(), 0), addr), &attacker);
            sc.expect_err(&format!("{name}: RemoveKey by its 'guardian' -> badRoot 1300"), r, Some(pferr::BAD_ROOT));
        }
        sc.expect("M3e the set is byte-identical after every refused call", bytes(sc, &set.set) == set_before, String::new());
    });
}

/// Kills Gm029GD (checkSet size): a program-owned account of 641 B that is a byte copy of a set (+ 1 byte).
#[test]
fn pushfeed_ms_m4_forged_set_size() {
    require_elf();
    run("pushfeed-ms-m4-forged-set", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        sc.w.set_slot(2_000);
        let mut d = bytes(sc, &set.set);
        d.push(0);
        let fake = Keypair::new().pubkey();
        sc.w.set_data(&fake, &s.prog, d.clone());
        let r = s.send_admin(&mut sc.w, ix_remove_key(s.prog, fake, s.admin.pubkey(), 0));
        sc.expect_err("M4a RemoveKey on a 641 B set copy -> badSet 1301", r, Some(pferr::BAD_SET));
        let pol = policy(70);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        let e = s.entry(&sc.w, feed, 100 * P, 0, &pol);
        let r = s.post_as(&mut sc.w, &fake, &set.pushers[0].insecure_clone(), 0, &[e]);
        sc.expect_err("M4b Post against the 641 B set copy -> badSet 1301 (not setMismatch 1303)", r, Some(pferr::BAD_SET));
        sc.expect("M4c the copy is unchanged", bytes(sc, &fake) == d, String::new());
    });
}

/// Kills Gm034GD (checkFeed second magic "PFDA"): a feed of this program, bound to the real set, whose bytes 32..36 are not "PFDA".
#[test]
fn pushfeed_ms_m5_forged_feed_magic2() {
    require_elf();
    run("pushfeed-ms-m5-forged-feed", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(71);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(2_000);
        let mut d = bytes(sc, &feed);
        d[32..36].copy_from_slice(&[0u8; 4]);
        sc.w.set_data(&feed, &s.prog, d.clone());
        let e = s.entry(&sc.w, feed, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 0, &[e]);
        sc.expect_err("M5a Post to a feed with magic2 = 0 -> badFeed 1302", r, Some(pferr::BAD_FEED));
        sc.expect("M5b the feed bytes are unchanged", bytes(sc, &feed) == d, String::new());
    });
}

/// Kills Gm005CMP (countsU price > 0 -> >= 0): two stored posts with price 0, current generation, fresh. The third key posts 100.
/// With the guard they do not count (F = 1 < k, no write); without it F = 3, m = 0, A = {0, 0}, the record is written with price 0.
#[test]
fn pushfeed_ms_m6_zero_price_stored_post() {
    require_elf();
    run("pushfeed-ms-m6-zero-price", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(72);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(3_000);
        let ts = now(&sc.w).1;
        let mut d = bytes(sc, &feed);
        for i in 0..2usize {
            let o = 120 + 40 * i;
            d[o..o + 16].fill(0); // price 0, conf 0
            d[o + 16..o + 24].copy_from_slice(&ts.to_le_bytes());
            d[o + 24..o + 32].copy_from_slice(&3_000u64.to_le_bytes());
            d[o + 32..o + 36].copy_from_slice(&1u32.to_le_bytes()); // gen 1 = the keys' generation
        }
        sc.w.set_data(&feed, &s.prog, d);
        sc.w.set_slot(3_001);
        let e = s.entry(&sc.w, feed, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 2, &[e]);
        landed(sc, "M6a key 2 posts 100", r);
        let fs = s.feed_state(&sc.w, &feed);
        sc.expect_eq("M6b price-0 posts do not count: no write (record 0, aggCount 0)", (fs.record(), fs.agg_count), ((MAGIC_FEED, 0, 0, 0), 0));
    });
}

/// Kills Gm068CMP (aggregateFeed k <= 8 -> k < 8) and Gm069GD (k == 0 early return): params.k injected in a set with 8 keys.
/// k = 8: the first post lands (F = 1 < 8, no write). k = 9: the post reverts badParams 1307. k = 0: no write (without the
/// guard one post would be written as the median of F = 1).
#[test]
fn pushfeed_ms_m7_injected_k() {
    require_elf();
    run("pushfeed-ms-m7-injected-k", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(73);
        let set = s.new_set(&mut sc.w, &Params::with_k(5), 8);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(4_000);
        let orig = bytes(sc, &set.set);
        let with_k = |sc: &mut Scenario, k: u64| {
            let mut d = orig.clone();
            put_params(&mut d, &Params::with_k(k));
            sc.w.set_data(&set.set, &s.prog, d);
        };
        with_k(sc, 8);
        let e = s.entry(&sc.w, feed, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 0, &[e]);
        landed(sc, "M7a k = 8 (== KEYS_MAX): the post lands, F = 1 < k", r);
        sc.expect_eq("M7a no write", s.feed_state(&sc.w, &feed).agg_count, 0);
        sc.w.set_slot(4_001);
        with_k(sc, 9);
        let e = s.entry(&sc.w, feed, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 1, &[e]);
        sc.expect_err("M7b k = 9 > KEYS_MAX -> badParams 1307", r, Some(pferr::BAD_PARAMS));
        sc.w.set_slot(4_002);
        with_k(sc, 0);
        let e = s.entry(&sc.w, feed, 100 * P, 0, &pol);
        let r = s.post(&mut sc.w, &set, 2, &[e]);
        landed(sc, "M7c k = 0: the post lands", r);
        let fs = s.feed_state(&sc.w, &feed);
        sc.expect_eq("M7c k = 0 never writes the record (record 0, aggCount 0)", (fs.record(), fs.agg_count), ((MAGIC_FEED, 0, 0, 0), 0));
    });
}

/// Kills Gm113GD (`if b < 5 then return`), Gm117GD (`b < 7`) and Gm119GD (`b < 8`) in postChain: batches of exactly 4, 5, 6 and 7
/// entries with exactly 2 + B accounts. Without the early return the chain walks one more step, whose account-count guard
/// (n >= 3 + B) then reverts badBatch 1317 (and, with extra accounts, would post an entry read past the instruction data).
#[test]
fn pushfeed_ms_m8_batch_sizes_4_to_7() {
    require_elf();
    run("pushfeed-ms-m8-batch", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(74);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        sc.w.set_slot(6_000);
        for b in 4..=7usize {
            let feeds: Vec<Address> = (0..b).map(|_| s.new_feed(&mut sc.w, &set.set, &pol)).collect();
            // key 0 posts the batch (no quorum yet), then key 1 posts the same feeds one slot later: every entry completes a quorum
            for (ki, slot) in [(0usize, 6_000 + 10 * b as u64), (1, 6_001 + 10 * b as u64)] {
                sc.w.set_slot(slot);
                let ents: Vec<Entry> = feeds.iter().map(|f| s.entry(&sc.w, *f, 100 * P, 0, &pol)).collect();
                let r = s.post(&mut sc.w, &set, ki, &ents);
                if let Some(t) = landed(sc, &format!("M8 batch of {b} by k{ki} with {} accounts lands", 2 + b), r) {
                    let written = if ki == 1 { b as u64 } else { 0 };
                    sc.expect_eq(&format!("M8 B={b} k{ki}: EVT_POST (key, B, written, slot)"), post_evt(&t), Some((ki as u64, b as u64, written, slot)));
                }
            }
            let ok = feeds.iter().all(|f| s.feed_state(&sc.w, f).record() == (MAGIC_FEED, 100 * P, 0, 6_000 + 10 * b as u64));
            sc.expect(&format!("M8 B={b}: all {b} records = (100e6, 0, slot of k0's post)"), ok, String::new());
        }
    });
}
