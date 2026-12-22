//! PushFeed mutant-survivor rows, batch 2 (ADDON-SAFETY-CHECKLIST item 4). One table-driven row per guard family:
//! U unrolled postChain / pauseChain batch sweeps, D duplicate-account guards (requireNonDup), W writable guards, A argument-count
//! guards, F forged upgrade-authority accounts (InitRoot), K key-index guards (idx / ki >= 8 aliases through `& 7`), I injected
//! state (defence in depth: states only the program could write, which v1.1 never writes), P forged feed in SetPause,
//! R InitRoot on a pre-funded root with a wrong size. Each row names the mutants it kills (Gm<id> of gen_pushfeed_mutants.py).
use scenario_harness::addons::pushfeed::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::World;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;


macro_rules! ld {
    ($sc:expr, $n:expr, $e:expr) => {{
        let r = $e;
        landed($sc, $n, r)
    }};
}
macro_rules! eb {
    ($sc:expr, $n:expr, $e:expr, $needle:expr) => {{
        let r = $e;
        expect_builtin($sc, $n, r, $needle)
    }};
}

const P: u64 = 1_000_000;
const D: u64 = DELAY_MIN;

fn bytes(sc: &Scenario, a: &Address) -> Vec<u8> {
    sc.w.svm.get_account(a).expect("account").data
}

/// A stack whose program id starts with a byte >= 12: an instruction that reads one byte past its data (the program id follows the
/// data in the input) then sees an opcode / scope / kind / idx that is NOT a valid small value, so a deleted length guard cannot
/// land on the same error by coincidence.
fn deploy_hi(w: &mut World) -> PfStack {
    loop {
        let s = PfStack::load_only(w, D);
        if s.prog.as_ref()[0] < 12 {
            continue;
        }
        let ix = ix_init_root(s.prog, s.upgrade_auth.pubkey(), s.admin.pubkey(), s.guardian.pubkey(), s.pauser0.pubkey(), s.pauser1.pubkey(), D);
        let ua = s.upgrade_auth.insecure_clone();
        w.send_as(&[ix], &[&ua]).unwrap_or_else(|e| panic!("InitRoot: {e} {:?}", e.logs));
        return s;
    }
}

/// Send `ix` signed by whichever of `kps` is still a signer of the (edited) instruction.
fn send_edited(sc: &mut Scenario, ix: Instruction, kps: &[&Keypair]) -> Result<Sent, Fail> {
    let signers: Vec<&Keypair> = kps.iter().copied().filter(|k| ix.accounts.iter().any(|m| m.is_signer && m.pubkey == k.pubkey())).collect();
    sc.w.send_raw(&[ix], &signers)
}

/// Kills the odd postChain ids Gm121GD, 123, 125, ..., 159 (`if b < J then return` deleted for J = 9..28): a batch of exactly B
/// entries with exactly 2 + B accounts, B = 8..28 (B = 28 has no guard; it is the control). Without the early return the chain walks
/// one more step, whose `n >= 3 + B` guard reverts the whole tx badBatch 1317. The even ids 122..160 (`n >= 3 + j` deleted) are
/// implied by handlePost's `n >= 2 + b` (see the report); they are not killed here.
#[test]
fn pushfeed_ms2_u1_post_batch_sweep() {
    require_elf();
    run("pushfeed-ms2-u1-post-batch", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(81);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        sc.w.set_slot(20_000);
        let feeds: Vec<Address> = (0..28).map(|_| s.new_feed(&mut sc.w, &set.set, &pol)).collect();
        for b in 8..=28usize {
            let slot0 = 20_000 + 200 * (b as u64 - 7); // > maxAgeSlots 75 and maxAgeSecs 30 s apart: a round never sees the last round's posts
            for (ki, slot) in [(0usize, slot0), (1, slot0 + 1)] {
                sc.w.set_slot(slot);
                let ents: Vec<Entry> = feeds[..b].iter().map(|f| s.entry(&sc.w, *f, 100 * P, 0, &pol)).collect();
                let r = s.post(&mut sc.w, &set, ki, &ents);
                if let Some(t) = landed(sc, &format!("U1 batch of {b} by k{ki} with {} accounts lands", 2 + b), r) {
                    let written = if ki == 1 { b as u64 } else { 0 };
                    sc.expect_eq(&format!("U1 B={b} k{ki}: EVT_POST (key, B, written, slot)"), post_evt(&t), Some((ki as u64, b as u64, written, slot)));
                }
            }
            let ok = feeds[..b].iter().all(|f| s.feed_state(&sc.w, f).record() == (MAGIC_FEED, 100 * P, 0, slot0));
            sc.expect(&format!("U1 B={b}: all {b} records = (100e6, 0, slot of k0's post)"), ok, String::new());
        }
    });
}

/// Kills the pauseChain ids Gm353IT (`if on == 1` forced: an unpause also zeroes price and publishSlot) and
/// Gm357GD, 359GD, 360GD ... 379GD, 381GD, 382GD (`if n < N then return ()` deleted): SetPause on / off of exactly m = 1..28
/// feeds (n = 2 + m accounts). Without the early return the chain walks one account past the list (the first bytes of the
/// instruction data read as an account header) and the tx reverts.
#[test]
fn pushfeed_ms2_u2_pause_batch_sweep() {
    require_elf();
    run("pushfeed-ms2-u2-pause-batch", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(82);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        sc.w.set_slot(30_000);
        let feeds: Vec<Address> = (0..28).map(|_| s.new_feed(&mut sc.w, &set.set, &pol)).collect();
        for (ki, slot) in [(0usize, 30_010u64), (1, 30_011)] {
            sc.w.set_slot(slot);
            let ents: Vec<Entry> = feeds.iter().map(|f| s.entry(&sc.w, *f, 100 * P, 7_000, &pol)).collect();
            let r = s.post(&mut sc.w, &set, ki, &ents);
            landed(sc, &format!("U2a k{ki} posts all 28 feeds"), r);
        }
        let live = |sc: &Scenario, f: &Address| s.feed_state(&sc.w, f).record();
        sc.expect("U2b 28 live records (100e6, 7000, 30010)", feeds.iter().all(|f| live(sc, f) == (MAGIC_FEED, 100 * P, 7_000, 30_010)), String::new());
        // Gm353IT: unpause of a feed that is not paused keeps its record
        sc.w.set_slot(30_012);
        let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &feeds[..3], 0));
        landed(sc, "U2c guardian unpauses 3 live (never paused) feeds", r);
        sc.expect("U2c their records are untouched (price, conf, publishSlot kept; only `paused` is written)",
            feeds[..3].iter().all(|f| live(sc, f) == (MAGIC_FEED, 100 * P, 7_000, 30_010) && s.feed_state(&sc.w, f).paused == 0), String::new());
        // pause m = 1..28, then unpause m = 1..28
        for m in 1..=28usize {
            sc.w.set_slot(30_020 + m as u64);
            let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &feeds[..m], 1));
            if let Some(t) = landed(sc, &format!("U2d pause {m} feeds ({} accounts) lands", 2 + m), r) {
                sc.expect_eq(&format!("U2d m={m}: EVT_PAUSE (on 1, m)"), log64s(&t.logs).into_iter().filter(|e| e[0] == evt::PAUSE).collect::<Vec<_>>(), vec![[evt::PAUSE, 1, m as u64, 0, 0]]);
            }
            let ok = (0..28).all(|i| {
                let fs = s.feed_state(&sc.w, &feeds[i]);
                if i < m { fs.paused == 1 && fs.record() == (MAGIC_FEED, 0, 7_000, 0) } else { fs.paused == 0 && fs.record() == (MAGIC_FEED, 100 * P, 7_000, 30_010) }
            });
            sc.expect(&format!("U2d m={m}: exactly the first {m} feeds are paused and zeroed, the rest untouched"), ok, String::new());
        }
        for m in 1..=28usize {
            sc.w.set_slot(30_100 + m as u64);
            let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &feeds[..m], 0));
            if let Some(t) = landed(sc, &format!("U2e unpause {m} feeds lands"), r) {
                sc.expect_eq(&format!("U2e m={m}: EVT_PAUSE (on 0, m)"), log64s(&t.logs).into_iter().filter(|e| e[0] == evt::PAUSE).collect::<Vec<_>>(), vec![[evt::PAUSE, 0, m as u64, 0, 0]]);
            }
            let ok = (0..28).all(|i| s.feed_state(&sc.w, &feeds[i]).paused == if i < m { 0 } else { 1 });
            sc.expect(&format!("U2e m={m}: exactly the first {m} feeds are unpaused"), ok, String::new());
        }
    });
}

/// Kills every requireNonDup guard that is not on the first account: for each handler and each account position i >= 1, account i is
/// replaced by a duplicate of every earlier position j < i (same key and flags). v1.1 answers aliasedAccounts 109 before it reads
/// anything; with that guard deleted the program reads the 8-byte duplicate stub as an account header and fails differently (or lands).
/// The guard on account 0 cannot be hit: the runtime never serialises the first instruction account as a duplicate (EQUIVALENT).
/// Kills Gm166GD, 195-198, 215-216, 229-231, 250-251, 267-269, 282, 296-298, 310-311, 317-319, 325-326, 333-334, 342-343, 385, 405.
#[test]
fn pushfeed_ms2_d1_duplicate_accounts() {
    require_elf();
    run("pushfeed-ms2-d1-dup", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let s0 = PfStack::load_only(&mut sc.w, D); // no root yet: for InitRoot
        let pol = policy(83);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        let feed2 = s.new_feed(&mut sc.w, &set.set, &pol);
        let fresh_set = s.alloc_set(&mut sc.w);
        let fresh_feed = sc.w.alloc(&s.prog, FEED_SIZE);
        sc.w.set_slot(2_000);
        let (adm, gu) = (s.admin.pubkey(), s.guardian.pubkey());
        let newkey = Keypair::new().pubkey();
        let keys: Vec<Address> = (0..3).map(|_| Keypair::new().pubkey()).collect();
        let e = s.entry(&sc.w, feed, 100 * P, 0, &pol);
        let e2 = s.entry(&sc.w, feed2, 100 * P, 0, &pol);
        let recip = Keypair::new().pubkey();
        let rows: Vec<(&str, Instruction)> = vec![
            ("InitRoot", ix_init_root(s0.prog, s0.upgrade_auth.pubkey(), s0.admin.pubkey(), s0.guardian.pubkey(), s0.pauser0.pubkey(), s0.pauser1.pubkey(), D)),
            ("InitSet", ix_init_set(s.prog, fresh_set, adm, &Params::with_k(2), &keys)),
            ("InitFeed", ix_init_feed(s.prog, fresh_feed, set.set, adm, -6, &pol)),
            ("Propose AddKey", ix_propose_add_key(s.prog, set.set, adm, 5, newkey)),
            ("Propose SetPolicy", ix_propose_set_policy(s.prog, feed, set.set, adm, &policy(84))),
            ("Apply set", ix_apply_set(s.prog, set.set)),
            ("Apply feed", ix_apply_feed(s.prog, feed, set.set, recip)),
            ("Cancel set", ix_cancel_set(s.prog, set.set, adm)),
            ("Cancel feed", ix_cancel_feed(s.prog, feed, set.set, adm)),
            ("RemoveKey", ix_remove_key(s.prog, set.set, gu, 2)),
            ("Tighten", ix_tighten(s.prog, set.set, adm, &Params::with_k(2))),
            ("RevertTighten", ix_revert_tighten(s.prog, set.set, gu)),
            ("SetPause", ix_set_pause(s.prog, gu, &[feed, feed2], 1)),
            ("SetPausers", ix_set_pausers(s.prog, gu, s.pauser0.pubkey(), s.pauser1.pubkey())),
            ("Post", ix_post(s.prog, set.pushers[0].pubkey(), set.set, 0, &[e, e2])),
        ];
        let all: Vec<&Keypair> = vec![&s.admin, &s.guardian, &s.upgrade_auth, &s0.upgrade_auth, &set.pushers[0]];
        let before = (bytes(sc, &set.set), bytes(sc, &feed), bytes(sc, &s.root));
        for (name, ix) in rows {
            for i in 1..ix.accounts.len() {
                for j in 0..i {
                    let mut d = ix.clone();
                    d.accounts[i] = d.accounts[j].clone();
                    let r = send_edited(sc, d, &all);
                    sc.expect_err(&format!("D1 {name}: account {i} = duplicate of account {j} -> aliasedAccounts 109"), r, Some(pferr::ALIASED));
                }
            }
        }
        sc.expect("D1 set, feed and root are byte-identical after every refused call", (bytes(sc, &set.set), bytes(sc, &feed), bytes(sc, &s.root)) == before, String::new());
    });
}

/// Kills Gm204GD (InitRoot root writable), Gm283GD (Apply set writable), Gm313GD (Cancel set writable), Gm321GD (Cancel feed writable):
/// the target account is passed read-only. v1.1 answers InvalidAccountData; with the guard deleted the call goes on (and ends in a
/// different error: noPending / the runtime's refusal of a write to a read-only account / a CPI privilege escalation).
#[test]
fn pushfeed_ms2_w1_readonly_targets() {
    require_elf();
    run("pushfeed-ms2-w1-readonly", file!(), Expect::Pass, NEEDS, |sc| {
        let s0 = PfStack::load_only(&mut sc.w, D);
        let mut ix = ix_init_root(s0.prog, s0.upgrade_auth.pubkey(), s0.admin.pubkey(), s0.guardian.pubkey(), s0.pauser0.pubkey(), s0.pauser1.pubkey(), D);
        ix.accounts[0].is_writable = false;
        let r = s0.send_signed(&mut sc.w, ix, &s0.upgrade_auth);
        expect_builtin(sc, "W1a InitRoot with the root read-only -> InvalidAccountData", r, "InvalidAccountData");
        sc.expect("W1a nothing created", sc.w.svm.get_account(&s0.root).map(|a| a.lamports).unwrap_or(0) == 0, String::new());

        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(85);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(1_000);
        let p = Params { max_age_slots: 60, ..Params::with_k(2) };
        ld!(sc, "W1b Propose SetParams", s.send_admin(&mut sc.w, ix_propose_set_params(s.prog, set.set, s.admin.pubkey(), &p)));
        ld!(sc, "W1b Propose SetPolicy", s.send_admin(&mut sc.w, ix_propose_set_policy(s.prog, feed, set.set, s.admin.pubkey(), &policy(86))));
        sc.w.set_slot(1_000 + D);
        let (set_b, feed_b) = (bytes(sc, &set.set), bytes(sc, &feed));
        let mut ix = ix_apply_set(s.prog, set.set);
        ix.accounts[0].is_writable = false;
        let r = s.send_anyone(&mut sc.w, ix);
        expect_builtin(sc, "W1c Apply (set) with the set read-only -> InvalidAccountData", r, "InvalidAccountData");
        let mut ix = ix_cancel_set(s.prog, set.set, s.admin.pubkey());
        ix.accounts[0].is_writable = false;
        let r = send_edited(sc, ix, &[&s.admin, &s.guardian]);
        expect_builtin(sc, "W1d Cancel (set) with the set read-only -> InvalidAccountData", r, "InvalidAccountData");
        let mut ix = ix_cancel_feed(s.prog, feed, set.set, s.admin.pubkey());
        ix.accounts[0].is_writable = false;
        let r = send_edited(sc, ix, &[&s.admin, &s.guardian]);
        expect_builtin(sc, "W1e Cancel (feed) with the feed read-only -> InvalidAccountData", r, "InvalidAccountData");
        sc.expect("W1f set and feed unchanged, both changes still pending", bytes(sc, &set.set) == set_b && bytes(sc, &feed) == feed_b && s.set_state(&sc.w, &set.set).p_kind == 2 && s.feed_state(&sc.w, &feed).p_kind == 3, String::new());
    });
}

/// Kills the argument-count guards: Gm238GD (Propose `n >= 3 && len >= 2`), Gm278GD (Apply `n >= 2 && len >= 2`), Gm306GD (Cancel
/// `n >= 3 && len >= 2`), Gm315GD (Cancel feed `n >= 4`), Gm323GD (RemoveKey `n >= 3 && len >= 2`), Gm340GD (RevertTighten `n >= 3`),
/// Gm409GD (dispatch `len >= 1`). Too few accounts, or data one byte short: v1.1 answers InvalidInstructionData /
/// NotEnoughAccountKeys. The program id (first byte >= 12) follows the data, so the byte a deleted guard reads past the data is a
/// non-zero scope, an out-of-range kind / idx / opcode and cannot end in the same error by coincidence.
#[test]
fn pushfeed_ms2_a1_arg_count_guards() {
    require_elf();
    run("pushfeed-ms2-a1-args", file!(), Expect::Pass, NEEDS, |sc| {
        let s = deploy_hi(&mut sc.w);
        let pol = policy(87);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(2_000);
        let adm = s.admin.pubkey();
        let ide = "InvalidInstructionData";
        let nak = "NotEnoughAccountKeys";
        let prop = ix_propose_add_key(s.prog, set.set, adm, 5, Keypair::new().pubkey());
        let mut ix = prop.clone(); ix.accounts.truncate(2);
        eb!(sc, "A1a Propose with 2 accounts", send_edited(sc, ix, &[&s.admin, &s.guardian]), ide);
        let mut ix = prop.clone(); ix.data = vec![4];
        eb!(sc, "A1b Propose with data [4]", send_edited(sc, ix, &[&s.admin, &s.guardian]), ide);

        let ap = ix_apply_set(s.prog, set.set);
        let mut ix = ap.clone(); ix.accounts.truncate(1);
        eb!(sc, "A1c Apply with 1 account", s.send_anyone(&mut sc.w, ix), ide);
        let mut ix = ap.clone(); ix.data = vec![5];
        eb!(sc, "A1d Apply with data [5]", s.send_anyone(&mut sc.w, ix), ide);

        let ca = ix_cancel_set(s.prog, set.set, adm);
        let mut ix = ca.clone(); ix.accounts.truncate(2);
        eb!(sc, "A1e Cancel with 2 accounts", send_edited(sc, ix, &[&s.admin, &s.guardian]), ide);
        let mut ix = ca.clone(); ix.data = vec![6];
        eb!(sc, "A1f Cancel with data [6]", send_edited(sc, ix, &[&s.admin, &s.guardian]), ide);
        let mut ix = ix_cancel_feed(s.prog, feed, set.set, adm); ix.accounts.truncate(3);
        eb!(sc, "A1g Cancel (feed scope) with 3 accounts", send_edited(sc, ix, &[&s.admin, &s.guardian]), nak);

        let rm = ix_remove_key(s.prog, set.set, adm, 2);
        let mut ix = rm.clone(); ix.accounts.truncate(2);
        eb!(sc, "A1h RemoveKey with 2 accounts", send_edited(sc, ix, &[&s.admin, &s.guardian]), ide);
        let mut ix = rm.clone(); ix.data = vec![7];
        eb!(sc, "A1i RemoveKey with data [7]", send_edited(sc, ix, &[&s.admin, &s.guardian]), ide);

        let mut ix = ix_revert_tighten(s.prog, set.set, s.guardian.pubkey()); ix.accounts.truncate(2);
        eb!(sc, "A1j RevertTighten with 2 accounts", send_edited(sc, ix, &[&s.admin, &s.guardian]), nak);

        let mut ix = ix_apply_set(s.prog, set.set); ix.data = vec![]; ix.accounts.truncate(1);
        eb!(sc, "A1k empty instruction data -> InvalidInstructionData (dispatch)", s.send_anyone(&mut sc.w, ix), ide);
        sc.expect("A1l the set is untouched", s.set_state(&sc.w, &set.set).p_kind == 0 && s.set_state(&sc.w, &set.set).n_live == 3, String::new());
    });
}

/// Kills Gm163GD (handlePost `n >= 2 + b` deleted). A batch that declares 5 entries but lists 2 feeds (4 accounts) is refused
/// badBatch 1317 before any account is read. Without the guard the per-step guard still reverts it badBatch, but only after the
/// pusher checks: sent by a signer that is not key 0, the mutant answers notPusher 1306 instead.
#[test]
fn pushfeed_ms2_a2_post_declared_count() {
    require_elf();
    run("pushfeed-ms2-a2-post-count", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(88);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feeds: Vec<Address> = (0..5).map(|_| s.new_feed(&mut sc.w, &set.set, &pol)).collect();
        sc.w.set_slot(3_000);
        let ents: Vec<Entry> = feeds.iter().map(|f| s.entry(&sc.w, *f, 100 * P, 0, &pol)).collect();
        let stranger = Keypair::new();
        let mut ix = ix_post(s.prog, stranger.pubkey(), set.set, 0, &ents);
        ix.accounts.truncate(4);
        let r = s.send_signed(&mut sc.w, ix, &stranger);
        sc.expect_err("A2a b = 5 with 4 accounts, signer is not key 0 -> badBatch 1317 (not notPusher 1306)", r, Some(pferr::BAD_BATCH));
        let mut ix = ix_post(s.prog, set.pushers[0].pubkey(), set.set, 0, &ents);
        ix.accounts.truncate(4);
        let r = s.send_signed(&mut sc.w, ix, &set.pushers[0]);
        sc.expect_err("A2b the same with the right signer -> badBatch 1317", r, Some(pferr::BAD_BATCH));
        sc.expect("A2c no feed was written", feeds.iter().all(|f| s.feed_state(&sc.w, f).posts.iter().all(|p| p.post_slot == 0)), String::new());
    });
}

/// Kills Gm167GD (handlePost `ki < KEYS_MAX`) and Gm258GD (Propose AddKey `idx < KEYS_MAX`): `keyEnt` / `postEnt` index with
/// `i & 7`, so ki = 8 + a is key a. Key 0 posting as ki = 8 must be refused notPusher 1306 (without the guard it lands, logged as
/// key 8), and AddKey for idx 11 (= 3 & 7, a dead slot) must be refused badKeys 1308 (without the guard it is stored with pIdx 11).
#[test]
fn pushfeed_ms2_k1_index_aliasing() {
    require_elf();
    run("pushfeed-ms2-k1-index", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(89);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(4_000);
        for (ki, who) in [(8u8, 0usize), (9, 1), (16, 0)] {
            let e = s.entry(&sc.w, feed, 100 * P, 0, &pol);
            let r = s.post_as(&mut sc.w, &set.set, &set.pushers[who].insecure_clone(), ki, &[e]);
            sc.expect_err(&format!("K1a key {who} posts as ki = {ki} -> notPusher 1306"), r, Some(pferr::NOT_PUSHER));
        }
        sc.expect("K1b no post stored", s.feed_state(&sc.w, &feed).posts.iter().all(|p| p.post_slot == 0), String::new());
        let before = bytes(sc, &set.set);
        for idx in [8u8, 11, 12, 255] {
            let r = s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, set.set, s.admin.pubkey(), idx, Keypair::new().pubkey()));
            sc.expect_err(&format!("K1c Propose AddKey idx {idx} (idx & 7 = {}) -> badKeys 1308", idx & 7), r, Some(pferr::BAD_KEYS));
        }
        sc.expect("K1d the set is byte-identical", bytes(sc, &set.set) == before, String::new());
    });
}

/// Kills Gm173GD (program account == this program), Gm177GD (programData == the program account's link) and Gm181GD (programData
/// authority option is Some). InitRoot decides who owns the whole add-on, so each of these is an attacker's way in:
/// F1 the attacker deploys a program of their own (they are its upgrade authority) and passes it as "this program";
/// F2 the real program account with the attacker's programData; F3 the real programData of an immutable program: the loader
/// leaves the former authority's bytes in place when it writes `None` (a bincode None is 1 byte), so only the option byte says no.
#[test]
fn pushfeed_ms2_f1_forged_upgrade_authority() {
    require_elf();
    run("pushfeed-ms2-f1-upgrade-auth", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::load_only(&mut sc.w, D);
        let (prog, ua) = (s.prog, s.upgrade_auth.insecure_clone());
        let (adm, gu, p0, p1) = (s.admin.pubkey(), s.guardian.pubkey(), s.pauser0.pubkey(), s.pauser1.pubkey());
        let attacker = Keypair::new();
        sc.w.fund_sol(&attacker.pubkey(), 1_000_000_000);
        let other = sc.w.load(ELF);
        set_upgrade_authority(&mut sc.w, &other, &attacker.pubkey());
        let other_pd = program_data_of(&other);
        let pd = program_data_of(&prog);
        let none = |sc: &Scenario| sc.w.svm.get_account(&s.root).map(|a| a.lamports).unwrap_or(0) == 0;
        // F1: the attacker's own program as "this program"
        let ix = ix_init_root_at(prog, s.root, attacker.pubkey(), true, other, other_pd, adm, gu, p0, p1, D);
        let r = s.send_signed(&mut sc.w, ix, &attacker);
        sc.expect_err("F1 attacker's own upgradeable program as the program account -> notUpgradeAuth 1316", r, Some(pferr::NOT_UPGRADE_AUTH));
        // F2: the real program account, the attacker's programData
        let ix = ix_init_root_at(prog, s.root, attacker.pubkey(), true, prog, other_pd, adm, gu, p0, p1, D);
        let r = s.send_signed(&mut sc.w, ix, &attacker);
        sc.expect_err("F2 real program account + attacker's programData -> 1316", r, Some(pferr::NOT_UPGRADE_AUTH));
        sc.expect("F1/F2 no root was created", none(sc), String::new());
        // F3: immutable program, stale authority bytes
        let mut acc: solana_account::Account = sc.w.svm.get_account(&pd).expect("pd").into();
        acc.data[12] = 0;
        acc.data[13..45].copy_from_slice(ua.pubkey().as_ref());
        sc.w.svm.set_account(pd, acc).unwrap();
        let ix = ix_init_root(prog, ua.pubkey(), adm, gu, p0, p1, D);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        sc.expect_err("F3 programData says authority None (stale bytes = the signer) -> 1316", r, Some(pferr::NOT_UPGRADE_AUTH));
        sc.expect("F3 no root was created", none(sc), String::new());
        // control: with the option byte back to Some the same call lands
        set_upgrade_authority(&mut sc.w, &prog, &ua.pubkey());
        let ix = ix_init_root(prog, ua.pubkey(), adm, gu, p0, p1, D);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        landed(sc, "F4 control: authority Some(ua) -> InitRoot lands", r);
    });
}

/// Probes which loader-account faults the VM still executes through, for the programData / program checks that no real
/// attacker can reach (they only matter if the loader's own accounts were corrupted): Gm174GD (program account owner), 175GD (len),
/// 176GD (tag), 178GD (programData owner), 179GD (programData len), 180GD (programData tag). Each variant corrupts exactly one
/// field of the real accounts, the authority signs, and v1.1 must answer 1316.
#[test]
fn pushfeed_ms2_f2_corrupt_loader_accounts() {
    require_elf();
    run("pushfeed-ms2-f2-loader", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::load_only(&mut sc.w, D);
        let prog = s.prog;
        // an authority whose last key byte is 0: a 44-byte programData then still reads the whole key (byte 45 is zero padding), so
        // only the length guard (Gm179GD) can refuse the 44-byte variant
        let ua = loop {
            let k = Keypair::new();
            if k.pubkey().as_ref()[31] == 0 {
                break k;
            }
        };
        set_upgrade_authority(&mut sc.w, &prog, &ua.pubkey());
        let (adm, gu, p0, p1) = (s.admin.pubkey(), s.guardian.pubkey(), s.pauser0.pubkey(), s.pauser1.pubkey());
        sc.w.fund_sol(&ua.pubkey(), 1_000_000_000);
        let pd = program_data_of(&prog);
        let pd_orig: solana_account::Account = sc.w.svm.get_account(&pd).expect("pd").into();
        let prog_orig: solana_account::Account = sc.w.svm.get_account(&prog).expect("prog").into();
        let mut variants: Vec<(&str, Address, solana_account::Account)> = vec![];
        let mut a = pd_orig.clone(); a.owner = Address::default();
        variants.push(("programData owner = system program (178)", pd, a));
        let mut a = pd_orig.clone(); a.data[0..4].copy_from_slice(&[2, 0, 0, 0]);
        variants.push(("programData tag 2 instead of 3 (180)", pd, a));
        let mut a = pd_orig.clone(); a.data.truncate(44);
        variants.push(("programData 44 bytes (179)", pd, a));
        let mut a = prog_orig.clone(); a.data[0..4].copy_from_slice(&[3, 0, 0, 0]);
        variants.push(("program account tag 3 instead of 2 (176)", prog, a));
        let mut a = prog_orig.clone(); a.data.truncate(35);
        variants.push(("program account 35 bytes (175)", prog, a));
        let mut a = prog_orig.clone(); a.owner = scenario_harness::core::SYSTEM_PROGRAM_ID;
        variants.push(("program account owner = system program (174)", prog, a));
        for (name, addr, acc) in variants {
            let orig = if addr == pd { pd_orig.clone() } else { prog_orig.clone() };
            if let Err(e) = sc.w.svm.set_account(addr, acc) {
                sc.w.note(format!("F2 probe {name}: not constructible in LiteSVM ({e:?})"));
                continue;
            }
            let ix = ix_init_root(prog, ua.pubkey(), adm, gu, p0, p1, D);
            let r = s.send_signed(&mut sc.w, ix, &ua);
            sc.expect_err(&format!("F2 {name} -> notUpgradeAuth 1316 (the VM keeps running the program through it)"), r, Some(pferr::NOT_UPGRADE_AUTH));
            sc.w.svm.set_account(addr, orig).unwrap();
        }
        // control: with every loader account restored the same call lands (so each refusal above was the corrupted field)
        let ix = ix_init_root(prog, ua.pubkey(), adm, gu, p0, p1, D);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        landed(sc, "F2 control: untouched loader accounts -> InitRoot lands", r);
    });
}

/// Kills Gm210GD (InitRoot pre-funded path: the root's data length must be 0 or 192): a pre-funded, system-owned root address
/// with 100 bytes of data. v1.1 refuses badRoot 1300; without the guard it Assigns the account and writes 192 bytes into 100.
#[test]
fn pushfeed_ms2_r1_prefunded_wrong_size() {
    require_elf();
    run("pushfeed-ms2-r1-prefunded", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::load_only(&mut sc.w, D);
        sc.w.set_data(&s.root, &scenario_harness::core::SYSTEM_PROGRAM_ID, vec![0u8; 100]);
        let ix = ix_init_root(s.prog, s.upgrade_auth.pubkey(), s.admin.pubkey(), s.guardian.pubkey(), s.pauser0.pubkey(), s.pauser1.pubkey(), D);
        let r = s.send_signed(&mut sc.w, ix, &s.upgrade_auth);
        sc.expect_err("R1a pre-funded root with 100 data bytes -> badRoot 1300", r, Some(pferr::BAD_ROOT));
        let a = sc.w.svm.get_account(&s.root).unwrap();
        sc.expect("R1b the account is untouched (system-owned, 100 B)", a.owner == scenario_harness::core::SYSTEM_PROGRAM_ID && a.data == vec![0u8; 100], String::new());
    });
}

/// Kills Gm350GD, 351GD, 352GD (pauseOne owner / size / PFDA magic): a feed look-alike in the SetPause list. 350: owned by another
/// program; 351: program-owned, 520 B; 352: program-owned, 512 zero bytes (creatable by anyone). v1.1: badFeed 1302, nothing written.
#[test]
fn pushfeed_ms2_p1_pause_forged_feed() {
    require_elf();
    run("pushfeed-ms2-p1-pause-forged", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let pol = policy(90);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let feed = s.new_feed(&mut sc.w, &set.set, &pol);
        sc.w.set_slot(5_000);
        let real = bytes(sc, &feed);
        let other = Keypair::new().pubkey();
        let mut long = real.clone();
        long.extend_from_slice(&[0u8; 8]);
        let variants: Vec<(&str, Address, Vec<u8>)> = vec![
            ("350 owner = another program", other, real.clone()),
            ("351 program-owned, 520 B", s.prog, long),
            ("352 program-owned, 512 zero bytes", s.prog, vec![0u8; FEED_SIZE]),
        ];
        for on in [1u8, 0] {
            for (name, owner, data) in &variants {
                let addr = Keypair::new().pubkey();
                sc.w.set_data(&addr, owner, data.clone());
                let r = s.send_guardian(&mut sc.w, ix_set_pause(s.prog, s.guardian.pubkey(), &[feed, addr], on));
                sc.expect_err(&format!("P1 on={on}: {name} as the 2nd feed -> badFeed 1302"), r, Some(pferr::BAD_FEED));
                sc.expect(&format!("P1 on={on}: {name}: look-alike untouched, real feed not paused"), bytes(sc, &addr) == *data && s.feed_state(&sc.w, &feed).paused == 0, String::new());
            }
        }
    });
}

/// Kills the guards that re-check state only the program writes (injected: v1.1 never produces these states, so the rows write
/// them into the set account directly; ASSUMED-unreachable, defence in depth):
/// Gm288GD (Apply AddKey `pIdx < KEYS_MAX`: pIdx 8 aliases dead key 0), Gm292GD (Apply SetParams `requireCanon` of the pending
/// payload), Gm346GD (RevertTighten `requireCanon prev`).
#[test]
fn pushfeed_ms2_i1_injected_state() {
    require_elf();
    run("pushfeed-ms2-i1-injected", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, D);
        let set = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        sc.w.set_slot(6_000);
        // I1a: pending AddKey with pIdx 8 (key 0 is dead, so idx & 7 = 0 would pass the live == 0 check)
        ld!(sc, "I1a remove key 0", s.send_admin(&mut sc.w, ix_remove_key(s.prog, set.set, s.admin.pubkey(), 0)));
        let newkey = Keypair::new().pubkey();
        ld!(sc, "I1a Propose AddKey idx 0", s.send_admin(&mut sc.w, ix_propose_add_key(s.prog, set.set, s.admin.pubkey(), 0, newkey)));
        let mut d = bytes(sc, &set.set);
        assert_eq!(d[105], 0);
        d[105] = 8; // pIdx
        sc.w.set_data(&set.set, &s.prog, d.clone());
        sc.w.set_slot(6_000 + D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        sc.expect_err("I1a Apply with pIdx 8 -> badKeys 1308", r, Some(pferr::BAD_KEYS));
        sc.expect("I1a set unchanged", bytes(sc, &set.set) == d, String::new());
        // I1b: pending SetParams whose payload is not in the canon (maxAgeSlots 0)
        ld!(sc, "I1b Cancel", s.send_admin(&mut sc.w, ix_cancel_set(s.prog, set.set, s.admin.pubkey())));
        sc.w.set_slot(7_000);
        ld!(sc, "I1b Propose SetParams", s.send_admin(&mut sc.w, ix_propose_set_params(s.prog, set.set, s.admin.pubkey(), &Params::with_k(2))));
        let mut d = bytes(sc, &set.set);
        d[128 + 8..128 + 16].copy_from_slice(&0u64.to_le_bytes()); // payload.maxAgeSlots
        sc.w.set_data(&set.set, &s.prog, d.clone());
        sc.w.set_slot(7_000 + D);
        let r = s.send_anyone(&mut sc.w, ix_apply_set(s.prog, set.set));
        sc.expect_err("I1b Apply of a non-canon pending payload -> badParams 1307", r, Some(pferr::BAD_PARAMS));
        sc.expect("I1b set unchanged", bytes(sc, &set.set) == d, String::new());
        // I1c: prev not in the canon
        ld!(sc, "I1c Cancel", s.send_admin(&mut sc.w, ix_cancel_set(s.prog, set.set, s.admin.pubkey())));
        let mut d = bytes(sc, &set.set);
        d[56 + 8..56 + 16].copy_from_slice(&0u64.to_le_bytes()); // prev.maxAgeSlots
        sc.w.set_data(&set.set, &s.prog, d.clone());
        let r = s.send_guardian(&mut sc.w, ix_revert_tighten(s.prog, set.set, s.guardian.pubkey()));
        sc.expect_err("I1c RevertTighten to a non-canon prev -> badParams 1307", r, Some(pferr::BAD_PARAMS));
        sc.expect("I1c set unchanged", bytes(sc, &set.set) == d, String::new());
    });
}

/// Evidence for the EQUIVALENT verdict of Gm187GD / Gm192GD (`rc == 0` after the system CPI in rootSystemCpi): a CPI that the system
/// program refuses aborts the whole instruction inside the syscall (the runtime error comes back as the tx error); the syscall never
/// returns a non-zero rc to the program. The row passes on v1.1 and on both mutants. E1a: CreateAccount from an authority without
/// lamports. E1b: Allocate on a pre-funded root address owned by another program.
#[test]
fn pushfeed_ms2_e1_cpi_failure_aborts() {
    require_elf();
    run("pushfeed-ms2-e1-cpi-abort", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::load_only(&mut sc.w, D);
        let poor = Keypair::new();
        set_upgrade_authority(&mut sc.w, &s.prog, &poor.pubkey());
        let ix = ix_init_root(s.prog, poor.pubkey(), s.admin.pubkey(), s.guardian.pubkey(), s.pauser0.pubkey(), s.pauser1.pubkey(), D);
        let r = s.send_signed(&mut sc.w, ix, &poor);
        let ok = matches!(&r, Err(f) if f.code != Some(pferr::NOT_UPGRADE_AUTH) && f.code != Some(pferr::BAD_ROOT));
        sc.expect("E1a CreateAccount with an unfunded authority fails in the system program, not with a PushFeed code", ok, format!("{:?}", r.as_ref().err().map(|f| (f.code, f.text.clone()))));
        sc.expect("E1a no root", sc.w.svm.get_account(&s.root).map(|a| a.lamports).unwrap_or(0) == 0, String::new());
        let s2 = PfStack::load_only(&mut sc.w, D);
        let other = Keypair::new().pubkey();
        sc.w.alloc_at(s2.root, &other, 0); // pre-funded (1e9 lamports), zero data, owned by another program
        let ix = ix_init_root(s2.prog, s2.upgrade_auth.pubkey(), s2.admin.pubkey(), s2.guardian.pubkey(), s2.pauser0.pubkey(), s2.pauser1.pubkey(), D);
        let r = s2.send_signed(&mut sc.w, ix, &s2.upgrade_auth);
        let ok = matches!(&r, Err(f) if f.code != Some(pferr::NOT_UPGRADE_AUTH) && f.code != Some(pferr::BAD_ROOT));
        sc.expect("E1b Allocate on a root owned by another program fails in the system program", ok, format!("{:?}", r.as_ref().err().map(|f| (f.code, f.text.clone()))));
        let a = sc.w.svm.get_account(&s2.root).unwrap();
        sc.expect("E1b the account is untouched", a.owner == other && a.data.is_empty(), String::new());
    });
}
