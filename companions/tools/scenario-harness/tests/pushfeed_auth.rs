//! PushFeed authorization sweep over the admin / guardian handlers: the right key that does not sign, the target account
//! passed read-only, short instruction data, too few accounts, a feed of another set, a stranger on the feed-scope Cancel,
//! and the pauser one-shot rolled back when its call fails. Every refusal leaves root, set and feed byte-identical.
use scenario_harness::addons::pushfeed::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

fn unsign(mut ix: Instruction, key: Address) -> Instruction {
    for a in ix.accounts.iter_mut() {
        if a.pubkey == key {
            a.is_signer = false;
        }
    }
    ix
}
fn readonly(mut ix: Instruction, idx: usize) -> Instruction {
    let a = &ix.accounts[idx];
    ix.accounts[idx] = AccountMeta { pubkey: a.pubkey, is_signer: a.is_signer, is_writable: false };
    ix
}
fn truncate(mut ix: Instruction, len: usize) -> Instruction {
    ix.data.truncate(len);
    ix
}

#[test]
fn pushfeed_auth_sweep() {
    require_elf();
    run("pushfeed-auth-sweep", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        let pol = policy(60);
        let set = s.new_set(&mut sc.w, &Params::with_k(3), 5);
        let other = s.new_set(&mut sc.w, &Params::with_k(2), 3);
        let f = s.new_feed(&mut sc.w, &set.set, &pol);
        let f_other = s.new_feed(&mut sc.w, &other.set, &pol);
        sc.w.set_slot(9_000);
        let (prog, adm, gu) = (s.prog, s.admin.pubkey(), s.guardian.pubkey());
        let snap = |sc: &Scenario| {
            let g = |a: &Address| sc.w.svm.get_account(a).map(|x| x.data).unwrap_or_default();
            (g(&s.root), g(&set.set), g(&f), g(&other.set), g(&f_other))
        };
        let before = snap(sc);
        let fresh_set = s.alloc_set(&mut sc.w);
        let fresh_feed = sc.w.alloc(&prog, FEED_SIZE);
        let keys: Vec<Address> = (0..3).map(|_| Keypair::new().pubkey()).collect();
        let p = Params::with_k(2);
        let send = |sc: &mut Scenario, ix: Instruction| sc.w.send_as(&[ix], &[]);

        // the right key, not signing
        let rows: Vec<(&str, Instruction)> = vec![
            ("A1 InitSet, admin does not sign", unsign(ix_init_set(prog, fresh_set, adm, &p, &keys), adm)),
            ("A2 InitFeed, admin does not sign", unsign(ix_init_feed(prog, fresh_feed, set.set, adm, -6, &pol), adm)),
            ("A3 Propose AddKey, admin does not sign", unsign(ix_propose_add_key(prog, set.set, adm, 5, Keypair::new().pubkey()), adm)),
            ("A4 Propose SetPolicy, admin does not sign", unsign(ix_propose_set_policy(prog, f, set.set, adm, &policy(61)), adm)),
            ("A5 Cancel, guardian does not sign", unsign(ix_cancel_set(prog, set.set, gu), gu)),
            ("A6 RemoveKey, guardian does not sign", unsign(ix_remove_key(prog, set.set, gu, 0), gu)),
            ("A7 Tighten, admin does not sign", unsign(ix_tighten(prog, set.set, adm, &Params::with_k(4)), adm)),
            ("A8 RevertTighten, guardian does not sign", unsign(ix_revert_tighten(prog, set.set, gu), gu)),
            ("A9 SetPause, guardian does not sign", unsign(ix_set_pause(prog, gu, &[f], 1), gu)),
            ("A10 SetPausers, guardian does not sign", unsign(ix_set_pausers(prog, gu, Keypair::new().pubkey(), Keypair::new().pubkey()), gu)),
        ];
        for (name, ix) in rows {
            let r = send(sc, ix);
            expect_builtin(sc, &format!("{name} -> MissingRequiredSignature"), r, "MissingRequiredSignature");
        }
        // the target passed read-only (signed by the right key)
        let a = s.admin.insecure_clone();
        let g = s.guardian.insecure_clone();
        let rows: Vec<(&str, Instruction, &Keypair)> = vec![
            ("W1 InitSet, set read-only", readonly(ix_init_set(prog, fresh_set, adm, &p, &keys), 0), &a),
            ("W2 InitSet, root read-only", readonly(ix_init_set(prog, fresh_set, adm, &p, &keys), 1), &a),
            ("W3 InitFeed, feed read-only", readonly(ix_init_feed(prog, fresh_feed, set.set, adm, -6, &pol), 0), &a),
            ("W4 InitFeed, root read-only", readonly(ix_init_feed(prog, fresh_feed, set.set, adm, -6, &pol), 2), &a),
            ("W5 Propose AddKey, set read-only", readonly(ix_propose_add_key(prog, set.set, adm, 5, Keypair::new().pubkey()), 0), &a),
            ("W6 Propose SetPolicy, feed read-only", readonly(ix_propose_set_policy(prog, f, set.set, adm, &policy(61)), 0), &a),
            ("W7 RemoveKey, set read-only", readonly(ix_remove_key(prog, set.set, gu, 0), 0), &g),
            ("W8 Tighten, set read-only", readonly(ix_tighten(prog, set.set, adm, &Params::with_k(4)), 0), &a),
            ("W9 RevertTighten, set read-only", readonly(ix_revert_tighten(prog, set.set, gu), 0), &g),
            ("W10 SetPause, feed read-only", readonly(ix_set_pause(prog, gu, &[f], 1), 2), &g),
            ("W11 SetPausers, root read-only", readonly(ix_set_pausers(prog, gu, Keypair::new().pubkey(), Keypair::new().pubkey()), 0), &g),
        ];
        for (name, ix, kp) in rows {
            let r = s.send_signed(&mut sc.w, ix, kp);
            expect_builtin(sc, &format!("{name} -> InvalidAccountData"), r, "InvalidAccountData");
        }
        // short data / too few accounts / other set / stranger
        let r = s.send_signed(&mut sc.w, truncate(ix_init_set(prog, fresh_set, adm, &p, &keys), 56 + 64), &a);
        expect_builtin(sc, "O1 InitSet nKeys 3 with 2 keys of data -> InvalidInstructionData", r, "InvalidInstructionData");
        let r = s.send_signed(&mut sc.w, truncate(ix_propose_set_policy(prog, f, set.set, adm, &policy(61)), 8), &a);
        expect_builtin(sc, "O2 Propose SetPolicy without the hash -> InvalidInstructionData", r, "InvalidInstructionData");
        let r = s.send_signed(&mut sc.w, truncate(ix_propose_add_key(prog, set.set, adm, 5, Keypair::new().pubkey()), 40), &a);
        expect_builtin(sc, "O3 Propose AddKey with 40 B of data (handler reads 56) -> InvalidInstructionData", r, "InvalidInstructionData");
        let r = s.send_signed(&mut sc.w, truncate(ix_tighten(prog, set.set, adm, &Params::with_k(4)), 55), &a);
        expect_builtin(sc, "O4 Tighten with 55 B -> InvalidInstructionData", r, "InvalidInstructionData");
        let r = s.send_signed(&mut sc.w, truncate(ix_set_pausers(prog, gu, Keypair::new().pubkey(), Keypair::new().pubkey()), 71), &g);
        expect_builtin(sc, "O5 SetPausers with 71 B -> InvalidInstructionData", r, "InvalidInstructionData");
        let mut ix = ix_propose_set_policy(prog, f, set.set, adm, &policy(61));
        ix.accounts.truncate(3);
        let r = s.send_anyone(&mut sc.w, ix);
        expect_builtin(sc, "O6 Propose SetPolicy with 3 accounts (admin dropped) -> NotEnoughAccountKeys", r, "NotEnoughAccountKeys");
        let r = s.send_signed(&mut sc.w, ix_propose_set_policy(prog, f_other, set.set, adm, &policy(61)), &a);
        sc.expect_err("O7 Propose SetPolicy on a feed of another set -> setMismatch 1303", r, Some(pferr::SET_MISMATCH));
        let mid = snap(sc);
        sc.expect("O9 every refused call (A1-O7) left root, both sets and both feeds byte-identical", mid == before, String::new());
        let _ = s.send_admin(&mut sc.w, ix_propose_set_policy(prog, f, set.set, adm, &policy(62)));
        let stranger = Keypair::new();
        let r = s.send_signed(&mut sc.w, ix_cancel_feed(prog, f, set.set, stranger.pubkey()), &stranger);
        sc.expect_err("O8 feed-scope Cancel by a stranger -> 1305", r, Some(pferr::NOT_GUARDIAN));
        let r = s.send_signed(&mut sc.w, ix_cancel_feed(prog, f, set.set, adm), &a);
        landed(sc, "O8 admin cancels the feed change", r);
        let after = snap(sc);
        let fd: Vec<usize> = (0..FEED_SIZE).filter(|&i| after.2[i] != before.2[i]).collect();
        sc.expect_eq("O9b after Propose+Cancel only the feed changed (root and sets identical)", (after.0 == before.0, after.1 == before.1, after.3 == before.3, after.4 == before.4), (true, true, true, true));
        let fs = s.feed_state(&sc.w, &f);
        sc.expect_eq("O9c Cancel zeroed the whole feed pending block (kind, propose, effective, policy)", (fs.p_kind, fs.p_propose, fs.p_effective, fs.p_policy), (0, 0, 0, [0u8; 32]));
        sc.expect("O9d the only feed bytes changed by Propose+Cancel are none (the pending block is back to zero)", fd.is_empty(), format!("{fd:?}"));
        sc.note(format!("O9 feed bytes changed by Propose+Cancel: {fd:?}"));

        // the pauser's one shot is rolled back when its call fails
        let p0 = s.pauser0.insecure_clone();
        let r = s.send_signed(&mut sc.w, ix_set_pause(prog, p0.pubkey(), &[f, set.set], 1), &p0);
        sc.expect_err("O10 pauser0 pauses [feed, a set account] -> 1302", r, Some(pferr::BAD_FEED));
        sc.expect_eq("O10 pauser0 still armed and the feed not paused (the whole call reverted)", (s.root_state(&sc.w).armed0, s.feed_state(&sc.w, &f).paused), (1, 0));
        // CloseFeed recipient read-only
        let _ = s.send_admin(&mut sc.w, ix_propose_close_feed(prog, f, set.set, adm));
        sc.w.set_slot(9_000 + DELAY_MIN);
        let r = s.send_anyone(&mut sc.w, readonly(ix_apply_feed(prog, f, set.set, adm), 3));
        expect_builtin(sc, "O11 Apply CloseFeed with the admin recipient read-only -> InvalidAccountData", r, "InvalidAccountData");
        let r = s.send_anyone(&mut sc.w, readonly(ix_apply_feed(prog, f, set.set, adm), 0));
        expect_builtin(sc, "O12 Apply (feed) with the feed read-only -> InvalidAccountData", r, "InvalidAccountData");
        sc.expect("O13 feed still open after the refused Applies", s.feed_state(&sc.w, &f).magic == MAGIC_FEED, String::new());
    });
}
