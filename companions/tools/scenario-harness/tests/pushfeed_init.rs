//! PushFeed InitRoot / InitSet / InitFeed: the upgradeable-loader authority checks of InitRoot (program + programdata
//! accounts), both creation paths (fresh address, pre-funded address), the canon and key invariants of InitSet, InitFeed's
//! initial record. Every refusal asserts the exact code and that nothing was written.
use scenario_harness::addons::pushfeed::*;
use scenario_harness::scenario::{run, Expect};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[test]
fn pushfeed_init_root() {
    require_elf();
    run("pushfeed-init-root", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::load_only(&mut sc.w, DELAY_MIN);
        let (prog, ua) = (s.prog, s.upgrade_auth.insecure_clone());
        let (adm, gu, p0, p1) = (s.admin.pubkey(), s.guardian.pubkey(), s.pauser0.pubkey(), s.pauser1.pubkey());
        let root = s.root;
        let pd = program_data_of(&prog);
        // another upgradeable program (its programdata is a valid loader account of a different program)
        let other = sc.w.load(ELF);
        let other_pd = program_data_of(&other);
        let stranger = Keypair::new();
        sc.w.fund_sol(&stranger.pubkey(), 1_000_000_000);

        let ix = ix_init_root(prog, stranger.pubkey(), adm, gu, p0, p1, DELAY_MIN);
        let r = s.send_signed(&mut sc.w, ix, &stranger);
        sc.expect_err("R0a signer is not the upgrade authority -> notUpgradeAuth 1316", r, Some(pferr::NOT_UPGRADE_AUTH));
        let ix = ix_init_root_at(prog, root, ua.pubkey(), false, prog, pd, adm, gu, p0, p1, DELAY_MIN);
        let r = s.send_anyone(&mut sc.w, ix);
        sc.expect_err("R0b upgrade authority does not sign -> 1316", r, Some(pferr::NOT_UPGRADE_AUTH));
        let ix = ix_init_root_at(prog, root, ua.pubkey(), true, prog, other_pd, adm, gu, p0, p1, DELAY_MIN);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        sc.expect_err("R0c programData of another program -> 1316", r, Some(pferr::NOT_UPGRADE_AUTH));
        let ix = ix_init_root_at(prog, root, ua.pubkey(), true, other, other_pd, adm, gu, p0, p1, DELAY_MIN);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        sc.expect_err("R0d program account is another program -> 1316", r, Some(pferr::NOT_UPGRADE_AUTH));
        let ix = ix_init_root(prog, ua.pubkey(), Address::default(), gu, p0, p1, DELAY_MIN);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        sc.expect_err("R0e zero admin -> badParams 1307", r, Some(pferr::BAD_PARAMS));
        let ix = ix_init_root(prog, ua.pubkey(), adm, Address::default(), p0, p1, DELAY_MIN);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        sc.expect_err("R0f zero guardian -> 1307", r, Some(pferr::BAD_PARAMS));
        let ix = ix_init_root(prog, ua.pubkey(), adm, gu, p0, p1, DELAY_MIN - 1);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        sc.expect_err("R0g addDelaySlots 215,999 -> 1307", r, Some(pferr::BAD_PARAMS));
        let ix = ix_init_root(prog, ua.pubkey(), adm, gu, p0, p1, DELAY_MAX + 1);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        sc.expect_err("R0h addDelaySlots 2,160,001 -> 1307", r, Some(pferr::BAD_PARAMS));
        let ix = ix_init_root(prog, ua.pubkey(), adm, gu, p0, p0, DELAY_MIN);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        sc.expect_err("R0i pauser0 = pauser1 -> 1307", r, Some(pferr::BAD_PARAMS));
        let fake_root = Keypair::new().pubkey();
        let ix = ix_init_root_at(prog, fake_root, ua.pubkey(), true, prog, pd, adm, gu, p0, p1, DELAY_MIN);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        sc.expect_err("R0i root is not the PDA [\"pfrt\"] -> badRoot 1300", r, Some(pferr::BAD_ROOT));
        sc.expect("R0j nothing created by the refused calls", sc.w.svm.get_account(&root).map(|a| a.lamports).unwrap_or(0) == 0, String::new());

        let ix = ix_init_root(prog, ua.pubkey(), adm, gu, p0, p1, DELAY_MAX);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        if let Some(sent) = landed(sc, "R1a InitRoot, fresh address (one CreateAccount CPI), delay at the canon max 2,160,000", r) {
            let ev: Vec<[u64; 5]> = log64s(&sent.logs).into_iter().filter(|e| e[0] == evt::ROOT).collect();
            sc.expect_eq("R1b EVT_ROOT (bump, path 0)", ev, vec![[evt::ROOT, derive_root(&prog).1 as u64, 0, 0, 0]]);
        }
        let acc = sc.w.svm.get_account(&root).unwrap();
        sc.expect("R1c root owner = program, 192 B, 2,227,200 lamports", acc.owner == prog && acc.data.len() == ROOT_SIZE && acc.lamports == 2_227_200, format!("{} {} {}", acc.owner, acc.data.len(), acc.lamports));
        let st = s.root_state(&sc.w);
        let want = RootState { magic: MAGIC_PFRT, version: 1, bump: derive_root(&prog).1, admin: adm, guardian: gu, pauser0: p0, pauser1: p1, armed0: 1, armed1: 1, add_delay_slots: DELAY_MAX, set_count: 0, feed_count: 0 };
        sc.expect_eq("R1d root words exact", st, want);
        let ix = ix_init_root(prog, ua.pubkey(), adm, gu, p0, p1, DELAY_MIN);
        let r = s.send_signed(&mut sc.w, ix, &ua);
        expect_builtin(sc, "R1e second InitRoot -> AccountAlreadyInitialized", r, "AccountAlreadyInitialized");

        // pre-funded root address: Allocate in a first call, Assign + write in a second
        let s2 = PfStack::load_only(&mut sc.w, DELAY_MIN);
        sc.w.fund_sol(&s2.root, 5_000_000);
        let ua2 = s2.upgrade_auth.insecure_clone();
        let ix = ix_init_root(s2.prog, ua2.pubkey(), s2.admin.pubkey(), s2.guardian.pubkey(), s2.pauser0.pubkey(), s2.pauser1.pubkey(), DELAY_MIN);
        let r = s2.send_signed(&mut sc.w, ix.clone(), &ua2);
        landed(sc, "R2a pre-funded root: first call lands (Allocate)", r);
        let acc = sc.w.svm.get_account(&s2.root).unwrap();
        sc.expect("R2b after call 1: system-owned, 192 zero bytes", acc.owner == scenario_harness::core::SYSTEM_PROGRAM_ID && acc.data == vec![0u8; ROOT_SIZE], format!("{} {}", acc.owner, acc.data.len()));
        let r = s2.send_signed(&mut sc.w, ix.clone(), &ua2);
        if let Some(sent) = landed(sc, "R2c second call lands (Assign + write)", r) {
            let ev: Vec<[u64; 5]> = log64s(&sent.logs).into_iter().filter(|e| e[0] == evt::ROOT).collect();
            sc.expect_eq("R2d EVT_ROOT (bump, path 1)", ev, vec![[evt::ROOT, derive_root(&s2.prog).1 as u64, 1, 0, 0]]);
        }
        let acc = sc.w.svm.get_account(&s2.root).unwrap();
        let st2 = parse_root(&acc.data);
        sc.expect("R2e root owned by the program, magic PFRT, both pausers armed, lamports kept", acc.owner == s2.prog && st2.magic == MAGIC_PFRT && st2.armed0 == 1 && st2.armed1 == 1 && acc.lamports == 5_000_000 && st2.add_delay_slots == DELAY_MIN, format!("{st2:?} {}", acc.lamports));
        let r = s2.send_signed(&mut sc.w, ix, &ua2);
        expect_builtin(sc, "R2f third call -> AccountAlreadyInitialized", r, "AccountAlreadyInitialized");

        let ix = solana_instruction::Instruction { program_id: prog, accounts: vec![solana_instruction::AccountMeta::new(root, false)], data: vec![12] };
        let r = s.send_anyone(&mut sc.w, ix);
        sc.expect_err("R3 unknown opcode 12 -> invalidInstruction 123", r, Some(pferr::INVALID_INSTRUCTION));
    });
}

#[test]
fn pushfeed_init_set_feed() {
    require_elf();
    run("pushfeed-init-set-feed", file!(), Expect::Pass, NEEDS, |sc| {
        let s = PfStack::deploy(&mut sc.w, DELAY_MIN);
        sc.w.set_slot(500);
        let keys: Vec<Address> = (0..8).map(|_| Keypair::new().pubkey()).collect();
        let base = Params::with_k(3);
        let set = s.alloc_set(&mut sc.w);
        let zero_set = vec![0u8; SET_SIZE];
        let mut bad_rows: Vec<(&str, Params, Vec<Address>, u32)> = vec![];
        bad_rows.push(("S0a k = 1 (canon k >= 2) -> 1307", Params::with_k(1), keys[..3].to_vec(), pferr::BAD_PARAMS));
        bad_rows.push(("S0b k = 9 -> 1307", Params::with_k(9), keys[..8].to_vec(), pferr::BAD_PARAMS));
        let cases: Vec<(&str, fn(&mut Params))> = vec![
            ("S0c maxAgeSlots 49 -> 1307", |p| p.max_age_slots = 49),
            ("S0d maxAgeSlots 101 -> 1307", |p| p.max_age_slots = 101),
            ("S0e maxAgeSecs 19 -> 1307", |p| p.max_age_secs = 19),
            ("S0f maxAgeSecs 61 -> 1307", |p| p.max_age_secs = 61),
            ("S0g maxFutureSecs 31 -> 1307", |p| p.max_future_secs = 31),
            ("S0h bandBps 9 -> 1307", |p| p.band_bps = 9),
            ("S0i bandBps 101 -> 1307", |p| p.band_bps = 101),
            ("S0j confCapBps 9 -> 1307", |p| p.conf_cap_bps = 9),
            ("S0k confCapBps 101 -> 1307", |p| p.conf_cap_bps = 101),
        ];
        for (name, f) in cases {
            let mut p = base;
            f(&mut p);
            bad_rows.push((name, p, keys[..5].to_vec(), pferr::BAD_PARAMS));
        }
        bad_rows.push(("S0l 2 keys (N_MIN 3) -> badKeys 1308", Params::with_k(2), keys[..2].to_vec(), pferr::BAD_KEYS));
        let nine: Vec<Address> = (0..9).map(|_| Keypair::new().pubkey()).collect();
        bad_rows.push(("S0m 9 keys -> 1308", Params::with_k(5), nine, pferr::BAD_KEYS));
        bad_rows.push(("S0n N=3, k=3 (k > nLive - 1) -> 1308", Params::with_k(3), keys[..3].to_vec(), pferr::BAD_KEYS));
        bad_rows.push(("S0o N=4, k=2 (2k <= nLive) -> 1308", Params::with_k(2), keys[..4].to_vec(), pferr::BAD_KEYS));
        bad_rows.push(("S0p duplicate key -> 1308", Params::with_k(2), vec![keys[0], keys[1], keys[0]], pferr::BAD_KEYS));
        bad_rows.push(("S0q zero key -> 1308", Params::with_k(2), vec![keys[0], Address::default(), keys[1]], pferr::BAD_KEYS));
        for (name, p, ks, code) in bad_rows {
            let r = s.init_set(&mut sc.w, &set, &p, &ks);
            sc.expect_err(name, r, Some(code));
        }
        sc.expect("S0r set still all zero after the refused calls", sc.w.svm.get_account(&set).unwrap().data == zero_set, String::new());
        let stranger = Keypair::new();
        let ix = ix_init_set(s.prog, set, stranger.pubkey(), &base, &keys[..5]);
        let r = s.send_signed(&mut sc.w, ix, &stranger);
        sc.expect_err("S0s non-admin signer -> notAdmin 1304", r, Some(pferr::NOT_ADMIN));
        let foreign = sc.w.alloc(&Keypair::new().pubkey(), SET_SIZE);
        let r = s.init_set(&mut sc.w, &foreign, &base, &keys[..5]);
        sc.expect_err("S0t set owned by another program -> badSet 1301", r, Some(pferr::BAD_SET));
        let big = sc.w.alloc(&s.prog, SET_SIZE + 8);
        let r = s.init_set(&mut sc.w, &big, &base, &keys[..5]);
        sc.expect_err("S0u set of 648 B -> 1301", r, Some(pferr::BAD_SET));

        let r = s.init_set(&mut sc.w, &set, &base, &keys[..5]);
        if let Some(sent) = landed(sc, "S1a InitSet N=5, k=3", r) {
            let ev: Vec<[u64; 5]> = log64s(&sent.logs).into_iter().filter(|e| e[0] == evt::SET).collect();
            sc.expect_eq("S1b EVT_SET (5, 3)", ev, vec![[evt::SET, 5, 3, 0, 0]]);
        }
        let st = s.set_state(&sc.w, &set);
        sc.expect("S1c magic PSET, version 1, nLive 5, params = prev = input, nothing pending", st.magic == MAGIC_PSET && st.version == 1 && st.n_live == 5 && st.params == base && st.prev == base && st.p_kind == 0, format!("{st:?}"));
        let ok_keys = (0..8).all(|i| {
            let k = st.keys[i];
            if i < 5 { k.key == keys[i] && k.live == 1 && k.gen == 1 && k.active_from == 500 } else { k == KeyEnt::default() }
        });
        sc.expect("S1d keys 0..4 live, gen 1, activeFrom = InitSet slot 500; 5..7 empty", ok_keys, format!("{:?}", st.keys));
        sc.expect_eq("S1e root setCount 1", s.root_state(&sc.w).set_count, 1);
        let r = s.init_set(&mut sc.w, &set, &base, &keys[..5]);
        sc.expect_err("S1f InitSet again -> alreadyInit 1315", r, Some(pferr::ALREADY_INIT));

        // InitFeed
        let pol = policy(7);
        let feed = sc.w.alloc(&s.prog, FEED_SIZE);
        let ix = ix_init_feed(s.prog, feed, set, stranger.pubkey(), -6, &pol);
        let r = s.send_signed(&mut sc.w, ix, &stranger);
        sc.expect_err("F0a non-admin InitFeed -> 1304", r, Some(pferr::NOT_ADMIN));
        let uninit_set = s.alloc_set(&mut sc.w);
        let r = s.init_feed(&mut sc.w, &feed, &uninit_set, &pol);
        sc.expect_err("F0b set not initialised -> badSet 1301", r, Some(pferr::BAD_SET));
        let foreign_feed = sc.w.alloc(&Keypair::new().pubkey(), FEED_SIZE);
        let r = s.init_feed(&mut sc.w, &foreign_feed, &set, &pol);
        sc.expect_err("F0c feed owned by another program -> badFeed 1302", r, Some(pferr::BAD_FEED));
        let small_feed = sc.w.alloc(&s.prog, 456);
        let r = s.init_feed(&mut sc.w, &small_feed, &set, &pol);
        sc.expect_err("F0d feed of 456 B (SPEC size; build is 512) -> 1302", r, Some(pferr::BAD_FEED));
        let r = s.init_feed(&mut sc.w, &feed, &set, &pol);
        landed(sc, "F1a InitFeed", r);
        let fs = s.feed_state(&sc.w, &feed);
        sc.expect_eq("F1b record = (FEED, price 0, conf 0, publishSlot 0)", fs.record(), (MAGIC_FEED, 0, 0, 0));
        sc.expect("F1c PFDA, version 1, unpaused, unitExp -6, set bound, policy stored, no posts, no pending", fs.magic2 == MAGIC_PFDA && fs.version == 1 && fs.paused == 0
            && fs.unit_exp == -6 && fs.set == set && fs.policy == pol && fs.posts.iter().all(|p| *p == PostRec::default()) && fs.p_kind == 0 && fs.agg_count == 0, format!("{fs:?}"));
        sc.expect_eq("F1d root feedCount 1", s.root_state(&sc.w).feed_count, 1);
        let r = s.init_feed(&mut sc.w, &feed, &set, &pol);
        sc.expect_err("F1e InitFeed again -> 1315", r, Some(pferr::ALREADY_INIT));
    });
}
