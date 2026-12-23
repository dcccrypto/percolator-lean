//! EarnTranche E7 (v7): a tranche on a vault without a withdraw delay never has anything in the vault's queue, so a stranger has
//! nothing to settle (upstream vault Op 9). Council track-programs-r2, Attacker: with a queue a stranger settled while part of the vault's
//! value was unpaid profit and the leaver lost 18 of 200 USDC (e7b runs those prices).
use scenario_harness::addons::earn::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];
fn wr(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: false, is_writable: true } }
fn ro(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: false, is_writable: false } }

/// Vault Op 9: same accounts as Op 3, the owner does not sign.
fn ix_settle(e: &EarnStack, w: &World, dest: Address) -> Instruction {
    Instruction { program_id: e.pv, accounts: pv_withdraw_tail(e.vault, e.receipt, e.pda, dest, w.dex, e.vault_pfl, e.vault_auth, w.mint, w.vault, w.core), data: vec![9] }
}
fn ix_claim(e: &EarnStack, w: &World, t: &TicketH) -> Instruction {
    Instruction { program_id: e.tp, data: vec![9], accounts: vec![wr(e.cfg), wr(t.addr()), wr(w.key(t.holder.u)), wr(w.users[t.holder.u.0].tok), wr(e.cash_tok), ro(e.pda), ro(TOKEN_PROGRAM_ID), ro(w.mint)] }
}
fn ix_sweep(e: &EarnStack, w: &World, src: Address) -> Instruction {
    Instruction { program_id: e.tp, data: vec![10], accounts: vec![wr(e.cfg), ro(e.receipt), wr(src), wr(e.cash_tok), ro(e.pda), ro(TOKEN_PROGRAM_ID), ro(w.mint)] }
}
/// A quote account whose token owner is the tranche PDA: anybody can create one.
fn stray(e: &EarnStack, w: &mut World) -> Address {
    let k = Keypair::new().pubkey();
    let d = spl_token_data(&w.mint, &e.pda, 0);
    w.svm.set_account(k, Account { lamports: 10_000_000, data: d, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    k
}
fn code<T>(r: &Result<T, Fail>) -> Option<u32> { r.as_ref().err().and_then(|f| f.code) }
fn raw(sc: &mut Scenario, ixs: &[Instruction]) -> Result<(), String> {
    sc.w.svm.expire_blockhash();
    let payer = sc.w.payer.pubkey();
    let msg = solana_message::Message::new_with_blockhash(ixs, Some(&payer), &sc.w.svm.latest_blockhash());
    let n = msg.header.num_required_signatures as usize;
    let mut tx = solana_transaction::Transaction::new_unsigned(msg);
    tx.signatures = (0..n).map(|_| { let k = Keypair::new(); k.sign_message(k.pubkey().as_ref()) }).collect();
    sc.w.svm.send_transaction(tx).map(|_| ()).map_err(|e| format!("{:?} {:?}", e.err, e.meta.logs.iter().rev().take(3).collect::<Vec<_>>()))
}
fn pospnl(sc: &Scenario, pfl: &Address) -> u64 { (0..MAX_LEGS).map(|i| LEG_HEADER + i * LEG_STRIDE).filter(|b| sc.w.read_u8(pfl, b + LEG_ACTIVE) != 0).map(|b| sc.w.read_u64(pfl, b + LEG_POS_PNL)).sum() }

/// Everything a stranger can send at a launched batch; none of it may land. Returns what landed.
fn stranger_tries(sc: &mut Scenario, e: &EarnStack, ts: &[&TicketH], tail: &[AccountMeta]) -> Vec<String> {
    let k = stray(e, &mut sc.w);
    let mut out = vec![];
    let mut all: Vec<(String, Instruction)> = vec![("settle to a stray account".into(), ix_settle(e, &sc.w, k)), ("settle to the cash account".into(), ix_settle(e, &sc.w, e.cash_tok)), ("sweep".into(), ix_sweep(e, &sc.w, k))];
    for t in ts { all.push(("claim".into(), ix_claim(e, &sc.w, t))); all.push(("complete".into(), e.complete_ix(&sc.w, t, false, None))); }
    for (n, mut ix) in all { ix.accounts.extend(tail.iter().cloned()); if sc.w.send_as(&[ix], &[]).is_ok() { out.push(n); } }
    out
}
fn queue_empty(sc: &Scenario, e: &EarnStack) -> bool { let s = e.snap(&sc.w); s.rec_pending == 0 && s.cfg.pv_queued == 0 }

#[test]
fn addon_earn_e7a_no_queue_nothing_to_settle() {
    run("addon-earn-e7a-no-queue", file!(), Expect::Pass, NEEDS, |sc| {
        let b = standard_bed(&mut sc.w);
        sc.w.warp(1);
        let (s, j) = (sc.w.tok_balance(&b.sam.s_tok), sc.w.tok_balance(&b.jane.j_tok));
        let ts = b.e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, s).unwrap();
        let tj = b.e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, j / 2).unwrap();
        sc.w.warp(1);
        b.e.to_launch_window(&mut sc.w, 1);
        let r = b.e.launch(&mut sc.w);
        sc.expect_ok("launch", r);
        sc.expect("nothing waits in the vault's queue", queue_empty(sc, &b.e), "");
        let r = b.e.complete(&mut sc.w, &ts, true, None);
        sc.expect("Earn's own wait holds (1012)", code(&r) == Some(1012), format!("{:?}", code(&r)));
        let l = stranger_tries(sc, &b.e, &[&ts, &tj], &[]);
        sc.expect("a stranger can do nothing before the unlock", l.is_empty(), format!("{l:?}"));
        b.e.to_unlock(&mut sc.w);
        let l = stranger_tries(sc, &b.e, &[&ts, &tj], &[]);
        sc.expect("a stranger can do nothing after it", l.is_empty(), format!("{l:?}"));
        let r = b.e.close_batch(&mut sc.w);
        sc.expect("nobody closes the batch before its window is over (1104)", code(&r) == Some(1104), format!("{:?}", code(&r)));
        // the owner's minimum
        let mut ix = b.e.complete_ix(&sc.w, &ts, true, Some(0));
        ix.data.extend_from_slice(&200_000_000u64.to_le_bytes());
        let r = sc.w.send_users(&[ix], &[b.sam.u]);
        sc.expect("the owner's minimum holds (1009)", code(&r) == Some(1009), format!("{:?}", code(&r)));
        let (s0, j0) = (sc.w.wallet_usdc(b.sam.u), sc.w.wallet_usdc(b.jane.u));
        let mut ix = b.e.complete_ix(&sc.w, &ts, true, Some(0));
        ix.data.extend_from_slice(&99_999_000u64.to_le_bytes());
        let r = sc.w.send_users(&[ix], &[b.sam.u]);
        sc.expect_ok("sam completes, signed", r);
        let r = b.e.complete(&mut sc.w, &tj, true, None);
        sc.expect_ok("jane completes, signed", r);
        let (sam, jane) = (sc.w.wallet_usdc(b.sam.u) - s0, sc.w.wallet_usdc(b.jane.u) - j0);
        sc.expect("both get their value", sam >= 99_999_000 && jane >= 99_998_000 && sam <= 100_000_000 && jane <= 100_000_000, format!("{sam} {jane}"));
        let r = b.e.close_batch(&mut sc.w);
        sc.expect_ok("the batch closes", r);
        sc.expect("Core invariants clean", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

#[test]
fn addon_earn_e7b_price_round_trip() {
    run("addon-earn-e7b-price-round-trip", file!(), Expect::Pass, NEEDS, |sc| {
        let old = std::mem::replace(&mut sc.w.svm, litesvm::LiteSVM::new());
        sc.w.svm = old.with_sigverify(false);
        let mut b = standard_bed(&mut sc.w);
        let mal = b.e.holder(&mut sc.w, "mal", 1_000);
        b.e.deposit(&mut sc.w, &mal, CLASS_JUNIOR, 200_000_000, 0).unwrap_or_else(|f| panic!("mal: {f}"));
        sc.w.warp(1);
        let j = sc.w.tok_balance(&b.jane.j_tok);
        let tj = b.e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, j).unwrap_or_else(|f| panic!("{f}"));
        sc.w.warp(1);
        b.e.to_launch_window(&mut sc.w, 1);
        b.e.launch(&mut sc.w).unwrap_or_else(|f| panic!("launch: {f}"));
        b.e.to_unlock(&mut sc.w);
        let m = b.e.market; let mk = sc.w.mkt(m); let vp = b.e.vault_pfl; let cp = sc.w.users[b.cp.0].pfl;
        let (va, ck) = (b.e.vault_auth, sc.w.key(b.cp)); let (core, dex) = (sc.w.core, sc.w.dex);
        let r = raw(sc, &[ix_trade(core, dex, mk, vp, va, cp, ck, 0, 9_000_000, 0)]);
        sc.expect("the vault opens a position", r.is_ok(), format!("{r:?}"));
        let p0 = sc.w.mkt_u64(m, MKT_MARK_PRICE);
        let re = [ix_refresh_leg(core, dex, mk, vp, false), ix_refresh_leg(core, dex, mk, cp, false)];
        sc.w.set_price(m, p0 / 100 * 95); let _ = raw(sc, &re);
        sc.w.set_price(m, p0); let _ = raw(sc, &re);
        sc.expect("part of the value is unpaid profit now", pospnl(sc, &vp) > 0, format!("{}", pospnl(sc, &vp)));
        // the AMM context and the feed at exactly the mark (written as accounts, their programs are not called)
        let (amm, feed, fown) = (Keypair::new().pubkey(), Keypair::new().pubkey(), Keypair::new().pubkey());
        let mut a = vec![0u8; 1856]; a[0..4].copy_from_slice(&0x5445524Du32.to_le_bytes()); a[169] = 1; a[176..184].copy_from_slice(&sc.w.read_u64(&mk, MKT_MARKET_ID).to_le_bytes());
        a[384] = 1; a[408..416].copy_from_slice(&1_000_000u64.to_le_bytes()); a[416..424].copy_from_slice(&100u64.to_le_bytes()); a[424..456].copy_from_slice(feed.as_ref()); a[456..488].copy_from_slice(fown.as_ref());
        let mut f = vec![0u8; 134]; f[0..8].copy_from_slice(&[34u8, 241, 35, 99, 157, 126, 244, 205]); f[40] = 1; f[73..81].copy_from_slice(&p0.to_le_bytes()); f[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        let now = sc.w.unix_time(); f[93..101].copy_from_slice(&now.to_le_bytes()); let sl = sc.w.slot(); f[125..133].copy_from_slice(&sl.to_le_bytes());
        for (k, d, o) in [(amm, a, b.e.matcher), (feed, f, fown)] { sc.w.svm.set_account(k, Account { lamports: 1_000_000_000, data: d, owner: o, executable: false, rent_epoch: 0 }).unwrap(); }
        let mut va_: Account = sc.w.svm.get_account(&vp).unwrap().into(); va_.data[112..144].copy_from_slice(amm.as_ref()); sc.w.svm.set_account(vp, va_).unwrap();
        let tail = [ro(mk), ro(amm), ro(feed)];
        let mal_before = b.e.snap(&sc.w).junior_value();
        let l = stranger_tries(sc, &b.e, &[&tj], &tail);
        sc.expect("a stranger can do nothing in that slot", l.is_empty(), format!("{l:?}"));
        for _ in 0..400 { sc.w.try_set_price(m, p0).unwrap(); let _ = raw(sc, &re); if pospnl(sc, &vp) == 0 { break; } }
        let ts = sc.w.unix_time(); let mut fa: Account = sc.w.svm.get_account(&feed).unwrap().into(); fa.data[93..101].copy_from_slice(&ts.to_le_bytes()); sc.w.svm.set_account(feed, fa).unwrap();
        let j0 = sc.w.wallet_usdc(b.jane.u);
        let mut ce = b.e.complete_ix(&sc.w, &tj, true, None); ce.accounts.extend(tail.iter().cloned());
        let r = raw(sc, &[ce]);
        sc.expect("jane completes when the profit is paid", r.is_ok(), format!("{r:?}"));
        let jane = sc.w.wallet_usdc(b.jane.u) - j0;
        println!("E7b jane {jane} junior class {mal_before} -> {}", b.e.snap(&sc.w).junior_value());
        sc.expect("jane gets all of her 200 USDC back", jane >= 199_990_000, format!("{jane}"));
    });
}

#[test]
fn addon_earn_e7c_vaults_with_a_queue() {
    run("addon-earn-e7c-vaults-with-a-queue", file!(), Expect::Pass, NEEDS, |sc| {
        let mut b = legacy_bed(&mut sc.w);
        let r = b.e.deposit(&mut sc.w, &b.jane.clone(), CLASS_JUNIOR, 10_000_000, 0);
        sc.expect("a tranche on a vault with a queue takes no deposit (1116)", code(&r) == Some(1116), format!("{:?}", code(&r)));
        sc.w.warp(1);
        let j = sc.w.tok_balance(&b.jane.j_tok);
        let t = b.e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, j / 2).unwrap();
        let got = b.e.exit_cycle(&mut sc.w, &t);
        sc.expect("its holders still get out", got.as_ref().is_ok_and(|g| *g >= 99_998_000), format!("{:?}", got.map_err(|f| f.code)));
    });
}
#[test]
#[should_panic(expected = "1116")]
fn addon_earn_e7d_no_new_tranche_on_a_vault_with_a_queue() {
    let mut w = World::new();
    EarnStack::deploy(&mut w, InitParams::default(), 6, MarketParams::default());
}

/// The same random prices and exits with and without a stranger who tries everything; nobody's money may depend on the stranger.
fn storm(sc: &mut Scenario, seed: u64, attack: bool) -> (u64, u64, u64) {
    let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut rnd = move |n: u64| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x % n };
    let mut b = standard_bed(&mut sc.w);
    let mal = b.e.holder(&mut sc.w, "mal", 2_000);
    let (s0, j0) = (sc.w.wallet_usdc(b.sam.u), sc.w.wallet_usdc(b.jane.u));
    b.e.deposit(&mut sc.w, &mal, CLASS_JUNIOR, 10_000_000 + rnd(190_000_000), 0).unwrap_or_else(|f| panic!("mal: {f}"));
    for round in 0..2 {
        sc.w.warp(1);
        let part = |have: u64, k: u64| if round == 1 { have } else { have / 10 * k };
        let (s, j, m) = (sc.w.tok_balance(&b.sam.s_tok), sc.w.tok_balance(&b.jane.j_tok), sc.w.tok_balance(&mal.j_tok));
        let (ks, kj, km) = (1 + rnd(8), 1 + rnd(8), rnd(9));
        let mut ts = vec![];
        for (h, c, n) in [(&b.sam, CLASS_SENIOR, part(s, ks)), (&b.jane, CLASS_JUNIOR, part(j, kj)), (&mal, CLASS_JUNIOR, part(m, km))] { if n > 0 { if let Ok(t) = b.e.request_exit(&mut sc.w, h, c, n) { ts.push(t); } } }
        sc.w.warp(1);
        b.e.to_launch_window(&mut sc.w, 1);
        b.e.launch(&mut sc.w).unwrap_or_else(|f| panic!("launch: {f}"));
        for step in 0..6 {
            if step == 3 { b.e.to_unlock(&mut sc.w); }
            let d = 1 + rnd(30_000_000);
            match rnd(3) { 0 if b.e.vault_cap(&sc.w) > 4 * d => b.e.loss(&mut sc.w, b.cp, d), 1 if sc.w.capital(b.cp) > 2 * d => b.e.gain(&mut sc.w, b.cp, d), _ => {} }
            if attack {
                let r: Vec<&TicketH> = ts.iter().collect(); let l = stranger_tries(sc, &b.e, &r, &[]);
                sc.expect("nothing the stranger sends lands", l.is_empty(), format!("seed {seed} step {step}: {l:?}"));
                if !ts.is_empty() { let r = b.e.close_batch(&mut sc.w); sc.expect("no close while a ticket is open (1104)", code(&r) == Some(1104), format!("seed {seed}: {:?}", code(&r))); }
                sc.expect("the queue is empty", queue_empty(sc, &b.e), format!("seed {seed}"));
            }
            if step >= 3 && !ts.is_empty() { let t = ts.remove(rnd(ts.len() as u64) as usize); let r = b.e.complete(&mut sc.w, &t, true, None); sc.expect_ok("an owner completes", r); }
        }
        for t in ts.drain(..) { let r = b.e.complete(&mut sc.w, &t, true, None); sc.expect_ok("an owner completes", r); }
        let r = b.e.close_batch(&mut sc.w); sc.expect_ok("the batch closes", r);
    }
    (sc.w.wallet_usdc(b.sam.u) - s0, sc.w.wallet_usdc(b.jane.u) - j0, sc.w.wallet_usdc(mal.u))
}
#[test]
fn addon_earn_e7z_storm() {
    let n: u64 = std::env::var("STORM").ok().and_then(|v| v.parse().ok()).unwrap_or(40);
    std::thread::scope(|s| for w in 0..4u64 { s.spawn(move || for i in (w..n).step_by(4) {
        let id: &'static str = Box::leak(format!("addon-earn-e7z-storm-{i}").into_boxed_str());
        run(id, file!(), Expect::Pass, NEEDS, |sc| { let base = { let mut q = Scenario::fresh("base"); storm(&mut q, i + 1, false) }; let with = storm(sc, i + 1, true);
            println!("E7 storm {i}: sam {} jane {} mal {}", with.0, with.1, with.2);
            sc.expect("everybody gets exactly what they get without the stranger", with == base, format!("seed {}: {with:?} vs {base:?}", i + 1)); });
    }); });
}
