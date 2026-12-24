//! EarnTranche E6: vault Op 9 (SettleMaturedWithdrawVault, upstream 14c4c52 and later) on a launched Earn batch, sent by a stranger.
//! Since v7 this can only happen on a tranche made before it, on a vault with a withdraw delay (legacy_bed); see e7 for the rest.
//! Real programs on both sides (the older e2e used a fixture for the settle).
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
/// Both holders ask to exit everything they can; the batch is launched and matured.
fn matured(sc: &mut Scenario) -> (Bed, TicketH, TicketH, u64) {
    let b = legacy_bed(&mut sc.w);
    sc.w.warp(1);
    let s = sc.w.tok_balance(&b.sam.s_tok);
    let j = sc.w.tok_balance(&b.jane.j_tok);
    let ts = b.e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, s).unwrap();
    let tj = b.e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, j / 2).unwrap();
    sc.w.warp(1);
    b.e.to_launch_window(&mut sc.w, 1);
    b.e.launch(&mut sc.w).unwrap_or_else(|f| panic!("launch: {f}"));
    let owed = b.e.snap(&sc.w).rec_exit_cap;
    b.e.to_unlock(&mut sc.w);
    (b, ts, tj, owed)
}
fn finish(sc: &mut Scenario, b: &Bed, ts: &TicketH, tj: &TicketH) -> u64 {
    let (s0, j0) = (sc.w.wallet_usdc(b.sam.u), sc.w.wallet_usdc(b.jane.u));
    for t in [ts, tj] {
        let ix = ix_claim(&b.e, &sc.w, t);
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect_ok("claim (a stranger sends it)", r);
    }
    sc.w.wallet_usdc(b.sam.u) - s0 + sc.w.wallet_usdc(b.jane.u) - j0
}

#[test]
fn addon_earn_e6a_settle_to_the_cash_account_pays_everyone() {
    run("addon-earn-e6a-settle-to-cash", file!(), Expect::Pass, NEEDS, |sc| {
        let (mut b, ts, tj, owed) = matured(sc);
        let ix = ix_settle(&b.e, &sc.w, b.e.cash_tok);
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect_ok("a stranger settles the batch on the real vault program", r);
        let r = b.e.sync(&mut sc.w, false);
        sc.expect_ok("Earn reconciles", r);
        let paid = finish(sc, &b, &ts, &tj);
        sc.expect("both tickets are paid what the vault owed", paid == owed && owed > 0, format!("{paid} vs {owed}"));
        sc.w.warp(1);
        let tom = b.e.holder(&mut sc.w, "tom", 100);
        let r = b.e.deposit(&mut sc.w, &tom, CLASS_JUNIOR, 10_000_000, 0);
        sc.expect("no new deposit on a vault with a queue (1116)", code(&r) == Some(1116), format!("{:?}", code(&r)));
        sc.expect("Core invariants clean", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

#[test]
fn addon_earn_e6b_settle_to_a_stray_account_then_sweep() {
    run("addon-earn-e6b-stray-then-sweep", file!(), Expect::Pass, NEEDS, |sc| {
        let (b, ts, tj, owed) = matured(sc);
        let k = stray(&b.e, &mut sc.w);
        let ixs = [ix_settle(&b.e, &sc.w, k), ix_sweep(&b.e, &sc.w, k)];
        let r = sc.w.send_as(&ixs[..1], &[]);
        sc.expect_ok("a stranger settles the batch into a stray account", r);
        let r = sc.w.send_as(&ixs[1..], &[]);
        sc.expect_ok("anybody sweeps it", r);
        let paid = finish(sc, &b, &ts, &tj);
        sc.expect("both tickets are paid what the vault owed", paid == owed && owed > 0, format!("{paid} vs {owed}"));
    });
}

/// What the users are owed must survive a settle into a stray account that nobody sweeps in time.
#[test]
fn addon_earn_e6c_a_stray_settle_nobody_sweeps_must_not_lose_the_exit() {
    run("addon-earn-e6c-stray-late", file!(), Expect::Pass, NEEDS, |sc| {
        let (b, ts, tj, owed) = matured(sc);
        let k = stray(&b.e, &mut sc.w);
        let ixs = [ix_settle(&b.e, &sc.w, k), b.e.sync_ix(&sc.w, false)];
        let r = sc.w.send_as(&ixs, &[]);
        sc.expect_ok("a stranger settles into a stray account and starts Earn's clock", r);
        let (s0, j0) = (sc.w.wallet_usdc(b.sam.u), sc.w.wallet_usdc(b.jane.u));
        let p = &b.e.params;
        let late = sc.w.slot() + p.withdraw_delay + p.exit_window + 1;
        sc.w.set_slot(late);
        for t in [&ts, &tj] {
            let ix = ix_claim(&b.e, &sc.w, t);
            let r = sc.w.send_as(&[ix], &[]);
            println!("E6c late claim by a stranger: {:?}", r.as_ref().err().map(|f| f.code));
        }
        let ix = ix_sweep(&b.e, &sc.w, k);
        let r = sc.w.send_as(&[ix], &[]);
        println!("E6c sweep after the window: {:?}", r.as_ref().err().map(|f| f.code));
        for t in [&ts, &tj] {
            let ix = ix_claim(&b.e, &sc.w, t);
            let _ = sc.w.send_as(&[ix], &[]);
        }
        let paid = sc.w.wallet_usdc(b.sam.u) - s0 + sc.w.wallet_usdc(b.jane.u) - j0;
        println!("E6c owed {owed} paid {paid} left in the stray account {}", sc.w.tok_balance(&k));
        sc.expect("the exiting users still get what they were owed", paid == owed, format!("paid {paid}, owed {owed}, stuck {}", sc.w.tok_balance(&k)));
    });
}

/// The ticket's owner signs: `[9, minOut]`.
fn owner_claim(sc: &mut Scenario, b: &Bed, t: &TicketH, min_out: u64) -> Result<Sent, Fail> {
    let mut ix = ix_claim(&b.e, &sc.w, t);
    ix.data.extend_from_slice(&min_out.to_le_bytes());
    ix.accounts[2].is_signer = true;
    sc.w.send_users(&[ix], &[t.holder.u])
}
fn code<T>(r: &Result<T, Fail>) -> Option<u32> { r.as_ref().err().and_then(|f| f.code) }

/// A dip between the launch and the settle: the vault pays less than its snapshot. `loss` is taken from the vault's 300 USDC.
fn dip(sc: &mut Scenario, loss: u64) {
    let (b, ts, tj, owed) = matured(sc);
    b.e.loss(&mut sc.w, b.cp, loss);
    sc.w.warp(1);
    let ixs = [ix_settle(&b.e, &sc.w, b.e.cash_tok), b.e.sync_ix(&sc.w, false)];
    let r = sc.w.send_as(&ixs, &[]);
    sc.expect_ok("a stranger settles in the dip", r);
    let cash = sc.w.tok_balance(&b.e.cash_tok);
    sc.expect("the vault paid less than its snapshot", cash > 0 && cash < owed, format!("{cash} of {owed}"));
    let seen = sc.w.slot();
    for at in [seen, seen + b.e.params.withdraw_delay + b.e.params.exit_window + 1, seen + 216_001, seen + 1_512_000] {
        sc.w.set_slot(at);
        let ix = ix_claim(&b.e, &sc.w, &ts);
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect("a stranger cannot close a ticket below what is owed for a week (1112)", code(&r) == Some(1112), format!("{:?}", code(&r)));
    }
    let s0 = sc.w.wallet_usdc(b.sam.u);
    let r = owner_claim(sc, &b, &ts, owed);
    sc.expect("the owner's minimum holds (1009)", code(&r) == Some(1009), format!("{:?}", code(&r)));
    let r = owner_claim(sc, &b, &ts, 1);
    sc.expect_ok("the owner takes less, signed, without the wait", r);
    let sam = sc.w.wallet_usdc(b.sam.u) - s0;
    sc.w.set_slot(seen + 1_512_001);
    let j0 = sc.w.wallet_usdc(b.jane.u);
    let ix = ix_claim(&b.e, &sc.w, &tj);
    let r = sc.w.send_as(&[ix], &[]);
    sc.expect_ok("after the week anybody closes the rest", r);
    let paid = sam + sc.w.wallet_usdc(b.jane.u) - j0;
    sc.expect("the tickets get all the cash that came", paid == cash, format!("{paid} vs {cash}"));
    sc.expect("the batch is closed", b.e.cfg_state(&sc.w).open_tickets == 0, "");
}
#[test]
fn addon_earn_e6d_small_dip_needs_the_owner_or_a_week() {
    run("addon-earn-e6d-small-dip", file!(), Expect::Pass, NEEDS, |sc| dip(sc, 15_000_000));
}
#[test]
fn addon_earn_e6e_big_dip_needs_the_owner_or_a_week() {
    run("addon-earn-e6e-big-dip", file!(), Expect::Pass, NEEDS, |sc| dip(sc, 60_000_000));
}

fn give(sc: &mut Scenario, u: UserId, to: Address, amt: u64) {
    let from = sc.w.users[u.0].tok;
    let mut d = vec![3u8];
    d.extend_from_slice(&amt.to_le_bytes());
    let ix = Instruction { program_id: TOKEN_PROGRAM_ID, accounts: vec![wr(from), wr(to), AccountMeta { pubkey: sc.w.key(u), is_signer: true, is_writable: false }], data: d };
    sc.w.send_users(&[ix], &[u]).unwrap_or_else(|f| panic!("donate: {f}"));
}
/// Batch 2 has mal's ticket only: mal settles it, sweeps every stray account into it and claims. This is how a stranger would
/// turn cash that batch 1 missed into their own.
fn mal_takes_batch_2(sc: &mut Scenario, b: &mut Bed, mal: &Holder, strays: &[Address]) {
    sc.w.warp(1);
    b.e.set_delay(&mut sc.w, 0); // v7 takes no deposit on a vault with a delay: mal is let in here to keep the attack going
    b.e.deposit(&mut sc.w, mal, CLASS_JUNIOR, 100_000_000, 0).unwrap_or_else(|f| panic!("mal deposit: {f}"));
    b.e.set_delay(&mut sc.w, 6);
    sc.w.warp(1);
    let j = sc.w.tok_balance(&mal.j_tok);
    let tm = b.e.request_exit(&mut sc.w, mal, CLASS_JUNIOR, j).unwrap_or_else(|f| panic!("mal req: {f}"));
    sc.w.warp(1);
    b.e.to_launch_window(&mut sc.w, 1);
    b.e.launch(&mut sc.w).unwrap_or_else(|f| panic!("launch2: {f}"));
    b.e.to_unlock(&mut sc.w);
    let ixs = [ix_settle(&b.e, &sc.w, b.e.cash_tok), b.e.sync_ix(&sc.w, false)];
    let r = sc.w.send_as(&ixs, &[]);
    sc.expect_ok("batch 2 settles", r);
    for k in strays {
        if sc.w.tok_balance(k) > 0 {
            let ix = ix_sweep(&b.e, &sc.w, *k);
            let r = sc.w.send_as(&[ix], &[]);
            sc.expect_ok("batch 2 sweeps old cash", r);
        }
    }
    let ix = ix_claim(&b.e, &sc.w, &tm);
    let r = sc.w.send_as(&[ix], &[]);
    sc.expect_ok("mal claims", r);
}

/// Council track-programs-r1 (Risk): settle to a stray account, donate `num/den` of what is owed, close the tickets on the
/// donation, take the stray cash with the next batch. The first fix let a stranger win 20 of 200 USDC this way.
fn capture(sc: &mut Scenario, num: u64, den: u64, wait: u64) {
    let (mut b, ts, tj, owed) = matured(sc);
    let mal = b.e.holder(&mut sc.w, "mal", 1_000);
    let (mal0, s0, j0) = (sc.w.wallet_usdc(mal.u), sc.w.wallet_usdc(b.sam.u), sc.w.wallet_usdc(b.jane.u));
    let k = stray(&b.e, &mut sc.w);
    let ixs = [ix_settle(&b.e, &sc.w, k), b.e.sync_ix(&sc.w, false)];
    let r = sc.w.send_as(&ixs, &[]);
    sc.expect_ok("mal settles into a stray account", r);
    let don = (owed as u128 * num as u128).div_ceil(den as u128) as u64;
    if don > 0 { give(sc, mal.u, b.e.cash_tok, don); }
    let late = sc.w.slot() + b.e.params.withdraw_delay + b.e.params.exit_window + 1 + wait;
    sc.w.set_slot(late);
    let ix = ix_claim(&b.e, &sc.w, &ts);
    let first = sc.w.send_as(&[ix], &[]).is_ok();
    // whoever is still open is made whole by the sweep, and by no more than that
    let ix = ix_sweep(&b.e, &sc.w, k);
    let r = sc.w.send_as(&[ix], &[]);
    sc.expect_ok("a sweep works while a ticket is open", r);
    let open: Vec<&TicketH> = if first { vec![&tj] } else { vec![&ts, &tj] };
    for t in open {
        let ix = ix_claim(&b.e, &sc.w, t);
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect_ok("claim after the sweep", r);
    }
    let (sam, jane) = (sc.w.wallet_usdc(b.sam.u) - s0, sc.w.wallet_usdc(b.jane.u) - j0);
    mal_takes_batch_2(sc, &mut b, &mal, &[k]);
    let gain = sc.w.wallet_usdc(mal.u) as i64 - mal0 as i64;
    println!("E6 capture {num}/{den} wait {wait}: owed {owed} donated {don} sam {sam} jane {jane} first-claim-before-sweep {first} mal {gain}");
    sc.expect("a stranger gains nothing", gain <= 0, format!("{gain}"));
    if wait == 0 || !first {
        let min = owed - owed / 10_000 - 2;
        sc.expect("the users get what they are owed", sam + jane >= min && sam + jane <= owed, format!("{} of {owed}", sam + jane));
    } else {
        sc.expect("the ticket still open gets its own part, not the closed one's", sam + jane < owed && jane > 0, format!("{sam} {jane}"));
    }
}
macro_rules! cap { ($($n:ident $id:expr, $a:expr, $b:expr, $w:expr;)*) => { $(#[test] fn $n() { run($id, file!(), Expect::Pass, NEEDS, |sc| capture(sc, $a, $b, $w)); })* } }
cap! {
    addon_earn_e6f_donate_90 "addon-earn-e6f-donate-90", 9, 10, 0;
    addon_earn_e6g_donate_89 "addon-earn-e6g-donate-89", 89, 100, 0;
    addon_earn_e6h_donate_9999 "addon-earn-e6h-donate-9999", 9_999, 10_000, 0;
    addon_earn_e6i_donate_all "addon-earn-e6i-donate-all", 1, 1, 0;
    addon_earn_e6j_nobody_sweeps_for_a_day "addon-earn-e6j-no-sweep-day", 0, 1, 216_001;
    addon_earn_e6k_donate_half_and_wait_a_day "addon-earn-e6k-half-day", 1, 2, 216_001;
    addon_earn_e6l_nobody_sweeps_for_a_week "addon-earn-e6l-no-sweep-week", 0, 1, 1_512_001;
}

/// Council track-programs-r4 (Attacker): settle to a stray account, one day without a sweep, then close every ticket for 0.
/// v8 paid 0 and refused the sweep after it (1113). v9: a stranger waits a week when less than half of what is owed came.
#[test]
fn addon_earn_e6m_a_day_without_a_sweep_must_not_zero_the_batch() {
    run("addon-earn-e6m-day-zero", file!(), Expect::Pass, NEEDS, |sc| {
        let (b, ts, tj, owed) = matured(sc);
        let k = stray(&b.e, &mut sc.w);
        let ixs = [ix_settle(&b.e, &sc.w, k), b.e.sync_ix(&sc.w, false)];
        let r = sc.w.send_as(&ixs, &[]);
        sc.expect_ok("a stranger settles into a stray account", r);
        let (seen, s0, j0) = (sc.w.slot(), sc.w.wallet_usdc(b.sam.u), sc.w.wallet_usdc(b.jane.u));
        for at in [seen + 216_001, seen + 1_512_000] {
            sc.w.set_slot(at);
            for t in [&ts, &tj] {
                let ix = ix_claim(&b.e, &sc.w, t);
                let r = sc.w.send_as(&[ix], &[]);
                println!("E6m claim by a stranger at +{}: {:?}", at - seen, code(&r));
                sc.expect("a stranger cannot close a ticket for nothing (1112)", code(&r) == Some(1112), format!("{:?}", code(&r)));
            }
        }
        let ix = ix_sweep(&b.e, &sc.w, k);
        let r = sc.w.send_as(&[ix], &[]);
        println!("E6m sweep: {:?}, left in the stray account {} of {owed}", code(&r), sc.w.tok_balance(&k));
        sc.expect_ok("the sweep still works", r);
        for t in [&ts, &tj] { let ix = ix_claim(&b.e, &sc.w, t); let r = sc.w.send_as(&[ix], &[]); sc.expect_ok("claim after the sweep", r); }
        let paid = sc.w.wallet_usdc(b.sam.u) - s0 + sc.w.wallet_usdc(b.jane.u) - j0;
        sc.expect("both tickets are paid what the vault owed", paid == owed && owed > 0, format!("{paid} vs {owed}"));
    });
}

/// Random orders of everything a stranger can do to a settled batch (with a ticket of their own in it), then batch 2.
/// Always: the stranger does not gain, nobody is paid more than their ticket is owed, and within a week nobody is paid less.
fn storm(sc: &mut Scenario, seed: u64) {
    let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut rnd = move |n: u64| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x % n };
    let mut b = standard_bed(&mut sc.w); // the delay comes after the deposits
    let mal = b.e.holder(&mut sc.w, "mal", 2_000);
    let mal0 = sc.w.wallet_usdc(mal.u);
    b.e.deposit(&mut sc.w, &mal, CLASS_JUNIOR, 10_000_000 + rnd(90_000_000), 0).unwrap_or_else(|f| panic!("mal: {f}"));
    b.e.set_delay(&mut sc.w, 6);
    sc.w.warp(1);
    let (s, j, m) = (sc.w.tok_balance(&b.sam.s_tok), sc.w.tok_balance(&b.jane.j_tok), sc.w.tok_balance(&mal.j_tok));
    let mut open = vec![
        b.e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, s).unwrap(),
        b.e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, j / 2).unwrap(),
        b.e.request_exit(&mut sc.w, &mal, CLASS_JUNIOR, m).unwrap(),
    ];
    sc.w.warp(1);
    b.e.to_launch_window(&mut sc.w, 1);
    b.e.launch(&mut sc.w).unwrap_or_else(|f| panic!("launch: {f}"));
    let owed = b.e.snap(&sc.w).rec_exit_cap;
    b.e.to_unlock(&mut sc.w);
    let strays = [stray(&b.e, &mut sc.w), stray(&b.e, &mut sc.w)];
    let dest = if rnd(4) == 0 { b.e.cash_tok } else { strays[0] };
    let ixs = [ix_settle(&b.e, &sc.w, dest), b.e.sync_ix(&sc.w, false)];
    let r = sc.w.send_as(&ixs, &[]);
    sc.expect_ok("settle", r);
    let seen = sc.w.slot();
    let (s0, j0) = (sc.w.wallet_usdc(b.sam.u), sc.w.wallet_usdc(b.jane.u));
    let (mut log, mut late) = (vec![], false);
    for _ in 0..14 {
        if open.is_empty() { break; }
        let what = rnd(6);
        let ok = match what {
            0 | 1 => { let i = rnd(open.len() as u64) as usize; let ix = ix_claim(&b.e, &sc.w, &open[i]); let r = sc.w.send_as(&[ix], &[]).is_ok(); if r { open.remove(i); } r }
            2 => { let to = [b.e.cash_tok, strays[0], strays[1]][rnd(3) as usize]; let a = [owed / 10 * 9, owed / 100, owed - owed / 10_000, 1 + rnd(owed)][rnd(4) as usize].min(sc.w.wallet_usdc(mal.u) / 3); give(sc, mal.u, to, a); true }
            3 => { let k = strays[rnd(2) as usize]; let ix = ix_sweep(&b.e, &sc.w, k); sc.w.send_as(&[ix], &[]).is_ok() }
            4 => { if let Some(i) = open.iter().position(|t| t.holder.u == mal.u) { let t = open.remove(i); let r = owner_claim(sc, &b, &t, 0).is_ok(); if !r { open.insert(i, t); } r } else { false } }
            _ => { let d = if rnd(3) == 0 { if rnd(2) == 0 { late = true; 1_512_001 } else { 216_001 } } else { 1 + rnd(20) }; let to = sc.w.slot() + d; sc.w.set_slot(to); true }
        };
        log.push((what, ok));
    }
    late |= sc.w.slot() > seen + 1_512_000;
    // the end: whatever is left is swept while a ticket is open, and anybody closes the tickets
    if !open.is_empty() {
        for k in strays { if sc.w.tok_balance(&k) > 0 { let ix = ix_sweep(&b.e, &sc.w, k); let r = sc.w.send_as(&[ix], &[]); sc.expect_ok("last sweep", r); } }
        for t in open.drain(..) { let ix = ix_claim(&b.e, &sc.w, &t); let r = sc.w.send_as(&[ix], &[]); sc.expect_ok("last claim", r); }
    }
    let (sam, jane) = (sc.w.wallet_usdc(b.sam.u) - s0, sc.w.wallet_usdc(b.jane.u) - j0);
    let week = sc.w.slot() <= seen + 1_512_000;
    mal_takes_batch_2(sc, &mut b, &mal, &strays);
    let gain = sc.w.wallet_usdc(mal.u) as i64 - mal0 as i64;
    println!("E6 storm {seed}: owed {owed} sam {sam} jane {jane} mal {gain} late {late} {log:?}");
    sc.expect("the stranger gains nothing (2 units of rounding allowed)", gain <= 2, format!("seed {seed}: {gain}"));
    sc.expect("nobody is paid more than owed", sam <= 100_000_002 && jane <= 100_000_002, format!("seed {seed}: {sam} {jane}"));
    if week { sc.expect("within a week nobody is paid less than half", sam >= 49_990_000 && jane >= 49_990_000, format!("seed {seed}: {sam} {jane}")); }
    if !late { sc.expect("within a week nobody is paid less", sam >= 99_989_000 && jane >= 99_989_000, format!("seed {seed}: {sam} {jane}")); }
}
#[test]
fn addon_earn_e6z_storm() {
    let n: u64 = std::env::var("STORM").ok().and_then(|v| v.parse().ok()).unwrap_or(40);
    std::thread::scope(|s| for w in 0..4u64 { s.spawn(move || for i in (w..n).step_by(4) { let id: &'static str = Box::leak(format!("addon-earn-e6z-storm-{i}").into_boxed_str()); run(id, file!(), Expect::Pass, NEEDS, |sc| storm(sc, i + 1)); }); });
}
