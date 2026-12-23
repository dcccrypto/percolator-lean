//! EarnTranche E6: vault Op 9 (SettleMaturedWithdrawVault, upstream 14c4c52 and later) on a launched Earn batch, sent by a stranger.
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
    let b = standard_bed(&mut sc.w);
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
        sc.expect_ok("Earn works on: a new deposit lands", r);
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

/// A dip between the launch and the settle: the vault pays less than its snapshot. `loss` is taken from the vault's 300 USDC.
fn dip(sc: &mut Scenario, loss: u64, waits_a_day: bool) {
    let (b, ts, tj, owed) = matured(sc);
    b.e.loss(&mut sc.w, b.cp, loss);
    sc.w.warp(1);
    let ixs = [ix_settle(&b.e, &sc.w, b.e.cash_tok), b.e.sync_ix(&sc.w, false)];
    let r = sc.w.send_as(&ixs, &[]);
    sc.expect_ok("a stranger settles in the dip", r);
    let cash = sc.w.tok_balance(&b.e.cash_tok);
    sc.expect("the vault paid less than its snapshot", cash > 0 && cash < owed, format!("{cash} of {owed}"));
    let ix = ix_claim(&b.e, &sc.w, &ts);
    let r = sc.w.send_as(&[ix], &[]);
    sc.expect("no claim inside the short window (1112)", r.as_ref().err().and_then(|f| f.code) == Some(1112), format!("{:?}", r.err().map(|f| f.code)));
    let short = sc.w.slot() + b.e.params.withdraw_delay + b.e.params.exit_window + 1;
    sc.w.set_slot(short);
    if waits_a_day {
        let ix = ix_claim(&b.e, &sc.w, &ts);
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect("a big gap waits for the day (1112)", r.as_ref().err().and_then(|f| f.code) == Some(1112), format!("{:?}", r.err().map(|f| f.code)));
        sc.w.set_slot(short + 216_000);
    }
    let paid = finish(sc, &b, &ts, &tj);
    sc.expect("the tickets get all the cash that came", paid == cash, format!("{paid} vs {cash}"));
}
#[test]
fn addon_earn_e6d_small_dip_is_final_after_the_short_window() {
    run("addon-earn-e6d-small-dip", file!(), Expect::Pass, NEEDS, |sc| dip(sc, 15_000_000, false));
}
#[test]
fn addon_earn_e6e_big_dip_waits_a_day_then_pays() {
    run("addon-earn-e6e-big-dip", file!(), Expect::Pass, NEEDS, |sc| dip(sc, 60_000_000, true));
}
