//! Addon earn e12: the limits of the settle rule of Earn v10 on an old tranche, from council track-programs-r5 (Risk and Clerk).
#![allow(dead_code, unused_imports)]
use scenario_harness::addons::earn::*;
use scenario_harness::core::*;
use scenario_harness::scenario::Scenario;
use scenario_harness::world::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
fn wr(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: false, is_writable: true } }
fn ro(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: false, is_writable: false } }
fn settle(e: &EarnStack, w: &World, dest: Address) -> Instruction { Instruction { program_id: e.pv, accounts: pv_withdraw_tail(e.vault, e.receipt, e.pda, dest, w.dex, e.vault_pfl, e.vault_auth, w.mint, w.vault, w.core), data: vec![9] } }
fn claim_ix(e: &EarnStack, w: &World, t: &TicketH) -> Instruction { Instruction { program_id: e.tp, data: vec![9], accounts: vec![wr(e.cfg), wr(t.addr()), wr(w.key(t.holder.u)), wr(w.users[t.holder.u.0].tok), wr(e.cash_tok), ro(e.pda), ro(TOKEN_PROGRAM_ID), ro(w.mint)] } }
fn sweep_ix(e: &EarnStack, w: &World, src: Address) -> Instruction { Instruction { program_id: e.tp, data: vec![10], accounts: vec![wr(e.cfg), ro(e.receipt), wr(src), wr(e.cash_tok), ro(e.pda), ro(TOKEN_PROGRAM_ID), ro(w.mint)] } }
fn stray(e: &EarnStack, w: &mut World) -> Address { let k = Keypair::new().pubkey(); let d = spl_token_data(&w.mint, &e.pda, 0); w.svm.set_account(k, Account { lamports: 10_000_000, data: d, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap(); k }
fn code<T>(r: &Result<T, Fail>) -> Option<u32> { r.as_ref().err().and_then(|f| f.code) }
fn claim(sc: &mut Scenario, b: &Bed, t: &TicketH) -> Option<u32> { sc.w.warp(1); let ix = claim_ix(&b.e, &sc.w, t); let r = sc.w.send_as(&[ix], &[]); if r.is_ok() { None } else { Some(code(&r).unwrap_or(u32::MAX)) } }
fn sweep(sc: &mut Scenario, b: &Bed, k: Address) -> Option<u32> { sc.w.warp(1); let ix = sweep_ix(&b.e, &sc.w, k); let r = sc.w.send_as(&[ix], &[]); if r.is_ok() { None } else { Some(code(&r).unwrap_or(u32::MAX)) } }
fn owner_claim(sc: &mut Scenario, b: &Bed, t: &TicketH, min: u64) -> Option<u32> { let mut ix = claim_ix(&b.e, &sc.w, t); ix.data.extend_from_slice(&min.to_le_bytes()); ix.accounts[2].is_signer = true; let r = sc.w.send_users(&[ix], &[t.holder.u]); if r.is_ok() { None } else { Some(code(&r).unwrap_or(u32::MAX)) } }
fn give(sc: &mut Scenario, u: UserId, to: Address, amt: u64) { let from = sc.w.users[u.0].tok; let mut d = vec![3u8]; d.extend_from_slice(&amt.to_le_bytes()); let ix = Instruction { program_id: TOKEN_PROGRAM_ID, accounts: vec![wr(from), wr(to), AccountMeta { pubkey: sc.w.key(u), is_signer: true, is_writable: false }], data: d }; sc.w.send_users(&[ix], &[u]).unwrap_or_else(|f| panic!("donate: {f}")); }
fn settle_seen(sc: &mut Scenario, b: &Bed, dest: Address) -> u64 { let ixs = [settle(&b.e, &sc.w, dest), b.e.sync_ix(&sc.w, false)]; sc.w.send_as(&ixs, &[]).unwrap_or_else(|f| panic!("settle {f}")); sc.w.slot() }
/// sam's whole senior and half of jane's junior ticket, launched and matured on an old tranche; mal can own junior shares outside of it.
fn bed(sc: &mut Scenario, mal_in: u64) -> (Bed, Holder, Vec<TicketH>, u64) {
    let mut b = standard_bed(&mut sc.w); let mal = b.e.holder(&mut sc.w, "mal", 2_000);
    if mal_in > 0 { b.e.deposit(&mut sc.w, &mal, CLASS_JUNIOR, mal_in, 0).unwrap(); }
    b.e.set_delay(&mut sc.w, 6); sc.w.warp(1);
    let (s, j) = (sc.w.tok_balance(&b.sam.s_tok), sc.w.tok_balance(&b.jane.j_tok));
    let t = vec![b.e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, s).unwrap(), b.e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, j / 2).unwrap()];
    sc.w.warp(1); b.e.to_launch_window(&mut sc.w, 1); b.e.launch(&mut sc.w).unwrap_or_else(|f| panic!("launch: {f}"));
    let owed = b.e.snap(&sc.w).rec_exit_cap; b.e.to_unlock(&mut sc.w); (b, mal, t, owed)
}

/// Half of what is owed minus one atom does not open the claims before a week is over; then they do (nobody is stuck).
#[test] fn addon_earn_e12a_one_atom_under_half_waits_a_week() {
    let mut s0 = Scenario::fresh("addon-earn-e12a-under-half"); let sc = &mut s0; let (b, mal, t, owed) = bed(sc, 0);
    let k = stray(&b.e, &mut sc.w); let seen = settle_seen(sc, &b, k); give(sc, mal.u, b.e.cash_tok, owed / 2 - 1);
    for at in [216_001, 1_000_000, 1_511_990] { sc.w.set_slot(seen + at); for x in &t { assert_eq!(claim(sc, &b, x), Some(1112), "+{at}"); } }
    sc.w.set_slot(seen + 1_512_001); for x in &t { assert_eq!(claim(sc, &b, x), None); }
}
/// The wait counts from the first Sync or Sweep that sees the settle. Claims alone never start it; one Sync by anybody does.
#[test] fn addon_earn_e12b_the_wait_starts_with_the_first_sync() {
    let mut s0 = Scenario::fresh("addon-earn-e12b-clock"); let sc = &mut s0; let (b, _, t, _) = bed(sc, 0);
    let k = stray(&b.e, &mut sc.w); let ix = settle(&b.e, &sc.w, k); sc.w.send_as(&[ix], &[]).unwrap_or_else(|f| panic!("settle {f}")); let at0 = sc.w.slot();
    for d in [1u64, 216_002, 1_512_002, 3_000_000] { sc.w.set_slot(at0 + d); assert_eq!(claim(sc, &b, &t[0]), Some(1113), "+{d}"); }
    let ix = b.e.sync_ix(&sc.w, false); sc.w.send_as(&[ix], &[]).unwrap_or_else(|f| panic!("sync {f}")); let s = sc.w.slot();
    assert_eq!(claim(sc, &b, &t[0]), Some(1112)); sc.w.set_slot(s + 1_512_001); assert_eq!(claim(sc, &b, &t[0]), None);
}
/// More than half of the money does not close the tickets early either (v9 let it after a day): a week, or nearly all of it.
#[test] fn addon_earn_e12c_half_is_not_enough() {
    for don in [2u64, 1] { let mut s0 = Scenario::fresh("addon-earn-e12c-half"); let sc = &mut s0; let (b, mal, t, owed) = bed(sc, 0); let k = stray(&b.e, &mut sc.w); let seen = settle_seen(sc, &b, k);
        give(sc, mal.u, b.e.cash_tok, if don == 2 { owed / 2 + 1 } else { owed / 10_000 * 9_980 });
        for at in [216_005, 1_000_000, 1_511_990] { sc.w.set_slot(seen + at); for x in &t { assert_eq!(claim(sc, &b, x), Some(1112), "+{at}"); } }
        let v0 = sc.w.wallet_usdc(b.sam.u) + sc.w.wallet_usdc(b.jane.u); assert_eq!(sweep(sc, &b, k), None); for x in &t { assert_eq!(claim(sc, &b, x), None); }
        assert!(sc.w.wallet_usdc(b.sam.u) + sc.w.wallet_usdc(b.jane.u) - v0 + 2 >= owed); }
}
