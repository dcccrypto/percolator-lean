//! Repro for InsuranceModule Op 1 (`Deposit`) floor-division check `total / DEAD_INS_SHARES <= nav`
//! (`Percolator/Insurance/Impl/Deposit.lean:91`): when `1000 * nav < total <= 1000 * nav + 999`, a single valid deposit
//! succeeds and immediately pushes `newTotal / 1000 > newNav` with zero losses, blocking all later deposits
//! (`Custom(508)` `IErr.poolWipedOut`).
use super::*;
use crate::new_market::{ix_new_market, Terms};
use crate::world::*;

const POOL_SHARES: usize = 16;
const RECEIPT_SIZE: usize = 128;
const R_SHARES: usize = 8;

fn r_meta(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, false) }
fn w_meta(k: Address) -> AccountMeta { AccountMeta::new(k, false) }

fn ins_ix(prog: Address, op: u8, args: &[u64], accounts: Vec<AccountMeta>) -> Instruction {
    let data = [vec![op], args.iter().flat_map(|n| n.to_le_bytes()).collect()].concat();
    Instruction { program_id: prog, accounts, data }
}

fn setup_buffer_pool(wait: u64) -> (World, Address, Address, Address) {
    let mut w = World::new();
    let ins = Address::new_unique();
    w.svm.add_program(ins, &elf("insurance_module.so")).unwrap();
    let mkt_kp = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
    let mkt = mkt_kp.pubkey();
    let seeds: [&[u8]; 4] = [b"bufp", mkt.as_ref(), &0u64.to_le_bytes(), &wait.to_le_bytes()];
    let pool = Address::find_program_address(&seeds, &ins).0;
    let terms = Terms { buffer_auth: pool, ..w.terms() };
    w.send(ix_new_market(w.core, w.dex, mkt, w.mint, w.admin.pubkey(), &terms), &[&mkt_kp]).unwrap();
    w.markets.push(mkt);
    w.wait(1);
    w.price(mkt, PRICE);
    let init = ins_ix(ins, 7, &[0, wait], vec![
        w_meta(pool), AccountMeta::new(w.payer.pubkey(), true),
        r_meta(mkt), r_meta(w.dex), r_meta(w.mint), r_meta(w.core), r_meta(SYSTEM_PROGRAM_ID),
    ]);
    w.send(init, &[]).unwrap();
    (w, ins, mkt, pool)
}

fn dep_buf_ix(
    w: &World, ins: Address, pool: Address, mkt: Address, receipt: Address,
    who: Address, from: Address, amount: u64, new_receipt: bool,
) -> Instruction {
    ins_ix(ins, 1, &[amount, 0], vec![
        w_meta(pool),
        if new_receipt { AccountMeta::new(receipt, true) } else { w_meta(receipt) },
        AccountMeta::new_readonly(who, true),
        w_meta(w.dex), w_meta(mkt), w_meta(from), r_meta(w.mint), w_meta(w.vault),
        r_meta(TOKEN_PROGRAM_ID), r_meta(w.core),
    ])
}

fn wd_buf_ix(
    w: &World, ins: Address, pool: Address, mkt: Address, receipt: Address,
    who: Address, dest: Address, shares: u64, least: u64,
) -> Instruction {
    ins_ix(ins, 8, &[shares, least], vec![
        w_meta(pool), w_meta(receipt), AccountMeta::new_readonly(who, true),
        r_meta(w.dex), w_meta(mkt), w_meta(dest), r_meta(w.mint), w_meta(w.vault),
        r_meta(TOKEN_PROGRAM_ID), r_meta(w.core),
    ])
}

fn forfeit_ix(ins: Address, pool: Address, receipt: Address, who: Address, mkt: Address) -> Instruction {
    ins_ix(ins, 6, &[], vec![w_meta(pool), w_meta(receipt), AccountMeta::new_readonly(who, true), r_meta(mkt)])
}

/// Real Core trade + price drop + Op 12 close-broke draining exactly `shortfall` atoms from `buffer`.
fn drain_buffer_via_core(w: &mut World, mkt: Address, shortfall: u64) {
    let mark = w.of_market(mkt, "markPrice");
    let col = 10 * U;
    let drop = col + shortfall;
    assert!(drop < mark, "drop {drop} >= mark {mark}");
    let loser = w.owner(col);
    let winner = w.owner(500 * U);
    w.trade(mkt, &loser, &winner, U).unwrap();
    w.prices_without_keeper(&[(mkt, mark - drop)]);
    w.send(w.whole_portfolio_ix(vec![12], loser.pfl), &[]).unwrap();
    w.refresh(winner.pfl);
    w.send(w.clear_ix(mkt, winner.pfl), &[]).unwrap();
    w.check();
}

#[test]
fn insurance_deposit_floor_div_self_brick_and_control() {
    // --- ATTACK / BUG CASE: (totalShares = 1,999, buffer = 1) passes `1999 / 1000 <= 1` ---
    let (mut w, ins, mkt, pool) = setup_buffer_pool(0);
    let alice = Keypair::new();
    w.svm.airdrop(&alice.pubkey(), 1_000_000_000).unwrap();
    let alice_tok = create_tok_acc(&mut w.svm, &w.mint, &alice.pubkey(), 2_000 * U);

    // 1. Seed 1,999 atoms ($0.001999): 1,000 dead shares + 999 user shares.
    let r1 = create_prog_acc_kp(&mut w.svm, &ins, RECEIPT_SIZE);
    let ix1 = dep_buf_ix(&w, ins, pool, mkt, r1.pubkey(), alice.pubkey(), alice_tok, 1_999, true);
    w.send(ix1, &[&r1, &alice]).unwrap();
    assert_eq!(read_u64(&w.svm, &pool, POOL_SHARES), 1_999);
    assert_eq!(w.of_market(mkt, "buffer"), 1_999);
    assert_eq!(read_u64(&w.svm, &r1.pubkey(), R_SHARES), 999);

    // 2. Real Core Op 12 bad-debt loss drains 1,998 atoms -> buffer = 1, totalShares = 1,999, market ACTIVE.
    drain_buffer_via_core(&mut w, mkt, 1_998);
    assert_eq!(w.of_market(mkt, "status"), ACTIVE);
    assert_eq!(w.of_market(mkt, "buffer"), 1);
    assert_eq!(read_u64(&w.svm, &pool, POOL_SHARES), 1_999);

    // 3. Alice deposits $1,000: passes `1999 / 1000 <= 1` even though 1 share = 1/1999 < 1/1000.
    let r2 = create_prog_acc_kp(&mut w.svm, &ins, RECEIPT_SIZE);
    let ix2 = dep_buf_ix(&w, ins, pool, mkt, r2.pubkey(), alice.pubkey(), alice_tok, 1_000 * U, true);
    w.send(ix2, &[&r2, &alice]).unwrap();
    let total_after = read_u64(&w.svm, &pool, POOL_SHARES);
    let buf_after = w.of_market(mkt, "buffer");
    assert_eq!(total_after, 1_999_000_001_999);
    assert_eq!(buf_after, 1_000_000_001);
    println!("[ATTACK] after Alice $1,000 deposit: totalShares={total_after}, buffer={buf_after}, total/1000={}",
        total_after / 1000);

    // 4. With ZERO losses in between, Bob's $100 deposit is refused with Custom(508) (IErr.poolWipedOut).
    let bob = Keypair::new();
    w.svm.airdrop(&bob.pubkey(), 1_000_000_000).unwrap();
    let bob_tok = create_tok_acc(&mut w.svm, &w.mint, &bob.pubkey(), 500 * U);
    let bob_r = create_prog_acc_kp(&mut w.svm, &ins, RECEIPT_SIZE);
    let bob_dep = dep_buf_ix(&w, ins, pool, mkt, bob_r.pubkey(), bob.pubkey(), bob_tok, 100 * U, true);
    let err = w.send(bob_dep.clone(), &[&bob_r, &bob]).expect_err("Bob must fail Custom(508) with zero losses");
    assert!(err.contains("Custom(508)"), "expected poolWipedOut Custom(508), got {err}");
    println!("[ATTACK] Bob $100 deposit refused with zero losses: {err}");

    // 5. Measure exact Core::DepositBuffer shortfall while Alice stays in: $998.999999 fails, $999.000000 unblocks.
    w.donate(DEPOSIT_BUFFER, mkt, 999 * U - 1);
    let err2 = w.send(bob_dep.clone(), &[&bob_r, &bob]).expect_err("1 atom short of $999 still fails");
    assert!(err2.contains("Custom(508)"), "{err2}");
    w.donate(DEPOSIT_BUFFER, mkt, 1);
    w.send(bob_dep, &[&bob_r, &bob]).unwrap();
    println!("[ATTACK] Bob unblocked only after $999.000000 direct DepositBuffer top-up");
    w.check();

    // --- RECOVERY CHECK (proving block is NOT permanent if Alice exits) ---
    let (mut rw, rins, rmkt, rpool) = setup_buffer_pool(0);
    let r_alice = Keypair::new();
    rw.svm.airdrop(&r_alice.pubkey(), 1_000_000_000).unwrap();
    let r_tok = create_tok_acc(&mut rw.svm, &rw.mint, &r_alice.pubkey(), 2_000 * U);
    let rr1 = create_prog_acc_kp(&mut rw.svm, &rins, RECEIPT_SIZE);
    rw.send(dep_buf_ix(&rw, rins, rpool, rmkt, rr1.pubkey(), r_alice.pubkey(), r_tok, 1_999, true), &[&rr1, &r_alice]).unwrap();
    drain_buffer_via_core(&mut rw, rmkt, 1_998);
    let rr2 = create_prog_acc_kp(&mut rw.svm, &rins, RECEIPT_SIZE);
    rw.send(dep_buf_ix(&rw, rins, rpool, rmkt, rr2.pubkey(), r_alice.pubkey(), r_tok, 1_000 * U, true), &[&rr2, &r_alice]).unwrap();
    // Alice withdraws all r2 shares -> gets $1,000.000000 back; pool returns to (1,999, 1) (not permanently dead).
    let r2_sh = read_u64(&rw.svm, &rr2.pubkey(), R_SHARES);
    let tok_before = token_amount(&rw.svm, &r_tok);
    rw.send(wd_buf_ix(&rw, rins, rpool, rmkt, rr2.pubkey(), r_alice.pubkey(), r_tok, r2_sh, 1), &[&r_alice]).unwrap();
    assert_eq!(token_amount(&rw.svm, &r_tok) - tok_before, 1_000 * U);
    assert_eq!((read_u64(&rw.svm, &rpool, POOL_SHARES), rw.of_market(rmkt, "buffer")), (1_999, 1));
    println!("[RECOVERY] Alice full exit returns $1,000.000000 and restores (1,999, 1)");
    rw.check();

    // --- CONTROL CASE: exact same flow, except r1 forfeits 999 worthless shares first -> (1,000, 1) ---
    let (mut cw, cins, cmkt, cpool) = setup_buffer_pool(0);
    let c_alice = Keypair::new();
    cw.svm.airdrop(&c_alice.pubkey(), 1_000_000_000).unwrap();
    let c_tok = create_tok_acc(&mut cw.svm, &cw.mint, &c_alice.pubkey(), 2_000 * U);
    let cr1 = create_prog_acc_kp(&mut cw.svm, &cins, RECEIPT_SIZE);
    cw.send(dep_buf_ix(&cw, cins, cpool, cmkt, cr1.pubkey(), c_alice.pubkey(), c_tok, 1_999, true), &[&cr1, &c_alice]).unwrap();
    drain_buffer_via_core(&mut cw, cmkt, 1_998);
    cw.send(forfeit_ix(cins, cpool, cr1.pubkey(), c_alice.pubkey(), cmkt), &[&c_alice]).unwrap();
    assert_eq!(read_u64(&cw.svm, &cpool, POOL_SHARES), 1_000);
    assert_eq!(cw.of_market(cmkt, "buffer"), 1);

    let cr2 = create_prog_acc_kp(&mut cw.svm, &cins, RECEIPT_SIZE);
    cw.send(dep_buf_ix(&cw, cins, cpool, cmkt, cr2.pubkey(), c_alice.pubkey(), c_tok, 1_000 * U, true), &[&cr2, &c_alice]).unwrap();
    let cbob = Keypair::new();
    cw.svm.airdrop(&cbob.pubkey(), 1_000_000_000).unwrap();
    let cbob_tok = create_tok_acc(&mut cw.svm, &cw.mint, &cbob.pubkey(), 500 * U);
    let cbob_r = create_prog_acc_kp(&mut cw.svm, &cins, RECEIPT_SIZE);
    let cbob_dep = dep_buf_ix(&cw, cins, cpool, cmkt, cbob_r.pubkey(), cbob.pubkey(), cbob_tok, 100 * U, true);
    cw.send(cbob_dep, &[&cbob_r, &cbob]).unwrap();
    assert_eq!(read_u64(&cw.svm, &cpool, POOL_SHARES), 1_100_000_001_000);
    assert_eq!(cw.of_market(cmkt, "buffer"), 1_100_000_001);
    println!("[CONTROL] With (1,000, 1) (no floor-div slack), Bob $100 deposit succeeds with $0 top-up");
    cw.check();
}
