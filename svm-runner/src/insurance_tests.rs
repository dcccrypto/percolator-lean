//! The insurance program with the real Core on the real virtual machine: both kinds of pool, with a waiting time and
//! without, what is refused, money that is lent out at the moment, and a pool that has lost everything.
use super::*;
use crate::core_runtime_tests::sol_ix;
use crate::new_market::{ix_new_market, Terms};
use crate::world::{elf, field, number, size, World, ACTIVE, DEPOSIT_BUFFER, PRICE, U};

// Bytes of a pool and of a receipt, and where their numbers are (`Percolator/Insurance/Impl/Records.lean`).
const POOL_SIZE: usize = 168;
const POOL_SHARES: usize = 16;
const RECEIPT_SIZE: usize = 128;
const SHARES: usize = 8;
const PENDING: usize = 88;
const UNLOCK: usize = 96;
const EXIT_CAP: usize = 112;

const WAIT: u64 = 1_000;
const POOL_WIPED_OUT: &str = "Custom(508)";
const MIN_PAYOUT_NOT_MET: &str = "Custom(515)";

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Insurance,
    Buffer,
}

impl Kind {
    fn cash(self) -> &'static str {
        if self == Kind::Insurance { "insurance" } else { "buffer" }
    }
    /// The operation for an insurance pool, or the one for a buffer pool.
    fn op(self, insurance: u8, buffer: u8) -> u8 {
        if self == Kind::Insurance { insurance } else { buffer }
    }
}

struct Pool {
    w: World,
    ins: Address,
    kind: Kind,
    mkt: Address,
    pool: Address,
    holder: Keypair,
    tok: Address,
    receipt: Address,
}

fn read(key: Address) -> AccountMeta {
    AccountMeta::new_readonly(key, false)
}

fn write(key: Address) -> AccountMeta {
    AccountMeta::new(key, false)
}

impl Pool {
    /// A market whose money of this kind belongs to a pool with this waiting time. The holder and somebody else pay in
    /// 100 each. The market may lend all of its insurance.
    fn new(kind: Kind, wait: u64) -> Pool {
        let mut p = Pool::without_pool(kind, wait);
        p.w.send(p.init(wait), &[]).unwrap();
        let other = Keypair::new();
        let theirs = create_tok_acc(&mut p.w.svm, &p.w.mint, &other.pubkey(), 100 * U);
        p.pay_in(&other, theirs);
        p.receipt = p.pay_in(&p.holder.insecure_clone(), p.tok);
        p
    }

    /// The market is there and names the address of the pool. The pool is not there yet.
    fn without_pool(kind: Kind, wait: u64) -> Pool {
        let mut w = World::new();
        let ins = Address::new_unique();
        w.svm.add_program(ins, &elf("insurance_module.so")).unwrap();
        let key = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
        let (mkt, tag) = (key.pubkey(), if kind == Kind::Insurance { b"insp" } else { b"bufp" });
        let seeds: [&[u8]; 4] = [tag, mkt.as_ref(), &0u64.to_le_bytes(), &wait.to_le_bytes()];
        let pool = Address::find_program_address(&seeds, &ins).0;
        let mut terms = Terms { max_front_bps: 10_000, ..w.terms() };
        if kind == Kind::Insurance { terms.insurance_auth = pool } else { terms.buffer_auth = pool }
        w.send(ix_new_market(w.core, w.dex, mkt, w.mint, w.admin.pubkey(), &terms), &[&key]).unwrap();
        w.markets.push(mkt);
        w.wait(1);
        w.price(mkt, PRICE);
        let holder = Keypair::new();
        w.svm.airdrop(&holder.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut w.svm, &w.mint, &holder.pubkey(), 100 * U);
        Pool { w, ins, kind, mkt, pool, holder, tok, receipt: Address::default() }
    }

    fn ix(&self, op: u8, numbers: &[u64], accounts: Vec<AccountMeta>) -> Instruction {
        let data = [vec![op], numbers.iter().flat_map(|n| n.to_le_bytes()).collect()].concat();
        Instruction { program_id: self.ins, accounts, data }
    }

    /// Op 0, for a buffer Op 7: the pool, with no waiting time after a deposit.
    fn init(&self, wait: u64) -> Instruction {
        let w = &self.w;
        self.ix(self.kind.op(0, 7), &[0, wait], vec![write(self.pool), AccountMeta::new(w.payer.pubkey(), true),
            read(self.mkt), read(w.dex), read(w.mint), read(w.core), read(SYSTEM_PROGRAM_ID)])
    }

    /// Op 1. A new receipt signs too.
    fn deposit(&self, receipt: Address, who: Address, from: Address, amount: u64) -> Instruction {
        let w = &self.w;
        self.ix(1, &[amount, 0], vec![write(self.pool), AccountMeta::new(receipt, true),
            AccountMeta::new_readonly(who, true), write(w.dex), write(self.mkt), write(from), read(w.mint),
            write(w.vault), read(TOKEN_PROGRAM_ID), read(w.core)])
    }

    fn pay_in(&mut self, who: &Keypair, from: Address) -> Address {
        let receipt = create_prog_acc_kp(&mut self.w.svm, &self.ins, RECEIPT_SIZE);
        self.w.send(self.deposit(receipt.pubkey(), who.pubkey(), from, 100 * U), &[&receipt, who]).unwrap();
        receipt.pubkey()
    }

    fn word(&self, account: Address, at: usize) -> u64 {
        u64::from_le_bytes(self.w.data(account)[at..at + 8].try_into().unwrap())
    }
    fn shares(&self) -> u64 {
        self.word(self.receipt, SHARES)
    }
    fn cash(&self) -> u64 {
        self.w.of_market(self.mkt, self.kind.cash())
    }
    /// What these shares are worth in cash now.
    fn part(&self, shares: u64) -> u64 {
        (shares as u128 * self.cash() as u128 / self.word(self.pool, POOL_SHARES) as u128) as u64
    }

    /// Op 2, for a buffer Op 8: at least `least` for these shares.
    fn withdraw(&self, shares: u64, least: u64) -> Instruction {
        let w = &self.w;
        self.ix(self.kind.op(2, 8), &[shares, least], vec![write(self.pool), write(self.receipt), self.signs(),
            read(w.dex), write(self.mkt), write(self.tok), read(w.mint), write(w.vault), read(TOKEN_PROGRAM_ID),
            read(w.core)])
    }

    fn signs(&self) -> AccountMeta {
        AccountMeta::new_readonly(self.holder.pubkey(), true)
    }

    /// Op 3: the empty receipt goes, and its SOL goes to the holder.
    fn close(&self) -> Instruction {
        self.ix(3, &[], vec![write(self.receipt), AccountMeta::new(self.holder.pubkey(), true)])
    }

    /// Op 4.
    fn request(&self, shares: u64) -> Instruction {
        self.ix(4, &[shares], vec![read(self.pool), write(self.receipt), self.signs(), read(self.mkt)])
    }

    /// Op 5.
    fn cancel(&self) -> Instruction {
        self.ix(5, &[], vec![write(self.receipt), self.signs()])
    }

    /// Op 6 gives up shares that are worth nothing.
    fn forfeit(&self) -> Instruction {
        self.ix(6, &[], vec![write(self.pool), write(self.receipt), self.signs(), read(self.mkt)])
    }

    /// The holder signs, and it works.
    fn done(&mut self, ix: Instruction) {
        self.w.send(ix, &[&self.holder.insecure_clone()]).unwrap();
    }

    /// These instructions work, and exactly `paid` arrives, from the cash of the market. Returns the compute units.
    fn paid(&mut self, before: &[Instruction], shares: u64, paid: u64) -> u64 {
        let (held, total) = (self.shares(), self.word(self.pool, POOL_SHARES));
        let (had, vault) = (token_amount(&self.w.svm, &self.tok), token_amount(&self.w.svm, &self.w.vault));
        let ixs = [before, &[self.withdraw(shares, paid)]].concat();
        let (units, _) = self.w.send_all(&ixs, &[&self.holder.insecure_clone()]).unwrap();
        assert_eq!(token_amount(&self.w.svm, &self.tok), had + paid);
        assert_eq!(token_amount(&self.w.svm, &self.w.vault), vault - paid);
        assert_eq!((self.shares(), self.word(self.pool, POOL_SHARES)), (held - shares, total - shares));
        self.w.check();
        units
    }

    /// Refused with this error, and no account is different.
    fn refused(&mut self, ix: Instruction, signer: &Keypair, code: &str, why: &str) {
        let state = |p: &Pool| ix.accounts.iter().map(|a| p.w.svm.get_account(&a.pubkey)).collect::<Vec<_>>();
        let before = state(self);
        let error = self.w.send(ix.clone(), &[signer]).expect_err(why);
        assert!(error.contains(code), "{why}: {error}");
        assert_eq!(state(self), before, "{why}");
    }
    /// The pool is initialized, with no deposits yet.
    fn empty(kind: Kind, wait: u64) -> Pool {
        let mut p = Pool::without_pool(kind, wait);
        p.w.send(p.init(wait), &[]).unwrap();
        p
    }

    /// Op 1, for a new or an existing receipt, with a chosen `min_shares`.
    fn deposit_with(
        &self, receipt: Address, new_receipt: bool, who: Address, from: Address, amount: u64, min_shares: u64,
    ) -> Instruction {
        let w = &self.w;
        self.ix(1, &[amount, min_shares], vec![
            write(self.pool),
            if new_receipt { AccountMeta::new(receipt, true) } else { write(receipt) },
            AccountMeta::new_readonly(who, true),
            write(w.dex), write(self.mkt), write(from), read(w.mint), write(w.vault),
            read(TOKEN_PROGRAM_ID), read(w.core),
        ])
    }

    /// Real Core trade + price drop + Op 12 close-broke draining `shortfall` units from the market's buffer.
    fn drain_buffer(&mut self, shortfall: u64) {
        let mark = self.w.of_market(self.mkt, "markPrice");
        let col = 10 * U;
        let drop = col + shortfall;
        assert!(drop < mark, "drop {drop} >= mark {mark}");
        let loser = self.w.owner(col);
        let winner = self.w.owner(500 * U);
        self.w.trade(self.mkt, &loser, &winner, U).unwrap();
        self.w.prices_without_keeper(&[(self.mkt, mark - drop)]);
        self.w.send(self.w.whole_portfolio_ix(vec![12], loser.pfl), &[]).unwrap();
        self.w.refresh(winner.pfl);
        self.w.send(self.w.clear_ix(self.mkt, winner.pfl), &[]).unwrap();
        self.w.check();
    }

    fn patch_u64(&mut self, account: Address, at: usize, val: u64) {
        let mut acc = self.w.svm.get_account(&account).unwrap();
        acc.data[at..at + 8].copy_from_slice(&val.to_le_bytes());
        self.w.svm.set_account(account, acc).unwrap();
    }
}

/// Refused with `POOL_WIPED_OUT` (508), and the pool and market stay as they were.
fn assert_wiped_out(p: &mut Pool, ix: Instruction, signers: &[&Keypair], why: &str) {
    let before = (p.word(p.pool, POOL_SHARES), p.cash());
    let err = p.w.send(ix, signers).expect_err(why);
    assert!(err.contains(POOL_WIPED_OUT), "{why}: expected {POOL_WIPED_OUT}, got {err}");
    assert_eq!((p.word(p.pool, POOL_SHARES), p.cash()), before, "{why}");
}

/// Helper: deposit `amount` from a fresh depositor into a new receipt and assert `totalShares <= 1000 * cash`.
fn deposit_fresh(p: &mut Pool, amount: u64) -> (Keypair, Address, Address) {
    let who = Keypair::new();
    p.w.svm.airdrop(&who.pubkey(), 1_000_000_000).unwrap();
    let tok = create_tok_acc(&mut p.w.svm, &p.w.mint, &who.pubkey(), amount);
    let r = create_prog_acc_kp(&mut p.w.svm, &p.ins, RECEIPT_SIZE);
    let ix = p.deposit_with(r.pubkey(), true, who.pubkey(), tok, amount, 0);
    p.w.send(ix, &[&r, &who]).unwrap();
    let total = p.word(p.pool, POOL_SHARES) as u128;
    let cash = p.cash() as u128;
    assert!(total <= 1_000 * cash, "floor broken after deposit: total={total}, cash={cash}");
    (who, tok, r.pubkey())
}

/// percolator-lean#486: a buffer pool with 1,999 shares and 1 unit left has share value 1/1999 < 1/1000.
/// Before the fix (`total / 1000 <= nav`), Alice's $1,000 deposit succeeded and blocked Bob's $100 deposit
/// with Custom(508) without any loss. Now Alice is refused at (1,999, 1); forfeiting the 999 shares or
/// donating 1 unit via DepositBuffer opens the pool, and both Alice and Bob succeed.
#[test]
fn deposit_floor_refuses_below_thousandth() {
    // 1. Seed (1,999, 1,999), drain 1,998 via real Core Op 12 -> (1,999, 1), market ACTIVE.
    let mut p = Pool::empty(Kind::Buffer, 0);
    let (alice, alice_tok, r1) = deposit_fresh(&mut p, 1_999);
    p.receipt = r1;
    p.holder = alice.insecure_clone();
    assert_eq!((p.word(p.pool, POOL_SHARES), p.cash(), p.shares()), (1_999, 1_999, 999));
    p.drain_buffer(1_998);
    assert_eq!((p.w.of_market(p.mkt, "status"), p.cash(), p.word(p.pool, POOL_SHARES)), (ACTIVE, 1, 1_999));

    // Alice's $1,000 deposit MUST be refused with Custom(508) (was accepted on main, bricking Bob).
    let alice_more = create_tok_acc(&mut p.w.svm, &p.w.mint, &alice.pubkey(), 2_000 * U);
    let r2 = create_prog_acc_kp(&mut p.w.svm, &p.ins, RECEIPT_SIZE);
    let alice_dep = p.deposit_with(r2.pubkey(), true, alice.pubkey(), alice_more, 1_000 * U, 0);
    assert_wiped_out(&mut p, alice_dep.clone(), &[&r2, &alice], "1,999 shares / 1 unit is below 1/1000");

    // 2. Forfeiting the 999 worthless shares leaves (1,000, 1): now Alice ($1,000) and Bob ($100) both succeed.
    p.done(p.forfeit());
    assert_eq!((p.word(p.pool, POOL_SHARES), p.cash()), (1_000, 1));
    p.w.send(alice_dep, &[&r2, &alice]).unwrap();
    assert!((p.word(p.pool, POOL_SHARES) as u128) <= 1_000 * (p.cash() as u128));
    deposit_fresh(&mut p, 100 * U);
    p.w.check();
    let _ = alice_tok;

    // 3. Alternatively, donating 1 unit via Core DepositBuffer brings (1,999, 1) to (1,999, 2), opening the pool
    //    for both Alice ($1,000) and Bob ($100).
    let mut p2 = Pool::empty(Kind::Buffer, 0);
    let _ = deposit_fresh(&mut p2, 1_999);
    p2.drain_buffer(1_998);
    assert_eq!((p2.word(p2.pool, POOL_SHARES), p2.cash()), (1_999, 1));
    p2.w.donate(DEPOSIT_BUFFER, p2.mkt, 1);
    assert_eq!((p2.word(p2.pool, POOL_SHARES), p2.cash()), (1_999, 2));
    deposit_fresh(&mut p2, 1_000 * U);
    deposit_fresh(&mut p2, 100 * U);
    p2.w.check();
}

/// Way 1 round the fix: exact +1 share over the floor at nav = 1, 2, 10 and 1000*nav + 999 at nav = 2.
#[test]
fn deposit_floor_way1_off_by_one_and_larger_nav() {
    for (seed, drain, expected_shares, expected_cash) in [
        (1_001, 1_000, 1_001, 1),
        (2_001, 1_999, 2_001, 2),
        (2_999, 2_997, 2_999, 2),
        (10_001, 9_991, 10_001, 10),
    ] {
        let mut p = Pool::empty(Kind::Buffer, 0);
        let _ = deposit_fresh(&mut p, seed);
        p.drain_buffer(drain);
        assert_eq!((p.word(p.pool, POOL_SHARES), p.cash()), (expected_shares, expected_cash));
        let who = Keypair::new();
        p.w.svm.airdrop(&who.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut p.w.svm, &p.w.mint, &who.pubkey(), 1_000 * U);
        let r = create_prog_acc_kp(&mut p.w.svm, &p.ins, RECEIPT_SIZE);
        let ix = p.deposit_with(r.pubkey(), true, who.pubkey(), tok, 1_000 * U, 0);
        assert_wiped_out(&mut p, ix, &[&r, &who], &format!("({expected_shares}, {expected_cash}) > 1000*cash"));
    }

    // Exact floor (1,000, 1) and (2,000, 2) succeed and stay open for Bob.
    for (seed, drain) in [(1_001, 1_000), (2_000, 1_998)] {
        let mut p = Pool::empty(Kind::Buffer, 0);
        let (who, _, r) = deposit_fresh(&mut p, seed);
        p.drain_buffer(drain);
        if seed == 1_001 {
            p.holder = who;
            p.receipt = r;
            p.done(p.forfeit());
        }
        deposit_fresh(&mut p, 1_000 * U);
        deposit_fresh(&mut p, 100 * U);
        p.w.check();
    }
}

/// Way 2 round the fix: depositing into an existing receipt, or varying amount / minShares / huge amount at (1,001, 1) and (1,999, 1).
#[test]
fn deposit_floor_way2_existing_receipt_and_amounts() {
    for seed in [1_001, 1_999] {
        let mut p = Pool::empty(Kind::Buffer, 0);
        let (alice, _, r1) = deposit_fresh(&mut p, seed);
        p.drain_buffer(seed - 1);
        let tok = create_tok_acc(&mut p.w.svm, &p.w.mint, &alice.pubkey(), 2_000 * U);
        for (amount, min_shares) in [
            (1, 0),
            (1, 1),
            (1_000 * U, 0),
            (1_000 * U, 1),
            (u64::MAX / 2, 0),
        ] {
            let ix = p.deposit_with(r1, false, alice.pubkey(), tok, amount, min_shares);
            assert_wiped_out(&mut p, ix, &[&alice], &format!("existing receipt seed={seed} amt={amount}"));
        }
    }
}

/// Way 3 round the fix: partial forfeit of one of two receipts still stays shut; once open at (1,000, 1),
/// a sequence of tiny, odd, and large deposits can never drift below the floor.
#[test]
fn deposit_floor_way3_partial_forfeit_and_tiny_deposits() {
    let mut p = Pool::empty(Kind::Buffer, 0);
    let (a, _, r_a) = deposit_fresh(&mut p, 1_500); // 1,000 dead + 500 A
    let (b, _, r_b) = deposit_fresh(&mut p, 499);   // + 499 B -> 1,999 total
    assert_eq!((p.word(p.pool, POOL_SHARES), p.cash()), (1_999, 1_999));
    p.drain_buffer(1_998);
    assert_eq!((p.word(p.pool, POOL_SHARES), p.cash()), (1_999, 1));

    // Forfeit A's 500 shares -> (1,499, 1): still shut.
    p.holder = a;
    p.receipt = r_a;
    p.done(p.forfeit());
    assert_eq!((p.word(p.pool, POOL_SHARES), p.cash()), (1_499, 1));
    let probe = Keypair::new();
    p.w.svm.airdrop(&probe.pubkey(), 1_000_000_000).unwrap();
    let probe_tok = create_tok_acc(&mut p.w.svm, &p.w.mint, &probe.pubkey(), 100 * U);
    let probe_r = create_prog_acc_kp(&mut p.w.svm, &p.ins, RECEIPT_SIZE);
    let ix = p.deposit_with(probe_r.pubkey(), true, probe.pubkey(), probe_tok, 100 * U, 0);
    assert_wiped_out(&mut p, ix, &[&probe_r, &probe], "partial forfeit (1,499, 1) must remain shut");

    // Forfeit B's 499 shares -> (1,000, 1): opens; tiny/odd/large deposits all succeed and keep the floor.
    p.holder = b;
    p.receipt = r_b;
    p.done(p.forfeit());
    assert_eq!((p.word(p.pool, POOL_SHARES), p.cash()), (1_000, 1));
    for amt in [1, 2, 3, 7, 999, 1_000, 100 * U] {
        deposit_fresh(&mut p, amt);
    }
    p.w.check();
}

/// Way 4 round the fix: total = 0 (first deposit, with or without pre-donated cash), nav = 0 (wiped out),
/// and huge nav > u64::MAX / 1000 where naive `1000 * nav` wraps in u64.
#[test]
fn deposit_floor_way4_zero_and_u64_mul_overflow() {
    // 1. Pre-donated buffer before first deposit (total = 0, nav = 500): no underflow on `total - 1`.
    let mut p0 = Pool::empty(Kind::Buffer, 0);
    p0.w.donate(DEPOSIT_BUFFER, p0.mkt, 500);
    deposit_fresh(&mut p0, 2_000);
    assert_eq!((p0.word(p0.pool, POOL_SHARES), p0.cash()), (2_500, 2_500));
    p0.w.check();

    // 2. Wiped out (total = 1,000, nav = 0) on an ACTIVE market: refused with 508, no underflow.
    let mut pw = Pool::empty(Kind::Buffer, 0);
    let (a, _, r_a) = deposit_fresh(&mut pw, 1_500);
    pw.drain_buffer(1_499);
    pw.holder = a;
    pw.receipt = r_a;
    pw.done(pw.forfeit());
    assert_eq!((pw.word(pw.pool, POOL_SHARES), pw.cash()), (1_000, 1));
    // Directly test nav = 0 while market stays ACTIVE (Core winds down a market when Op 12 hits buffer = 0).
    pw.patch_u64(pw.mkt, field("Market", "buffer").0, 0);
    pw.patch_u64(pw.w.vault, 64, 0);
    let who = Keypair::new();
    pw.w.svm.airdrop(&who.pubkey(), 1_000_000_000).unwrap();
    let tok = create_tok_acc(&mut pw.w.svm, &pw.w.mint, &who.pubkey(), 10 * U);
    let r = create_prog_acc_kp(&mut pw.w.svm, &pw.ins, RECEIPT_SIZE);
    let ix = pw.deposit_with(r.pubkey(), true, who.pubkey(), tok, 10 * U, 0);
    assert_wiped_out(&mut pw, ix, &[&r, &who], "ACTIVE market with nav = 0 must fail 508");

    // 3. Huge nav = 18_446_744_073_709_552: 1000 * nav = 2^64 + 384 (wraps to 384 in u64!).
    //    Healthy 1:1 pool MUST accept deposit (naive `total <= 1000 * nav` would wrongly reject).
    let mut ph = Pool::empty(Kind::Buffer, 0);
    let _ = deposit_fresh(&mut ph, 2_000);
    let huge_nav: u64 = 18_446_744_073_709_552;
    ph.patch_u64(ph.mkt, field("Market", "buffer").0, huge_nav);
    ph.patch_u64(ph.pool, POOL_SHARES, huge_nav);
    ph.patch_u64(ph.w.vault, 64, huge_nav);
    deposit_fresh(&mut ph, 1_000);
    assert_eq!((ph.word(ph.pool, POOL_SHARES), ph.cash()), (huge_nav + 1_000, huge_nav + 1_000));
    ph.w.check();

    // 4. Near-u64::MAX over-floor: nav = 18_446_744_073_709_550, total = 1000 * nav + 1: refused with 508.
    let big_nav: u64 = 18_446_744_073_709_550;
    ph.patch_u64(ph.mkt, field("Market", "buffer").0, big_nav);
    ph.patch_u64(ph.pool, POOL_SHARES, big_nav * 1_000 + 1);
    ph.patch_u64(ph.w.vault, 64, big_nav);
    let who2 = Keypair::new();
    ph.w.svm.airdrop(&who2.pubkey(), 1_000_000_000).unwrap();
    let tok2 = create_tok_acc(&mut ph.w.svm, &ph.w.mint, &who2.pubkey(), 1_000);
    let r2 = create_prog_acc_kp(&mut ph.w.svm, &ph.ins, RECEIPT_SIZE);
    let ix2 = ph.deposit_with(r2.pubkey(), true, who2.pubkey(), tok2, 1_000, 0);
    assert_wiped_out(&mut ph, ix2, &[&r2, &who2], "near-u64::MAX total = 1000*nav + 1 must fail 508");
}

/// Way 5 round the fix: withdrawal rounding at the boundary cannot push a pool below the floor,
/// and an insurance pool (kind 0) enforces the exact same floor check.
#[test]
fn deposit_floor_way5_withdraw_rounding_and_insurance_kind() {
    // 1. Buffer pool at (3,000, 3): Alice withdraws 1,001 shares -> payout 1, leaving (1,999, 2) <= 1000*2.
    let mut p = Pool::empty(Kind::Buffer, 0);
    let (alice, alice_tok, r1) = deposit_fresh(&mut p, 3_000);
    p.holder = alice;
    p.tok = alice_tok;
    p.receipt = r1;
    p.drain_buffer(2_997);
    assert_eq!((p.word(p.pool, POOL_SHARES), p.cash(), p.shares()), (3_000, 3, 2_000));
    p.paid(&[], 1_001, 1);
    assert_eq!((p.word(p.pool, POOL_SHARES), p.cash()), (1_999, 2));
    deposit_fresh(&mut p, 100 * U);
    deposit_fresh(&mut p, 50 * U);
    p.w.check();

    // 2. Insurance pool (kind 0): (1,001, 1) refused with 508; (1,000, 1) accepts two deposits in a row.
    let mut pi = Pool::empty(Kind::Insurance, 0);
    let _ = deposit_fresh(&mut pi, 2_000);
    pi.patch_u64(pi.mkt, field("Market", "insurance").0, 1);
    pi.patch_u64(pi.pool, POOL_SHARES, 1_001);
    pi.patch_u64(pi.w.vault, 64, 1);
    let who = Keypair::new();
    pi.w.svm.airdrop(&who.pubkey(), 1_000_000_000).unwrap();
    let tok = create_tok_acc(&mut pi.w.svm, &pi.w.mint, &who.pubkey(), 100 * U);
    let r = create_prog_acc_kp(&mut pi.w.svm, &pi.ins, RECEIPT_SIZE);
    let ix = pi.deposit_with(r.pubkey(), true, who.pubkey(), tok, 100 * U, 0);
    assert_wiped_out(&mut pi, ix, &[&r, &who], "insurance pool (1,001, 1) must fail 508");

    pi.patch_u64(pi.pool, POOL_SHARES, 1_000);
    deposit_fresh(&mut pi, 100 * U);
    deposit_fresh(&mut pi, 100 * U);
    pi.w.check();
}

/// In two parts, everything comes back but the locked first shares, and then the receipt can be closed.
#[test]
fn everybody_is_paid_their_part() {
    for kind in [Kind::Insurance, Kind::Buffer] {
        for wait in [0, WAIT] {
            let mut p = Pool::new(kind, wait);
            let all = p.shares();
            if wait != 0 {
                p.done(p.request(all));
                p.w.wait(wait);
            }
            let (some, cash) = (all / 3, p.cash());
            let first = p.part(some);
            let units = p.paid(&[], some, first);
            assert_eq!(p.cash(), cash - first);
            let rest = p.part(all - some);
            p.paid(&[], all - some, rest);
            assert_eq!(p.cash(), cash - first - rest);
            assert!(first + rest <= 100 * U && first + rest >= 100 * U - 2, "{} came back", first + rest);
            assert_eq!([PENDING, UNLOCK, EXIT_CAP].map(|at| p.word(p.receipt, at)), [0; 3]);
            p.done(p.close());
            println!("withdraw, op {}, waiting time {wait}: {units} compute units", p.kind.op(2, 8));
        }
    }
}

#[test]
fn what_is_refused() {
    for kind in [Kind::Insurance, Kind::Buffer] {
        let mut p = Pool::new(kind, WAIT);
        let (holder, all) = (p.holder.insecure_clone(), p.shares());
        let worth = p.part(all);
        p.refused(p.withdraw(all, worth), &holder, "Custom(", "nothing was requested");
        p.done(p.request(all - 1));
        let limit = p.word(p.receipt, EXIT_CAP);
        p.w.wait(WAIT - 1);
        p.refused(p.withdraw(all - 1, limit), &holder, "Custom(", "one slot too early");
        p.w.wait(1);
        p.refused(p.withdraw(all, limit), &holder, "Custom(", "one share more than requested");
        p.refused(p.withdraw(0, 1), &holder, "Custom(", "no shares");
        p.refused(p.withdraw(all - 1, 0), &holder, "Custom(", "no least amount is named");
        p.refused(p.withdraw(all - 1, limit + 1), &holder, MIN_PAYOUT_NOT_MET, "less than the least");
        let mut wrong = p.withdraw(all - 1, limit);
        wrong.data[0] = kind.op(8, 2);
        p.refused(wrong, &holder, "InvalidSeeds", "the operation of the other kind");
        let mut short = p.withdraw(all - 1, limit);
        short.data.truncate(9);
        p.refused(short, &holder, "InvalidInstructionData", "the least amount is missing");
        let mut more = p.withdraw(all - 1, limit);
        more.accounts.push(AccountMeta::new_readonly(p.w.mint, false));
        p.refused(more, &holder, "", "one account too many");
        let stranger = Keypair::new();
        let mut theirs = p.withdraw(all - 1, limit);
        theirs.accounts[2].pubkey = stranger.pubkey();
        p.refused(theirs, &stranger, "Custom(", "somebody else");
        let mut unsigned = p.withdraw(all - 1, limit);
        unsigned.accounts[2].is_signer = false;
        let error = p.w.send(unsigned, &[]).expect_err("the owner did not sign");
        assert!(error.contains("MissingRequiredSignature"), "{error}");
        let other = p.w.market();
        let mut elsewhere = p.withdraw(all - 1, limit);
        elsewhere.accounts[4].pubkey = other;
        p.refused(elsewhere, &holder, "InvalidSeeds", "another market");
        p.paid(&[], all - 1, limit);
    }
}

/// Profits are paid out of the insurance until the losers are settled. Whoever names a least amount is refused in the
/// meantime. Settling the loser and withdrawing fit in one transaction, and then everything is paid.
#[test]
fn lent_money_comes_back() {
    let mut p = Pool::new(Kind::Insurance, WAIT);
    let (long, short) = (p.w.owner(200 * U), p.w.owner(200 * U));
    let mkt = p.mkt;
    p.w.trade(mkt, &long, &short, 10 * U).unwrap();
    let all = p.shares();
    let full = p.part(all);
    p.done(p.request(all));
    p.w.wait(WAIT);
    p.w.price(mkt, PRICE + PRICE * 75 / 10_000);
    p.w.refresh(long.pfl);
    let lent = number(&p.w.data(mkt), 0, "Market", "insFronted");
    assert!(lent > 0, "nothing is lent");
    let holder = p.holder.insecure_clone();
    p.refused(p.withdraw(all, full), &holder, MIN_PAYOUT_NOT_MET, "part of the money is lent");
    let settle = p.w.whole_portfolio_ix(vec![10], short.pfl);
    p.paid(&[settle], all, full);
    assert_eq!(p.w.of_market(mkt, "insFronted"), 0);
}

/// The buffer pays what a trader cannot, and all of it is gone. The shares are worth nothing: nobody can ask for money,
/// but the holder can give them up and gets the SOL of the receipt back.
#[test]
fn a_pool_that_lost_everything() {
    let mut p = Pool::new(Kind::Buffer, WAIT);
    let (ann, bob) = (p.w.owner(110 * U), p.w.owner(1_000 * U));
    let (mkt, holder) = (p.mkt, p.holder.insecure_clone());
    p.w.trade(mkt, &ann, &bob, 10 * U).unwrap();
    p.refused(p.forfeit(), &holder, "Custom(516)", "the shares are worth something");
    p.w.prices_without_keeper(&[(mkt, 60 * U)]);
    p.w.send(p.w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap(); // $290 are missing, and $200 were there
    assert_eq!(p.cash(), 0);
    p.refused(p.request(p.shares()), &holder, "Custom(", "a request for nothing");
    let (all, total) = (p.shares(), p.word(p.pool, POOL_SHARES));
    // fees wait in the market, and a part of them may come into the buffer: the shares are not given up
    let quiet = p.w.svm.get_account(&mkt).unwrap();
    let mut fees = quiet.clone();
    let at = field("Market", "rewardAccrued").0;
    for (waiting, held_up) in [(U, true), (total / all + 1, true), (1, false)] {
        fees.data[at..at + 8].copy_from_slice(&waiting.to_le_bytes());
        p.w.svm.set_account(mkt, fees.clone()).unwrap();
        if held_up {
            p.refused(p.forfeit(), &holder, "Custom(516)", "fees wait");
            // they can be asked for: what waits counts for the limit, so a payout that comes later is still theirs
            let before = p.w.svm.clone();
            p.done(p.request(all));
            assert_eq!(p.word(p.receipt, EXIT_CAP) as u128, all as u128 * waiting as u128 / total as u128);
            p.w.svm = before;
        } else {
            p.refused(p.request(all), &holder, "Custom(508)", "their part is less than one unit");
            let before = p.w.svm.clone();
            p.done(p.forfeit()); // less than one unit of them is for these shares
            p.w.svm = before;
        }
    }
    p.w.svm.set_account(mkt, quiet).unwrap();
    p.done(p.forfeit());
    assert_eq!((p.shares(), p.word(p.pool, POOL_SHARES)), (0, total - all));
    p.done(p.close());
    p.w.check();
}

/// One unit is left in the buffer. A share is worth less than a thousandth of a unit then, and the pool takes no deposit:
/// a few dollars would bring the count of the shares to its end. (#431) It takes one again when money has come in.
#[test]
fn a_pool_with_one_unit_left() {
    let mut p = Pool::new(Kind::Buffer, WAIT);
    let (mkt, at) = (p.mkt, field("Market", "buffer").0);
    let total = p.word(p.pool, POOL_SHARES);
    let full = p.w.svm.get_account(&mkt).unwrap();
    let who = Keypair::new();
    let from = create_tok_acc(&mut p.w.svm, &p.w.mint, &who.pubkey(), 10 * U);
    let receipt = create_prog_acc_kp(&mut p.w.svm, &p.ins, RECEIPT_SIZE);
    let deposit = p.deposit(receipt.pubkey(), who.pubkey(), from, U);
    let enough = (total - 1) / 1_000 + 1;
    for (left, opens) in [(1, false), (enough - 1, false), (enough, true)] {
        let mut lost = full.clone();
        lost.data[at..at + 8].copy_from_slice(&left.to_le_bytes());
        p.w.svm.set_account(mkt, lost).unwrap();
        let sent = p.w.send(deposit.clone(), &[&receipt, &who]);
        if opens {
            sent.unwrap();
        } else {
            let error = sent.expect_err("a share is worth too little");
            assert!(error.contains("Custom(508)"), "{error}");
        }
    }
}

/// Anybody can send SOL to the address of a pool before the pool is there. That does not stop it.
#[test]
fn sol_waits_at_the_address_of_the_pool() {
    for kind in [Kind::Insurance, Kind::Buffer] {
        let mut p = Pool::without_pool(kind, WAIT);
        let rent = p.w.svm.minimum_balance_for_rent_exemption(POOL_SIZE);
        let before = p.w.svm.clone();
        for there in [rent / 2 + 1, rent, 5 * rent] {
            p.w.svm = before.clone();
            // less than the rent of an empty account cannot be sent
            let there = there.max(p.w.svm.minimum_balance_for_rent_exemption(0));
            p.w.send(sol_ix(p.w.payer.pubkey(), p.pool, there), &[]).unwrap();
            p.w.send(p.init(WAIT), &[]).unwrap();
            let made = p.w.svm.get_account(&p.pool).unwrap();
            assert_eq!((made.owner, made.data.len()), (p.ins, POOL_SIZE));
            assert!(made.lamports >= there.max(rent));
            p.w.send(p.init(WAIT), &[]).expect_err("the pool is there already");
            assert_eq!(p.w.svm.get_account(&p.pool).unwrap(), made);
        }
    }
}

/// A receipt is closed and gets SOL again. A deposit into it in the same transaction is refused, and nothing of the
/// receipt is left afterwards.
#[test]
fn a_closed_receipt_is_not_used_again() {
    let mut p = Pool::new(Kind::Insurance, 0);
    let holder = p.holder.insecure_clone();
    let receipt = create_prog_acc_kp(&mut p.w.svm, &p.ins, RECEIPT_SIZE);
    p.receipt = receipt.pubkey();
    let deposit = p.deposit(p.receipt, holder.pubkey(), p.tok, U);
    p.w.svm.set_account(p.tok, Account { data: make_spl_token_account(&p.w.mint, &holder.pubkey(), 10 * U),
        ..p.w.svm.get_account(&p.tok).unwrap() }).unwrap();
    p.w.send(deposit.clone(), &[&receipt, &holder]).unwrap();
    let all = p.shares();
    p.done(p.withdraw(all, p.part(all)));
    let refill = sol_ix(p.w.payer.pubkey(), p.receipt, 10_000_000);
    let error = p.w.send_all(&[p.close(), refill.clone(), deposit], &[&receipt, &holder]).expect_err("it is closed");
    assert!(error.contains("InstructionError(2, "), "only the last one is refused: {error}");
    p.w.send_all(&[p.close(), refill], &[&holder]).unwrap();
    let left = p.w.svm.get_account(&p.receipt).unwrap();
    assert_eq!((left.lamports, left.data.len(), left.owner), (10_000_000, 0, SYSTEM_PROGRAM_ID));
}

/// A receipt without SOL would be gone after the transaction, and the shares with it.
#[test]
fn a_new_receipt_needs_sol() {
    let mut p = Pool::without_pool(Kind::Insurance, 0);
    p.w.send(p.init(0), &[]).unwrap();
    let (receipt, holder) = (Keypair::new(), p.holder.insecure_clone());
    let deposit = p.deposit(receipt.pubkey(), holder.pubkey(), p.tok, U);
    p.w.needs_sol(&receipt, p.ins, RECEIPT_SIZE, deposit, &[&holder]);
}

/// Each account of every call is too short, or too long if the call writes it, with the right bytes as far as it goes.
/// The call is refused, and nothing crashes. (#235) A request takes a market that is too long, but Core makes none.
#[test]
fn accounts_of_a_wrong_length() {
    for kind in [Kind::Insurance, Kind::Buffer] {
        let mut p = Pool::new(kind, WAIT);
        let holder = p.holder.insecure_clone();
        let all = p.shares();
        let more = create_prog_acc_kp(&mut p.w.svm, &p.ins, RECEIPT_SIZE);
        let from = create_tok_acc(&mut p.w.svm, &p.w.mint, &holder.pubkey(), U);
        let deposit = p.deposit(more.pubkey(), holder.pubkey(), from, U);
        for (ix, wait) in [(deposit, 0), (p.request(all), 0), (p.cancel(), 0), (p.request(all), 0),
            (p.withdraw(all, 1), WAIT), (p.close(), 0)] {
            p.w.wait(wait);
            let signers: Vec<&Keypair> = [&holder, &more].into_iter()
                .filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect();
            for AccountMeta { pubkey: account, is_writable, .. } in ix.accounts.clone() {
                let right = p.w.svm.get_account(&account).unwrap();
                if ![p.ins, p.w.core, TOKEN_PROGRAM_ID].contains(&right.owner) {
                    continue;
                }
                let longest = right.data.len() + is_writable as usize;
                for length in [0, 1, 7, 8, right.data.len() - 1, longest] {
                    if length == right.data.len() {
                        continue;
                    }
                    let mut wrong = right.clone();
                    wrong.data.resize(length, 0);
                    p.w.svm.set_account(account, wrong).unwrap();
                    let label = format!("Op {}, {length} of {} bytes", ix.data[0], right.data.len());
                    let error = p.w.send(ix.clone(), &signers).expect_err(&label);
                    let known = ["InvalidAccountData", "InvalidSeeds", "Custom("].iter().any(|k| error.contains(k));
                    assert!(known, "{label}: {error}");
                }
                p.w.svm.set_account(account, right).unwrap();
            }
            p.w.send(ix, &signers).unwrap();
        }
    }
}

/// A deposit into either pool with a DEX account that is read-only.
#[test]
fn row_d_deposit_with_a_read_only_dex() {
    for kind in [Kind::Insurance, Kind::Buffer] {
        let mut p = Pool::new(kind, 0);
        let (who, cash) = (Keypair::new(), p.cash());
        let from = create_tok_acc(&mut p.w.svm, &p.w.mint, &who.pubkey(), 100 * U);
        let receipt = create_prog_acc_kp(&mut p.w.svm, &p.ins, RECEIPT_SIZE);
        let mut ix = p.deposit(receipt.pubkey(), who.pubkey(), from, 100 * U);
        let dex = p.w.dex;
        ix.accounts.iter_mut().filter(|a| a.pubkey == dex).for_each(|a| a.is_writable = false);
        let paid = p.w.send(ix, &[&receipt, &who]);
        println!("deposit: {paid:?}");
        assert_eq!((paid.is_ok(), p.cash()), (true, cash + 100 * U));
    }
}
