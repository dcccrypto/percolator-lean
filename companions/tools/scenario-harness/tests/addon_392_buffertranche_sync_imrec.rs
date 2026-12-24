//! #392 in OUR BufferTranche `syncNow` / `liveNav` (sweep r3 G2). Every handler that syncs the ledger (Sync, DepositJunior/Senior, RequestExit,
//! CompleteExit, JuniorWithdraw) read the IM receipt at `cfg.imReceipt` by KEY only: `liveNav` trusted magic + shares with no check of the receipt's
//! program owner, `receipt.pool` or `receipt.owner` (must be the tranche PDA). A receipt-shaped account owned by another program (funded, or unfunded
//! with System Allocate + Assign) or a genuine IM receipt owned by someone else made Sync book junior value / claim from it, and `jclaim` stayed
//! stale after the account was replaced. Fix: `liveNav` requires, once the magic says "initialised", program owner == the pool's owner (the IM),
//! `receipt.pool` == the pool key, `receipt.owner` == the tranche PDA. A blank receipt (magic 0) is still NAV 0.
//! RED on the release ELF b12eb1bc and on the previous head ELF 01a79588 (release callees, the default); GREEN on the fixed ELF.
//! The attacker program is tests/buffertranche_fixtures/poke.so (poke.c: copies its instruction data to the start of account 0's data; test-only).
mod ghost_common;
use ghost_common::*;
use scenario_harness::addons::buffertranche as bt;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "buffer_tranche"];
const USDC: u64 = 1_000_000;
const POKE: &[u8] = include_bytes!("buffertranche_fixtures/poke.so");
const MAGIC_INSR: u32 = 0x5253_4e49;

fn wr(a: Address, s: bool) -> AccountMeta { AccountMeta::new(a, s) }
fn ro(a: Address, s: bool) -> AccountMeta { AccountMeta::new_readonly(a, s) }

struct Ctx { st: bt::BtStack, ck: Keypair, ctok: Address, rk: Keypair, ak: Keypair, atok: Address, poke: Address }

/// Stack + InitTranche (imRec blank, IM-owned, funded) + alice deposits 500 USDC directly into the IM pool so the pool has shares and Market.buffer > 0.
fn setup(sc: &mut Scenario) -> Ctx {
    let mut st = bt::BtStack::deploy(&mut sc.w);
    let ck = sc.w.users[st.creator.0].kp.insecure_clone();
    let ctok = sc.w.users[st.creator.0].tok;
    let (cfg, rk) = (Keypair::new(), Keypair::new());
    sc.w.alloc_at(cfg.pubkey(), &st.bt, bt::BT_CFG_SIZE);
    sc.w.alloc_at(rk.pubkey(), &st.im, bt::IM_RECEIPT_SIZE);
    let (pda, _) = bt::derive_tranche_pda(&st.bt, &cfg.pubkey());
    st.tr_cfg = cfg.pubkey();
    st.tr_pda = pda;
    st.staging = sc.w.token_account(&pda, 0);
    st.im_receipt = rk.pubkey();
    let ix = bt::ix_init_tranche(&st.init_args(&sc.w, bt::TrParams::default()));
    let r = sc.w.send_as(&[ix], &[&cfg, &rk, &ck]);
    sc.expect_ok("setup InitTranche", r);
    let alice = sc.w.user("alice", 1_000);
    let ak = sc.w.users[alice.0].kp.insecure_clone();
    let atok = sc.w.users[alice.0].tok;
    let e = st.env(&sc.w);
    let arec = Keypair::new();
    sc.w.alloc_at(arec.pubkey(), &st.im, bt::IM_RECEIPT_SIZE);
    let r = sc.w.send_as(&[bt::ix_ins_deposit(st.im, st.pool, arec.pubkey(), true, ak.pubkey(), e.dex, e.market, atok, e.mint, e.dex_vault, e.perc_prog, 500 * USDC)], &[&ak, &arec]);
    sc.expect_ok("setup: alice deposits 500 USDC directly into the IM pool (own receipt)", r);
    let poke = Keypair::new().pubkey();
    sc.w.svm.add_program(poke, POKE).expect("load poke");
    let s = sc.w.slot() + 40;
    sc.w.set_slot(s);
    Ctx { st, ck, ctok, rk, ak, atok, poke }
}

/// Deposit at the IM into the pinned imRec with `owner` (a plain IM deposit, no tranche involved). `rk_sig`: also sign with the receipt key.
fn im_deposit_direct(sc: &mut Scenario, c: &Ctx, owner: &Keypair, tok: Address, amount: u64, rk_sig: bool) -> Result<scenario_harness::world::Sent, scenario_harness::world::Fail> {
    let e = c.st.env(&sc.w);
    let ix = bt::ix_ins_deposit(c.st.im, c.st.pool, c.rk.pubkey(), rk_sig, owner.pubkey(), e.dex, e.market, tok, e.mint, e.dex_vault, e.perc_prog, amount);
    if rk_sig { sc.w.send_as(&[ix], &[owner, &c.rk]) } else { sc.w.send_as(&[ix], &[owner]) }
}

/// `owner` withdraws all shares of the pinned imRec at the IM and closes it (lamports to owner; account deleted at tx end).
fn im_exit_close(sc: &mut Scenario, c: &Ctx, owner: &Keypair, tok: Address) {
    let e = c.st.env(&sc.w);
    let s = sc.w.slot() + 40;
    sc.w.set_slot(s);
    let sh = c.st.im_shares(&sc.w);
    let mut d = vec![2u8];
    d.extend_from_slice(&sh.to_le_bytes());
    let wd = Instruction { program_id: c.st.im, data: d, accounts: vec![wr(c.st.pool, false), wr(c.rk.pubkey(), false), ro(owner.pubkey(), true), wr(e.dex, false), wr(e.market, false), wr(tok, false), ro(e.mint, false), wr(e.dex_vault, false), ro(TOKEN_PROGRAM_ID, false), ro(e.perc_prog, false)] };
    let cl = Instruction { program_id: c.st.im, data: vec![3], accounts: vec![wr(c.rk.pubkey(), false), wr(owner.pubkey(), true)] };
    let r = sc.w.send_as(&[wd, cl], &[owner]);
    sc.expect_ok("owner withdraws all at the IM and closes imRec", r);
}

/// Receipt-shaped bytes: magic, shares = `mult` x the pool's shares, receipt.pool = `pool`, receipt.owner = `owner`.
fn forged_data(c: &Ctx, sc: &Scenario, mult: u64, pool: &Address, owner: &Address) -> Vec<u8> {
    let tot = c.st.pool_shares(&sc.w);
    let mut d = vec![0u8; bt::IM_RECEIPT_SIZE];
    d[0..4].copy_from_slice(&MAGIC_INSR.to_le_bytes());
    d[8..16].copy_from_slice(&(tot * mult).to_le_bytes());
    d[16..48].copy_from_slice(pool.as_ref());
    d[48..80].copy_from_slice(owner.as_ref());
    d
}
fn poke_ix(c: &Ctx, data: Vec<u8>) -> Instruction { Instruction { program_id: c.poke, data, accounts: vec![wr(c.rk.pubkey(), false)] } }
fn create_funded(c: &Ctx, payer: Address, owner: Address) -> Instruction {
    let mut d = 0u32.to_le_bytes().to_vec();
    d.extend_from_slice(&3_000_000u64.to_le_bytes());
    d.extend_from_slice(&(bt::IM_RECEIPT_SIZE as u64).to_le_bytes());
    d.extend_from_slice(owner.as_ref());
    Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &d, vec![AccountMeta::new(payer, true), AccountMeta::new(c.rk.pubkey(), true)])
}

const ERR_BAD_IM_RECEIPT: u32 = 1064; // BErr.badImReceipt: receipt not owned by the IM program
const ERR_PIN_MISMATCH: u32 = 1061; // BErr.pinMismatch: receipt.pool / receipt.owner is not the tranche's

fn jv_jclaim(sc: &Scenario, c: &Ctx) -> (u64, u64) { let g = c.st.cfg(&sc.w); (g.jv, g.jclaim) }

/// The attacker-chosen state must not have been booked.
fn nothing_booked(sc: &mut Scenario, c: &Ctx, what: &str) {
    let (jv, jc) = jv_jclaim(sc, c);
    sc.expect(&format!("{what}: no junior value / claim booked from the foreign receipt"), jv == 0 && jc == 0, format!("jv {jv} jclaim {jc}"));
}

/// Control: the key holder re-creates a blank IM-owned funded imRec, Sync lands (NAV 0), and the creator's legitimate first DepositJunior (100 USDC,
/// owner = tranche PDA) lands with jv == jclaim == 100 (a stale jclaim from the foreign receipt would show here).
fn control(sc: &mut Scenario, c: &Ctx, what: &str) {
    sc.w.alloc_at(c.rk.pubkey(), &c.st.im, bt::IM_RECEIPT_SIZE);
    let s = sc.w.slot() + 1;
    sc.w.set_slot(s);
    let r = sc.w.send_as(&[bt::ix_sync(&c.st.env(&sc.w))], &[]);
    sc.expect_ok(&format!("{what}: control Sync on a blank funded IM-owned imRec lands"), r);
    let e = c.st.env(&sc.w);
    let r = sc.w.send_as(&[bt::ix_deposit_junior(&e, c.ck.pubkey(), c.ctok, 100 * USDC, true)], &[&c.ck, &c.rk]);
    sc.expect_ok(&format!("{what}: control legitimate DepositJunior 100 USDC lands"), r);
    let (jv, jc) = jv_jclaim(sc, c);
    sc.expect(&format!("{what}: control jv == jclaim == 100 USDC"), jv == 100 * USDC && jc == 100 * USDC, format!("jv {jv} jclaim {jc}"));
}

#[test]
fn addon_392_buffertranche_sync_blank_control() {
    run("addon-392-bt-sync-blank-control", file!(), Expect::Pass, NEEDS, |sc| {
        println!("BTSYNC-ELF {}", scenario_harness::elfs::describe("buffer_tranche"));
        let c = setup(sc);
        let r = sc.w.send_as(&[bt::ix_sync(&c.st.env(&sc.w))], &[]);
        sc.expect_ok("Sync on the blank IM-owned imRec lands (NAV 0)", r);
        nothing_booked(sc, &c, "blank");
        control(sc, &c, "blank");
    });
}

/// (a) a GENUINE IM receipt (IM-owned, receipt.pool right) whose owner is the creator's wallet, not the tranche PDA, at the pinned imRec.
#[test]
fn addon_392_buffertranche_sync_creator_owned_genuine_receipt() {
    run("addon-392-bt-sync-creator-genuine", file!(), Expect::Pass, NEEDS, |sc| {
        println!("BTSYNC-ELF {}", scenario_harness::elfs::describe("buffer_tranche"));
        let c = setup(sc);
        let (ck, ctok) = (c.ck.insecure_clone(), c.ctok);
        let r = im_deposit_direct(sc, &c, &ck, ctok, 100 * USDC, true);
        sc.expect_ok("precondition: creator deposits 100 USDC directly at the IM into the pinned imRec (receipt.owner = creator wallet)", r);
        sc.expect("precondition: a genuine receipt with shares sits at imRec", c.st.im_shares(&sc.w) > 0, String::new());
        let r = sc.w.send_as(&[bt::ix_sync(&c.st.env(&sc.w))], &[]);
        sc.expect_err("Sync with the creator-owned genuine receipt is refused (pinMismatch)", r, Some(ERR_PIN_MISMATCH));
        nothing_booked(sc, &c, "creator-owned genuine receipt");
        im_exit_close(sc, &c, &ck, ctok);
        control(sc, &c, "creator-owned genuine receipt");
    });
}

/// Receipt-shaped account owned by the attacker program (shares = the pool's shares, receipt.pool and receipt.owner = the REAL pool and tranche PDA, so only the
/// program-owner check can refuse it), created funded.
/// Sync in the SAME tx is refused; so is a separate Sync on the account the attack tx left behind.
#[test]
fn addon_392_buffertranche_sync_foreign_owned_funded_receipt() {
    run("addon-392-bt-sync-foreign-funded", file!(), Expect::Pass, NEEDS, |sc| {
        println!("BTSYNC-ELF {}", scenario_harness::elfs::describe("buffer_tranche"));
        let c = setup(sc);
        let (ck, ctok) = (c.ck.insecure_clone(), c.ctok);
        let r = im_deposit_direct(sc, &c, &ck, ctok, 10 * USDC, true);
        sc.expect_ok("precondition: creator deposits directly into the blank imRec", r);
        im_exit_close(sc, &c, &ck, ctok);
        let d = forged_data(&c, sc, 1, &c.st.pool, &c.st.tr_pda); // pool and owner are the REAL ones: only the program owner is wrong
        let payer = sc.w.payer.pubkey();
        let e = c.st.env(&sc.w);
        let ixs = vec![create_funded(&c, payer, c.poke), poke_ix(&c, d.clone()), bt::ix_sync(&e)];
        let r = sc.w.send_raw(&ixs, &[&c.rk]);
        sc.expect_err("funded foreign-owned receipt + Sync, one tx, is refused (badImReceipt at the Sync)", r, Some(ERR_BAD_IM_RECEIPT));
        nothing_booked(sc, &c, "funded foreign-owned, same tx");
        // the attack tx without Sync lands (the attacker owns that account); a later Sync must still refuse it
        let r = sc.w.send_raw(&[create_funded(&c, payer, c.poke), poke_ix(&c, d)], &[&c.rk]);
        sc.expect_ok("the attacker program creates the funded receipt-shaped account (no BufferTranche instruction)", r);
        let r = sc.w.send_as(&[bt::ix_sync(&c.st.env(&sc.w))], &[]);
        sc.expect_err("Sync on the left-behind foreign-owned receipt is refused (badImReceipt)", r, Some(ERR_BAD_IM_RECEIPT));
        let e = c.st.env(&sc.w);
        let r = sc.w.send_as(&[bt::ix_deposit_junior(&e, c.ck.pubkey(), c.ctok, 100 * USDC, true)], &[&c.ck, &c.rk]);
        sc.expect("DepositJunior on the foreign-owned receipt is refused", r.is_err(), format!("{:?}", r.as_ref().err().map(|f| f.text.clone())));
        nothing_booked(sc, &c, "funded foreign-owned, left behind");
        control(sc, &c, "funded foreign-owned");
    });
}

/// The same receipt-shaped account made UNFUNDED (System Allocate + Assign to the attacker program in the same tx, 0 lamports, deleted at tx end).
#[test]
fn addon_392_buffertranche_sync_foreign_owned_unfunded_receipt() {
    run("addon-392-bt-sync-foreign-unfunded", file!(), Expect::Pass, NEEDS, |sc| {
        println!("BTSYNC-ELF {}", scenario_harness::elfs::describe("buffer_tranche"));
        let c = setup(sc);
        let (ck, ctok) = (c.ck.insecure_clone(), c.ctok);
        let r = im_deposit_direct(sc, &c, &ck, ctok, 10 * USDC, true);
        sc.expect_ok("precondition: creator deposits directly into the blank imRec", r);
        im_exit_close(sc, &c, &ck, ctok);
        let d = forged_data(&c, sc, 10, &c.st.pool, &c.st.tr_pda);
        let mut ixs = ghost_alloc(c.rk.pubkey(), c.poke, bt::IM_RECEIPT_SIZE);
        ixs.push(poke_ix(&c, d));
        ixs.push(bt::ix_sync(&c.st.env(&sc.w)));
        let r = sc.w.send_raw(&ixs, &[&c.rk]);
        sc.expect_err("unfunded foreign-owned receipt (10x the pool's shares) + Sync, one tx, is refused (badImReceipt at the Sync)", r, Some(ERR_BAD_IM_RECEIPT));
        nothing_booked(sc, &c, "unfunded foreign-owned");
        control(sc, &c, "unfunded foreign-owned");
    });
}

/// An IM-OWNED receipt whose `receipt.pool` is another pool (state injected into the harness: only the IM can write a receipt, and no instruction path
/// has the tranche PDA sign a deposit into another pool, so this is defence in depth). receipt.owner is the tranche PDA, so only the pool check refuses it.
#[test]
fn addon_392_buffertranche_sync_other_pool_receipt() {
    run("addon-392-bt-sync-other-pool", file!(), Expect::Pass, NEEDS, |sc| {
        println!("BTSYNC-ELF {}", scenario_harness::elfs::describe("buffer_tranche"));
        let c = setup(sc);
        let other_pool = Keypair::new().pubkey();
        let d = forged_data(&c, sc, 1, &other_pool, &c.st.tr_pda);
        sc.w.set_data(&c.rk.pubkey(), &c.st.im, d);
        let r = sc.w.send_as(&[bt::ix_sync(&c.st.env(&sc.w))], &[]);
        sc.expect_err("Sync with an IM-owned receipt of another pool (owner = tranche PDA) is refused (pinMismatch)", r, Some(ERR_PIN_MISMATCH));
        nothing_booked(sc, &c, "other-pool receipt");
        control(sc, &c, "other-pool receipt");
    });
}

/// InitTranche binds `tranchePda` (the owner of the staging token account) and every later handler re-derives it from cfg (`checkPda`). InitTranche itself
/// must refuse a `tranchePda` that is not PDA["btrn", cfg, bump] (BErr.badPda 1062): kills the `verifyPda3` mutant of `handleInit` (no e2e suite passes a wrong PDA).
#[test]
fn addon_392_buffertranche_init_wrong_tranche_pda() {
    run("addon-392-bt-init-wrong-pda", file!(), Expect::Pass, NEEDS, |sc| {
        println!("BTSYNC-ELF {}", scenario_harness::elfs::describe("buffer_tranche"));
        let mut st = bt::BtStack::deploy(&mut sc.w);
        let ck = sc.w.users[st.creator.0].kp.insecure_clone();
        let (cfg, rk) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(cfg.pubkey(), &st.bt, bt::BT_CFG_SIZE);
        sc.w.alloc_at(rk.pubkey(), &st.im, bt::IM_RECEIPT_SIZE);
        let (pda, _) = bt::derive_tranche_pda(&st.bt, &cfg.pubkey());
        st.tr_cfg = cfg.pubkey();
        st.tr_pda = pda;
        st.staging = sc.w.token_account(&pda, 0); // owned by the real PDA, so only the PDA check can refuse
        st.im_receipt = rk.pubkey();
        let mut ix = bt::ix_init_tranche(&st.init_args(&sc.w, bt::TrParams::default()));
        let k = ix.accounts.iter().position(|m| m.pubkey == pda).expect("tranchePda account meta");
        ix.accounts[k].pubkey = Keypair::new().pubkey(); // a tranchePda that is not PDA[btrn, cfg, bump]
        let r = sc.w.send_as(&[ix], &[&cfg, &rk, &ck]);
        sc.expect_err("InitTranche with a tranchePda that is not PDA[btrn, cfg, bump] is refused (badPda)", r, Some(1062));
        let g = sc.w.svm.get_account(&cfg.pubkey()).map(|a| a.data.iter().all(|b| *b == 0)).unwrap_or(true);
        sc.expect("the cfg account is still blank (nothing written)", g, String::new());
    });
}
