//! btranche-design.md section 8.1 X12: `liveNav` checks the pinned InsuranceModule receipt before it reads any shares, so a foreign receipt with 0 shares is refused too;
//! the tranche's own receipt with 0 shares reads NAV 0; a receipt closed to 0 bytes aborts the call until it exists again. Cases from council addons-392-1223-r4.
#[allow(dead_code)]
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


fn refused(sc: &mut Scenario, id: &str, r: Result<scenario_harness::world::Sent, scenario_harness::world::Fail>, code: &str) {
    let text = match &r { Ok(_) => "landed".to_string(), Err(f) => f.text.clone() };
    sc.expect(&format!("{id}: refused with {code}"), r.is_err() && text.contains(code), text);
}
#[test]
fn bt_receipt_with_0_shares() {
    run("bt-receipt-0-shares", file!(), Expect::Pass, NEEDS, |sc| {
        println!("BTSYNC-ELF {}", scenario_harness::elfs::describe("buffer_tranche"));
        let c = setup(sc);
        let (ck, ctok) = (c.ck.insecure_clone(), c.ctok);
        // 1. real path: creator deposits directly at the IM into imRec, withdraws every share, does not close it
        let r = im_deposit_direct(sc, &c, &ck, ctok, 100 * USDC, true);
        sc.expect_ok("creator direct IM deposit", r);
        let e = c.st.env(&sc.w);
        let s = sc.w.slot() + 40; sc.w.set_slot(s);
        let sh = c.st.im_shares(&sc.w);
        let mut d = vec![2u8]; d.extend_from_slice(&sh.to_le_bytes());
        let wd = Instruction { program_id: c.st.im, data: d, accounts: vec![wr(c.st.pool, false), wr(c.rk.pubkey(), false), ro(ck.pubkey(), true), wr(e.dex, false), wr(e.market, false), wr(ctok, false), ro(e.mint, false), wr(e.dex_vault, false), ro(TOKEN_PROGRAM_ID, false), ro(e.perc_prog, false)] };
        let r = sc.w.send_as(&[wd], &[&ck]);
        sc.expect_ok("creator withdraws all shares, receipt stays", r);
        sc.expect_eq("the creator's receipt holds 0 shares", c.st.im_shares(&sc.w), 0);
        let r = sc.w.send_as(&[bt::ix_sync(&c.st.env(&sc.w))], &[]);
        sc.expect_err("creator's own receipt, 0 shares: Sync", r, Some(ERR_PIN_MISMATCH)); nothing_booked(sc, &c, "creator's own receipt");
        // 2. injected: foreign program, magic, 0 shares, right pool and owner
        let d0 = forged_data(&c, sc, 0, &c.st.pool, &c.st.tr_pda);
        sc.w.set_data(&c.rk.pubkey(), &c.poke, d0.clone());
        let s = sc.w.slot() + 1; sc.w.set_slot(s);
        let r = sc.w.send_as(&[bt::ix_sync(&c.st.env(&sc.w))], &[]);
        sc.expect_err("receipt of another program, 0 shares: Sync", r, Some(ERR_BAD_IM_RECEIPT)); nothing_booked(sc, &c, "receipt of another program");
        // 3. control: IM-owned, right pool and owner, 0 shares
        sc.w.set_data(&c.rk.pubkey(), &c.st.im, d0);
        let s = sc.w.slot() + 1; sc.w.set_slot(s);
        let r = sc.w.send_as(&[bt::ix_sync(&c.st.env(&sc.w))], &[]);
        sc.expect_ok("control: the tranche's own receipt, 0 shares: Sync", r); nothing_booked(sc, &c, "the tranche's own receipt");
    });
}

#[test]
fn bt_receipt_closed() {
    run("bt-receipt-closed", file!(), Expect::Pass, NEEDS, |sc| {
        let c = setup(sc);
        let (ck, ctok) = (c.ck.insecure_clone(), c.ctok);
        let r = im_deposit_direct(sc, &c, &ck, ctok, 100 * USDC, true);
        sc.expect_ok("creator direct IM deposit", r);
        im_exit_close(sc, &c, &ck, ctok);
        let s = sc.w.slot() + 1; sc.w.set_slot(s);
        let r = sc.w.send_as(&[bt::ix_sync(&c.st.env(&sc.w))], &[]);
        refused(sc, "receipt closed to 0 bytes: Sync", r, "AccountDataTooSmall");
        control(sc, &c, "after re-creation");
    });
}
