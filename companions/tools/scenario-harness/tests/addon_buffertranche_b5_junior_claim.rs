//! BufferTranche: value that never belonged to the tranche must not raise the junior claim (`jclaim`). Before the first tranche deposit the
//! creator holds the key of the bound IM receipt (`imRec`). `Sync` pinned it by key only, so (path 1) the creator's own IM deposit in that
//! receipt, or (path 2) an account of another program at that key, was booked as a junior gain. The value left again, `jclaim` stayed, and
//! later gains went to the junior "deficit" before the seniors got their share.
use scenario_harness::addons::buffertranche as bt;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "buffer_tranche"];
const USDC: u64 = 1_000_000;
const IM_MAGIC: u32 = 0x5253_4E49;

fn wr(a: Address, s: bool) -> AccountMeta { AccountMeta::new(a, s) }
fn ro(a: Address, s: bool) -> AccountMeta { AccountMeta::new_readonly(a, s) }

/// InitTranche with an IM receipt `rk` whose key the creator holds (so it can use and close it directly at the IM).
fn setup(sc: &mut Scenario) -> (bt::BtStack, Keypair, Address, Keypair) {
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
    sc.expect_ok("setup InitTranche, funded imRec", r);
    (st, ck, ctok, rk)
}

/// The key holder of the bound IM receipt withdraws everything at the IM and closes the receipt (it is gone, cfg still binds it).
fn empty_and_close(sc: &mut Scenario, st: &bt::BtStack, ck: &Keypair, ctok: Address, rk: &Keypair, direct_deposit: bool) {
    let e = st.env(&sc.w);
    if direct_deposit {
        let r = sc.w.send_as(&[bt::ix_ins_deposit(st.im, st.pool, rk.pubkey(), true, ck.pubkey(), e.dex, e.market, ctok, e.mint, e.dex_vault, e.perc_prog, 10 * USDC)], &[ck, rk]);
        sc.expect_ok("key holder deposits directly into the bound imRec at the IM", r);
        let s = sc.w.slot() + 40;
        sc.w.set_slot(s);
    }
    let sh = st.im_shares(&sc.w);
    let mut d = vec![2u8];
    d.extend_from_slice(&sh.to_le_bytes());
    let wd = Instruction { program_id: st.im, data: d, accounts: vec![wr(st.pool, false), wr(rk.pubkey(), false), ro(ck.pubkey(), true), wr(e.dex, false), wr(e.market, false), wr(ctok, false), ro(e.mint, false), wr(e.dex_vault, false), ro(TOKEN_PROGRAM_ID, false), ro(e.perc_prog, false)] };
    let cl = Instruction { program_id: st.im, data: vec![3], accounts: vec![wr(rk.pubkey(), false), wr(ck.pubkey(), true)] };
    let r = sc.w.send_as(&[wd, cl], &[ck]);
    sc.expect_ok("key holder withdraws everything and closes imRec at the IM", r);
    sc.expect("imRec is gone while the tranche cfg still binds it", sc.w.svm.get_account(&rk.pubkey()).map(|a| a.lamports == 0).unwrap_or(true) && st.cfg(&sc.w).im_receipt == rk.pubkey(), String::new());
}


fn own_im(st: &bt::BtStack, sc: &mut Scenario, ck: &Keypair, ctok: Address, rk: &Keypair, amount: u64) {
    let e = st.env(&sc.w);
    let r = sc.w.send_as(&[bt::ix_ins_deposit(st.im, st.pool, rk.pubkey(), true, ck.pubkey(), e.dex, e.market, ctok, e.mint, e.dex_vault, e.perc_prog, amount)], &[ck, rk]);
    sc.expect_ok("creator deposits into the bound receipt directly at the IM", r);
}

/// Deposits of $100 junior and $50 senior, then $30 of fees reach the market buffer. Returns (senior value, junior value, junior claim).
fn round(sc: &mut Scenario, path: u8) -> (u64, u64, u64) {
    let (st, ck, ctok, rk) = setup(sc);
    if path > 0 {
        // somebody has shares in the IM pool: another depositor, not the tranche
        let bob = sc.w.user("bob", 1_000);
        let (bk, btok) = (sc.w.users[bob.0].kp.insecure_clone(), sc.w.users[bob.0].tok);
        let brec = Keypair::new();
        sc.w.alloc_at(brec.pubkey(), &st.im, bt::IM_RECEIPT_SIZE);
        let e = st.env(&sc.w);
        let r = sc.w.send_as(&[bt::ix_ins_deposit(st.im, st.pool, brec.pubkey(), true, bk.pubkey(), e.dex, e.market, btok, e.mint, e.dex_vault, e.perc_prog, 10 * USDC)], &[&bk, &brec]);
        sc.expect_ok("bob deposits $10 at the IM", r);
    }
    match path {
        1 => {
            own_im(&st, sc, &ck, ctok, &rk, 400 * USDC);
            // a fixed program may refuse this Sync or book nothing; what counts is the money at the end
            let r = st.sync(&mut sc.w); println!("[bt-g2] Sync over a receipt that is not the tranche's: {}", match &r { Ok(_) => "accepted".into(), Err(f) => format!("refused, {}", f.text) });
            println!("[bt-g2] path 1 after Sync: {:?}", (st.cfg(&sc.w).jv, st.cfg(&sc.w).jclaim));
            let s = sc.w.slot() + 40; sc.w.set_slot(s);
            empty_and_close(sc, &st, &ck, ctok, &rk, false);
            sc.w.alloc_at(rk.pubkey(), &st.im, bt::IM_RECEIPT_SIZE);
        }
        2 => {
            // the account is owned by the creator's own program, which wrote the IM magic and a share count into it
            let mut a = sc.w.svm.get_account(&rk.pubkey()).unwrap();
            let clean = a.clone();
            let own_prog = Address::new_unique();
            a.owner = own_prog;
            a.data[0..4].copy_from_slice(&IM_MAGIC.to_le_bytes());
            a.data[8..16].copy_from_slice(&(st.pool_shares(&sc.w) * 40).to_le_bytes());
            assert_eq!(bt::im_receipt_shares(&a.data), st.pool_shares(&sc.w) * 40);
            sc.w.svm.set_account(rk.pubkey(), a).unwrap();
            // a fixed program may refuse this Sync or book nothing; what counts is the money at the end
            let r = st.sync(&mut sc.w); println!("[bt-g2] Sync over a receipt that is not the tranche's: {}", match &r { Ok(_) => "accepted".into(), Err(f) => format!("refused, {}", f.text) });
            println!("[bt-g2] path 2 after Sync: {:?}", (st.cfg(&sc.w).jv, st.cfg(&sc.w).jclaim));
            sc.w.svm.set_account(rk.pubkey(), clean).unwrap();
        }
        _ => {}
    }
    let r = { let e = st.env(&sc.w); sc.w.send_as(&[bt::ix_deposit_junior(&e, ck.pubkey(), ctok, 100 * USDC, true)], &[&ck, &rk]) };
    sc.expect_ok("DepositJunior $100", r);
    let alice = sc.w.user("alice", 1_000);
    let rec = st.new_receipt(&mut sc.w);
    let r = st.deposit_senior(&mut sc.w, alice, &rec, true, 50 * USDC, 0, 0); sc.expect_ok("Alice DepositSenior $50", r);
    let c0 = st.cfg(&sc.w);
    let don = sc.w.user("fees", 1_000);
    let r = st.donate(&mut sc.w, don, 30 * USDC); sc.expect_ok("$30 of fees reach the market buffer", r);
    let r = st.sync(&mut sc.w); sc.expect_ok("Sync", r);
    let c = st.cfg(&sc.w);
    println!("[bt-g2] path {path}: before the gain sv {} jv {} jclaim {}; after sv {} jv {} jclaim {}; senior gain {}", c0.sv, c0.jv, c0.jclaim, c.sv, c.jv, c.jclaim, c.sv - c0.sv);
    (c.sv - c0.sv, c0.jv, c0.jclaim)
}

/// Control: without any of it Alice's share gets 80% of the gain that reaches the tranche.
#[test]
fn bt_junior_claim_control() {
    run("bt-junior-claim-control", file!(), Expect::Pass, NEEDS, |sc| {
        println!("[sha256] buffer_tranche {}", scenario_harness::elfs::describe("buffer_tranche"));
        let (g, jv, jclaim) = round(sc, 0);
        sc.expect("control: the seniors get their part of the gain", g > 23 * USDC, format!("{g}"));
        sc.expect("control: the junior claim is the junior value", jclaim == jv, format!("jclaim {jclaim} jv {jv}"));
    });
}
fn attack(id: &'static str, path: u8) {
    run(id, file!(), Expect::Pass, NEEDS, |sc| {
        let (g, jv, jclaim) = round(sc, path);
        sc.expect("the junior claim is not above the junior value", jclaim <= jv, format!("jclaim {jclaim} jv {jv}"));
        // the other depositor in the IM pool takes his part of the $30 first
        sc.expect("the seniors get their part of the gain", g > 20 * USDC, format!("{g}"));
    });
}
#[test]
fn bt_junior_claim_own_im_deposit() { attack("bt-junior-claim-own-deposit", 1); }
#[test]
fn bt_junior_claim_account_of_another_program() { attack("bt-junior-claim-other-program", 2); }
