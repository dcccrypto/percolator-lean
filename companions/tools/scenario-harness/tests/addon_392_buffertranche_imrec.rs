//! #392 in OUR BufferTranche `depositIm` (found by council r2, F1): the IM receipt `imRec` bound at InitTranche is re-created by the
//! BufferTranche deposit through the Insurance Module (cpiImDeposit). Its key holder empties and closes it directly at the IM, then in ONE
//! transaction allocates it unfunded (0 lamports) and sends a deposit. With the pre-#392 Insurance Module the deposit lands, the tranche
//! books value (and a senior depositor is credited), and the runtime deletes `imRec` at the end of the transaction. The release IM refuses
//! it; BufferTranche must refuse it itself (`requireFunded imRec` before the first state read), so it does not depend on the IM version.
//! Red on the release BufferTranche ELF b12eb1bc with the pre-#392 Insurance Module (ghost accepted); CI runs it STRICT with that module
//! (`pre392/core_insurance_module.so`). Each ghost case has a control: the same instruction with `imRec` re-created FUNDED lands.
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

#[test]
fn addon_392_buffertranche_deposit_junior_unfunded_imrec() {
    run("addon-392-buffertranche-junior-imrec", file!(), Expect::Pass, NEEDS, |sc| {
        let (st, ck, ctok, rk) = setup(sc);
        empty_and_close(sc, &st, &ck, ctok, &rk, true);
        let e = st.env(&sc.w);
        let (cw, b0) = (sc.w.wallet_usdc(st.creator), st.buffer(&sc.w));
        let ix = bt::ix_deposit_junior(&e, ck.pubkey(), ctok, 100 * USDC, true);
        expect_ghost_refused(sc, "DepositJunior: unfunded (re-created) IM receipt is refused (AccountNotRentExempt at DepositJunior)", &[(&rk, st.im, bt::IM_RECEIPT_SIZE)], vec![ix.clone()], &[&ck]);
        let c = st.cfg(&sc.w);
        sc.expect_eq("DepositJunior: junior value unchanged (nothing booked)", c.jv, 0);
        sc.expect_eq("DepositJunior: creator wallet unchanged", sc.w.wallet_usdc(st.creator), cw);
        sc.expect_eq("DepositJunior: Core buffer unchanged", st.buffer(&sc.w), b0);
        sc.expect("DepositJunior: the refused imRec does not exist", sc.w.svm.get_account(&rk.pubkey()).map(|a| a.lamports == 0).unwrap_or(true), String::new());

        // control: the same address re-created FUNDED, same instruction
        sc.w.alloc_at(rk.pubkey(), &st.im, bt::IM_RECEIPT_SIZE);
        let r = sc.w.send_as(&[ix], &[&ck, &rk]);
        sc.expect_ok("DepositJunior control: funded re-created imRec lands", r);
        sc.expect("DepositJunior control: junior value credited", st.cfg(&sc.w).jv > 0, String::new());
        sc.expect("DepositJunior control: imRec is alive", sc.w.svm.get_account(&rk.pubkey()).map(|a| a.lamports > 0).unwrap_or(false), String::new());
    });
}

/// The council attack shape: ghost imRec + first DepositJunior 100 + DepositSenior 50 of another user, one transaction. The junior deposit is the
/// first instruction that reads imRec, so it is the one that must refuse (AccountNotRentExempt at ix 2, after the two ghost-allocation
/// instructions); nothing of the senior deposit may land either.
#[test]
fn addon_392_buffertranche_junior_and_senior_unfunded_imrec() {
    run("addon-392-buffertranche-attack-imrec", file!(), Expect::Pass, NEEDS, |sc| {
        let (st, ck, ctok, rk) = setup(sc);
        empty_and_close(sc, &st, &ck, ctok, &rk, true);
        let alice = sc.w.user("alice", 1_000);
        let ak = sc.w.users[alice.0].kp.insecure_clone();
        let atok = sc.w.users[alice.0].tok;
        let arec = st.new_receipt(&mut sc.w);
        let e = st.env(&sc.w);
        let (cw, aw, b0) = (sc.w.wallet_usdc(st.creator), sc.w.wallet_usdc(alice), st.buffer(&sc.w));
        let ixs = vec![
            bt::ix_deposit_junior(&e, ck.pubkey(), ctok, 100 * USDC, true),
            bt::ix_deposit_senior(&e, arec.pubkey(), true, ak.pubkey(), atok, 50 * USDC, 0, 0, true),
        ];
        let mut all = ghost_alloc(rk.pubkey(), st.im, bt::IM_RECEIPT_SIZE);
        all.extend(ixs.clone());
        match sc.w.send_raw(&all, &[&rk, &ck, &ak, &arec]) {
            Ok(_) => sc.expect("ghost imRec + DepositJunior + DepositSenior is refused", false, "an unfunded (0-lamport) record was ACCEPTED: #392 present".to_string()),
            Err(f) => sc.expect("ghost imRec + DepositJunior + DepositSenior is refused (AccountNotRentExempt at the DepositJunior)", refused_unfunded(&f, 2), format!("reverted at ix {:?} (want 2) with {}", f.ix_index, f.text)),
        }
        let c = st.cfg(&sc.w);
        sc.expect_eq("attack: junior value unchanged", c.jv, 0);
        sc.expect_eq("attack: senior value unchanged", c.sv, 0);
        sc.expect_eq("attack: creator wallet unchanged", sc.w.wallet_usdc(st.creator), cw);
        sc.expect_eq("attack: depositor wallet unchanged", sc.w.wallet_usdc(alice), aw);
        sc.expect_eq("attack: Core buffer unchanged", st.buffer(&sc.w), b0);

        // control: same two instructions, same addresses, imRec re-created FUNDED
        sc.w.alloc_at(rk.pubkey(), &st.im, bt::IM_RECEIPT_SIZE);
        let r = sc.w.send_as(&ixs, &[&ck, &ak, &arec, &rk]);
        sc.expect_ok("control: DepositJunior 100 + DepositSenior 50 with the funded imRec land", r);
        let c1 = st.cfg(&sc.w);
        sc.expect("control: junior and senior value credited", c1.jv > 0 && c1.sv == 50 * USDC, format!("jv {} sv {}", c1.jv, c1.sv));
    });
}
