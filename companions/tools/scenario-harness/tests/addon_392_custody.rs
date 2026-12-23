//! #392 in OUR PositionCustody: `Open` must refuse a `crec` (the custody record) and a `portfolio` (the fresh Core portfolio that
//! Core Op 5 initialises by CPI) holding 0 lamports, and `SetMatcher` must refuse a `matcherCtx` holding 0 lamports (checked
//! before the Core bind CPI). A zero-lamport record/portfolio/context is deleted at the end of the transaction while the NFT,
//! the frozen holder account and the Core binding stay behind. Red-first: on the pre-fix ELF (`df831cf6`) all three are accepted.
mod custody_common;
mod ghost_common;
use custody_common::*;
use ghost_common::*;
use scenario_harness::addons::custody::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::UserId;
use solana_account::Account;
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

/// The fresh accounts of one Open like `CustodyStack::prepare`, but `rec` and `pfl` are NOT allocated (the caller allocates them
/// funded or as ghosts). The NFT mint / opener token account are funded.
fn prep(sc: &mut Scenario, st: &CustodyStack, opener: &Address) -> (Prepared, Keypair) {
    let w = &mut sc.w;
    let rec_kp = Keypair::new();
    let rec = rec_kp.pubkey();
    let (pda, bump) = derive_custody_pda(&st.prog, &rec);
    let pfl_kp = Keypair::new();
    let pfl = pfl_kp.pubkey();
    let nft = Keypair::new().pubkey();
    w.svm
        .set_account(nft, Account { lamports: 10_000_000, data: mint_image(0, 0, Some(&pda), Some(&pda)), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 })
        .unwrap();
    let tok = Keypair::new().pubkey();
    w.svm
        .set_account(tok, Account { lamports: 10_000_000, data: token_acct_image(&nft, opener, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 })
        .unwrap();
    (Prepared { rec, rec_kp: std::rc::Rc::new(rec_kp), pda, bump, pfl, nft, tok }, pfl_kp)
}

fn open_ix(sc: &Scenario, st: &CustodyStack, pr: &Prepared, opener: UserId) -> solana_instruction::Instruction {
    ix_open(st.prog, pr.rec, sc.w.key(opener), sc.w.core, pr.pda, sc.w.dex, pr.pfl, pr.nft, pr.tok, st.cfg, pr.bump)
}

#[test]
fn addon_392_custody_unfunded_records() {
    run("addon-392-custody", file!(), Expect::Pass, NEED, |sc| {
        let _m = sc.w.market(MarketParams::default());
        let alice = sc.w.user("alice", 10_000);
        let st = CustodyStack::deploy(&mut sc.w);
        let core = sc.w.core;
        let ak = sc.w.key(alice);
        let akp = sc.w.users[alice.0].kp.insecure_clone();

        // ---- Open, ghost crec (portfolio funded) ----
        let (pr, pfl_kp) = prep(sc, &st, &ak);
        sc.w.alloc_at(pr.pfl, &core, PFL_SIZE);
        let ix = open_ix(sc, &st, &pr, alice);
        let rec_kp = pr.rec_kp.insecure_clone();
        expect_ghost_refused(sc, "Open: unfunded crec is refused (AccountNotRentExempt at Open)", &[(&rec_kp, st.prog, CUSTODY_REC_SIZE)], vec![ix], &[&akp]);
        sc.expect("Open ghost crec: the record does not exist afterwards", sc.w.svm.get_account(&pr.rec).is_none(), String::new());
        sc.expect_eq("Open ghost crec: no NFT was minted", mint_view(&sc.w, &pr.nft).supply, 0);
        let _ = pfl_kp;

        // ---- Open, ghost portfolio (crec funded) ----
        let (pr, pfl_kp) = prep(sc, &st, &ak);
        sc.w.alloc_at(pr.rec, &st.prog, CUSTODY_REC_SIZE);
        let ix = open_ix(sc, &st, &pr, alice);
        let rec_kp = pr.rec_kp.insecure_clone();
        expect_ghost_refused(sc, "Open: unfunded portfolio is refused (AccountNotRentExempt at Open, before the Core Op 5 CPI)", &[(&pfl_kp, core, PFL_SIZE)], vec![ix], &[&rec_kp, &akp]);
        sc.expect("Open ghost portfolio: the portfolio does not exist afterwards", sc.w.svm.get_account(&pr.pfl).is_none(), String::new());
        sc.expect("Open ghost portfolio: crec stays uninitialised", sc.w.svm.get_account(&pr.rec).map(|a| a.data.iter().all(|b| *b == 0)).unwrap_or(true), String::new());
        sc.expect_eq("Open ghost portfolio: no NFT was minted", mint_view(&sc.w, &pr.nft).supply, 0);

        // ---- control: the same Open with both accounts funded lands ----
        let (pr, _k) = prep(sc, &st, &ak);
        sc.w.alloc_at(pr.rec, &st.prog, CUSTODY_REC_SIZE);
        sc.w.alloc_at(pr.pfl, &core, PFL_SIZE);
        let r = st.send_open(&mut sc.w, &pr, alice);
        sc.expect("Open control: funded crec + funded portfolio open", r.is_ok(), format!("{:?}", r.as_ref().err().map(|e| (&e.text, &e.logs))));
        let pos = r.expect("control Open");

        // ---- SetMatcher, ghost matcherCtx ----
        let h = st.holder_of(&sc.w, &pos, alice);
        let ctx_kp = Keypair::new();
        let other_prog = Keypair::new().pubkey();
        let ix = ix_set_matcher(st.prog, &h, pos.pfl, Some(ctx_kp.pubkey()));
        expect_ghost_refused(sc, "SetMatcher: unfunded matcherCtx is refused (AccountNotRentExempt at SetMatcher, before the Core bind CPI)", &[(&ctx_kp, other_prog, 16)], vec![ix], &[&akp]);
        sc.expect_eq("SetMatcher ghost ctx: nothing bound on the portfolio", pfl_matcher_ctx(&sc.w, &pos.pfl), Address::default());
        sc.expect("SetMatcher ghost ctx: the context does not exist afterwards", sc.w.svm.get_account(&ctx_kp.pubkey()).is_none(), String::new());

        // control: same instruction with a funded context of the same owner / size binds
        let ctx_ok = Keypair::new().pubkey();
        sc.w.alloc_at(ctx_ok, &other_prog, 16);
        let r = sc.w.send_users(&[ix_set_matcher(st.prog, &h, pos.pfl, Some(ctx_ok))], &[alice]);
        sc.expect_ok("SetMatcher control: funded matcherCtx binds", r);
        sc.expect_eq("SetMatcher control: the context is bound", pfl_matcher_ctx(&sc.w, &pos.pfl), ctx_ok);
    });
}
