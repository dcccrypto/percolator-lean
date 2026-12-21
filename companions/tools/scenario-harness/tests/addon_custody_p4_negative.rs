//! P4: negative cases from the findings e2es, with the spec error codes. Each row is a refusal that must (a) carry the
//! exact custody / Core / SPL code, and (b) leave the world untouched (the invariants run after every landed tx; a refused
//! tx changes nothing, and the rows re-read the NFT / capital where it matters).
//! Rows follow `custody-e2e.ts` (O0*, O2*, T3*, X0*, K0, K1, K7) and `custody-findings*-e2e.ts` (find2:G*, find3:E*/W4, find4:M3,
//! find6:G3-G5, find6:Ku1, find9:LG6). Spec: Open checks, Frozen NFT, Op 7 destination and data, Sale commitment checks,
//! Gift, Priced sale (R-1), Close.
mod custody_common;
use custody_common::*;
use scenario_harness::addons::custody::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::Fail;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

/// Core `PErr.nonzeroState` (the Close of a portfolio that still has capital or a leg): 119.
const CORE_NONZERO_STATE: u32 = 119;

/// Expect a refusal whose builtin error text contains `needle` (no custom code).
fn expect_builtin(sc: &mut Scenario, name: &str, r: Result<scenario_harness::world::Sent, Fail>, needle: &str) {
    match r {
        Ok(_) => sc.expect(name, false, "transaction succeeded, expected a revert"),
        Err(f) => {
            let ok = f.code.is_none() && f.text.contains(needle);
            sc.expect(name, ok, format!("reverted with {:?} ({})", f.code, f.text))
        }
    }
}
fn spl_ix(data: Vec<u8>, accts: Vec<AccountMeta>) -> Instruction {
    Instruction { program_id: TOKEN_PROGRAM_ID, accounts: accts, data }
}

#[test]
fn custody_p4a_open_refusals() {
    run("custody-p4a-open-refusals", file!(), Expect::Pass, NEED, |sc| {
        let alice = sc.w.user("alice", 1_000);
        let eve = sc.w.user("eve", 1_000);
        let st = CustodyStack::deploy(&mut sc.w);
        let (ak, ek) = (sc.w.key(alice), sc.w.key(eve));
        let cases: Vec<(&str, OpenOpts, u32)> = vec![
            ("O0a mint authority is alice, not the PDA", OpenOpts { mint_auth: Some(ak), ..Default::default() }, cerr::BAD_MINT),
            ("O0b mint freeze authority is eve", OpenOpts { freeze: Some(Some(ek)), ..Default::default() }, cerr::BAD_MINT),
            ("O0c mint without a freeze authority", OpenOpts { freeze: Some(None), ..Default::default() }, cerr::BAD_MINT),
            ("O0d mint with 6 decimals", OpenOpts { decimals: 6, ..Default::default() }, cerr::BAD_MINT),
            ("O0e opener token account is eve's", OpenOpts { tok_owner: Some(ek), ..Default::default() }, cerr::BAD_TOKEN_ACCT),
        ];
        for (name, o, code) in cases {
            let pr = st.prepare(&mut sc.w, &ak, &o);
            let r = st.send_open(&mut sc.w, &pr, alice);
            sc.expect_err(name, r, Some(code));
        }
        // a Dex that is not the pinned one: 981; a Core that is not the pinned one: 980
        let pr = st.prepare(&mut sc.w, &ak, &OpenOpts::default());
        let fake_dex = sc.w.alloc(&sc.w.core.clone(), DEX_SIZE);
        let ix = ix_open(st.prog, pr.rec, ak, sc.w.core, pr.pda, fake_dex, pr.pfl, pr.nft, pr.tok, st.cfg, pr.bump);
        let (rk, kp) = (pr.rec_kp.insecure_clone(), sc.w.users[alice.0].kp.insecure_clone());
        let r = sc.w.send_as(&[ix], &[&rk, &kp]);
        sc.expect_err("O0h a Dex that is not the pinned one", r, Some(cerr::DEX_MISMATCH));
        let other_prog = sc.w.load("feed_relay");
        let ix = ix_open(st.prog, pr.rec, ak, other_prog, pr.pda, sc.w.dex, pr.pfl, pr.nft, pr.tok, st.cfg, pr.bump);
        let r = sc.w.send_as(&[ix], &[&rk, &kp]);
        sc.expect_err("O0i an executable that is not the pinned Core", r, Some(cerr::PROG_MISMATCH));
        // PDA of another record: 984
        let pr2 = st.prepare(&mut sc.w, &ak, &OpenOpts::default());
        let ix = ix_open(st.prog, pr.rec, ak, sc.w.core, pr2.pda, sc.w.dex, pr.pfl, pr.nft, pr.tok, st.cfg, pr.bump);
        let r = sc.w.send_as(&[ix], &[&rk, &kp]);
        sc.expect_err("O0f custody PDA derived from another record", r, Some(cerr::BAD_PDA));
        // the opener must sign (builtin MissingRequiredSignature)
        let mut ix = ix_open(st.prog, pr.rec, ak, sc.w.core, pr.pda, sc.w.dex, pr.pfl, pr.nft, pr.tok, st.cfg, pr.bump);
        ix.accounts[1].is_signer = false;
        let r = sc.w.send_as(&[ix], &[&rk]);
        expect_builtin(sc, "O0k opener not flagged as signer", r, "MissingRequiredSignature");
        // eve initialises the portfolio first (front-run): Core's InitPortfolio refuses inside Open
        let ix = ix_init_portfolio(sc.w.core, sc.w.dex, pr.pfl, ek);
        sc.w.send_users(&[ix], &[eve]).unwrap();
        let r = st.send_open(&mut sc.w, &pr, alice).map(|_| scenario_harness::world::Sent::default());
        expect_builtin(sc, "O0j portfolio already initialised by another key", r, "AccountAlreadyInitialized");
        // all of that left no custody portfolio behind
        sc.expect_eq("no refused Open registered a portfolio", sc.w.extra_portfolios.len(), 0);
        // a good Open still works, and Open on the SAME record again is refused
        let good = st.prepare(&mut sc.w, &ak, &OpenOpts::default());
        let pos = st.send_open(&mut sc.w, &good, alice);
        sc.expect("a clean Open lands", pos.is_ok(), format!("{:?}", pos.as_ref().err().map(|e| e.text.clone())));
        let again = st.prepare(&mut sc.w, &ak, &OpenOpts::default());
        let ix = ix_open(st.prog, good.rec, ak, sc.w.core, good.pda, sc.w.dex, again.pfl, again.nft, again.tok, st.cfg, good.bump);
        let (gk, kp) = (good.rec_kp.insecure_clone(), sc.w.users[alice.0].kp.insecure_clone());
        let r = sc.w.send_as(&[ix], &[&gk, &kp]);
        expect_builtin(sc, "O2d Open on an already-initialised record (double mint of a position)", r, "AccountAlreadyInitialized");
        sc.expect_eq("still exactly one NFT of the first position", mint_view(&sc.w, &good.nft).supply, 1);
        sc.expect_eq("the second NFT mint stayed at supply 0", mint_view(&sc.w, &again.nft).supply, 0);
    });
}

#[test]
fn custody_p4b_holder_gate_refusals() {
    run("custody-p4b-holder-gate", file!(), Expect::Pass, NEED, |sc| {
        let fx = traded(sc, MarketParams::default(), 500, 10 * POS_SCALE);
        let (st, m, alice, bob, eve) = (CustodyStack { prog: fx.st.prog, cfg: fx.st.cfg }, fx.m, fx.alice, fx.bob, fx.eve);
        let p = fx.pos;
        let ek = sc.w.key(eve);
        let ak = sc.w.key(alice);
        let pos2 = st.open(&mut sc.w, alice).unwrap();
        let cap0 = equity(sc, &p.pfl);
        let nft_before = tok_view(&sc.w, &p.holder_tok);

        // eve signs as holder with alice's token account (owner mismatch)
        let h = Holder { holder: ek, ..st.holder_of(&sc.w, &p, alice) };
        let r = st.trade(&mut sc.w, &p, &h, eve, m, bob, SIDE_CUSTODY_LONG, TRADE_CLOSE, 10 * POS_SCALE);
        sc.expect_err("T3a eve with alice's token account: 982", r, Some(cerr::NOT_HOLDER));
        // eve's own empty NFT-mint account
        let eve_empty = st.fresh_nft_tok(&mut sc.w, &p, &ek);
        let h = st.holder(&sc.w, &p, ek, eve_empty);
        let r = st.trade(&mut sc.w, &p, &h, eve, m, bob, SIDE_CUSTODY_LONG, TRADE_CLOSE, 10 * POS_SCALE);
        sc.expect_err("T3b eve's empty (amount 0, unfrozen) NFT account: 982", r, Some(cerr::NOT_HOLDER));
        // eve's USDC account (amount > 0, wrong mint)
        let eve_usdc = sc.w.users[eve.0].tok;
        let h = st.holder(&sc.w, &p, ek, eve_usdc);
        let r = st.withdraw(&mut sc.w, &p, &h, eve, eve, 1);
        sc.expect_err("T3c eve's USDC account as the holder account: 982", r, Some(cerr::NOT_HOLDER));
        // position #2's NFT used for position #1
        let h = st.holder(&sc.w, &p, ak, pos2.holder_tok);
        let r = st.withdraw(&mut sc.w, &p, &h, alice, alice, 1);
        sc.expect_err("T3d alice's NFT #2 for position #1: 982", r, Some(cerr::NOT_HOLDER));
        // holder passes another portfolio in the custody slot
        let wrong_pfl = Position { pfl: pos2.pfl, ..p };
        let h = st.holder_of(&sc.w, &p, alice);
        let r = st.trade(&mut sc.w, &wrong_pfl, &h, alice, m, bob, SIDE_CUSTODY_LONG, TRADE_CLOSE, 10 * POS_SCALE);
        sc.expect_err("T3e the portfolio is not the record's: 985", r, Some(cerr::PFL_MISMATCH));
        let r = st.withdraw(&mut sc.w, &wrong_pfl, &h, alice, alice, 1);
        sc.expect_err("T3e' Withdraw with another portfolio: 985", r, Some(cerr::PFL_MISMATCH));
        // custody PDA of record #2 with record #1
        let h = Holder { pda: pos2.pda, ..st.holder_of(&sc.w, &p, alice) };
        let r = st.withdraw(&mut sc.w, &p, &h, alice, alice, 1);
        sc.expect_err("T3g wrong custody PDA: 984", r, Some(cerr::BAD_PDA));
        // the holder must sign (builtin)
        let h = st.holder_of(&sc.w, &p, alice);
        let mut ix = ix_withdraw(st.prog, &h, sc.w.dex, p.pfl, sc.w.users[alice.0].tok, sc.w.mint, sc.w.vault, 1, &[]);
        ix.accounts[1].is_signer = false;
        let r = sc.w.send_as(&[ix], &[]);
        expect_builtin(sc, "T3h holder not flagged as signer", r, "MissingRequiredSignature");
        // bad side byte
        let ix = ix_trade_custody(st.prog, &h, sc.w.dex, sc.w.mkt(m), p.pfl, sc.w.users[bob.0].pfl, sc.w.key(bob), 2, TRADE_CLOSE, 10 * POS_SCALE, 0);
        let r = sc.w.send_users(&[ix], &[alice, bob]);
        sc.expect_err("T4 trade side 2: badSide 988", r, Some(cerr::BAD_SIDE));
        // Core's own gates still apply through custody
        let r = st.withdraw(&mut sc.w, &p, &h, alice, alice, 10_000 * U);
        sc.expect_err("X5 withdraw above the free capital: Core insufficientFunds 108", r, Some(perr::INSUFFICIENT_FUNDS));
        let ix = ix_withdraw(st.prog, &h, sc.w.dex, p.pfl, sc.w.users[alice.0].tok, sc.w.mint, sc.w.vault, 10 * U, &[]);
        let r = sc.w.send_users(&[ix], &[alice]);
        sc.expect_err("X2 withdraw with a stale leg (no same-slot refresh): Core 122 still applies through custody", r, Some(perr::STALE_PORTFOLIO_LEG));
        // Close with an open position: Core refuses, the NFT survives
        let r = st.close(&mut sc.w, &p, &h, alice);
        sc.expect_err("K0 Close with capital and an open leg: Core nonzeroState 119", r, Some(CORE_NONZERO_STATE));
        sc.expect("the failed Close left the NFT, record and portfolio", tok_view(&sc.w, &p.holder_tok) == nft_before && lamports(&sc.w, &p.rec) > 0 && lamports(&sc.w, &p.pfl) > 0, "intact");
        sc.expect_eq("nothing changed in the custody portfolio through all those refusals", equity(sc, &p.pfl), cap0);
        // Frozen NFT: every plain SPL path on the frozen account is refused 17
        let bk0 = sc.w.key(bob);
        let bt = st.fresh_nft_tok(&mut sc.w, &p, &bk0);
        let r = sc.w.send_users(&[ix_spl_transfer(p.holder_tok, bt, ak, 1)], &[alice]);
        sc.expect_err("X0a plain SPL Transfer of the frozen NFT: 17", r, Some(spl_err::ACCOUNT_FROZEN));
        let mut d = vec![8u8];
        d.extend_from_slice(&1u64.to_le_bytes());
        let r = sc.w.send_users(&[spl_ix(d, vec![AccountMeta::new(p.holder_tok, false), AccountMeta::new(p.nft, false), AccountMeta::new_readonly(ak, true)])], &[alice]);
        sc.expect_err("X0b Burn of the frozen NFT outside Close: 17", r, Some(spl_err::ACCOUNT_FROZEN));
        let mut d = vec![4u8];
        d.extend_from_slice(&1u64.to_le_bytes());
        let r = sc.w.send_users(&[spl_ix(d, vec![AccountMeta::new(p.holder_tok, false), AccountMeta::new_readonly(ek, false), AccountMeta::new_readonly(ak, true)])], &[alice]);
        sc.expect_err("X0c Approve on the frozen NFT account: 17", r, Some(spl_err::ACCOUNT_FROZEN));
        let mut d = vec![6u8, 2, 1];
        d.extend_from_slice(bob_key(sc, bob).as_ref());
        let r = sc.w.send_users(&[spl_ix(d, vec![AccountMeta::new(p.holder_tok, false), AccountMeta::new_readonly(ak, true)])], &[alice]);
        sc.expect_err("X0d SetAuthority(AccountOwner) on the frozen NFT account: 17", r, Some(spl_err::ACCOUNT_FROZEN));
        let r = sc.w.send_users(&[ix_spl_set_mint_authority(p.nft, ak, Some(ak))], &[alice]);
        sc.expect_err("O2b the mint authority cannot be re-created: FixedSupply 5", r, Some(spl_err::FIXED_SUPPLY));
        sc.expect_eq("NFT supply is 1", mint_view(&sc.w, &p.nft).supply, 1);
        sc.expect_eq("alice still holds the NFT", tok_view(&sc.w, &p.holder_tok), nft_before);
    });
}
fn bob_key(sc: &Scenario, b: scenario_harness::world::UserId) -> Address {
    sc.w.key(b)
}

#[test]
fn custody_p4c_sale_commitment_refusals() {
    run("custody-p4c-sale-commitment", file!(), Expect::Pass, NEED, |sc| {
        let fx = traded(sc, MarketParams::default(), 500, 10 * POS_SCALE);
        let m2 = sc.w.market(MarketParams::default());
        let (st, m, alice, carol, eve) = (CustodyStack { prog: fx.st.prog, cfg: fx.st.cfg }, fx.m, fx.alice, fx.carol, fx.eve);
        let mut pos = fx.pos;
        let (ak, ck) = (sc.w.key(alice), sc.w.key(carol));
        let tok0 = pos.holder_tok;
        let h = st.holder_of(&sc.w, &pos, alice);
        let dest = st.fresh_nft_tok(&mut sc.w, &pos, &ck);
        let good = priced_commit(&sc.w, &pos.pfl, 0, 1_000, 150);
        let send = |sc: &mut Scenario, ixs: Vec<Instruction>| sc.w.send_users(&ixs, &[alice, carol]);
        let held = |sc: &Scenario| tok_view(&sc.w, &tok0).map(|t| (t.amount, t.frozen));

        // data length: 56 B, and 57 + 17 n + 1
        let mut ix = ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &good);
        ix.data.pop();
        let r = send(sc, vec![ix]);
        sc.expect_err("G2 Op 7 data one byte short: 987", r, Some(cerr::BAD_PARAMS));
        // fewer commitments than active legs (gift-length data on a one-leg portfolio is a priced shape with n = 0): 987
        let mut few = good.clone();
        few.legs.clear();
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &few)]);
        sc.expect_err("LG6 0 commitments for 1 active leg: 987", r, Some(cerr::BAD_PARAMS));
        // deadline in the past
        let mut late = good.clone();
        late.deadline_slot = sc.w.slot() - 1;
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &late)]);
        sc.expect_err("E1 deadline already passed: 994", r, Some(cerr::SALE_EXPIRED));
        // Op 7 not the last instruction
        let tail = ix_spl_transfer(sc.w.users[carol.0].tok, sc.w.users[alice.0].tok, ck, 0);
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &good), tail]);
        sc.expect_err("W4 an instruction after Op 7: 995", r, Some(cerr::NOT_LAST_IX));
        // destination account is not an NFT-mint account (carol's USDC account)
        let usdc = sc.w.users[carol.0].tok;
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, usdc, ck, &good)]);
        sc.expect_err("X0g destination is a USDC account: 986", r, Some(cerr::BAD_TOKEN_ACCT));
        // destination owner is not the signer-owner of destTok (eve passed as destOwner, signing)
        let ek = sc.w.key(eve);
        let r = sc.w.send_users(&[ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ek, &good)], &[alice, eve]);
        sc.expect_err("D2 destTok is carol's but eve is passed as owner: 986", r, Some(cerr::BAD_TOKEN_ACCT));
        // destination owner does not sign (builtin)
        let mut ix = ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &good);
        ix.accounts[9].is_signer = false;
        let r = sc.w.send_users(&[ix], &[alice]);
        expect_builtin(sc, "D2b destination owner does not sign", r, "MissingRequiredSignature");
        // destination with a pre-existing balance is not fresh
        let busy = Keypair::new().pubkey();
        let mut img = token_acct_image(&pos.nft, &ck, 0);
        img[72..76].copy_from_slice(&1u32.to_le_bytes()); // a delegate is set
        img[76..108].copy_from_slice(sc.w.key(eve).as_ref());
        sc.w.set_data(&busy, &TOKEN_PROGRAM_ID, img);
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, busy, ck, &good)]);
        sc.expect_err("D4 destination token account has a delegate: 986", r, Some(cerr::BAD_TOKEN_ACCT));
        // a market that is not the leg's
        let mut wm = good.clone();
        wm.legs[0].market = sc.w.mkt(m2);
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &wm)]);
        sc.expect_err("M3 leg market is not the leg's market: 996", r, Some(cerr::LEG_MARKET_MISMATCH));
        // committed status differs
        let mut ws = good.clone();
        ws.legs[0].status = 1;
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &ws)]);
        sc.expect_err("M5 committed market status differs: 997", r, Some(cerr::VALUE_DRIFT));
        // K-drop above maxValueDrop: commit a K above the market's (the market K has not moved), maxValueDrop 0
        let mut wk = good.clone();
        wk.legs[0].k += 10 * K_SCALE * POS_SCALE; // 10 * 1e10 / (rawBasis 10e6 * ...) -> cost > 0
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &wk)]);
        sc.expect_err("O1 committed K above the market's, maxValueDrop 0: 997", r, Some(cerr::VALUE_DRIFT));
        // ... and the same K-drop is accepted when maxValueDrop covers it (cost = ceil(10e6 * dK / 1e10) = 10e6 * 1e11 / 1e10 = 100e6)
        let mut wk2 = wk.clone();
        wk2.max_value_drop = 100 * U;
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &wk2)]);
        sc.expect_ok("O2 the same K-drop with maxValueDrop = its cost (100 USDC): lands", r);
        sc.expect_eq("seller no longer holds the NFT after O2", held(sc), Some((0, false)));
        pos.holder_tok = dest;
        // ---- the NFT is carol's now; sell back to alice to continue (gift)
        let slot = sc.w.slot();
        let r = st.transfer(&mut sc.w, &mut pos, carol, alice, &gift_commit(slot + 150));
        sc.expect_ok("gift back to alice", r);
        let tok1 = pos.holder_tok;
        let h = st.holder_of(&sc.w, &pos, alice);
        let dest = st.fresh_nft_tok(&mut sc.w, &pos, &ck);
        // mark moved beyond maxMarkMove 0 between commit and landing
        let c0 = priced_commit(&sc.w, &pos.pfl, U64_MAX, 0, 1_000);
        sc.w.set_price(m, 100 * POS_SCALE + 50_000); // +0.05
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &c0)]);
        sc.expect_err("Ku1 mark moved with maxMarkMove 0: 997", r, Some(cerr::VALUE_DRIFT));
        // a refresh / outsider deposit between snapshot and landing changes the bytes: 993 (R-1)
        let c1 = priced_commit(&sc.w, &pos.pfl, U64_MAX, U64_MAX, 1_000);
        let r = st.deposit(&mut sc.w, &pos, eve, 1);
        sc.expect_ok("eve (outsider) deposits 1 USDC into the custody portfolio", r);
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &c1)]);
        sc.expect_err("G2 outsider's 1-unit deposit between snapshot and landing: 993 (disclosed R-1)", r, Some(cerr::SNAPSHOT_MISMATCH));
        // gift-shaped data that is not a gift: zero snapshot with maxMarkMove 0
        let mut ng = gift_commit(sc.w.slot() + 100);
        ng.max_mark_move = 0;
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &ng)]);
        sc.expect_err("G3a zero snapshot with maxMarkMove 0 is not a gift: 993", r, Some(cerr::SNAPSHOT_MISMATCH));
        let mut ng = gift_commit(sc.w.slot() + 100);
        ng.legs = good.legs.clone();
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &ng)]);
        sc.expect_err("G5 zero snapshot with a leg commitment is not a gift: 993", r, Some(cerr::SNAPSHOT_MISMATCH));
        // gift deadline
        let mut gd = gift_commit(sc.w.slot() - 1);
        gd.legs = vec![];
        let r = send(sc, vec![ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &gd)]);
        sc.expect_err("G6 gift past its deadline: 994", r, Some(cerr::SALE_EXPIRED));
        sc.expect_eq("after all the refusals alice still holds the NFT in her account", tok_view(&sc.w, &tok1).map(|t| (t.amount, t.frozen)), Some((1, true)));
    });
}

#[test]
fn custody_p4d_closed_position() {
    run("custody-p4d-closed-position", file!(), Expect::Pass, NEED, |sc| {
        let fx = opened(sc, MarketParams::default());
        let (st, alice, carol) = (CustodyStack { prog: fx.st.prog, cfg: fx.st.cfg }, fx.alice, fx.carol);
        let p = fx.pos;
        let h = st.holder_of(&sc.w, &p, alice);
        let sol0 = lamports(&sc.w, &sc.w.key(alice));
        let rent = lamports(&sc.w, &p.pfl) + lamports(&sc.w, &p.rec) + lamports(&sc.w, &p.holder_tok);
        let r = st.close(&mut sc.w, &p, &h, alice);
        sc.expect_ok("Close of an empty position", r);
        sc.expect_eq("NFT burned (supply 0), rent to the holder", (mint_view(&sc.w, &p.nft).supply, lamports(&sc.w, &sc.w.key(alice)) - sol0), (0, rent));
        // every op through the dead record is refused by the runtime (the record is System-owned now)
        let atok = sc.w.users[alice.0].tok;
        let ix = ix_withdraw(st.prog, &h, sc.w.dex, p.pfl, atok, sc.w.mint, sc.w.vault, 1, &[]);
        let r = sc.w.send_users(&[ix], &[alice]);
        expect_builtin(sc, "K7 Withdraw through a closed record", r, "IllegalOwner");
        let r = st.close(&mut sc.w, &p, &h, alice);
        expect_builtin(sc, "K7b second Close", r, "IllegalOwner");
        let ck = sc.w.key(carol);
        let dest = Keypair::new().pubkey();
        sc.w.set_data(&dest, &TOKEN_PROGRAM_ID, token_acct_image(&p.nft, &ck, 0));
        let r = sc.w.send_users(&[ix_transfer(st.prog, &h, p.pfl, p.nft, dest, ck, &gift_commit(sc.w.slot() + 100))], &[alice, carol]);
        expect_builtin(sc, "K7c Transfer of a closed position", r, "IllegalOwner");
        let r = sc.w.send_users(&[ix_set_matcher(st.prog, &h, p.pfl, None)], &[alice]);
        expect_builtin(sc, "K7d SetMatcher of a closed position", r, "IllegalOwner");
        let ak = sc.w.key(alice);
        let r = sc.w.send_users(&[ix_spl_mint_to(p.nft, dest, ak, 1)], &[alice]);
        sc.expect_err("the NFT mint cannot be minted again (FixedSupply)", r, Some(spl_err::FIXED_SUPPLY));
    });
}
