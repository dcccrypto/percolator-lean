//! P2: the custody NFT moves to another wallet (Op 7, gift mode). Afterwards the new holder can trade, withdraw and close
//! the position (Core still sees the PDA as owner), and the old holder is refused 982 on every holder-gated op. A plain SPL
//! transfer of the frozen NFT account is refused (AccountFrozen 17), a matcher binding the seller made is cleared by the
//! transfer, and the PnL the position earned goes to whoever holds the NFT when it is closed.
//! Spec: "Instructions" (Op 7), N1, Frozen NFT, Sale binding, Gift; rows main:X0a-X0j, X1a-X1d, X3, K2-K6.
mod custody_common;
use custody_common::*;
use scenario_harness::addons::custody::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use solana_keypair::Keypair;
use solana_signer::Signer;

#[test]
fn custody_p2_transfer_new_owner_old_owner() {
    run("custody-p2-transfer", file!(), Expect::Pass, NEED, |sc| {
        let fx = traded(sc, MarketParams::default(), 500, 10 * POS_SCALE);
        let (st, m, alice, bob, carol, eve) = (CustodyStack { prog: fx.st.prog, cfg: fx.st.cfg }, fx.m, fx.alice, fx.bob, fx.carol, fx.eve);
        let p0 = fx.pos;
        let (ak, ck) = (sc.w.key(alice), sc.w.key(carol));

        // alice binds a matcher context while she holds the NFT; the transfer must clear it
        // funded (#392: the custody refuses to bind a 0-lamport / nonexistent context)
        let ctx = sc.w.alloc(&Keypair::new().pubkey(), 64);
        let h = st.holder_of(&sc.w, &p0, alice);
        let r = sc.w.send_users(&[ix_set_matcher(st.prog, &h, p0.pfl, Some(ctx))], &[alice]);
        sc.expect_ok("alice (holder) binds a matcher ctx", r);
        sc.expect_eq("matcherCtx bound", pfl_matcher_ctx(&sc.w, &p0.pfl), ctx);

        // a plain SPL transfer of the frozen NFT account is refused
        let carol_nft = st.fresh_nft_tok(&mut sc.w, &p0, &ck);
        let r = sc.w.send_users(&[ix_spl_transfer(p0.holder_tok, carol_nft, ak, 1)], &[alice]);
        sc.expect_err("plain SPL transfer of the frozen NFT is refused (AccountFrozen)", r, Some(spl_err::ACCOUNT_FROZEN));

        // price moves in the position's favour: custody long from 100 to 102
        sc.w.set_price(m, 102 * POS_SCALE);

        // a non-holder cannot move it
        let ek = sc.w.key(eve);
        let eve_nft = st.fresh_nft_tok(&mut sc.w, &p0, &ek);
        let he = Holder { holder: sc.w.key(eve), ..st.holder_of(&sc.w, &p0, alice) };
        let ix = ix_transfer(st.prog, &he, p0.pfl, p0.nft, eve_nft, sc.w.key(eve), &gift_commit(sc.w.slot() + 150));
        let r = sc.w.send_users(&[ix], &[eve]);
        sc.expect_err("eve cannot move alice's NFT through custody (notHolder 982)", r, Some(cerr::NOT_HOLDER));

        // ---- the gift: alice -> carol
        let slot = sc.w.slot();
        let mut pos = p0;
        let eq_pfl0 = equity(sc, &p0.pfl);
        let r = st.transfer(&mut sc.w, &mut pos, alice, carol, &gift_commit(slot + 150));
        sc.expect_ok("Op 7 gift alice -> carol", r);
        let (old, new) = (tok_view(&sc.w, &p0.holder_tok).unwrap(), tok_view(&sc.w, &pos.holder_tok).unwrap());
        sc.expect_eq("alice's old NFT account: amount 0, thawed", (old.amount, old.frozen), (0, false));
        sc.expect_eq("carol's NFT account: owner carol, amount 1, frozen", (new.owner, new.amount, new.frozen), (ck, 1, true));
        sc.expect_eq("NFT supply is still 1", mint_view(&sc.w, &p0.nft).supply, 1);
        sc.expect_eq("the Core owner is still the custody PDA", pfl_owner(&sc.w, &p0.pfl), p0.pda);
        sc.expect_eq("matcher binding cleared by the transfer", pfl_matcher_ctx(&sc.w, &p0.pfl), solana_address::Address::default());
        sc.expect_eq("the transfer did not touch the portfolio's equity", equity(sc, &p0.pfl), eq_pfl0);
        sc.expect_eq("the leg is still LONG 10", pfl_leg(&sc.w, &p0.pfl, m).map(|l| (l.0, l.1)), Some((SIDE_LONG, 10 * POS_SCALE)));

        // ---- the old holder is out of every holder-gated op (her token account is empty; she may also pass carol's account)
        let h_old = st.holder(&sc.w, &p0, ak, p0.holder_tok);
        let r = st.withdraw(&mut sc.w, &p0, &h_old, alice, alice, 1 * U);
        sc.expect_err("alice (old holder) Withdraw refused 982", r, Some(cerr::NOT_HOLDER));
        let r = st.trade(&mut sc.w, &p0, &h_old, alice, m, bob, SIDE_CUSTODY_LONG, TRADE_CLOSE, 10 * POS_SCALE);
        sc.expect_err("alice Trade (close) refused 982", r, Some(cerr::NOT_HOLDER));
        let r = st.close(&mut sc.w, &p0, &h_old, alice);
        sc.expect_err("alice Close refused 982", r, Some(cerr::NOT_HOLDER));
        let r = sc.w.send_users(&[ix_set_matcher(st.prog, &h_old, p0.pfl, Some(ctx))], &[alice]);
        sc.expect_err("alice re-bind of a matcher refused 982", r, Some(cerr::NOT_HOLDER));
        let h_borrow = st.holder(&sc.w, &p0, ak, pos.holder_tok);
        let r = st.withdraw(&mut sc.w, &p0, &h_borrow, alice, alice, 1 * U);
        sc.expect_err("alice with carol's NFT account (owner is carol) refused 982", r, Some(cerr::NOT_HOLDER));
        let r = sc.w.send_users(&[ix_transfer(st.prog, &h_old, p0.pfl, p0.nft, carol_nft, ck, &gift_commit(sc.w.slot() + 150))], &[alice, carol]);
        sc.expect_err("alice cannot transfer it again (982)", r, Some(cerr::NOT_HOLDER));
        let r = sc.w.send_users(&[ix_close_tok_ix(&p0.holder_tok, &ak)], &[alice]);
        sc.expect_ok("alice can reclaim the rent of her empty, thawed NFT account", r);
        sc.expect("alice's old token account is gone", tok_view(&sc.w, &p0.holder_tok).is_none(), "closed");

        // ---- the new holder: partial withdraw of free capital, then close the position and take everything out
        let eq0 = equity(sc, &pos.pfl);
        let wal0 = sc.w.wallet_usdc(carol);
        let h_new = st.holder_of(&sc.w, &pos, carol);
        let r = st.withdraw(&mut sc.w, &pos, &h_new, carol, carol, 100 * U);
        sc.expect_ok("carol withdraws 100 USDC of free capital", r);
        sc.expect_eq("carol's wallet +100", sc.w.wallet_usdc(carol) - wal0, 100 * U);
        sc.expect_eq("custody equity (free + locked) -100: the 0.5 USDC of extra margin the refresh locked is not a withdrawal", eq0 - equity(sc, &pos.pfl), 100 * U);
        let r = st.withdraw(&mut sc.w, &pos, &h_new, carol, carol, 10_000 * U);
        sc.expect_err("carol cannot withdraw more than the free capital (Core insufficientFunds)", r, Some(perr::INSUFFICIENT_FUNDS));
        let r = st.trade(&mut sc.w, &pos, &h_new, carol, m, bob, SIDE_CUSTODY_LONG, TRADE_CLOSE, 10 * POS_SCALE);
        sc.expect_ok("carol closes the position through custody", r);
        sc.expect("custody leg is gone", pfl_leg(&sc.w, &pos.pfl, m).is_none(), "flat");
        sc.expect_eq("OI is zero", (sc.w.mkt_u64(m, MKT_OI_LONG), sc.w.mkt_u64(m, MKT_OI_SHORT)), (0, 0));
        sc.expect_eq("bob (the short) paid the 20 USDC the long won: his equity is 3000 - 20", equity(sc, &sc.w.users[bob.0].pfl), 2_980 * U);
        // settle: refresh both flat sides so the PnL lands in capital, then withdraw all of it
        let _ = st.refresh(&mut sc.w, &pos, m);
        let cap = pfl_capital(&sc.w, &pos.pfl);
        sc.expect_eq("custody capital after the close = 500 - 100 + 20 (price 100 -> 102 on 10 units)", cap, 420 * U);
        let wal1 = sc.w.wallet_usdc(carol);
        let r = st.withdraw(&mut sc.w, &pos, &h_new, carol, carol, cap);
        sc.expect_ok("carol withdraws all remaining capital", r);
        sc.expect_eq("carol's wallet got exactly the capital", sc.w.wallet_usdc(carol) - wal1, 420 * U);
        sc.expect_eq("custody portfolio capital is 0", pfl_capital(&sc.w, &pos.pfl), 0);

        // ---- Close: NFT burned, record, portfolio and token account closed, rent to the holder
        let rent = lamports(&sc.w, &pos.pfl) + lamports(&sc.w, &pos.rec) + lamports(&sc.w, &pos.holder_tok);
        let sol0 = lamports(&sc.w, &ck);
        let r = st.close(&mut sc.w, &pos, &h_new, carol);
        sc.expect_ok("carol closes the custody position", r);
        sc.expect_eq("NFT supply 0", mint_view(&sc.w, &pos.nft).supply, 0);
        sc.expect("record, portfolio and NFT account are gone", lamports(&sc.w, &pos.rec) == 0 && lamports(&sc.w, &pos.pfl) == 0 && lamports(&sc.w, &pos.holder_tok) == 0, "closed");
        sc.expect_eq("carol received portfolio + record + token-account rent", lamports(&sc.w, &ck) - sol0, rent);
    });
}

/// SPL CloseAccount (opcode 9) of an empty token account to its owner.
fn ix_close_tok_ix(tok: &solana_address::Address, owner: &solana_address::Address) -> solana_instruction::Instruction {
    solana_instruction::Instruction {
        program_id: scenario_harness::core::TOKEN_PROGRAM_ID,
        accounts: vec![
            solana_instruction::AccountMeta::new(*tok, false),
            solana_instruction::AccountMeta::new(*owner, false),
            solana_instruction::AccountMeta::new_readonly(*owner, true),
        ],
        data: vec![9],
    }
}
