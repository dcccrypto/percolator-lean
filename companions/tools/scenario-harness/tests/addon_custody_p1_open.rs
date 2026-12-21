//! P1: a trader opens a Core position through PositionCustody. Custody creates the Core portfolio with the custody PDA as
//! its owner, mints one NFT (supply 1, no mint authority, frozen holder account) to the trader, and the trader's collateral
//! and position live in that portfolio. Core's own owner gate keeps the trader's wallet out; conservation is exact because
//! the custody portfolio is registered with the World (`extra_portfolios`).
//! Spec: nft-custody-spec.md "Purpose", "Instructions" (Open), N1-N3 and main:O1a / O1b / D1 / T1 / T2.
mod custody_common;
use custody_common::*;
use scenario_harness::addons::custody::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn custody_p1_open_and_trade() {
    run("custody-p1-open-and-trade", file!(), Expect::Pass, NEED, |sc| {
        let fx = opened(sc, MarketParams::default());
        let p = fx.pos;
        let pda = p.pda;
        // ---- Open: the portfolio belongs to the custody PDA, the record binds everything, the NFT is locked at supply 1
        let rec = parse_rec(&sc.w.svm.get_account(&p.rec).unwrap().data);
        sc.expect(
            "record binds core, dex, portfolio and NFT mint",
            rec.as_ref().map(|r| r.percolator == sc.w.core && r.dex == sc.w.dex && r.portfolio == p.pfl && r.nft_mint == p.nft && r.bump == p.bump).unwrap_or(false),
            format!("{rec:?}"),
        );
        sc.expect_eq("Core portfolio owner is the custody PDA", pfl_owner(&sc.w, &p.pfl), pda);
        sc.expect("the PDA is not the trader's wallet", pda != sc.w.key(fx.alice), "pda != alice");
        let mv = mint_view(&sc.w, &p.nft);
        sc.expect_eq("NFT supply 1, decimals 0, no mint authority, freeze authority = custody PDA", (mv.supply, mv.decimals, mv.mint_authority, mv.freeze_authority), (1, 0, None, Some(pda)));
        let tv = tok_view(&sc.w, &p.holder_tok).unwrap();
        sc.expect_eq("alice holds the NFT in a frozen account", (tv.owner, tv.amount, tv.frozen), (sc.w.key(fx.alice), 1, true));
        sc.expect("the custody portfolio is registered with the World", sc.w.extra_portfolios.contains(&p.pfl), "extra_portfolios");
        let ak0 = sc.w.key(fx.alice);
        let spare = fx.st.fresh_nft_tok(&mut sc.w, &p, &ak0);
        let r = sc.w.send_users(&[ix_spl_mint_to(p.nft, spare, ak0, 1)], &[fx.alice]);
        sc.expect_err("second MintTo on the NFT mint is refused (FixedSupply)", r, Some(spl_err::FIXED_SUPPLY));

        // ---- the trader funds the custody portfolio (Core Op 6: permissionless, the depositor's wallet pays)
        let wal0 = sc.w.wallet_usdc(fx.alice);
        let c0 = sc.w.dex_u64(DEX_TOTAL_CAPITAL);
        let r = fx.st.deposit(&mut sc.w, &p, fx.alice, 500);
        sc.expect_ok("alice deposits 500 USDC into the custody portfolio", r);
        sc.expect_eq("alice's wallet paid exactly 500", wal0 - sc.w.wallet_usdc(fx.alice), 500 * U);
        sc.expect_eq("custody portfolio capital is 500", pfl_capital(&sc.w, &p.pfl), 500 * U);
        sc.expect_eq("Core total capital grew by 500", sc.w.dex_u64(DEX_TOTAL_CAPITAL) - c0, 500 * U);
        sc.expect_eq("alice's own Core portfolio holds nothing", sc.w.capital(fx.alice), 0);

        // ---- the trader's wallet cannot trade the custody portfolio directly: Core compares the signer with the owner (the PDA)
        let (ak, bk, bpfl) = (sc.w.key(fx.alice), sc.w.key(fx.bob), sc.w.users[fx.bob.0].pfl);
        let direct = ix_trade(sc.w.core, sc.w.dex, sc.w.mkt(fx.m), p.pfl, ak, bpfl, bk, TRADE_OPEN, 10 * POS_SCALE, 0);
        let r = sc.w.send_users(&[direct], &[fx.alice, fx.bob]);
        sc.expect_err("alice's wallet cannot call Core Trade on the custody portfolio (owner is the PDA)", r, Some(CORE_OWNER_MISMATCH));
        let atok = sc.w.users[fx.alice.0].tok;
        let direct_w = ix_collateral(sc.w.core, sc.w.dex, p.pfl, ak, atok, sc.w.mint, sc.w.vault, 1, true);
        let r = sc.w.send_users(&[direct_w], &[fx.alice]);
        sc.expect_err("alice's wallet cannot call Core Withdraw on the custody portfolio", r, Some(CORE_OWNER_MISMATCH));

        // ---- the position: custody long 10 at $100 through custody Op 2, bob short
        let eq_before = equity(sc, &p.pfl) + equity(sc, &sc.w.users[fx.bob.0].pfl);
        let tot_before = quote_total(&sc.w);
        let h = fx.st.holder_of(&sc.w, &p, fx.alice);
        let r = fx.st.trade(&mut sc.w, &p, &h, fx.alice, fx.m, fx.bob, SIDE_CUSTODY_LONG, TRADE_OPEN, 10 * POS_SCALE);
        sc.expect_ok("custody Trade: custody portfolio long 10 vs bob", r);
        sc.expect_eq("custody portfolio leg is LONG 10", pfl_leg(&sc.w, &p.pfl, fx.m).map(|l| (l.0, l.1)), Some((SIDE_LONG, 10 * POS_SCALE)));
        sc.expect_eq("bob is SHORT 10", sc.w.leg(fx.bob, fx.m).map(|l| (l.side, l.raw_basis)), Some((SIDE_SHORT, 10 * POS_SCALE)));
        sc.expect("alice's own portfolio has no leg: the leg is owned by custody", sc.w.leg(fx.alice, fx.m).is_none(), "alice leg none");
        sc.expect_eq("market OI long == short == 10", (sc.w.mkt_u64(fx.m, MKT_OI_LONG), sc.w.mkt_u64(fx.m, MKT_OI_SHORT)), (10 * POS_SCALE, 10 * POS_SCALE));
        let eq_after = equity(sc, &p.pfl) + equity(sc, &sc.w.users[fx.bob.0].pfl);
        sc.expect_eq("fee-free market: equity of the two portfolios is unchanged by the trade", eq_after, eq_before);
        sc.expect_eq("every quote token is still somewhere (wallets + vault)", quote_total(&sc.w), tot_before);
        sc.expect("margin is locked on the custody leg", sc.w.read_u64(&p.pfl, PFL_TOTAL_LOCKED_MM) > 0, format!("locked {}", sc.w.read_u64(&p.pfl, PFL_TOTAL_LOCKED_MM)));
        sc.expect_eq("the NFT stayed with alice through the trade", tok_view(&sc.w, &p.holder_tok).map(|t| (t.amount, t.frozen)), Some((1, true)));
        // control: the exact-sum invariant really counts the custody portfolio (unregistered it would be reported)
        let saved = std::mem::take(&mut sc.w.extra_portfolios);
        let without = sc.w.invariant_violations();
        sc.w.extra_portfolios = saved;
        sc.expect("control: without the registration the sum of portfolios != C is detected", without.iter().any(|v| v.contains("Σ portfolio")), format!("{without:?}"));
        sc.expect_eq("with the registration the invariants are clean", sc.w.invariant_violations().len(), 0);
        sc.w.trace_state("P1 after open + trade", fx.m, &[fx.bob]);
    });
}
