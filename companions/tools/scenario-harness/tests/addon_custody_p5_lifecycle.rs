//! P5: what happens to a custody position when its market is wound down or the position is liquidated. Custody gives no
//! protection and no obstacle: Core's permissionless ops (Op 12 liquidation, Op 14 wind-down, Op 13 ClearDeadLeg, Op 16 Resolve,
//! Op 17 ClaimResolved) act on the PDA-owned portfolio without an owner signature (spec: Outside calls), and whoever holds the
//! NFT at that time collects: Withdraw (Op 1) and Close (Op 5) keep working through custody on a WINDDOWN / RESOLVED market, a
//! sale in WINDDOWN commits the status byte (1), and a commitment taken before a liquidation no longer matches (993).
mod custody_common;
use custody_common::*;
use scenario_harness::addons::custody::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

macro_rules! ok {
    ($sc:ident, $n:expr, $e:expr) => {{
        let r = $e;
        $sc.expect_ok($n, r);
    }};
}
macro_rules! err {
    ($sc:ident, $n:expr, $e:expr, $c:expr) => {{
        let r = $e;
        $sc.expect_err($n, r, $c);
    }};
}

fn fee_of(price: u64, bps: u64) -> u64 {
    ((price as u128 * bps as u128) / 10_000) as u64
}

/// Wind-down with a cooperating counterparty: the new holder (bought in WINDDOWN) closes the leg inside the exit window.
#[test]
fn custody_p5a_winddown_holder_closes_in_exit_window() {
    run("custody-p5a-winddown-close", file!(), Expect::Pass, NEED, |sc| {
        let fx = traded(sc, MarketParams::default(), 500, 10 * POS_SCALE);
        let (st, m, alice, bob, carol, eve) = (CustodyStack { prog: fx.st.prog, cfg: fx.st.cfg }, fx.m, fx.alice, fx.bob, fx.carol, fx.eve);
        let mut pos = fx.pos;
        sc.w.warp(2_100); // past maxStaleness 2000: nobody priced the market
        let r = sc.w.start_wind_down(m, eve);
        sc.expect_ok("anyone starts the wind-down of the stale market", r);
        sc.expect_eq("market is in WINDDOWN", sc.w.mkt_u64(m, MKT_STATUS) & 0xff, STATUS_WINDDOWN as u64);
        // a new position cannot be opened any more, through custody either
        let h = st.holder_of(&sc.w, &pos, alice);
        let r = st.trade(&mut sc.w, &pos, &h, alice, m, bob, SIDE_CUSTODY_LONG, TRADE_OPEN, POS_SCALE);
        sc.expect_err("Trade OPEN on a WINDDOWN market is refused by Core (invalidStatus 101)", r, Some(perr::INVALID_STATUS));
        // the sale commits status 1 and lands in WINDDOWN
        let commit = priced_commit(&sc.w, &pos.pfl, 0, 1_000, 150);
        sc.expect_eq("the buyer's commitment carries market status WINDDOWN", commit.legs[0].status, 1);
        let r = st.sale(&mut sc.w, &mut pos, alice, carol, 400 * U, None, &commit);
        sc.expect_ok("sale at 400 USDC during the wind-down lands", r);
        let hc = st.holder_of(&sc.w, &pos, carol);
        let r = st.trade(&mut sc.w, &pos, &hc, carol, m, bob, SIDE_CUSTODY_LONG, TRADE_CLOSE, 10 * POS_SCALE);
        sc.expect_ok("carol closes the leg inside the exit window (reduce-only trade is allowed in WINDDOWN)", r);
        sc.expect("custody leg is gone", pfl_leg(&sc.w, &pos.pfl, m).is_none(), "flat");
        sc.expect_eq("OI is zero", (sc.w.mkt_u64(m, MKT_OI_LONG), sc.w.mkt_u64(m, MKT_OI_SHORT)), (0, 0));
        let r = sc.w.resolve_market(m);
        sc.expect_ok("resolve is possible once OI is 0 (before the exit window ends it is refused; here OI is 0)", r);
        sc.expect_eq("market RESOLVED", sc.w.mkt_u64(m, MKT_STATUS) & 0xff, STATUS_RESOLVED as u64);
        let w0 = sc.w.wallet_usdc(carol);
        let cap = pfl_capital(&sc.w, &pos.pfl);
        sc.expect_eq("nothing was lost: capital is the 500 alice deposited", cap, 500 * U);
        let r = st.withdraw(&mut sc.w, &pos, &hc, carol, carol, cap);
        sc.expect_ok("carol withdraws everything on the RESOLVED market through custody", r);
        sc.expect_eq("carol's wallet +500", sc.w.wallet_usdc(carol) - w0, 500 * U);
        let r = st.withdraw(&mut sc.w, &pos, &h, alice, alice, 1);
        sc.expect_err("alice (seller) is refused 982", r, Some(cerr::NOT_HOLDER));
        let r = st.close(&mut sc.w, &pos, &hc, carol);
        sc.expect_ok("carol closes the custody position", r);
        sc.expect_eq("NFT burned", mint_view(&sc.w, &pos.nft).supply, 0);
        let _ = eve;
    });
}

/// Wind-down, nobody closes: after the exit window ClearDeadLeg (permissionless) clears both legs, the market resolves, the
/// custody portfolio's gain is paid by ClaimResolved, and the holder at that time (a buyer) withdraws it.
#[test]
fn custody_p5b_winddown_dead_leg_resolve_claim() {
    run("custody-p5b-winddown-resolve", file!(), Expect::Pass, NEED, |sc| {
        let fx = traded(sc, MarketParams::default(), 500, 10 * POS_SCALE);
        let (st, m, alice, bob, carol, eve) = (CustodyStack { prog: fx.st.prog, cfg: fx.st.cfg }, fx.m, fx.alice, fx.bob, fx.carol, fx.eve);
        let mut pos = fx.pos;
        sc.w.set_price(m, 110 * POS_SCALE); // custody long +100 USDC
        sc.w.warp(2_100);
        ok!(sc, "wind-down", sc.w.start_wind_down(m, eve));
        // alice sells while the market is in the exit window
        let commit = priced_commit(&sc.w, &pos.pfl, 0, 1_000, 150);
        let r = st.sale(&mut sc.w, &mut pos, alice, carol, 550 * U, None, &commit);
        sc.expect_ok("sale at 550 USDC in WINDDOWN", r);
        sc.w.warp(150); // past exitWindow 100
        let r = sc.w.resolve_market(m);
        sc.expect_err("resolve with open interest left is refused (nonzeroOi 118)", r, Some(perr::NONZERO_OI));
        ok!(sc, "anyone clears the custody leg (no owner signature needed)", st.clear_dead_leg(&mut sc.w, &pos, m));
        sc.expect("custody leg is gone", pfl_leg(&sc.w, &pos.pfl, m).is_none(), "cleared");
        sc.expect_eq("capital is still the 500 deposited; the 100 gain is a pending claim", pfl_capital(&sc.w, &pos.pfl), 500 * U);
        ok!(sc, "bob's orphaned short is cleared", sc.w.clear_dead_leg(m, bob));
        ok!(sc, "resolve", sc.w.resolve_market(m));
        ok!(sc, "ClaimResolved on the custody portfolio (permissionless)", st.claim_resolved(&mut sc.w, &pos, m));
        sc.expect_eq("custody capital = 500 + 100 gain, paid in full (R = P+)", pfl_capital(&sc.w, &pos.pfl), 600 * U);
        sc.expect_eq("bob's capital = 3000 - 100", sc.w.capital(bob), 2_900 * U);
        let hc = st.holder_of(&sc.w, &pos, carol);
        let w0 = sc.w.wallet_usdc(carol);
        let r = st.withdraw(&mut sc.w, &pos, &hc, carol, carol, 600 * U);
        sc.expect_ok("the buyer withdraws 600 USDC through custody", r);
        sc.expect_eq("carol net: paid 550, received 600", (sc.w.wallet_usdc(carol) - w0, sc.w.wallet_usdc(carol)), (600 * U, (10_000 - 550 + 600) * U));
        let h_old = st.holder(&sc.w, &pos, sc.w.key(alice), fx.pos.holder_tok);
        err!(sc, "alice (seller) cannot touch the position: 982", st.withdraw(&mut sc.w, &pos, &h_old, alice, alice, 1), Some(cerr::NOT_HOLDER));
        ok!(sc, "Close", st.close(&mut sc.w, &pos, &hc, carol));
        sc.expect_eq("the vault holds only what is still owed (invariants checked every tx)", sc.w.dex_u64(DEX_TOTAL_CAPITAL), sc.w.capital(bob) + sc.w.capital(eve) + sc.w.capital(alice) + sc.w.capital(carol));
    });
}

/// Bankrupt liquidation (Op 12 mode 0) of the custody portfolio on a market with an empty buffer: the leg is gone, the capital is
/// gone, the market winds down, and the NFT is a claim on an empty portfolio that can still be gifted, sold and closed.
#[test]
fn custody_p5c_bankrupt_liquidation() {
    run("custody-p5c-bankrupt-liquidation", file!(), Expect::Pass, NEED, |sc| {
        let fx = traded(sc, MarketParams::default(), 250, 40 * POS_SCALE);
        let (st, m, alice, bob, carol, eve) = (CustodyStack { prog: fx.st.prog, cfg: fx.st.cfg }, fx.m, fx.alice, fx.bob, fx.carol, fx.eve);
        let mut pos = fx.pos;
        // a buyer prices the position at the open
        let stale = priced_commit(&sc.w, &pos.pfl, U64_MAX, U64_MAX, 100_000);
        sc.w.set_price(m, 88 * POS_SCALE); // loss 40 x 12 = 480 > 250
        let r = st.liquidate(&mut sc.w, &pos, m, eve, 0);
        sc.expect_ok("keeper liquidates the custody portfolio (bankruptcy, no buffer)", r);
        sc.expect("custody leg is gone", pfl_leg(&sc.w, &pos.pfl, m).is_none(), "flat");
        sc.expect_eq("custody capital and locked margin are 0", (pfl_capital(&sc.w, &pos.pfl), sc.w.read_u64(&pos.pfl, PFL_TOTAL_LOCKED_MM)), (0, 0));
        sc.expect_eq("market is in WINDDOWN (empty buffer)", sc.w.mkt_u64(m, MKT_STATUS) & 0xff, STATUS_WINDDOWN as u64);
        sc.expect_eq("realized pool R holds alice's 250", sc.w.mkt_u64(m, MKT_REALIZED_POOL), 250 * U);
        sc.expect_eq("the NFT is untouched by the liquidation", tok_view(&sc.w, &pos.holder_tok).map(|t| (t.amount, t.frozen, t.owner)), Some((1, true, sc.w.key(alice))));
        // the commitment taken before the liquidation is dead (portfolio bytes changed)
        let ck = sc.w.key(carol);
        let dest = st.fresh_nft_tok(&mut sc.w, &pos, &ck);
        let h = st.holder_of(&sc.w, &pos, alice);
        let r = sc.w.send_users(&[ix_transfer(st.prog, &h, pos.pfl, pos.nft, dest, ck, &stale)], &[alice, carol]);
        sc.expect_err("sale with the pre-liquidation commitment: 993", r, Some(cerr::SNAPSHOT_MISMATCH));
        // a fresh commitment on the empty portfolio (no active leg) lands: zero legs, a priced 0-value position
        let fresh = priced_commit(&sc.w, &pos.pfl, 0, 0, 100);
        sc.expect_eq("fresh commitment has no legs", fresh.legs.len(), 0);
        let r = st.sale(&mut sc.w, &mut pos, alice, carol, 0, None, &fresh);
        sc.expect_ok("the liquidated, empty position changes hands at 0", r);
        let hc = st.holder_of(&sc.w, &pos, carol);
        let k0 = lamports(&sc.w, &sc.w.key(carol));
        let rent = lamports(&sc.w, &pos.pfl) + lamports(&sc.w, &pos.rec) + lamports(&sc.w, &pos.holder_tok);
        let r = st.close(&mut sc.w, &pos, &hc, carol);
        sc.expect_ok("the new holder closes the empty portfolio (Core accepts: no capital, no leg)", r);
        sc.expect_eq("rent to the holder, NFT burned", (lamports(&sc.w, &sc.w.key(carol)) - k0, mint_view(&sc.w, &pos.nft).supply), (rent, 0));
        // bob (the orphaned short, claims 480, pool holds 250) settles through the normal lifecycle
        sc.w.warp(150);
        ok!(sc, "bob's orphaned short is cleared", sc.w.clear_dead_leg(m, bob));
        ok!(sc, "resolve", sc.w.resolve_market(m));
        ok!(sc, "bob claims", sc.w.claim_resolved(m, bob));
        sc.expect_eq("bob is paid the whole realized pool (haircut from 480 to 250): 3000 + 250", sc.w.capital(bob), 3_250 * U);
    });
}

/// Takeover liquidation (Op 12 mode 1) of a solvent custody leg that fell below maintenance margin: the leg moves to the
/// liquidator, the holder keeps what is left and can withdraw and close.
#[test]
fn custody_p5d_takeover_liquidation() {
    run("custody-p5d-takeover", file!(), Expect::Pass, NEED, |sc| {
        let fx = traded(sc, MarketParams::default(), 230, 40 * POS_SCALE);
        let (st, m, alice, eve) = (CustodyStack { prog: fx.st.prog, cfg: fx.st.cfg }, fx.m, fx.alice, fx.eve);
        let pos = fx.pos;
        sc.w.deposit(eve, 2_000).unwrap();
        sc.w.set_price(m, 96 * POS_SCALE); // loss 160, equity 70 < MM 96
        let mkt = sc.w.mkt(m);
        let (lp, lo, ltok) = {
            let u = &sc.w.users[eve.0];
            (u.pfl, sc.w.key(eve), u.tok)
        };
        let ix = ix_liquidate(sc.w.core, sc.w.dex, mkt, pos.pfl, ltok, sc.w.mint, sc.w.vault, 0, 0, None);
        let ixs = sc.w.with_fresh_legs(ix, &[pos.pfl], &mkt);
        let r = sc.w.send_as(&ixs, &[]);
        sc.expect_err("mode 0 on a solvent custody leg is refused (invalidParams 103)", r, Some(perr::INVALID_PARAMS));
        let ix = ix_liquidate(sc.w.core, sc.w.dex, mkt, pos.pfl, ltok, sc.w.mint, sc.w.vault, 1, 0, Some((lp, lo)));
        let ixs = sc.w.with_fresh_legs(ix, &[pos.pfl, lp], &mkt);
        let r = sc.w.send_users(&ixs, &[eve]);
        sc.expect_ok("keeper takes the custody leg over (mode 1)", r);
        sc.expect("custody leg is gone", pfl_leg(&sc.w, &pos.pfl, m).is_none(), "flat");
        sc.expect_eq("eve holds the long 40", sc.w.leg(eve, m).map(|l| (l.side, l.raw_basis)), Some((SIDE_LONG, 40 * POS_SCALE)));
        let left = 230 * U - 160 * U - fee_of(40 * 96 * U, 50);
        sc.expect_eq("custody capital = 230 - loss 160 - liquidation fee 0.5% of 3,840 = 50.8", pfl_capital(&sc.w, &pos.pfl), left);
        sc.expect_eq("market stays Active", sc.w.mkt_u64(m, MKT_STATUS) & 0xff, STATUS_ACTIVE as u64);
        // the holder keeps the NFT and the remainder
        let h = st.holder_of(&sc.w, &pos, alice);
        let w0 = sc.w.wallet_usdc(alice);
        let r = st.withdraw(&mut sc.w, &pos, &h, alice, alice, left);
        sc.expect_ok("alice withdraws the remainder through custody", r);
        sc.expect_eq("wallet +50.8", sc.w.wallet_usdc(alice) - w0, left);
        let r = st.close(&mut sc.w, &pos, &h, alice);
        sc.expect_ok("alice closes the (now empty) custody position", r);
        sc.expect_eq("NFT burned", mint_view(&sc.w, &pos.nft).supply, 0);
    });
}
