//! P3: priced sales of a custody position. PositionCustody has no price or fee of its own: a sale is ONE client-composed
//! transaction `[SPL pay seller, SPL pay marketplace fee, custody Op 7]` with Op 7 last, carrying the buyer's commitment
//! (sha256 of the portfolio bytes, per-leg K / status / mark, deadline, maxValueDrop, maxMarkMove). Custody checks the
//! commitment and moves the NFT; the payment legs are plain SPL transfers it never sees (spec: Priced sale, R-5). So "exact
//! amounts" here are the SPL legs' amounts, and what custody guarantees is atomicity: the NFT moves iff the whole tx lands.
//! `custody-fee-fuzz.ts` fuzzes the TS `agaveFee` (transaction fee bound, client side only); it has no on-chain behaviour, so
//! the rounding edge cases below are the marketplace-fee split (floor bps) at tiny prices.
//!
//! Also here: Core's own market fee on a custody trade (trade_fee_bps with a reward recipient) is exact and claimable.
mod custody_common;
use custody_common::*;
use scenario_harness::addons::custody::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::UserId;

fn fee_of(price: u64, bps: u64) -> u64 {
    ((price as u128 * bps as u128) / 10_000) as u64
}

/// One priced sale seller -> buyer at `price` with a `bps` marketplace fee to `sink`. Asserts exact balances and conservation.
fn priced_sale(sc: &mut Scenario, st: &CustodyStack, pos: &mut Position, seller: UserId, buyer: UserId, sink: UserId, price: u64, bps: u64, label: &str) {
    let fee = fee_of(price, bps);
    let commit = priced_commit(&sc.w, &pos.pfl, 0, 1_000, 150);
    let (s0, b0, f0, tot0) = (sc.w.wallet_usdc(seller), sc.w.wallet_usdc(buyer), sc.w.wallet_usdc(sink), quote_total(&sc.w));
    let eq0 = equity(sc, &pos.pfl);
    let r = st.sale(&mut sc.w, pos, seller, buyer, price - fee, if fee > 0 { Some((sink, fee)) } else { None }, &commit);
    sc.expect_ok(&format!("{label}: sale at {price} lands"), r);
    sc.expect_eq(&format!("{label}: seller receives price - fee"), sc.w.wallet_usdc(seller) - s0, price - fee);
    sc.expect_eq(&format!("{label}: fee recipient receives floor(price * {bps} / 10000)"), sc.w.wallet_usdc(sink) - f0, fee);
    sc.expect_eq(&format!("{label}: buyer pays exactly the price"), b0 - sc.w.wallet_usdc(buyer), price);
    sc.expect_eq(&format!("{label}: seller + fee == price (no dust lost)"), (sc.w.wallet_usdc(seller) - s0) + (sc.w.wallet_usdc(sink) - f0), price);
    sc.expect_eq(&format!("{label}: all quote tokens conserved"), quote_total(&sc.w), tot0);
    sc.expect_eq(&format!("{label}: portfolio equity untouched by the sale"), equity(sc, &pos.pfl), eq0);
    let t = tok_view(&sc.w, &pos.holder_tok).unwrap();
    sc.expect_eq(&format!("{label}: buyer holds the NFT (frozen, amount 1)"), (t.owner, t.amount, t.frozen), (sc.w.key(buyer), 1, true));
}

#[test]
fn custody_p3_priced_sale_exact_amounts_and_rounding() {
    run("custody-p3-priced-sale", file!(), Expect::Pass, NEED, |sc| {
        let fx = traded(sc, MarketParams::default(), 500, 10 * POS_SCALE);
        let sink = sc.w.user("fee-sink", 0);
        let (st, m, alice, carol, eve, bob) = (CustodyStack { prog: fx.st.prog, cfg: fx.st.cfg }, fx.m, fx.alice, fx.carol, fx.eve, fx.bob);
        let mut pos = fx.pos;
        // sale 1: alice -> carol at 480 USDC, 2.5% marketplace fee = exactly 12 USDC
        priced_sale(sc, &st, &mut pos, alice, carol, sink, 480 * U, 250, "S1 480 USDC");
        sc.expect_eq("S1: fee recipient holds exactly 12 USDC", sc.w.wallet_usdc(sink), 12 * U);
        sc.expect_eq("S1: seller wallet = 10,000 - 500 deposit + 468", sc.w.wallet_usdc(alice), (10_000 - 500 + 468) * U);
        // the buyer owns the position as it was priced: same leg, same capital
        sc.expect_eq("S1: the leg is still LONG 10 and the capital still 500", (pfl_leg(&sc.w, &pos.pfl, m).map(|l| (l.0, l.1)), pfl_capital(&sc.w, &pos.pfl) + sc.w.read_u64(&pos.pfl, PFL_TOTAL_LOCKED_MM)), (Some((SIDE_LONG, 10 * POS_SCALE)), 500 * U));
        // rounding at tiny prices (floor): 39 -> fee 0, 40 -> fee 1, 1 -> fee 0, 10_001 -> fee 250 (floor(250.025))
        priced_sale(sc, &st, &mut pos, carol, eve, sink, 39, 250, "S2 39 base units");
        sc.expect_eq("S2: floor(39 * 250 / 10000) = 0, the seller keeps all 39", fee_of(39, 250), 0);
        priced_sale(sc, &st, &mut pos, eve, alice, sink, 40, 250, "S3 40 base units");
        sc.expect_eq("S3: fee is exactly 1 base unit", fee_of(40, 250), 1);
        priced_sale(sc, &st, &mut pos, alice, carol, sink, 1, 250, "S4 1 base unit");
        priced_sale(sc, &st, &mut pos, carol, eve, sink, 10_001, 250, "S5 10001 base units");
        sc.expect_eq("S5: fee is floor(250.025) = 250", fee_of(10_001, 250), 250);
        // a priced sale at 0 base units: custody does not look at payments, so the NFT moves for free (the buyer's own choice)
        priced_sale(sc, &st, &mut pos, eve, alice, sink, 0, 250, "S6 price 0");
        // the buyer (alice again) now operates: withdraw free capital, exact
        let h = st.holder_of(&sc.w, &pos, alice);
        let (w0, c0) = (sc.w.wallet_usdc(alice), equity(sc, &pos.pfl));
        let r = st.withdraw(&mut sc.w, &pos, &h, alice, alice, 100 * U);
        sc.expect_ok("the last buyer withdraws 100 USDC through custody", r);
        sc.expect_eq("wallet +100, equity -100", (sc.w.wallet_usdc(alice) - w0, c0 - equity(sc, &pos.pfl)), (100 * U, 100 * U));
        // the previous holders are out
        let h_old = Holder { holder: sc.w.key(eve), holder_tok: pos.holder_tok, ..h };
        let r = st.withdraw(&mut sc.w, &pos, &h_old, eve, eve, 1);
        sc.expect_err("eve (previous holder) is refused 982", r, Some(cerr::NOT_HOLDER));
        sc.w.trace_state("P3 end", m, &[bob]);
    });
}

#[test]
fn custody_p3_sale_is_atomic_with_its_payment() {
    run("custody-p3-sale-atomic", file!(), Expect::Pass, NEED, |sc| {
        let fx = traded(sc, MarketParams::default(), 500, 10 * POS_SCALE);
        let (st, alice, carol) = (CustodyStack { prog: fx.st.prog, cfg: fx.st.cfg }, fx.alice, fx.carol);
        let mut pos = fx.pos;
        let tok0 = pos.holder_tok;
        let (a0, c0, tot0) = (sc.w.wallet_usdc(alice), sc.w.wallet_usdc(carol), quote_total(&sc.w));
        // price overflow: the buyer cannot pay u64::MAX, the payment leg fails, the NFT does not move
        let commit = priced_commit(&sc.w, &pos.pfl, 0, 1_000, 150);
        let r = st.sale(&mut sc.w, &mut pos, alice, carol, u64::MAX, None, &commit);
        sc.expect_err("price u64::MAX: SPL InsufficientFunds, the whole sale reverts", r, Some(spl_err::INSUFFICIENT_FUNDS));
        sc.expect_eq("the NFT is still with the seller", (pos.holder_tok, tok_view(&sc.w, &tok0).map(|t| (t.amount, t.frozen))), (tok0, Some((1, true))));
        sc.expect_eq("no token moved", (sc.w.wallet_usdc(alice), sc.w.wallet_usdc(carol), quote_total(&sc.w)), (a0, c0, tot0));
        // buyer pays more than he has (10,000 USDC wallet, price 10,001)
        let r = st.sale(&mut sc.w, &mut pos, alice, carol, 10_001 * U, None, &commit);
        sc.expect_err("price above the buyer's balance: refused", r, Some(spl_err::INSUFFICIENT_FUNDS));
        // a commitment that fails after the payment leg: the payment is rolled back with it
        let mut bad = priced_commit(&sc.w, &pos.pfl, 0, 1_000, 150);
        bad.snapshot[0] ^= 1;
        let r = st.sale(&mut sc.w, &mut pos, alice, carol, 300 * U, None, &bad);
        sc.expect_err("payment then a wrong snapshot: 993 and the payment is rolled back", r, Some(cerr::SNAPSHOT_MISMATCH));
        sc.expect_eq("buyer's balance unchanged after the failed sale", sc.w.wallet_usdc(carol), c0);
        sc.expect_eq("seller still holds the NFT", tok_view(&sc.w, &tok0).map(|t| t.amount), Some(1));
        // and the honest sale then lands
        let r = st.sale(&mut sc.w, &mut pos, alice, carol, 300 * U, None, &commit);
        sc.expect_ok("the honest sale lands", r);
        sc.expect_eq("seller +300, buyer -300", (sc.w.wallet_usdc(alice) - a0, c0 - sc.w.wallet_usdc(carol)), (300 * U, 300 * U));
    });
}

#[test]
fn custody_p3_core_trade_fee_to_reward_recipient() {
    run("custody-p3-core-trade-fee", file!(), Expect::Pass, NEED, |sc| {
        // market with a 10 bps trade fee whose reward recipient is eve: the custody trade pays Core's fee exactly
        let eve_key = {
            // eve must exist before the market: create her first through a throw-away fixture? the fixture creates the market, so
            // build the world by hand here
            let e = sc.w.user("eve-recipient", 0);
            sc.w.key(e)
        };
        let eve_id = UserId(sc.w.users.len() - 1);
        let m = sc.w.market(MarketParams { trade_fee_bps: 10, reward_recipient: Some(eve_key), ..Default::default() });
        let alice = sc.w.user("alice", 10_000);
        let bob = sc.w.user("bob", 10_000);
        sc.w.deposit(bob, 3_000).unwrap();
        let st = CustodyStack::deploy(&mut sc.w);
        let pos = st.open(&mut sc.w, alice).unwrap();
        st.deposit(&mut sc.w, &pos, alice, 500).unwrap();
        let (ec0, eb0) = (equity(sc, &pos.pfl), equity(sc, &sc.w.users[bob.0].pfl));
        let h = st.holder_of(&sc.w, &pos, alice);
        let r = st.trade(&mut sc.w, &pos, &h, alice, m, bob, SIDE_CUSTODY_LONG, TRADE_OPEN, 10 * POS_SCALE);
        sc.expect_ok("custody Trade 10 @ $100 with a 10 bps fee", r);
        let accrued = sc.w.mkt_u64(m, MKT_REWARD_ACCRUED);
        let notional = 1_000 * U;
        sc.expect_eq("Core accrues 10 bps of the notional from EACH side: 2 x 1.0 USDC", accrued, 2 * fee_of(notional, 10));
        sc.expect_eq("the custody portfolio paid exactly 1.0 USDC", ec0 - equity(sc, &pos.pfl), fee_of(notional, 10));
        sc.expect_eq("bob paid exactly 1.0 USDC", eb0 - equity(sc, &sc.w.users[bob.0].pfl), fee_of(notional, 10));
        let w0 = sc.w.wallet_usdc(eve_id);
        let r = sc.w.claim_reward(m, eve_id, 0);
        sc.expect_ok("the reward recipient claims everything", r);
        sc.expect_eq("recipient wallet +accrued exactly", sc.w.wallet_usdc(eve_id) - w0, accrued);
        sc.expect_eq("Core's reward bucket F is empty", sc.w.dex_u64(DEX_TOTAL_REWARDS), 0);
    });
}
