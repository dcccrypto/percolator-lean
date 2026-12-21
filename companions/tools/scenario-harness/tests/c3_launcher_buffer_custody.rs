//! C3 (composition, three add-ons on ONE market): a Launcher-created market + BufferTranche (first-loss capital in the market buffer)
//! + PositionCustody (the position is held by a custody PDA and travels as an NFT). Core, Launcher, InsuranceModule, OracleAdapter,
//! BufferTranche and PositionCustody all act on the same market, Dex and vault; Core conservation is checked after every landed tx.
//!
//! Story. Alice opens a custody position (long 40 against bob, 466 USDC of margin), sells the NFT to carol, and the market falls until the custody
//! portfolio is bankrupt. Compare custody-p5c (same story on a plain market with an EMPTY buffer: the market winds down and bob is haircut
//! from 480 to 250): here the buffer is the tranche capital, so (1) the shortfall is paid by the tranche (junior first) and the market
//! stays Active; (2) the winner bob is paid in full; (3) the holder (carol) can still settle through custody (sale at 0, Close);
//! (4) the tranche books follow the NAV drop and the seniors are untouched; (5) the Launcher fee split still sums to the fees accrued.
use scenario_harness::addons::buffertranche::*;
use scenario_harness::addons::custody::*;
use scenario_harness::addons::launcher::ix_distribute;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "buffer_tranche", "position_custody"];
const USDC: u64 = 1_000_000;
macro_rules! ok {
    ($sc:ident, $name:expr, $e:expr) => {{
        let r = $e;
        $sc.expect_ok($name, r)
    }};
}

#[test]
fn c3_launcher_buffer_custody() {
    run("c3-launcher-buffer-custody", file!(), Expect::Pass, NEEDS, |sc| {
        let mut st = BtStack::deploy(&mut sc.w);
        ok!(sc, "InitTranche", st.init_tranche(&mut sc.w, TrParams::default()));
        let m = st.market;
        let mkt = sc.w.mkt(m);
        let creator = st.creator;
        let sam = sc.w.user("sam", 1_000);
        ok!(sc, "junior 40", st.deposit_junior(&mut sc.w, creator, 40 * USDC, true));
        let rec_s = st.new_receipt(&mut sc.w);
        let kept = st.cfg(&sc.w).jv;
        ok!(sc, "senior 100", st.deposit_senior(&mut sc.w, sam, &rec_s, true, 100 * USDC, 0, kept));

        let cu = CustodyStack::deploy(&mut sc.w);
        let (alice, bob, carol, keeper) = (sc.w.user("alice", 1_000), sc.w.user("bob", 3_000), sc.w.user("carol", 1_000), sc.w.user("keeper", 0));
        ok!(sc, "bob deposits 2000 into Core", sc.w.deposit(bob, 2_000));
        let mut pos = cu.open(&mut sc.w, alice).unwrap_or_else(|e| panic!("Open: {e} {:?}", e.logs));
        ok!(sc, "alice funds the custody portfolio with 466", cu.deposit(&mut sc.w, &pos, alice, 466));
        let h = cu.holder_of(&sc.w, &pos, alice);
        ok!(sc, "custody long 40 against bob", cu.trade(&mut sc.w, &pos, &h, alice, m, bob, SIDE_CUSTODY_LONG, TRADE_OPEN, 40 * POS_SCALE));
        sc.expect_eq("custody leg is long 40", sc.w.mkt_u64(m, MKT_OI_LONG), 40 * POS_SCALE);
        sc.expect_eq("NFT supply 1 in alice's token account", mint_view(&sc.w, &pos.nft).supply, 1);

        // alice sells the position to carol at 100 USDC (client-composed sale, custody Op 7)
        let commit = priced_commit(&sc.w, &pos.pfl, 0, 0, 100);
        let (a0, c0) = (sc.w.wallet_usdc(alice), sc.w.wallet_usdc(carol));
        ok!(sc, "sale at 100 USDC (seller + NFT transfer)", cu.sale(&mut sc.w, &mut pos, alice, carol, 100 * USDC, None, &commit));
        sc.expect_eq("seller +100, buyer -100", (sc.w.wallet_usdc(alice) - a0, c0 - sc.w.wallet_usdc(carol)), (100 * USDC, 100 * USDC));
        let hc = cu.holder_of(&sc.w, &pos, carol);

        // the market falls: the custody long (equity ~420 - fees) goes bankrupt (loss 40 x 12 = 480)
        let pre = st.cfg(&sc.w);
        let (v_pre, buf_pre, vault_pre) = (st.live_nav(&sc.w), st.buffer(&sc.w), sc.w.dex_u64(DEX_VAULT_BALANCE));
        let (ins0, rp0) = (sc.w.read_u64(&mkt, MKT_INSURANCE), sc.w.read_u64(&mkt, MKT_REALIZED_POOL));
        st.price_to(&mut sc.w, 88 * POS_SCALE);
        let eq = sc.w.read_u64(&pos.pfl, PFL_CAPITAL) + sc.w.read_u64(&pos.pfl, PFL_TOTAL_LOCKED_MM);
        let bob_before = sc.w.equity_in_core(bob);
        sc.expect("the custody portfolio is bankrupt at 88 (loss 480 > equity)", eq < 480 * USDC, format!("equity {eq}"));
        ok!(sc, "keeper liquidates the custody portfolio (mode 0)", cu.liquidate(&mut sc.w, &pos, m, keeper, 0));
        sc.expect("custody leg gone, capital and locked margin 0", pfl_leg(&sc.w, &pos.pfl, m).is_none() && pfl_capital(&sc.w, &pos.pfl) == 0 && sc.w.read_u64(&pos.pfl, PFL_TOTAL_LOCKED_MM) == 0, String::new());
        sc.expect_eq("the market stays ACTIVE (the buffer was not empty)", sc.w.read_u8(&mkt, MKT_STATUS), STATUS_ACTIVE);
        let (buf_mid, v_mid) = (st.buffer(&sc.w), st.live_nav(&sc.w));
        let debit = buf_pre - buf_mid;
        sc.expect_eq("the buffer paid exactly shortfall = 480 - the custody equity", debit, 480 * USDC - eq);
        sc.expect_eq("insurance untouched", sc.w.read_u64(&mkt, MKT_INSURANCE), ins0);
        sc.expect_eq("realized pool holds what the winner is owed: the custody equity + the buffer's payment = 480", sc.w.read_u64(&mkt, MKT_REALIZED_POOL) - rp0, eq + debit);
        sc.expect_eq("... which is the loss of 40 x 12", eq + debit, 480 * USDC);
        sc.expect_eq("vault total unchanged by the liquidation", sc.w.dex_u64(DEX_VAULT_BALANCE), vault_pre);

        // bob, the winner, is settled in full (no haircut): refresh his leg, then his equity grew by exactly 480
        let _ = sc.w.refresh_leg(m, bob, false);
        let bob_after = sc.w.equity_in_core(bob) + sc.w.pos_pnl(bob, m);
        sc.expect_eq("bob (winner) is paid the whole 480 (compare custody-p5c: haircut to 250 when the buffer is empty)", bob_after - bob_before, 480 * USDC);

        // the tranche books follow the NAV drop junior-first, seniors untouched
        ok!(sc, "tranche Sync", st.sync(&mut sc.w));
        let c1 = st.cfg(&sc.w);
        sc.expect_eq("ledger == model settle", c1.led(), settle(true, 8000, pre.led(), v_mid));
        sc.expect_eq("junior absorbed exactly the NAV drop (loss is below the junior)", pre.jv - c1.jv, v_pre - v_mid);
        sc.expect_eq("senior value untouched", c1.sv, pre.sv);
        sc.expect_eq("books == live NAV", c1.sv + c1.jv, v_mid);

        // the new holder settles through custody: sale of the empty position at 0, then Close (no capital, no leg)
        let stale = priced_commit(&sc.w, &pos.pfl, 0, 0, 100);
        sc.expect_eq("fresh commitment has no legs", stale.legs.len(), 0);
        ok!(sc, "carol closes the empty custody position", cu.close(&mut sc.w, &pos, &hc, carol));
        sc.expect_eq("NFT burned", mint_view(&sc.w, &pos.nft).supply, 0);

        // fee split: Launcher Distribute still sums exactly on this market
        let acc = sc.w.read_u64(&mkt, MKT_REWARD_ACCRUED);
        let creator_kp = sc.w.users[creator.0].kp.insecure_clone();
        let toks = (sc.w.token_account(&st.protocol_owner, 0), sc.w.token_account(&creator_kp.pubkey(), 0), sc.w.token_account(&st.split, 0));
        let buf0 = st.buffer(&sc.w);
        let dix = ix_distribute(st.lp, st.lcfg, st.record, sc.w.core, sc.w.dex, mkt, st.split, sc.w.mint, sc.w.vault, toks.0, toks.1, toks.2, Keypair::new().pubkey(), Keypair::new().pubkey());
        ok!(sc, "Launcher Distribute", sc.w.send_as(&[dix], &[]));
        let share = st.buffer(&sc.w) - buf0;
        let (p, c, b) = (sc.w.tok_balance(&toks.0), sc.w.tok_balance(&toks.1), sc.w.tok_balance(&toks.2));
        sc.expect_eq("protocol + creator + transit + buffer share == fees accrued (no dust lost)", p + c + b + share, acc);
        sc.expect_eq("buffer share is 12%", share, acc * 1200 / 10_000);
        ok!(sc, "tranche Sync after the fee deposit", st.sync(&mut sc.w));
        let c2 = st.cfg(&sc.w);
        sc.expect_eq("books == live NAV after the fee deposit", c2.sv + c2.jv, st.live_nav(&sc.w));
        let inv = sc.w.invariant_violations();
        sc.expect("Core invariants clean at the end", inv.is_empty(), format!("{inv:?}"));
    });
}
