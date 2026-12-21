//! B3: first loss on bad debt. Core charges a bankrupt leg's shortfall to Market.buffer (Liquidate mode 0) before insurance /
//! ADL. The tranche's NAV (IM receipt shares x buffer / pool shares) drops with it and `Sync` books the drop junior-first:
//! (1) a bankruptcy smaller than the junior: only jv moves, by exactly the NAV drop; sv / claim / senior value per share
//! untouched; (2) a bankruptcy larger than the remaining junior: jv wiped to 0, the seniors lose exactly the rest pro rata,
//! claim stays (a deficit is open: new senior deposits are refused 1081); (3) exits after the loss pay the reduced value
//! (never more, model-exact); (4) Core conservation holds on every tx, insurance and ADL are untouched, and the vault total
//! V does not change by a charge (bad debt moves buckets, not tokens). Note: Core's forced close of a bankrupt leg also reduces the
//! opposite side's OI through the ADL index; the loss itself is funded by the buffer (debit == shortfall exactly), not socialised.
use scenario_harness::addons::buffertranche::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "buffer_tranche"];
const USDC: u64 = 1_000_000;
macro_rules! ok {
    ($sc:ident, $name:expr, $e:expr) => {{
        let r = $e;
        $sc.expect_ok($name, r)
    }};
}

#[test]
fn addon_buffertranche_b3_first_loss() {
    run("addon-buffertranche-b3-first-loss", file!(), Expect::Pass, NEEDS, |sc| {
        let mut st = BtStack::deploy(&mut sc.w);
        ok!(sc, "InitTranche", st.init_tranche(&mut sc.w, TrParams::default()));
        let m = st.market;
        let (alice, bob) = (sc.w.user("alice", 1_000), sc.w.user("bob", 1_000));
        let (carol, dave, frank, keeper) = (sc.w.user("carol", 1_000), sc.w.user("dave", 200), sc.w.user("frank", 200), sc.w.user("keeper", 0));
        let creator = st.creator;
        ok!(sc, "junior 40", st.deposit_junior(&mut sc.w, creator, 40 * USDC, true));
        let (rec_a, rec_b) = (st.new_receipt(&mut sc.w), st.new_receipt(&mut sc.w));
        let kept = st.cfg(&sc.w).jv;
        ok!(sc, "alice 100", st.deposit_senior(&mut sc.w, alice, &rec_a, true, 100 * USDC, 0, kept));
        ok!(sc, "bob 60", st.deposit_senior(&mut sc.w, bob, &rec_b, true, 60 * USDC, 0, kept));

        // ---- trading on the launched market: carol long 10 against dave and frank (each short 10 at $100)
        ok!(sc, "carol deposits 900", sc.w.deposit(carol, 900));
        ok!(sc, "dave deposits 102", sc.w.deposit(dave, 102));
        ok!(sc, "frank deposits 102", sc.w.deposit(frank, 102));
        ok!(sc, "carol long / dave short 10", sc.w.trade(m, carol, dave, TRADE_OPEN, 10 * POS_SCALE));
        ok!(sc, "carol long / frank short 10", sc.w.trade(m, carol, frank, TRADE_OPEN, 10 * POS_SCALE));
        let mkt = sc.w.mkt(m);
        let (ins0, adl0) = (sc.w.read_u64(&mkt, MKT_INSURANCE), (sc.w.read_u64(&mkt, MKT_ADL_LONG), sc.w.read_u64(&mkt, MKT_ADL_SHORT)));
        st.price_to(&mut sc.w, 111 * POS_SCALE);
        sc.expect_eq("mark is 111", sc.w.mkt_u64(m, MKT_MARK_PRICE), 111 * POS_SCALE);
        let (_, c_dave) = (0, sc.w.equity_in_core(dave));
        sc.w.trace_state("before bankruptcy 1", m, &[carol, dave, frank]);

        // ---- bankruptcy 1: dave (loss 110 on equity ~101) -> shortfall charged to the buffer
        let pre = st.cfg(&sc.w);
        let (v_pre, buf_pre, vault_pre, ns_pre) = (st.live_nav(&sc.w), st.buffer(&sc.w), sc.w.dex_u64(DEX_VAULT_BALANCE), st.pool_shares(&sc.w));
        let rec_shares = st.im_shares(&sc.w);
        ok!(sc, "Liquidate mode 0 on dave (bankrupt)", sc.w.liquidate(m, dave, keeper, 0, 0));
        let (buf_mid, v_mid) = (st.buffer(&sc.w), st.live_nav(&sc.w));
        let debit = buf_pre - buf_mid;
        sc.expect("Core charged a positive shortfall to Market.buffer", debit > 0, format!("equity before {c_dave}, debit {debit}"));
        sc.expect_eq("shortfall == loss - equity (110 - what dave had)", debit, 110 * USDC - c_dave.min(110 * USDC));
        sc.expect_eq("market still ACTIVE (buffer not emptied)", sc.w.read_u8(&mkt, MKT_STATUS), STATUS_ACTIVE);
        sc.expect_eq("insurance untouched", sc.w.read_u64(&mkt, MKT_INSURANCE), ins0);
        // Core's forced close of a bankrupt leg also removes the matching OI from the opposite side through the ADL index (10 of 20 long
        // units): that is OI bookkeeping, the LOSS was funded by the buffer (debit == shortfall above), not socialised onto carol.
        sc.expect_eq("short ADL index untouched; long index == 1 - 10/20 (OI removal only)", (sc.w.read_u64(&mkt, MKT_ADL_LONG), sc.w.read_u64(&mkt, MKT_ADL_SHORT)), (adl0.0 / 2, adl0.1));
        sc.expect_eq("vault total V unchanged by a charge", sc.w.dex_u64(DEX_VAULT_BALANCE), vault_pre);
        sc.expect_eq("Dex.totalBuffer == Market.buffer", sc.w.dex_u64(DEX_TOTAL_BUFFER), buf_mid);
        let loss1 = v_pre - v_mid;
        let share_of_debit = (debit as u128 * rec_shares as u128 / ns_pre as u128) as u64;
        sc.expect("tranche NAV fell by the tranche's pool share of the debit (IM dead shares carry the rest, +-1 rounding)", loss1 + 1 >= share_of_debit && loss1 <= share_of_debit + 1, format!("loss {loss1} vs {share_of_debit}, debit {debit}"));
        sc.expect_eq("the books have not moved yet (Sync not run)", st.cfg(&sc.w).led(), pre.led());
        ok!(sc, "Sync", st.sync(&mut sc.w));
        let c1 = st.cfg(&sc.w);
        sc.expect_eq("ledger == model settle", c1.led(), settle(true, 8000, pre.led(), v_mid));
        sc.expect("loss smaller than the junior", loss1 < pre.jv, format!("{loss1} < {}", pre.jv));
        sc.expect_eq("junior absorbed exactly the NAV drop", pre.jv - c1.jv, loss1);
        sc.expect_eq("senior value, claim and shares untouched", (c1.sv, c1.claim, c1.senior_shares), (pre.sv, pre.claim, pre.senior_shares));
        sc.expect_eq("books == live NAV", c1.sv + c1.jv, v_mid);
        sc.expect_eq("jclaim keeps the junior's claim (deficit open on the junior side)", c1.jclaim, pre.jclaim);

        // ---- bankruptcy 2: frank, price 118: shortfall larger than the remaining junior
        st.price_to(&mut sc.w, 118 * POS_SCALE);
        let c_frank = sc.w.equity_in_core(frank);
        let pre2 = st.cfg(&sc.w);
        let (v2_pre, buf2_pre) = (st.live_nav(&sc.w), st.buffer(&sc.w));
        ok!(sc, "Liquidate mode 0 on frank (bankrupt, big)", sc.w.liquidate(m, frank, keeper, 0, 0));
        let (buf2_mid, v2_mid) = (st.buffer(&sc.w), st.live_nav(&sc.w));
        let debit2 = buf2_pre - buf2_mid;
        sc.expect_eq("shortfall == loss 180 - equity", debit2, 180 * USDC - c_frank.min(180 * USDC));
        sc.expect_eq("market still ACTIVE", sc.w.read_u8(&mkt, MKT_STATUS), STATUS_ACTIVE);
        sc.expect_eq("insurance still untouched", sc.w.read_u64(&mkt, MKT_INSURANCE), ins0);
        sc.expect_eq("long ADL index 0 (remaining 10 long removed with frank's 10), short untouched", (sc.w.read_u64(&mkt, MKT_ADL_LONG), sc.w.read_u64(&mkt, MKT_ADL_SHORT)), (0, adl0.1));
        let loss2 = v2_pre - v2_mid;
        sc.expect("loss 2 is bigger than the remaining junior", loss2 > pre2.jv, format!("{loss2} > {}", pre2.jv));
        ok!(sc, "Sync", st.sync(&mut sc.w));
        let c2 = st.cfg(&sc.w);
        sc.expect_eq("ledger == model settle", c2.led(), settle(true, 8000, pre2.led(), v2_mid));
        sc.expect_eq("junior wiped to 0", c2.jv, 0);
        sc.expect_eq("seniors lost exactly the part the junior could not cover", pre2.sv - c2.sv, loss2 - pre2.jv);
        sc.expect_eq("total tranche value fell by exactly the loss", (pre2.sv + pre2.jv) - (c2.sv + c2.jv), loss2);
        sc.expect_eq("claim unchanged: the deficit stays owed", c2.claim, pre2.claim);
        sc.expect_eq("books == live NAV", c2.sv + c2.jv, v2_mid);
        // pro rata between the two seniors
        let (ra, rb) = (st.receipt(&sc.w, &rec_a.pubkey()), st.receipt(&sc.w, &rec_b.pubkey()));
        let (va, vb) = (senior_redeem(ra.shares, c2.senior_shares, c2.sv), senior_redeem(rb.shares, c2.senior_shares, c2.sv));
        sc.expect("alice and bob lose pro rata (equal value per share, +-1 atom)", (va as u128 * rb.shares as u128).abs_diff(vb as u128 * ra.shares as u128) <= (ra.shares + rb.shares) as u128, format!("alice {va} bob {vb}"));
        sc.expect("seniors' value < what they paid", va < 100 * USDC && vb < 60 * USDC, format!("alice {va} bob {vb}"));
        // a deficit is open: no newcomer buys in at the depressed price
        let dora = sc.w.user("dora", 100);
        let rec_d = st.new_receipt(&mut sc.w);
        let (dw0, led0) = (sc.w.wallet_usdc(dora), st.cfg(&sc.w).led());
        let r = st.deposit_senior(&mut sc.w, dora, &rec_d, true, 5 * USDC, 0, 0);
        sc.expect_err("deposit while the senior deficit is open is refused (deficitOpen)", r, Some(berr::DEFICIT_OPEN));
        sc.expect_eq("nothing moved", (sc.w.wallet_usdc(dora), st.cfg(&sc.w).led()), (dw0, led0));

        // ---- exits after the loss pay the reduced amount
        let (a_sh, b_sh) = (ra.shares, rb.shares);
        ok!(sc, "alice requests all", st.request_exit(&mut sc.w, alice, &rec_a.pubkey(), a_sh));
        let ta = st.receipt(&sc.w, &rec_a.pubkey());
        sc.expect_eq("ticket cap == claim share at request (> live value: the deficit is not paid out)", ta.cap_val, claim_out(a_sh, c2.senior_shares, c2.claim));
        sc.expect("cap above the live value", ta.cap_val > va, format!("cap {} live {va}", ta.cap_val));
        sc.w.set_slot(ta.unlock);
        let (mdl, w0) = (st.exit_model(&sc.w, &rec_a.pubkey()), sc.w.wallet_usdc(alice));
        ok!(sc, "alice completes", st.complete_exit(&mut sc.w, alice, &rec_a.pubkey()));
        let paid_a = sc.w.wallet_usdc(alice) - w0;
        sc.expect_eq("alice paid == model (live value, not the cap)", paid_a, mdl.im_pay);
        sc.expect_eq("redeemed value == live pro rata", mdl.out, va);
        sc.expect("paid <= exact pro rata and far below 100", paid_a as u128 * c2.senior_shares as u128 <= a_sh as u128 * c2.sv as u128 && paid_a < 100 * USDC, format!("paid {paid_a}"));
        ok!(sc, "bob requests all", st.request_exit(&mut sc.w, bob, &rec_b.pubkey(), b_sh));
        let tb = st.receipt(&sc.w, &rec_b.pubkey());
        sc.w.set_slot(tb.unlock);
        let (mdl_b, w0) = (st.exit_model(&sc.w, &rec_b.pubkey()), sc.w.wallet_usdc(bob));
        ok!(sc, "bob completes", st.complete_exit(&mut sc.w, bob, &rec_b.pubkey()));
        let paid_b = sc.w.wallet_usdc(bob) - w0;
        sc.expect_eq("bob paid == model", paid_b, mdl_b.im_pay);
        sc.expect("bob paid < 60 and per-share value equals alice's (+-1 atom of rounding)", paid_b < 60 * USDC && (paid_a as u128 * b_sh as u128).abs_diff(paid_b as u128 * a_sh as u128) <= (a_sh + b_sh) as u128 * 2, format!("alice {paid_a} bob {paid_b}"));
        let fin = st.cfg(&sc.w);
        sc.expect_eq("only dead shares left", fin.senior_shares, BT_DEAD_SHARES);
        sc.expect_eq("books == live NAV at the end", fin.sv + fin.jv, st.live_nav(&sc.w));
        let inv = sc.w.invariant_violations();
        sc.expect("Core invariants clean", inv.is_empty(), format!("{inv:?}"));
    });
}
