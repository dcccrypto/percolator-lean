//! B1: BufferTranche v7 on a launched Core market. InitTranche, the creator's junior, two senior LPs; share accounting is
//! exact (model `seniorMint`, IM first-deposit dead shares) and every atom lands in Core's buffer bucket (Market.buffer and
//! Dex.totalBuffer), the staging account stays empty, the books equal the live NAV after each deposit, conservation holds
//! on every landed tx (World checks).
use scenario_harness::addons::buffertranche::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "buffer_tranche"];
const USDC: u64 = 1_000_000;

#[test]
fn addon_buffertranche_b1_deposit() {
    run("addon-buffertranche-b1-deposit", file!(), Expect::Pass, NEEDS, |sc| {
        let mut st = BtStack::deploy(&mut sc.w);
        let r = st.init_tranche(&mut sc.w, TrParams::default());
        sc.expect_ok("InitTranche", r);
        let alice = sc.w.user("alice", 1_000);
        let bob = sc.w.user("bob", 1_000);
        let creator = st.creator;
        let (b0, db0) = (st.buffer(&sc.w), sc.w.dex_u64(DEX_TOTAL_BUFFER));
        sc.expect("buffer starts empty", b0 == 0 && db0 == 0, format!("Market.buffer {b0}, Dex.totalBuffer {db0}"));

        // ---- creator junior: IM's first deposit locks 1000 dead shares, so the measured credit is amount - 1000
        let jun = 40 * USDC;
        let cw0 = sc.w.wallet_usdc(creator);
        let r = st.deposit_junior(&mut sc.w, creator, jun, true);
        sc.expect_ok("creator junior deposit 40", r);
        let c = st.cfg(&sc.w);
        sc.expect_eq("jv = deposit - 1000 IM dead shares", c.jv, jun - IM_DEAD_SHARES);
        sc.expect_eq("sv 0, no senior shares yet", (c.sv, c.senior_shares, c.claim), (0, 0, 0));
        sc.expect_eq("creator wallet debited exactly 40", cw0 - sc.w.wallet_usdc(creator), jun);
        sc.expect_eq("Core buffer == 40 (funds landed in the buffer bucket)", st.buffer(&sc.w), jun);
        sc.expect_eq("Dex.totalBuffer == Market.buffer", sc.w.dex_u64(DEX_TOTAL_BUFFER), st.buffer(&sc.w));
        sc.expect_eq("IM pool shares == 40 (dead 1000 included)", st.pool_shares(&sc.w), jun);
        sc.expect_eq("tranche IM shares == jv", st.im_shares(&sc.w), jun - IM_DEAD_SHARES);
        sc.expect_eq("books == live NAV", c.sv + c.jv, st.live_nav(&sc.w));
        sc.expect_eq("staging empty", st.staging_balance(&sc.w), 0);

        // ---- alice: the first senior deposit locks 1000 tranche dead shares
        let rec_a = st.new_receipt(&mut sc.w);
        let a_dep = 100 * USDC;
        let (aw0, buf0) = (sc.w.wallet_usdc(alice), st.buffer(&sc.w));
        let kept = c.jv - c.j_pending;
        let r = st.deposit_senior(&mut sc.w, alice, &rec_a, true, a_dep, 0, kept);
        sc.expect_ok("alice senior 100", r);
        let c1 = st.cfg(&sc.w);
        let ra = st.receipt(&sc.w, &rec_a.pubkey());
        sc.expect_eq("alice wallet debited exactly 100", aw0 - sc.w.wallet_usdc(alice), a_dep);
        sc.expect_eq("buffer grew by exactly 100", st.buffer(&sc.w) - buf0, a_dep);
        sc.expect_eq("sv == claim == 100 (credit 100: pool at price 1)", (c1.sv, c1.claim), (a_dep, a_dep));
        sc.expect_eq("senior shares == 100 (price 1, 1000 dead)", c1.senior_shares, a_dep);
        sc.expect_eq("alice shares == 100 - 1000 dead", ra.shares, a_dep - BT_DEAD_SHARES);
        sc.expect_eq("junior untouched", c1.jv, c.jv);
        sc.expect_eq("books == live NAV", c1.sv + c1.jv, st.live_nav(&sc.w));
        sc.expect_eq("Dex.totalBuffer == Market.buffer", sc.w.dex_u64(DEX_TOTAL_BUFFER), st.buffer(&sc.w));

        // ---- bob: priced by the model
        let rec_b = st.new_receipt(&mut sc.w);
        let b_dep = 60 * USDC;
        let exp_sh = senior_mint(c1.senior_shares, c1.sv, b_dep);
        let (bw0, buf1) = (sc.w.wallet_usdc(bob), st.buffer(&sc.w));
        let r = st.deposit_senior(&mut sc.w, bob, &rec_b, true, b_dep, exp_sh, c1.jv - c1.j_pending);
        sc.expect_ok("bob senior 60 (minShares = model)", r);
        let c2 = st.cfg(&sc.w);
        let rb = st.receipt(&sc.w, &rec_b.pubkey());
        sc.expect_eq("bob shares == model seniorMint", rb.shares, exp_sh);
        sc.expect_eq("bob wallet debited exactly 60", bw0 - sc.w.wallet_usdc(bob), b_dep);
        sc.expect_eq("buffer grew by exactly 60", st.buffer(&sc.w) - buf1, b_dep);
        sc.expect_eq("sv/claim/ss grew by credit/credit/shares", (c2.sv, c2.claim, c2.senior_shares), (c1.sv + b_dep, c1.claim + b_dep, c1.senior_shares + exp_sh));
        sc.expect_eq("junior unchanged by a senior deposit", (c2.jv, c2.jclaim), (c1.jv, c1.jclaim));
        sc.expect_eq("books == live NAV", c2.sv + c2.jv, st.live_nav(&sc.w));
        sc.expect_eq("senior shares == alice + bob + dead", c2.senior_shares, ra.shares + rb.shares + BT_DEAD_SHARES);
        // value of both stakers never exceeds what they paid (rounding is not in their favour)
        let va = senior_redeem(ra.shares, c2.senior_shares, c2.sv);
        let vb = senior_redeem(rb.shares, c2.senior_shares, c2.sv);
        sc.expect("alice's shares worth <= her 100, bob's <= his 60", va <= a_dep && vb <= b_dep, format!("alice {va} bob {vb}"));
        sc.expect_eq("pool shares: IM (junior 40 + alice 100 + bob 60, 1:1)", st.pool_shares(&sc.w), 200 * USDC);
        sc.expect_eq("whole vault buffer bucket == 200", sc.w.dex_u64(DEX_TOTAL_BUFFER), 200 * USDC);
        sc.expect_eq("staging empty", st.staging_balance(&sc.w), 0);
        let v = sc.w.invariant_violations();
        sc.expect("Core invariants clean", v.is_empty(), format!("{v:?}"));
    });
}
