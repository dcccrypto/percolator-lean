//! B2b: rounding guard. Tiny deposits (minDeposit 1001 atoms: 3 shares of 1 atom), a 1-atom-share exit, a donation-inflation
//! attack (the first staker owns 2 real shares, donates 1000 tokens straight into Core's buffer, then a victim deposits), and the v7
//! 1 bp price guard boundary. Every deposit verdict is compared with the proven model: 0 shares -> 1074, mint worth more than 1 bp
//! less than the credit -> 1090, otherwise it lands. Refusals move nothing. The attacker ends with a loss, the victim loses at most
//! 1 bp of the credit plus a few atoms of IM rounding.
use scenario_harness::addons::buffertranche::*;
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

/// The deposit verdict the model predicts: None = lands, Some(code) = refused.
fn verdict(st: &BtStack, w: &scenario_harness::world::World, amount: u64) -> Option<u32> {
    let c = st.cfg(w);
    let credit = st.credit_model(w, amount);
    let v = st.live_nav(w);
    let l = settle(has_real_senior(c.senior_shares), c.senior_gain_bps, c.led(), v);
    let m = senior_mint(c.senior_shares, l.sv, credit);
    if m == 0 {
        Some(berr::BELOW_MIN)
    } else if !mint_guard_ok(credit, c.senior_shares, l.sv, m) {
        Some(berr::PRICE_GUARD)
    } else {
        None
    }
}

#[test]
fn addon_buffertranche_b2_rounding() {
    run("addon-buffertranche-b2-rounding", file!(), Expect::Pass, NEEDS, |sc| {
        let mut st = BtStack::deploy(&mut sc.w);
        let params = TrParams { min_deposit: 1_001, junior_min_bps: 1000, ..TrParams::default() };
        ok!(sc, "InitTranche (minDeposit 1001, cushion 10%)", st.init_tranche(&mut sc.w, params));
        let mallory = sc.w.user("mallory", 2_000);
        let bob = sc.w.user("bob", 20_000);
        let creator = st.creator;
        ok!(sc, "junior 2000", st.deposit_junior(&mut sc.w, creator, 2_000 * USDC, true));
        let kept = st.cfg(&sc.w).jv;

        // ---- tiny first deposit: 1003 atoms = 1000 dead + 3 real shares at price 1
        let rec_m = st.new_receipt(&mut sc.w);
        let m_w0 = sc.w.wallet_usdc(mallory);
        ok!(sc, "mallory first senior deposit 1003 atoms", st.deposit_senior(&mut sc.w, mallory, &rec_m, true, 1_003, 0, kept));
        let c = st.cfg(&sc.w);
        sc.expect_eq("sv == 1003, shares == 1003, mallory holds 3", (c.sv, c.senior_shares, st.receipt(&sc.w, &rec_m.pubkey()).shares), (1_003, 1_003, 3));
        sc.expect_eq("1 atom per share: junior unchanged", c.jv, kept);

        // ---- a deposit below minDeposit is refused and moves nothing
        let t0 = (sc.w.wallet_usdc(mallory), st.buffer(&sc.w), st.cfg(&sc.w).led());
        let r = st.deposit_senior(&mut sc.w, mallory, &rec_m, false, 1_000, 0, kept);
        sc.expect_err("1000 atoms < minDeposit refused (belowMin)", r, Some(berr::BELOW_MIN));
        sc.expect_eq("nothing moved", (sc.w.wallet_usdc(mallory), st.buffer(&sc.w), st.cfg(&sc.w).led()), t0);

        // ---- 1-atom share exit at price 1
        let x = 1u64;
        ok!(sc, "request exit of 1 share", st.request_exit(&mut sc.w, mallory, &rec_m.pubkey(), x));
        let unlock = st.receipt(&sc.w, &rec_m.pubkey()).unlock;
        sc.w.set_slot(unlock);
        let (w0, m) = (sc.w.wallet_usdc(mallory), st.exit_model(&sc.w, &rec_m.pubkey()));
        ok!(sc, "complete the 1-share exit", st.complete_exit(&mut sc.w, mallory, &rec_m.pubkey()));
        let paid = sc.w.wallet_usdc(mallory) - w0;
        sc.expect_eq("1 share pays exactly the model amount (1 atom)", (paid, m.out), (m.im_pay, 1));
        let c = st.cfg(&sc.w);
        sc.expect_eq("sv 1002, ss 1002, mallory 2 shares", (c.sv, c.senior_shares, st.receipt(&sc.w, &rec_m.pubkey()).shares), (1_002, 1_002, 2));

        // ---- the attack: donate 1000 tokens straight to the buffer (Core DepositBuffer needs no authority), then Sync
        ok!(sc, "mallory donates 1000 tokens to the buffer", st.donate(&mut sc.w, mallory, 1_000 * USDC));
        ok!(sc, "Sync", st.sync(&mut sc.w));
        let c = st.cfg(&sc.w);
        sc.expect("share price jumped (hundreds of thousands of atoms per share)", c.sv / c.senior_shares > 500_000, format!("sv {} ss {}", c.sv, c.senior_shares));
        sc.expect_eq("books == live NAV", c.sv + c.jv, st.live_nav(&sc.w));

        // ---- victim deposits small amounts at the inflated price: each verdict equals the model, none lands
        let rec_v = st.new_receipt(&mut sc.w);
        for amt in [5 * USDC, 100 * USDC, 1_000 * USDC] {
            let want = verdict(&st, &sc.w, amt);
            let t0 = (sc.w.wallet_usdc(bob), st.buffer(&sc.w), st.cfg(&sc.w).led(), st.cfg(&sc.w).senior_shares);
            let r = st.deposit_senior(&mut sc.w, bob, &rec_v, true, amt, 0, kept);
            sc.expect_eq(&format!("model says {amt} atoms is refused"), want.is_some(), true);
            sc.expect_err(&format!("victim deposit {amt} refused with the model's code {want:?}"), r, want);
            sc.expect_eq(&format!("victim funds, buffer, ledger unchanged after refusal of {amt}"), (sc.w.wallet_usdc(bob), st.buffer(&sc.w), st.cfg(&sc.w).led(), st.cfg(&sc.w).senior_shares), t0);
        }

        // ---- boundary: scan amounts from 1000 tokens; each model-refused one is refused 1090, the first model-pass lands
        let start = 1_000 * USDC;
        let (mut first_pass, mut refused_checked) = (0u64, 0);
        for a in start..start + 10_000_000 {
            if a > start + 9_000_000 && first_pass == 0 && refused_checked < 5 {
                break;
            }
            match verdict(&st, &sc.w, a) {
                Some(code) => {
                    if refused_checked < 25 || a % 9973 == 0 {
                        let t0 = (sc.w.wallet_usdc(bob), st.cfg(&sc.w).led());
                        let r = st.deposit_senior(&mut sc.w, bob, &rec_v, true, a, 0, kept);
                        let got = r.as_ref().err().and_then(|f| f.code);
                        sc.expect(&format!("boundary: {a} refused {code}"), got == Some(code) && t0 == (sc.w.wallet_usdc(bob), st.cfg(&sc.w).led()), format!("got {got:?}"));
                        refused_checked += 1;
                    }
                }
                None => {
                    first_pass = a;
                    break;
                }
            }
        }
        sc.expect("the scan met refusals before the first pass (the boundary is exercised)", refused_checked >= 5, format!("{refused_checked} refusals checked, first pass at {first_pass}"));
        sc.expect("a passing amount exists within one share's width", first_pass != 0, format!("first_pass {first_pass}"));
        let (pre, credit) = (st.cfg(&sc.w), st.credit_model(&sc.w, first_pass));
        let b0 = sc.w.wallet_usdc(bob);
        let settled = settle(true, 8000, pre.led(), st.live_nav(&sc.w));
        let exp_sh = senior_mint(pre.senior_shares, settled.sv, credit);
        ok!(sc, "first passing amount lands (guard passes, minShares = model)", st.deposit_senior(&mut sc.w, bob, &rec_v, true, first_pass, exp_sh, kept));
        let post = st.cfg(&sc.w);
        let got_sh = st.receipt(&sc.w, &rec_v.pubkey()).shares;
        sc.expect_eq("shares minted == model", got_sh, exp_sh);
        sc.expect_eq("sv grew by exactly the measured credit", post.sv - settled.sv, credit);
        let value = senior_redeem(got_sh, post.senior_shares, post.sv);
        sc.expect("minted shares worth <= credit (rounding never favours the depositor)", value <= credit, format!("value {value} credit {credit}"));
        sc.expect("loss at the deposit <= 1 bp of the credit", (credit - value) as u128 * 10_000 <= credit as u128, format!("loss {}", credit - value));
        sc.expect_eq("bob wallet debited exactly the amount", b0 - sc.w.wallet_usdc(bob), first_pass);

        // ---- exits: bob leaves 1 share first (1-share ticket at a high price), then everything; mallory leaves
        let bob_start = 20_000 * USDC;
        let one = {
            ok!(sc, "bob requests 1 share", st.request_exit(&mut sc.w, bob, &rec_v.pubkey(), 1));
            let u = st.receipt(&sc.w, &rec_v.pubkey()).unlock;
            sc.w.set_slot(u);
            let (w0, m, c0) = (sc.w.wallet_usdc(bob), st.exit_model(&sc.w, &rec_v.pubkey()), st.cfg(&sc.w));
            ok!(sc, "bob completes the 1-share exit", st.complete_exit(&mut sc.w, bob, &rec_v.pubkey()));
            let p = sc.w.wallet_usdc(bob) - w0;
            sc.expect_eq("1-share exit == model", p, m.im_pay);
            sc.expect("1-share exit never above exact pro-rata", p as u128 * c0.senior_shares as u128 <= m.settled.sv as u128, format!("paid {p}"));
            p
        };
        let rest = st.receipt(&sc.w, &rec_v.pubkey()).shares;
        ok!(sc, "bob requests the rest", st.request_exit(&mut sc.w, bob, &rec_v.pubkey(), rest));
        let u = st.receipt(&sc.w, &rec_v.pubkey()).unlock;
        sc.w.set_slot(u);
        let (w0, m) = (sc.w.wallet_usdc(bob), st.exit_model(&sc.w, &rec_v.pubkey()));
        ok!(sc, "bob completes the rest", st.complete_exit(&mut sc.w, bob, &rec_v.pubkey()));
        let paid_rest = sc.w.wallet_usdc(bob) - w0;
        sc.expect_eq("rest == model", paid_rest, m.im_pay);
        let bob_loss = bob_start as i128 - sc.w.wallet_usdc(bob) as i128;
        sc.expect(
            "victim's total loss is a bound by design: 0 <= loss <= 1 bp of the credit + 4 atoms of IM rounding (the program's own guard is 1 bp)",
            bob_loss >= 0 && bob_loss as u128 <= (credit / 10_000) as u128 + 4,
            format!("loss {bob_loss} atoms on {first_pass} (1bp = {}); 1-share part {one}", credit / 10_000),
        );

        let (w0, m) = (sc.w.wallet_usdc(mallory), (0, 0));
        let _ = m;
        ok!(sc, "mallory requests his 2 shares", st.request_exit(&mut sc.w, mallory, &rec_m.pubkey(), 2));
        let u = st.receipt(&sc.w, &rec_m.pubkey()).unlock;
        sc.w.set_slot(u);
        let m = st.exit_model(&sc.w, &rec_m.pubkey());
        ok!(sc, "mallory completes", st.complete_exit(&mut sc.w, mallory, &rec_m.pubkey()));
        let m_paid = sc.w.wallet_usdc(mallory) - w0;
        sc.expect_eq("mallory's exit == model", m_paid, m.im_pay);
        sc.expect(
            "attack unprofitable: mallory ends below his start (donation 1000 tokens lost mostly to junior/IM dead shares)",
            sc.w.wallet_usdc(mallory) < m_w0,
            format!("start {m_w0} end {}", sc.w.wallet_usdc(mallory)),
        );
        let c = st.cfg(&sc.w);
        sc.expect_eq("books == live NAV at the end", c.sv + c.jv, st.live_nav(&sc.w));
        sc.expect_eq("only dead senior shares remain", c.senior_shares, BT_DEAD_SHARES);
        let inv = sc.w.invariant_violations();
        sc.expect("Core invariants clean", inv.is_empty(), format!("{inv:?}"));
    });
}
