//! B2a: exits. Full and partial exits through the ticket flow (RequestExit -> delay -> CompleteExit) pay exactly the model value
//! (`seniorExit`: min(live pro-rata, claim share at request), then IM's whole-share payout), never more than the exact pro-rata
//! value (rounding is not in the exiter's favour), and the stayers' value per share never drops. The price is made odd first
//! (a donation + Sync), so floors actually bite. Ledger == model after every step; Core buffer and vault conservation hold.
use scenario_harness::addons::buffertranche::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::UserId;
use solana_address::Address;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "buffer_tranche"];
const USDC: u64 = 1_000_000;
macro_rules! ok {
    ($sc:ident, $name:expr, $e:expr) => {{
        let r = $e;
        $sc.expect_ok($name, r)
    }};
}

/// Request `x` shares, wait for the ticket, complete, and check everything against the model. Returns atoms paid.
fn exit_checked(sc: &mut Scenario, st: &BtStack, who: UserId, rec: &Address, x: u64, label: &str) -> u64 {
    let r = st.request_exit(&mut sc.w, who, rec, x);
    sc.expect_ok(&format!("{label}: request {x} shares"), r);
    let rc = st.receipt(&sc.w, rec);
    let c = st.cfg(&sc.w);
    sc.expect_eq(&format!("{label}: ticket cap == claim share at request"), rc.cap_val, claim_out(x, c.senior_shares, c.claim));
    sc.expect(&format!("{label}: ticket open, shares not burned"), rc.pending == x && rc.shares >= x, format!("{rc:?}"));
    let early = st.complete_exit(&mut sc.w, who, rec);
    sc.expect_err(&format!("{label}: complete before the delay is refused (timerActive)"), early, Some(berr::TIMER_ACTIVE));
    sc.w.set_slot(rc.unlock);
    let m = st.exit_model(&sc.w, rec);
    let (pre_cfg, w0) = (st.cfg(&sc.w), sc.w.wallet_usdc(who));
    let (buf0, dbuf0) = (st.buffer(&sc.w), sc.w.dex_u64(DEX_TOTAL_BUFFER));
    let r = st.complete_exit(&mut sc.w, who, rec);
    sc.expect_ok(&format!("{label}: complete"), r);
    let paid = sc.w.wallet_usdc(who) - w0;
    let post = st.cfg(&sc.w);
    sc.expect_eq(&format!("{label}: paid == model (IM whole-share payout of the capped value)"), paid, m.im_pay);
    sc.expect(&format!("{label}: paid <= redeemed value"), paid <= m.out, format!("paid {paid} out {}", m.out));
    sc.expect(
        &format!("{label}: paid never exceeds the exact pro-rata value (rounding does not favour the exiter)"),
        paid as u128 * pre_cfg.senior_shares as u128 <= x as u128 * m.settled.sv as u128,
        format!("paid {paid} * ss {} <= x {x} * sv {}", pre_cfg.senior_shares, m.settled.sv),
    );
    sc.expect_eq(&format!("{label}: Market.buffer fell by exactly what left the vault"), buf0 - st.buffer(&sc.w), dbuf0 - sc.w.dex_u64(DEX_TOTAL_BUFFER));
    sc.expect(&format!("{label}: buffer fell by >= paid (IM pool share rounding stays in the pool)"), buf0 - st.buffer(&sc.w) >= paid, format!("{}", buf0 - st.buffer(&sc.w)));
    let exp = settle(has_real_senior(post.senior_shares), post.senior_gain_bps, m.after, st.live_nav(&sc.w));
    sc.expect_eq(&format!("{label}: ledger == model seniorExit + settle"), post.led(), exp);
    sc.expect_eq(&format!("{label}: senior shares fell by x"), post.senior_shares, pre_cfg.senior_shares - x);
    sc.expect_eq(&format!("{label}: books == live NAV"), post.sv + post.jv, st.live_nav(&sc.w));
    sc.expect(
        &format!("{label}: stayers' value per share did not drop"),
        post.senior_shares == 0 || post.sv as u128 * pre_cfg.senior_shares as u128 >= m.settled.sv as u128 * post.senior_shares as u128,
        format!("sv {} ss {} -> sv {} ss {}", m.settled.sv, pre_cfg.senior_shares, post.sv, post.senior_shares),
    );
    sc.expect_eq(&format!("{label}: staging empty"), st.staging_balance(&sc.w), 0);
    paid
}

#[test]
fn addon_buffertranche_b2_exit() {
    run("addon-buffertranche-b2-exit", file!(), Expect::Pass, NEEDS, |sc| {
        let mut st = BtStack::deploy(&mut sc.w);
        ok!(sc, "InitTranche", st.init_tranche(&mut sc.w, TrParams::default()));
        let alice = sc.w.user("alice", 1_000);
        let bob = sc.w.user("bob", 1_000);
        let donor = sc.w.user("donor", 100);
        let creator = st.creator;
        ok!(sc, "junior 40", st.deposit_junior(&mut sc.w, creator, 40 * USDC, true));
        let (rec_a, rec_b) = (st.new_receipt(&mut sc.w), st.new_receipt(&mut sc.w));
        let kept = st.cfg(&sc.w).jv;
        ok!(sc, "alice 100", st.deposit_senior(&mut sc.w, alice, &rec_a, true, 100 * USDC, 0, kept));
        ok!(sc, "bob 60", st.deposit_senior(&mut sc.w, bob, &rec_b, true, 60 * USDC, 0, kept));

        // an odd gain: price per share stops being 1 and every floor matters
        let pre = st.cfg(&sc.w);
        let pre_v = st.live_nav(&sc.w);
        ok!(sc, "donation 12.345679 straight into the buffer", st.donate(&mut sc.w, donor, 12_345_679));
        ok!(sc, "Sync (permissionless)", st.sync(&mut sc.w));
        let post = st.cfg(&sc.w);
        let v = st.live_nav(&sc.w);
        sc.expect("donation visible in the live NAV", v > pre_v, format!("{pre_v} -> {v}"));
        sc.expect_eq("Sync ledger == model settle (gain order: deficits, then 80/20)", post.led(), settle(true, 8000, pre.led(), v));
        sc.expect_eq("books == live NAV after Sync", post.sv + post.jv, v);
        sc.expect("senior got 80% of the gain (floor), junior the rest", post.sv > pre.sv && post.jv > pre.jv, format!("{:?} -> {:?}", pre.led(), post.led()));

        // ---- bob: partial exit of a third (odd count)
        let b_sh = st.receipt(&sc.w, &rec_b.pubkey()).shares;
        let x1 = b_sh / 3 | 1;
        let paid_b1 = exit_checked(sc, &st, bob, &rec_b.pubkey(), x1, "bob partial");
        sc.expect_eq("bob keeps b_sh - x1 shares", st.receipt(&sc.w, &rec_b.pubkey()).shares, b_sh - x1);
        sc.expect("a partial exit paid something and not more than he put in per share", paid_b1 > 0 && paid_b1 < 60 * USDC, format!("{paid_b1}"));

        // ---- alice: full exit
        let a_sh = st.receipt(&sc.w, &rec_a.pubkey()).shares;
        let paid_a = exit_checked(sc, &st, alice, &rec_a.pubkey(), a_sh, "alice full");
        sc.expect_eq("alice has 0 shares", st.receipt(&sc.w, &rec_a.pubkey()).shares, 0);
        sc.expect("alice got her 100 back plus part of the gain", paid_a > 100 * USDC, format!("paid {paid_a}"));
        let ix = ix_close_receipt(st.bt, rec_a.pubkey(), sc.w.key(alice));
        ok!(sc, "CloseReceipt of the emptied receipt", sc.w.send_users(&[ix], &[alice]));

        // ---- bob: the rest
        let b_rest = st.receipt(&sc.w, &rec_b.pubkey()).shares;
        let paid_b2 = exit_checked(sc, &st, bob, &rec_b.pubkey(), b_rest, "bob rest");
        let fin = st.cfg(&sc.w);
        sc.expect_eq("only the 1000 dead senior shares remain", fin.senior_shares, BT_DEAD_SHARES);
        sc.expect("senior value left is dust (dead shares only)", fin.sv <= 1_000 * 2, format!("sv {}", fin.sv));
        sc.expect("bob total back >= 60 less nothing: his shares were bought at price <= 1 and a gain landed", paid_b1 + paid_b2 > 60 * USDC - 1_000, format!("{paid_b1}+{paid_b2}"));
        let inv = sc.w.invariant_violations();
        sc.expect("Core invariants clean", inv.is_empty(), format!("{inv:?}"));
    });
}
