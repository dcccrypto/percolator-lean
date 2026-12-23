//! C4 (composition, three add-ons on ONE market): a Launcher-created market + BufferTranche (first-loss capital in the market buffer)
//! + EarnTranche (senior / junior waterfall over a PercolatorVault whose allowed market is the SAME launched market).
//! Both tranches take LP money on the same market, Dex and vault; Core conservation is checked after every landed tx.
//!
//! Story. (1) Both tranches are filled: BufferTranche (junior 40, senior 100 -> Market.buffer) and EarnTranche (junior 200, senior
//! 100 -> PV vault portfolio). (2) A bankruptcy on the market: Core charges the buffer, the BufferTranche books drop junior-first;
//! the EarnTranche is untouched (its NAV, claim and share supplies do not move; the Earn vault is flat, so this shows the two tranches do not share state, not that Earn survives a loss). (3) The Earn vault gains 30 (zero-sum fixture): the
//! waterfall gives the senior its priority bump exactly as in addon-earn-e2, no effect on the BufferTranche. (4) Both senior LPs
//! exit (BufferTranche model value; EarnTranche exit cycle) and the Launcher fee split still sums to the fees accrued. Core conservation
//! (which covers every token the add-ons hold in the vault) is checked after every landed tx.
use scenario_harness::addons::buffertranche::*;
use scenario_harness::addons::earn::{EarnStack, InitParams, CLASS_JUNIOR, CLASS_SENIOR};
use scenario_harness::addons::launcher::ix_distribute;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "core_oracle_amm_matcher", "buffer_tranche", "earn_tranche"];
const USDC: u64 = 1_000_000;
macro_rules! ok {
    ($sc:ident, $name:expr, $e:expr) => {{
        let r = $e;
        $sc.expect_ok($name, r)
    }};
}

#[test]
fn c4_launcher_buffer_earn() {
    run("c4-launcher-buffer-earn", file!(), Expect::Pass, NEEDS, |sc| {
        let mut st = BtStack::deploy(&mut sc.w);
        ok!(sc, "InitTranche (BufferTranche)", st.init_tranche(&mut sc.w, TrParams::default()));
        let m = st.market;
        let mkt = sc.w.mkt(m);
        let creator = st.creator;
        let (alice, bob) = (sc.w.user("alice", 1_000), sc.w.user("bob", 1_000));
        ok!(sc, "BT junior 40", st.deposit_junior(&mut sc.w, creator, 40 * USDC, true));
        let (rec_a, rec_b) = (st.new_receipt(&mut sc.w), st.new_receipt(&mut sc.w));
        let kept = st.cfg(&sc.w).jv;
        ok!(sc, "BT alice senior 100", st.deposit_senior(&mut sc.w, alice, &rec_a, true, 100 * USDC, 0, kept));
        ok!(sc, "BT bob senior 60", st.deposit_senior(&mut sc.w, bob, &rec_b, true, 60 * USDC, 0, kept));

        // EarnTranche on the same launched market
        let mut e = EarnStack::deploy_on(&mut sc.w, InitParams::default(), 0, m);
        let jane = e.holder(&mut sc.w, "jane", 1_000);
        let sam = e.holder(&mut sc.w, "sam", 1_000);
        let cp = sc.w.user("cp", 1_000);
        ok!(sc, "cp deposits 400 into Core (the fixture counterparty)", sc.w.deposit(cp, 400));
        ok!(sc, "Earn jane junior 200", e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 200 * USDC, 0));
        ok!(sc, "Earn sam senior 100", e.deposit(&mut sc.w, &sam, CLASS_SENIOR, 100 * USDC, 0));
        let s0 = e.snap(&sc.w);
        sc.expect_eq("Earn bed: NAV = hw = 299_999_000, C = 100e6 (same numbers as on a plain market)", (s0.nav, s0.cfg.hw_nav, s0.cfg.senior_claim), (299_999_000, 299_999_000, 100_000_000));

        // ---- bankruptcy on the market
        let (carol, dave, frank, keeper) = (sc.w.user("carol", 1_000), sc.w.user("dave", 200), sc.w.user("frank", 200), sc.w.user("keeper", 0));
        for (u, a) in [(carol, 900), (dave, 102), (frank, 102)] {
            ok!(sc, "deposit", sc.w.deposit(u, a));
        }
        ok!(sc, "carol long / dave short 10", sc.w.trade(m, carol, dave, TRADE_OPEN, 10 * POS_SCALE));
        ok!(sc, "carol long / frank short 10", sc.w.trade(m, carol, frank, TRADE_OPEN, 10 * POS_SCALE));
        st.price_to(&mut sc.w, 111 * POS_SCALE);
        let pre = st.cfg(&sc.w);
        let (v_pre, buf_pre) = (st.live_nav(&sc.w), st.buffer(&sc.w));
        let earn_pre = e.snap(&sc.w);
        let c_dave = sc.w.equity_in_core(dave);
        ok!(sc, "Liquidate mode 0 on dave (bankrupt)", sc.w.liquidate(m, dave, keeper, 0, 0));
        let (buf_mid, v_mid) = (st.buffer(&sc.w), st.live_nav(&sc.w));
        sc.expect_eq("the buffer paid the shortfall (110 - equity)", buf_pre - buf_mid, 110 * USDC - c_dave.min(110 * USDC));
        ok!(sc, "BT Sync", st.sync(&mut sc.w));
        let c1 = st.cfg(&sc.w);
        sc.expect_eq("BT ledger == model settle", c1.led(), settle(true, 8000, pre.led(), v_mid));
        sc.expect_eq("BT junior absorbed exactly the NAV drop", pre.jv - c1.jv, v_pre - v_mid);
        sc.expect_eq("BT senior value untouched", c1.sv, pre.sv);
        ok!(sc, "Earn Sync after the bankruptcy", e.sync(&mut sc.w, false));
        let earn_post = e.snap(&sc.w);
        sc.expect_eq("EarnTranche does not move: NAV, claim, hw, share supplies", (earn_post.nav, earn_post.cfg.senior_claim, earn_post.cfg.hw_nav, earn_post.s_supply, earn_post.j_supply), (earn_pre.nav, earn_pre.cfg.senior_claim, earn_pre.cfg.hw_nav, earn_pre.s_supply, earn_pre.j_supply));

        // ---- the Earn vault gains 30: waterfall as in addon-earn-e2; the BufferTranche does not move
        let bt_before = st.cfg(&sc.w).led();
        e.gain(&mut sc.w, cp, 30 * USDC);
        ok!(sc, "Earn Sync (gain)", e.sync(&mut sc.w, false));
        let s = e.snap(&sc.w);
        sc.expect_eq("Earn claim C = 100e6 + 3_000_000 (senior priority bump)", s.cfg.senior_claim, 103_000_000);
        sc.expect_eq("Earn senior value = min(NAV, C), junior = the residual, sum = NAV", (s.senior_value(), s.junior_value(), s.senior_value() + s.junior_value()), (103_000_000, 226_998_900, s.nav));
        ok!(sc, "BT Sync (nothing changed there)", st.sync(&mut sc.w));
        sc.expect_eq("BT ledger unchanged by the Earn gain", st.cfg(&sc.w).led(), bt_before);

        // ---- exits: BT senior alice at the model value, Earn senior sam through the exit cycle
        let sh = st.receipt(&sc.w, &rec_a.pubkey()).shares;
        ok!(sc, "BT alice requests all", st.request_exit(&mut sc.w, alice, &rec_a.pubkey(), sh));
        let ta = st.receipt(&sc.w, &rec_a.pubkey());
        sc.w.set_slot(ta.unlock);
        let (mdl, w0) = (st.exit_model(&sc.w, &rec_a.pubkey()), sc.w.wallet_usdc(alice));
        ok!(sc, "BT alice completes", st.complete_exit(&mut sc.w, alice, &rec_a.pubkey()));
        sc.expect_eq("BT alice paid == model", sc.w.wallet_usdc(alice) - w0, mdl.im_pay);
        let sam_sh = sc.w.tok_balance(&sam.s_tok);
        let pre_exit = e.snap(&sc.w);
        // launch value of the ticket (EarnTranche spec): floor(shares * min(NAV, C) / S); PV pays at most that
        let launch_value = (sam_sh as u128 * pre_exit.nav.min(pre_exit.cfg.senior_claim) as u128 / pre_exit.s_total() as u128) as u64;
        let t = e.request_exit(&mut sc.w, &sam, CLASS_SENIOR, sam_sh);
        let t = sc.expect_ok("Earn sam requests exit of all his senior shares", t).unwrap();
        let paid = e.exit_cycle(&mut sc.w, &t);
        let paid = sc.expect_ok("Earn sam's exit cycle (Sync + LaunchBatch + CompleteExit + CloseBatch)", paid).unwrap_or(0);
        sc.expect("sam is paid his launch value to within PV's rounding (<= launch value, at most 3 atoms below)", paid <= launch_value && launch_value - paid <= 3, format!("paid {paid} launch value {launch_value}"));

        // ---- fee split on this market
        let acc = sc.w.read_u64(&mkt, MKT_REWARD_ACCRUED);
        let creator_kp = sc.w.users[creator.0].kp.insecure_clone();
        let toks = (sc.w.token_account(&st.protocol_owner, 0), sc.w.token_account(&creator_kp.pubkey(), 0), sc.w.token_account(&st.split, 0));
        let buf0 = st.buffer(&sc.w);
        let dix = ix_distribute(st.lp, st.lcfg, st.record, sc.w.core, sc.w.dex, mkt, st.split, sc.w.mint, sc.w.vault, toks.0, toks.1, toks.2, Keypair::new().pubkey(), Keypair::new().pubkey());
        ok!(sc, "Launcher Distribute", sc.w.send_as(&[dix], &[]));
        let share = st.buffer(&sc.w) - buf0;
        let (p, c, b) = (sc.w.tok_balance(&toks.0), sc.w.tok_balance(&toks.1), sc.w.tok_balance(&toks.2));
        sc.expect_eq("protocol + creator + transit + buffer share == fees accrued", p + c + b + share, acc);
        ok!(sc, "BT Sync after the fee deposit", st.sync(&mut sc.w));
        let cf = st.cfg(&sc.w);
        sc.expect_eq("BT books == live NAV at the end", cf.sv + cf.jv, st.live_nav(&sc.w));
        let inv = sc.w.invariant_violations();
        sc.expect("Core invariants clean at the end", inv.is_empty(), format!("{inv:?}"));
    });
}
