//! EarnTranche E1: init a senior / junior tranche on a flat PercolatorVault (PV) that serves a Core market, deposit into both
//! classes, and check the share accounting to the atom against the spec (`Companions/EarnTranche.lean`: `applyDeposit`, dead shares).
//!
//! Numbers (atoms, 1 USDC = 1e6): the first PV deposit mints `amount - 1000` PV shares (1000 PV dead shares), the first deposit into a class
//! mints `aPay - 1000` class shares (1000 class dead shares), later deposits mint `floor(aPay * S / V)` where V is the class value.
//! The senior deposit needs junior cover (`juniorMinBps` 10% of the senior claim), so the junior is funded first.
use scenario_harness::addons::earn::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

const NEEDS: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];

#[test]
fn addon_earn_e1_init_deposits() {
    run("addon-earn-e1-init-deposits", file!(), Expect::Pass, NEEDS, |sc| {
        let mut e = EarnStack::deploy(&mut sc.w, InitParams::default(), 6, MarketParams::default());
        let tok_before_holders = e.total_tokens(&sc.w);

        // ---- init state
        let c = e.cfg_state(&sc.w);
        sc.expect_eq("cfg version", c.version, 6);
        sc.expect_eq("cfg pda bump", c.pda_bump, e.pda_bump);
        sc.expect("cfg pins Core, PV, vault, receipt, portfolio, mints, cash account", c.percolator == sc.w.core && c.pv_program == e.pv && c.pv_vault == e.vault && c.pv_receipt == e.receipt
            && c.pv_portfolio == e.vault_pfl && c.senior_mint == e.s_mint && c.junior_mint == e.j_mint && c.cash_tok == e.cash_tok && c.dex == sc.w.dex && c.quote_mint == sc.w.mint, String::new());
        sc.expect("cfg params as given", c.senior_target_bps == 3000 && c.junior_min_bps == 1000 && c.withdraw_delay == 6 && c.exit_window == 6 && c.launch_every == 16 && c.launch_window == 8, String::new());
        sc.expect("no shares, no claim, no hw before the first deposit", c.senior_shares == 0 && c.junior_shares == 0 && c.senior_claim == 0 && c.hw_nav == 0 && c.tkt_pv == 0 && c.open_tickets == 0, format!("{c:?}"));
        let pins = sc.w.svm.get_account(&e.pins).unwrap();
        sc.expect("pins singleton: magic ETPN, Core and PV ids", pins.data.len() == PINS_SIZE && u32::from_le_bytes(pins.data[0..4].try_into().unwrap()) == MAGIC_ETPN
            && pins.data[8..40] == *sc.w.core.as_ref() && pins.data[40..72] == *e.pv.as_ref(), String::new());
        let s0 = e.snap(&sc.w);
        sc.expect("share mints start at supply 0", s0.s_supply == 0 && s0.j_supply == 0, String::new());
        sc.expect_eq("PV vault is empty", s0.pv_total, 0);

        let jane = e.holder(&mut sc.w, "jane", 1_000);
        let sam = e.holder(&mut sc.w, "sam", 1_000);
        let w0 = (sc.w.wallet_usdc(jane.u), sc.w.wallet_usdc(sam.u));

        // ---- junior genesis deposit 200 USDC
        let r = e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 200_000_000, 199_998_000);
        sc.expect_ok("jane deposits 200 into the junior (minSharesOut = the exact mint)", r);
        let s = e.snap(&sc.w);
        sc.expect_eq("jane junior shares = amount - 2000 (1000 PV dead + 1000 class dead)", sc.w.tok_balance(&jane.j_tok), 199_998_000);
        sc.expect_eq("junior class total (supply + dead)", s.j_total(), 199_999_000);
        sc.expect_eq("junior dead shares", s.cfg.junior_dead, DEAD);
        sc.expect_eq("junior shares ledger", s.cfg.junior_shares, 199_999_000);
        sc.expect_eq("PV total shares = amount", s.pv_total, 200_000_000);
        sc.expect_eq("tranche PV receipt shares = amount - 1000", s.rec_shares, 199_999_000);
        sc.expect_eq("vault portfolio capital = the deposit", s.cap, 200_000_000);
        sc.expect_eq("NAV = receipt shares priced at cap/T", s.nav, 199_999_000);
        sc.expect_eq("high-water mark follows the deposit", s.cfg.hw_nav, 199_999_000);
        sc.expect_eq("no senior claim yet", s.cfg.senior_claim, 0);
        sc.expect_eq("jane's wallet", sc.w.wallet_usdc(jane.u), w0.0 - 200_000_000);
        sc.expect_eq("Core total capital C = the vault's capital", sc.w.dex_u64(DEX_TOTAL_CAPITAL), 200_000_000);

        // ---- senior genesis deposit 100 USDC
        let r = e.deposit(&mut sc.w, &sam, CLASS_SENIOR, 100_000_000, 0);
        sc.expect_ok("sam deposits 100 into the senior", r);
        let s = e.snap(&sc.w);
        sc.expect_eq("sam senior shares = amount - 1000 (PV shares are 1:1 at price 1.0)", sc.w.tok_balance(&sam.s_tok), 99_999_000);
        sc.expect_eq("senior class total", s.s_total(), 100_000_000);
        sc.expect_eq("senior claim C = the deposit's NAV", s.cfg.senior_claim, 100_000_000);
        sc.expect_eq("PV total after", s.pv_total, 300_000_000);
        sc.expect_eq("receipt shares after", s.rec_shares, 299_999_000);
        sc.expect_eq("NAV after", s.nav, 299_999_000);
        sc.expect_eq("hw after", s.cfg.hw_nav, 299_999_000);
        sc.expect_eq("senior value = min(NAV, C)", s.senior_value(), 100_000_000);
        sc.expect_eq("junior value = NAV - senior value", s.junior_value(), 199_999_000);
        sc.expect_eq("sam's wallet", sc.w.wallet_usdc(sam.u), w0.1 - 100_000_000);

        // ---- second senior deposit 50: pro rata at price 1.0 (m = floor(aPay * S / C))
        let r = e.deposit(&mut sc.w, &sam, CLASS_SENIOR, 50_000_000, 0);
        sc.expect_ok("sam adds 50 to the senior", r);
        let s = e.snap(&sc.w);
        sc.expect_eq("sam minted floor(50e6 * 100e6 / 100e6)", sc.w.tok_balance(&sam.s_tok), 99_999_000 + 50_000_000);
        sc.expect_eq("senior total / claim", (s.s_total(), s.cfg.senior_claim), (150_000_000, 150_000_000));
        sc.expect_eq("NAV", s.nav, 349_999_000);

        // ---- second junior deposit 100
        let r = e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 100_000_000, 0);
        sc.expect_ok("jane adds 100 to the junior", r);
        let s = e.snap(&sc.w);
        sc.expect_eq("jane minted floor(100e6 * 199_999_000 / 199_999_000)", sc.w.tok_balance(&jane.j_tok), 199_998_000 + 100_000_000);
        sc.expect_eq("junior total", s.j_total(), 299_999_000);
        sc.expect_eq("NAV", s.nav, 449_999_000);
        sc.expect_eq("senior value + junior value = NAV", s.senior_value() + s.junior_value(), s.nav);
        sc.expect_eq("senior value (claim, whole)", s.senior_value(), 150_000_000);
        sc.expect_eq("junior value", s.junior_value(), 299_999_000);
        sc.expect_eq("Core total capital = 450e6 = the vault portfolio (no other Core deposits)", sc.w.dex_u64(DEX_TOTAL_CAPITAL), 450_000_000);
        sc.expect_eq("vault portfolio capital", sc.w.read_u64(&e.vault_pfl, PFL_CAPITAL), 450_000_000);
        sc.expect_eq("PV total shares", s.pv_total, 450_000_000);

        // ---- holders' values from shares: floor(shares * classValue / classTotal), never above the cash put in
        let jv = (sc.w.tok_balance(&jane.j_tok) as u128 * s.junior_value() as u128 / s.j_total() as u128) as u64;
        let sv = (sc.w.tok_balance(&sam.s_tok) as u128 * s.senior_value() as u128 / s.s_total() as u128) as u64;
        sc.expect_eq("jane's junior value (floor)", jv, 299_998_000 * 299_999_000 / 299_999_000);
        sc.expect_eq("sam's senior value (floor)", sv, 149_999_000);
        sc.expect("holders' values are below what they paid (the dead shares and PV dead shares are the floor of the first deposit)", jv <= 300_000_000 && sv <= 150_000_000, format!("{jv} {sv}"));

        // ---- minted shares can be priced by a second holder: a new depositor into a class at a non-trivial price gets exact floor shares
        let tom = e.holder(&mut sc.w, "tom", 1_000);
        let sn = e.snap(&sc.w);
        let r = e.deposit(&mut sc.w, &tom, CLASS_JUNIOR, 33_333_333, 0);
        sc.expect_ok("tom deposits 33_333_333 into the junior", r);
        let sa = e.snap(&sc.w);
        // PV mint floor(33_333_333 * 450e6 / 450e6) = 33_333_333; aEff = NAV rise; class mint floor(aPay * Sj / Vj)
        let a_eff = sa.nav - sn.nav;
        let want = (a_eff.min(33_333_333) as u128 * sn.j_total() as u128 / sn.junior_value() as u128) as u64;
        sc.expect_eq("tom's junior shares = floor(min(aEff, amount) * Sj / Vj)", sc.w.tok_balance(&tom.j_tok), want);
        sc.expect_eq("tom got exactly 33_333_333 shares at price 1.0 (Sj == Vj)", want, 33_333_333);

        // ---- token conservation across the whole flow (World invariants ran after every landed tx)
        sc.expect_eq("every quote token is still where the books say", e.total_tokens(&sc.w), tok_before_holders + 3_000_000_000);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}
