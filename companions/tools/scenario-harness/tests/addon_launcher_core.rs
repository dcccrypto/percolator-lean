//! Launcher (certified ELF `launcher` c0377405, v10) on real Core: scenarios L1 (launch), L2 (fee split), L3 (refusals), L4 (no creator lever).
//!
//! Oracle class 0 (Toly OracleAdapter). The launched market's oracle authority is the adapter cfg's PDA; these scenarios do not
//! need the adapter cfg to exist (LaunchMarket only pins the PDA); the Activate flow (L5) is in `addon_launcher_activate.rs`.
//! Every Launcher-created Core market is registered in `World::extra_markets`, so the conservation checks cover it after every tx.
use scenario_harness::addons::launcher::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::{UserId, World};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault"];

fn tok_bal(w: &World, t: &Address) -> u64 {
    w.tok_balance(t)
}

fn two_traders(sc: &mut Scenario) -> (UserId, UserId) {
    let a = sc.w.user("alice", 1_000);
    let b = sc.w.user("bob", 1_000);
    sc.w.deposit(a, 500).unwrap();
    sc.w.deposit(b, 500).unwrap();
    (a, b)
}

/// L1: LaunchMarket through the real Launcher creates an Active Core market with exactly the launched terms; the record, the cfg
/// counter and the market's birth fields (reward recipient = split PDA, buffer auth = IM buffer pool PDA, oracle auth = OracleAdapter
/// PDA, no insurance auth, no fronting) match the spec; the market is registered with the world and conservation holds.
#[test]
fn l1_launch_market() {
    run("addon-launcher-l1-launch", file!(), Expect::Pass, NEEDS, |sc| {
        let st = LauncherStack::deploy(&mut sc.w, InitParams::default());
        let c = st.cfg_state(&sc.w);
        sc.expect(
            "L0.init: cfg pins Core, Dex, mint, IM, OA, PV, protocolOwner and the fee split",
            c.version == LAUNCHER_VERSION
                && c.percolator == sc.w.core
                && c.dex == sc.w.dex
                && c.quote_mint == sc.w.mint
                && c.protocol_owner == st.protocol_owner.pubkey()
                && c.insurance_module == st.im
                && c.oracle_adapter == st.oa
                && c.percolator_vault == st.pv
                && c.protocol_bps == 2000
                && c.buffer_bps == 1200
                && c.lp_bps == 3200
                && c.min_trade_fee_bps == 5
                && c.buf_cooldown == 0
                && c.buf_delay == 300
                && c.min_lp_lockup == 150
                && c.lp_drip_slots == 1200
                && c.market_count == 0
                && c.feed_registry == st.registry
                && c.pyth_push_prog == st.push_prog
                && c.feed_owner0 == st.pyth_owner,
            format!("{c:?}"),
        );

        let creator = Keypair::new();
        let p = LaunchParams::default();
        let slot0 = sc.w.slot();
        let l = st.launch(&mut sc.w, &creator, &p);
        let m = l.market;
        sc.expect("market registered in world.extra_markets", sc.w.extra_markets.contains(&m), format!("{m}"));
        sc.expect_eq("market is owned by Core", sc.w.svm.get_account(&m).unwrap().owner, sc.w.core);

        // the Core market, as created by the Launcher's CPI
        sc.expect_eq("market Active", sc.w.read_u8(&m, MKT_STATUS), STATUS_ACTIVE);
        sc.expect_eq("mark = initPrice", mkt_u64(&sc.w, &m, MKT_MARK_PRICE), p.init_price);
        sc.expect_eq("imBps", mkt_u64(&sc.w, &m, MKT_IM_BPS), p.im_bps);
        sc.expect_eq("mmBps", mkt_u64(&sc.w, &m, MKT_MM_BPS), p.mm_bps);
        sc.expect_eq("liqFeeBps", mkt_u64(&sc.w, &m, MKT_LIQ_FEE_BPS), p.liq_fee_bps);
        sc.expect_eq("tradeFeeBps", mkt_u64(&sc.w, &m, MKT_TRADE_FEE_BPS), p.trade_fee_bps);
        sc.expect_eq("maxMoveBps", mkt_u64(&sc.w, &m, MKT_MAX_MOVE_BPS), p.max_move_bps);
        sc.expect_eq("maxOi", mkt_u64(&sc.w, &m, MKT_MAX_OI), p.max_oi);
        sc.expect_eq("maxStaleness", mkt_u64(&sc.w, &m, MKT_MAX_STALENESS), p.max_staleness);
        sc.expect_eq("minMm", mkt_u64(&sc.w, &m, MKT_MIN_MM), p.min_mm);
        sc.expect_eq("fundingCfg", mkt_u64(&sc.w, &m, MKT_FUNDING_CFG), p.funding_cfg);
        sc.expect_eq("exitWindow is 0 (the Launcher's CPI passes 0)", mkt_u64(&sc.w, &m, MKT_EXIT_WINDOW), 0);
        sc.expect_eq("lastOracleSlot stamped at birth", mkt_u64(&sc.w, &m, MKT_LAST_ORACLE_SLOT), sc.w.slot());
        sc.expect("OI zero, nothing accrued", mkt_u64(&sc.w, &m, MKT_OI_LONG) == 0 && mkt_u64(&sc.w, &m, MKT_REWARD_ACCRUED) == 0 && mkt_u64(&sc.w, &m, MKT_BUFFER) == 0, String::new());
        sc.expect_eq("market.dex", mkt_key(&sc.w, &m, MKT_DEX), sc.w.dex);
        sc.expect_eq("rewardRecipient = split PDA", mkt_key(&sc.w, &m, MKT_REWARD_RECIPIENT), l.split);
        sc.expect_eq("oracleAuth = OracleAdapter PDA of the named cfg", mkt_key(&sc.w, &m, MKT_ORACLE_AUTH), l.oracle_auth);
        sc.expect_eq("bufferAuth = IM buffer pool PDA (cooldown 0, delay 300)", mkt_key(&sc.w, &m, MKT_BUFFER_AUTH), l.buf_pool);
        sc.expect_eq("insuranceAuth zero", mkt_key(&sc.w, &m, MKT_INSURANCE_AUTH), Address::default());
        let mf = sc.w.svm.get_account(&m).unwrap().data;
        sc.expect_eq("maxFrontBps 0", u16::from_le_bytes([mf[MKT_MAX_FRONT_BPS], mf[MKT_MAX_FRONT_BPS + 1]]), 0u16);
        let mid = mkt_u64(&sc.w, &m, MKT_MARKET_ID);

        // the record
        let r = st.record_of(&sc.w, &l);
        sc.expect_eq("record owned by the launcher", sc.w.svm.get_account(&l.rec()).unwrap().owner, st.lp);
        sc.expect(
            "record fields: cfg, market, creator, marketId, fee snapshots, class 0, adapter cfg, oracleBump 0 until Activate, unverified, no vault",
            r.cfg == st.cfg
                && r.market == m
                && r.creator == creator.pubkey()
                && r.market_id == mid
                && r.protocol_bps == 2000
                && r.buffer_bps == 1200
                && r.lp_bps == 3200
                && r.trade_fee_bps == p.trade_fee_bps
                && r.oracle_class == 0
                && r.adapter_cfg == l.oracle_cfg.pubkey()
                && r.oracle_bump == 0
                && r.split_bump == l.split_bump
                && r.verified == 0
                && r.lp_portfolio == Address::default()
                && r.launch_slot >= slot0
                && r.launch_slot <= sc.w.slot()
                && r.cum_protocol == 0
                && r.cum_buffer == 0
                && r.cum_lp == 0
                && r.cum_creator == 0
                && r.held_lp == 0
                && r.distributions == 0,
            format!("{r:?}"),
        );
        sc.expect_eq("cfg.marketCount == 1", st.cfg_state(&sc.w).market_count, 1);

        // a second launch gets its own market id and record
        let l2 = st.launch(&mut sc.w, &creator, &p);
        let mid2 = mkt_u64(&sc.w, &l2.market, MKT_MARKET_ID);
        sc.expect("second launch: distinct market id, record, split PDA", mid2 != mid && l2.rec() != l.rec() && l2.split != l.split, format!("{mid} vs {mid2}"));
        sc.expect_eq("cfg.marketCount == 2", st.cfg_state(&sc.w).market_count, 2);
        sc.expect("both markets registered", sc.w.extra_markets == vec![l.market, l2.market], String::new());

        // the launched market takes trades without Activate (Core does not care), and the Core invariants stay clean
        let (a, b) = two_traders(sc);
        let r = trade(&mut sc.w, &m, a, b, TRADE_OPEN, 10 * POS_SCALE);
        sc.expect_ok("trade on the launched market", r);
        sc.expect_eq("OI long", mkt_u64(&sc.w, &m, MKT_OI_LONG), 10 * POS_SCALE);
        sc.expect_eq("OI short", mkt_u64(&sc.w, &m, MKT_OI_SHORT), 10 * POS_SCALE);
    });
}

/// L2: fee split. Trades accrue Core fees in `rewardAccrued`; Distribute splits them exactly per the record's snapshots
/// (protocol 20% / buffer 12% / LP 32% / creator = the remainder), the LP leg is HELD in Core while no vault is bound, a second
/// Distribute with nothing new is refused (909), dust shares floor to 0 and the creator takes the remainder, and no atom is lost.
#[test]
fn l2_fee_split() {
    run("addon-launcher-l2-fee-split", file!(), Expect::Pass, NEEDS, |sc| {
        let st = LauncherStack::deploy(&mut sc.w, InitParams::default());
        let creator = Keypair::new();
        let p = LaunchParams::default();
        let l = st.launch(&mut sc.w, &creator, &p);
        let m = l.market;
        let (a, b) = two_traders(sc);
        let toks = st.dist_tokens(&mut sc.w, &l);
        let mark = mkt_u64(&sc.w, &m, MKT_MARK_PRICE);
        let mut total_fees = 0u64;

        // nothing accrued yet
        let r = st.distribute(&mut sc.w, &l, toks);
        sc.expect_err("D0: Distribute on a fresh market is refused (nothingAccrued 909)", r, Some(lerr::NOTHING_ACCRUED));

        // T1: open 10 units at $100: notional 1000 USDC, fee ceil(1e9 * 10 / 1e4) = 1_000_000 per side
        let qty = 10 * POS_SCALE;
        let fee = trade_fee(qty, mark, p.trade_fee_bps);
        sc.expect_eq("per-side fee is 1_000_000", fee, 1_000_000);
        let eq_before = sc.w.equity_in_core(a) + sc.w.equity_in_core(b);
        let r = trade(&mut sc.w, &m, a, b, TRADE_OPEN, qty);
        sc.expect_ok("T1: open 10 units", r);
        total_fees += 2 * fee;
        let eq_after = sc.w.equity_in_core(a) + sc.w.equity_in_core(b);
        sc.expect_eq("T1: both traders paid the fee out of capital+locked", eq_before - eq_after, 2 * fee);
        sc.expect_eq("T1: rewardAccrued == 2 x fee", mkt_u64(&sc.w, &m, MKT_REWARD_ACCRUED), 2 * fee);
        sc.expect_eq("T1: Dex.totalRewards == rewardAccrued", sc.w.dex_u64(DEX_TOTAL_REWARDS), 2 * fee);

        // D1: the exact split of A = 2_000_000
        let acc = 2 * fee;
        let (wp, wb, wl) = (acc * 2000 / 10_000, acc * 1200 / 10_000, acc * 3200 / 10_000);
        let wc = acc - wp - wb - wl;
        sc.expect("D1: plan is 400_000 / 240_000 / 640_000 / 720_000", (wp, wb, wl, wc) == (400_000, 240_000, 640_000, 720_000), format!("{wp} {wb} {wl} {wc}"));
        let (p0, c0, bt0) = (tok_bal(&sc.w, &toks.0), tok_bal(&sc.w, &toks.1), tok_bal(&sc.w, &toks.2));
        let (f0, b0, v0, cap0) = (sc.w.dex_u64(DEX_TOTAL_REWARDS), sc.w.dex_u64(DEX_TOTAL_BUFFER), sc.w.dex_u64(DEX_VAULT_BALANCE), sc.w.dex_u64(DEX_TOTAL_CAPITAL));
        let buf0 = mkt_u64(&sc.w, &m, MKT_BUFFER);
        // anyone may run it: the world payer pays, no creator / protocol signature
        let r = st.distribute(&mut sc.w, &l, toks);
        sc.expect_ok("D1: Distribute (permissionless, no vault bound)", r);
        sc.expect_eq("D1: protocol token +20%", tok_bal(&sc.w, &toks.0) - p0, wp);
        sc.expect_eq("D1: creator token +36% (not 68%: the LP leg is held)", tok_bal(&sc.w, &toks.1) - c0, wc);
        sc.expect_eq("D1: buffer transit account back to its start (claimed then deposited)", tok_bal(&sc.w, &toks.2), bt0);
        sc.expect_eq("D1: Core market buffer +12%", mkt_u64(&sc.w, &m, MKT_BUFFER) - buf0, wb);
        sc.expect_eq("D1: rewardAccrued left == the held LP leg", mkt_u64(&sc.w, &m, MKT_REWARD_ACCRUED), wl);
        let r = st.record_of(&sc.w, &l);
        sc.expect(
            "D1: record counters",
            r.cum_protocol == wp && r.cum_buffer == wb && r.cum_creator == wc && r.cum_lp == 0 && r.held_lp == wl && r.distributions == 1,
            format!("{r:?}"),
        );
        sc.expect_eq("D1: Dex F fell by protocol + buffer + creator", f0 - sc.w.dex_u64(DEX_TOTAL_REWARDS), wp + wb + wc);
        sc.expect_eq("D1: Dex B rose by the buffer leg", sc.w.dex_u64(DEX_TOTAL_BUFFER) - b0, wb);
        sc.expect_eq("D1: Dex V fell by what left the vault (protocol + creator)", v0 - sc.w.dex_u64(DEX_VAULT_BALANCE), wp + wc);
        sc.expect_eq("D1: Dex C unchanged (no LP vault bound)", sc.w.dex_u64(DEX_TOTAL_CAPITAL), cap0);

        // D2: nothing new: refused, held leg not split again
        let r = st.distribute(&mut sc.w, &l, toks);
        sc.expect_err("D2: second Distribute with nothing new is refused (nothingAccrued 909)", r, Some(lerr::NOTHING_ACCRUED));
        sc.expect_eq("D2: held LP leg unchanged", st.record_of(&sc.w, &l).held_lp, wl);

        // D3 dust: 1 base unit -> fee 1 per side, accrued 2; protocol / buffer / LP floor to 0, the creator takes both atoms
        let fee_d = trade_fee(1, mark, p.trade_fee_bps);
        let r = trade(&mut sc.w, &m, a, b, TRADE_OPEN, 1);
        sc.expect_ok("D3: dust trade of 1 base unit", r);
        total_fees += 2 * fee_d;
        sc.expect_eq("D3: accrued on top of held == 2 x dust fee", mkt_u64(&sc.w, &m, MKT_REWARD_ACCRUED), wl + 2 * fee_d);
        let (p1, c1) = (tok_bal(&sc.w, &toks.0), tok_bal(&sc.w, &toks.1));
        let r = st.distribute(&mut sc.w, &l, toks);
        sc.expect_ok("D3: Distribute of dust", r);
        let rr = st.record_of(&sc.w, &l);
        sc.expect(
            "D3: protocol +0, creator +2 (zero shares skipped), held LP unchanged, 2 distributions",
            tok_bal(&sc.w, &toks.0) == p1 && tok_bal(&sc.w, &toks.1) - c1 == 2 * fee_d && rr.held_lp == wl && rr.distributions == 2 && mkt_u64(&sc.w, &m, MKT_REWARD_ACCRUED) == wl,
            format!("{rr:?}"),
        );

        // T2/D4: a second full-size accrual: the held leg is NOT re-split, only the new accrual is
        let r = trade(&mut sc.w, &m, a, b, TRADE_OPEN, qty);
        sc.expect_ok("T2: open 10 more units", r);
        total_fees += 2 * fee;
        let held_before = st.record_of(&sc.w, &l).held_lp;
        let (p2, c2, buf2) = (tok_bal(&sc.w, &toks.0), tok_bal(&sc.w, &toks.1), mkt_u64(&sc.w, &m, MKT_BUFFER));
        let r = st.distribute(&mut sc.w, &l, toks);
        sc.expect_ok("D4: Distribute", r);
        let rr = st.record_of(&sc.w, &l);
        sc.expect("D4: same split of the NEW accrual only", tok_bal(&sc.w, &toks.0) - p2 == wp && tok_bal(&sc.w, &toks.1) - c2 == wc && mkt_u64(&sc.w, &m, MKT_BUFFER) - buf2 == wb, format!("{rr:?}"));
        sc.expect_eq("D4: held LP leg grew by exactly the new LP share", rr.held_lp, held_before + wl);
        sc.expect_eq("D4: rewardAccrued == held", mkt_u64(&sc.w, &m, MKT_REWARD_ACCRUED), rr.held_lp);

        // Z: every fee atom is paid out or held
        let rr = st.record_of(&sc.w, &l);
        sc.expect_eq("Z: cumProtocol + cumBuffer + cumLp + cumCreator + held == all fees charged", rr.cum_protocol + rr.cum_buffer + rr.cum_lp + rr.cum_creator + rr.held_lp, total_fees);
        sc.expect_eq("Z: protocol + creator tokens == their counters", tok_bal(&sc.w, &toks.0) + tok_bal(&sc.w, &toks.1), rr.cum_protocol + rr.cum_creator);
        sc.expect_eq("Z: Core buffer == cumBuffer", mkt_u64(&sc.w, &m, MKT_BUFFER), rr.cum_buffer);
        sc.expect_eq("Z: buffer transit account is empty", tok_bal(&sc.w, &toks.2), 0);
    });
}

fn patch_pk(ix: &mut solana_instruction::Instruction, off: usize, k: &Address) {
    ix.data[off..off + 32].copy_from_slice(k.as_ref());
}

/// L3: refusals. Unauthorised / malformed LaunchMarket and InitLauncher are refused with the spec error codes (LErr) and
/// leave no market, no record and an unchanged cfg counter.
#[test]
fn l3_negative() {
    run("addon-launcher-l3-negative", file!(), Expect::Pass, NEEDS, |sc| {
        let st = LauncherStack::deploy(&mut sc.w, InitParams::default());
        let creator = Keypair::new();
        let stranger = Keypair::new();
        sc.w.fund_sol(&stranger.pubkey(), 1_000_000_000);
        let p = LaunchParams::default();
        let n_markets = |sc: &Scenario| sc.w.extra_markets.len();

        // ---- InitLauncher
        let r = st.try_init(&mut sc.w, &stranger, &InitParams::default());
        sc.expect_err("I0: InitLauncher by a key that is not the upgrade authority (notAuthorized 919)", r, Some(lerr::NOT_AUTHORIZED));
        let adm = sc.w.admin.insecure_clone(); let r = st.try_init(&mut sc.w, &adm, &InitParams { protocol_bps: 9500, buffer_bps: 600, lp_bps: 0, ..Default::default() });
        sc.expect_err("I1: protocol + buffer > 100% (badParams 907)", r, Some(lerr::BAD_PARAMS));
        let adm = sc.w.admin.insecure_clone(); let r = st.try_init(&mut sc.w, &adm, &InitParams { lp_bps: 6801, ..Default::default() });
        sc.expect_err("I2: protocol + buffer + lp > 100% (badParams 907)", r, Some(lerr::BAD_PARAMS));
        let adm = sc.w.admin.insecure_clone(); let r = st.try_init(&mut sc.w, &adm, &InitParams { min_lp_lockup: 10, ..Default::default() });
        sc.expect_err("I3: LP lockup below the 150-slot floor (badParams 907)", r, Some(lerr::BAD_PARAMS));
        let adm = sc.w.admin.insecure_clone(); let r = st.try_init(&mut sc.w, &adm, &InitParams { lp_drip_slots: 8 * 150 - 1, ..Default::default() });
        sc.expect_err("I4: drip window below 8 x lockup (badParams 907)", r, Some(lerr::BAD_PARAMS));
        let adm = sc.w.admin.insecure_clone(); let r = st.try_init(&mut sc.w, &adm, &InitParams { min_trade_fee_bps: 0, ..Default::default() });
        sc.expect_err("I5: min trade fee 0 (badParams 907)", r, Some(lerr::BAD_PARAMS));
        // re-init of the live cfg: a builtin error, cfg unchanged
        {
            let admin = sc.w.admin.insecure_clone();
            let ix = ix_init_launcher(st.lp, st.cfg, st.registry, sc.w.core, sc.w.dex, stranger.pubkey(), st.im, st.oa, st.pv, admin.pubkey(), st.push_prog, &[st.pyth_owner], &InitParams { protocol_bps: 0, ..Default::default() });
            let (ck, rk) = (st.cfg_kp.insecure_clone(), st.reg_kp.insecure_clone());
            let r = sc.w.send_as(&[ix], &[&ck, &rk, &admin]);
            sc.expect("I6: re-InitLauncher on the live cfg is refused", r.is_err(), format!("{:?}", r.as_ref().err().map(|e| e.text.clone())));
            sc.expect_eq("I6: cfg protocolOwner unchanged", st.cfg_state(&sc.w).protocol_owner, st.protocol_owner.pubkey());
        }

        // ---- LaunchMarket: terms
        let l = st.prepare(&mut sc.w, &creator, &LaunchParams { trade_fee_bps: 4, ..p.clone() }, &LaunchOpts::default());
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("L1: tradeFeeBps 4 < the cfg floor 5 (feeTooLow 906)", r, Some(lerr::FEE_TOO_LOW));
        let l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts { split_for: Some(stranger.pubkey()), ..Default::default() });
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("L2: rewardRecipient PDA derived from another record (badSplitPda 905)", r, Some(lerr::BAD_SPLIT_PDA));
        let l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts { buffer_auth: Some(stranger.pubkey()), ..Default::default() });
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("L3: bufferAuth = a wallet (badBufferAuth 911)", r, Some(lerr::BAD_BUFFER_AUTH));
        let mut l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts::default());
        let (wrong_delay, _) = derive_buf_pool(&st.im, &l.market, st.init.buf_cooldown, 0);
        patch_pk(&mut l.ix, 120, &wrong_delay);
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("L4: bufferAuth = IM buffer pool with delay 0 instead of 300 (badBufferAuth 911)", r, Some(lerr::BAD_BUFFER_AUTH));
        let l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts { insurance_auth: Some(stranger.pubkey()), ..Default::default() });
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("L5: insuranceAuth nonzero (badInsuranceAuth 912)", r, Some(lerr::BAD_INSURANCE_AUTH));
        let l = st.prepare(&mut sc.w, &creator, &LaunchParams { mm_bps: 200, ..p.clone() }, &LaunchOpts::default());
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("L6: mmBps below Core's envelope: Core CreateMarket rejects through the CPI (invalidParams 103)", r, Some(perr::INVALID_PARAMS));
        let l = st.prepare(&mut sc.w, &creator, &LaunchParams { max_staleness: 100, ..p.clone() }, &LaunchOpts::default());
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("L7: class 0 maxStaleness 100 below the 316-slot floor (markTerms 1095)", r, Some(lerr::MARK_TERMS));

        // ---- LaunchMarket: oracle class / pins
        let l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts { oracle_auth: Some(stranger.pubkey()), ..Default::default() });
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("O1: oracleAuth = a wallet (badAdapter 913)", r, Some(lerr::BAD_ADAPTER));
        let other = Keypair::new().pubkey();
        let l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts { oracle_auth: Some(derive_oracle_auth(&st.oa, &other).0), ..Default::default() });
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("O2: oracleAuth = OA PDA of another cfg than the one named (badAdapter 913)", r, Some(lerr::BAD_ADAPTER));
        let l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts { oracle_class: 1, ..Default::default() });
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("O3: oracle class 1 (FeedRelay) on a cfg without a FeedRelay program (badAdapter 913)", r, Some(lerr::BAD_ADAPTER));
        let l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts { oracle_class: 7, ..Default::default() });
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("O4: unknown oracle class 7 (badAdapter 913)", r, Some(lerr::BAD_ADAPTER));
        let mut l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts::default());
        patch_pk(&mut l.ix, 152, &Address::default());
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("O5: zero oracle cfg (badAdapter 913)", r, Some(lerr::BAD_ADAPTER));

        // ---- LaunchMarket: authorisation and identity
        let mut l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts::default());
        l.ix.accounts[2].is_signer = false;
        let r = sc.w.send_as(&[l.ix.clone()], &[&l.record]);
        sc.expect("A1: creator does not sign: refused (MissingRequiredSignature)", matches!(&r, Err(f) if f.text.contains("MissingRequiredSignature")), format!("{:?}", r.as_ref().err().map(|e| e.text.clone())));
        let mut l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts::default());
        l.ix.accounts[1].is_signer = false;
        let r = sc.w.send_as(&[l.ix.clone()], &[&creator]);
        sc.expect("A2: record does not sign: refused (MissingRequiredSignature)", matches!(&r, Err(f) if f.text.contains("MissingRequiredSignature")), format!("{:?}", r.as_ref().err().map(|e| e.text.clone())));
        let mut l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts::default());
        l.ix.accounts[3].pubkey = Keypair::new().pubkey();
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("A3: percolator account is not the cfg's Core (progMismatch 900)", r, Some(lerr::PROG_MISMATCH));
        let mut l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts::default());
        l.ix.accounts[4].pubkey = Keypair::new().pubkey();
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("A4: dex is not the cfg's Dex (dexMismatch 901)", r, Some(lerr::DEX_MISMATCH));
        let mut l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts::default());
        l.ix.accounts[6].pubkey = Keypair::new().pubkey();
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect_err("A5: mint is not the cfg's quote mint (mintMismatch 902)", r, Some(lerr::MINT_MISMATCH));
        // a cfg of another version under the launcher program id (an in-place upgrade over an old cfg)
        {
            let mut old = sc.w.svm.get_account(&st.cfg).unwrap().data;
            old[4] = 5;
            let old_cfg = Keypair::new().pubkey();
            sc.w.set_data(&old_cfg, &st.lp, old);
            let l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts { cfg: Some(old_cfg), ..Default::default() });
            let r = st.send_launch(&mut sc.w, &l);
            sc.expect_err("A6: cfg with version 5 (badVersion 1092)", r, Some(lerr::BAD_VERSION));
        }
        // a Core market account that is not owned by Core
        let mut l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts::default());
        let fake = sc.w.alloc(&st.lp, MKT_SIZE);
        l.ix.accounts[5].pubkey = fake;
        let r = st.send_launch(&mut sc.w, &l);
        sc.expect("A7: market account not owned by Core is refused", r.is_err(), format!("{:?}", r.as_ref().err().map(|e| (e.code, e.text.clone()))));

        sc.expect_eq("no refused launch registered a market", n_markets(sc), 0);
        sc.expect_eq("cfg.marketCount still 0 after all refusals", st.cfg_state(&sc.w).market_count, 0);

        // ---- duplicates: the honest launch, then the same record / the same Core market again
        let l1 = st.launch(&mut sc.w, &creator, &p);
        sc.expect_eq("honest launch lands, marketCount 1", st.cfg_state(&sc.w).market_count, 1);
        let rec_before = sc.w.svm.get_account(&l1.rec()).unwrap().data;
        // duplicate record: a new market under the already-initialised record account
        let mut l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts::default());
        let dup_split = derive_split_pda(&st.lp, &l1.rec());
        let (bp, bb) = derive_buf_pool(&st.im, &l.market, 0, 300);
        l.ix.accounts[1].pubkey = l1.rec();
        l.ix.accounts[8].pubkey = dup_split.0;
        l.ix.data[1] = dup_split.1;
        l.ix.data[2] = bb;
        patch_pk(&mut l.ix, 120, &bp);
        let r = sc.w.send_as(&[l.ix.clone()], &[&l1.record, &creator]);
        sc.expect("DUP1: reuse of a live record account is refused (AccountAlreadyInitialized)", matches!(&r, Err(f) if f.text.contains("AccountAlreadyInitialized")), format!("{:?}", r.as_ref().err().map(|e| e.text.clone())));
        sc.expect("DUP1: the live record is byte-for-byte unchanged", sc.w.svm.get_account(&l1.rec()).unwrap().data == rec_before, String::new());
        // duplicate Core market: a new record over the already-created market account
        let mut l = st.prepare(&mut sc.w, &creator, &p, &LaunchOpts::default());
        l.ix.accounts[5].pubkey = l1.market;
        patch_pk(&mut l.ix, 120, &l1.buf_pool);
        l.ix.data[2] = l1.buf_bump;
        let r = sc.w.send_as(&[l.ix.clone()], &[&l.record, &creator]);
        sc.expect("DUP2: re-creating the live Core market account is refused", r.is_err(), format!("{:?}", r.as_ref().err().map(|e| (e.code, e.text.clone()))));
        sc.note(format!("DUP2 refusal: {:?}", r.as_ref().err().map(|e| (e.code, e.text.clone()))));
        sc.expect_eq("DUP: marketCount still 1, one market registered", (st.cfg_state(&sc.w).market_count, n_markets(sc)), (1, 1));
        sc.expect_eq("DUP2: the live market keeps its first record's id", mkt_u64(&sc.w, &l1.market, MKT_MARKET_ID), st.record_of(&sc.w, &l1).market_id);
    });
}

/// L4: the creator holds no halt / guardian / pool lever on a launched market. The class-0 market is priced by the OracleAdapter PDA,
/// its reward recipient is the split PDA, its buffer authority the IM pool PDA, it has no insurance authority; the creator's own
/// attempts at every Core authority op and every Launcher admin op are refused, and the Launcher has no instruction above op 9.
/// (FeedRelay's guardian = protocolOwner applies to class 1; see the report.)
#[test]
fn l4_creator_has_no_lever() {
    run("addon-launcher-l4-no-creator-lever", file!(), Expect::Pass, NEEDS, |sc| {
        let st = LauncherStack::deploy(&mut sc.w, InitParams::default());
        let creator = Keypair::new();
        sc.w.fund_sol(&creator.pubkey(), 1_000_000_000);
        let p = LaunchParams::default();
        let l = st.launch(&mut sc.w, &creator, &p);
        let m = l.market;
        let (a, b) = two_traders(sc);
        let r = trade(&mut sc.w, &m, a, b, TRADE_OPEN, 10 * POS_SCALE);
        sc.expect_ok("a trade opens on the launched market", r);
        let snap = |sc: &Scenario| (sc.w.svm.get_account(&m).unwrap().data, sc.w.svm.get_account(&l.rec()).unwrap().data, sc.w.svm.get_account(&st.cfg).unwrap().data);
        let before = snap(sc);

        sc.expect("creator is not the Dex admin", sc.w.admin.pubkey() != creator.pubkey(), String::new());
        sc.expect("every authority slot of the market is a PDA, not the creator", {
            let ks = [mkt_key(&sc.w, &m, MKT_REWARD_RECIPIENT), mkt_key(&sc.w, &m, MKT_ORACLE_AUTH), mkt_key(&sc.w, &m, MKT_BUFFER_AUTH), mkt_key(&sc.w, &m, MKT_INSURANCE_AUTH)];
            ks.iter().all(|k| *k != creator.pubkey()) && ks[3] == Address::default()
        }, String::new());

        // Core authority ops signed by the creator
        let ix = ix_claim_reward(sc.w.core, sc.w.dex, m, creator.pubkey(), sc.w.token_account(&creator.pubkey(), 0), sc.w.mint, sc.w.vault, 0);
        let r = sc.w.send_as(&[ix], &[&creator]);
        sc.expect_err("C1: creator signs Core ClaimReward (unauthorized 102)", r, Some(perr::UNAUTHORIZED));
        sc.w.warp(1);
        let ix = ix_update_oracle(sc.w.core, m, creator.pubkey(), 101 * POS_SCALE, 0, 0);
        let r = sc.w.send_as(&[ix], &[&creator]);
        sc.expect_err("C2: creator signs Core UpdateOracle (unauthorized 102): cannot move the price", r, Some(perr::UNAUTHORIZED));
        let dest = sc.w.token_account(&creator.pubkey(), 0);
        let ix = ix_pool(sc.w.core, 9, sc.w.dex, m, creator.pubkey(), dest, sc.w.mint, sc.w.vault, 1);
        let r = sc.w.send_as(&[ix], &[&creator]);
        sc.expect_err("C3: creator withdraws insurance (Core op 9, unauthorized 102)", r, Some(perr::UNAUTHORIZED));
        let ix = ix_pool(sc.w.core, 25, sc.w.dex, m, creator.pubkey(), dest, sc.w.mint, sc.w.vault, 1);
        let r = sc.w.send_as(&[ix], &[&creator]);
        sc.expect_err("C4: creator withdraws the buffer (Core op 25, unauthorized 102)", r, Some(perr::UNAUTHORIZED));
        let ix = ix_start_wind_down(sc.w.core, m, creator.pubkey());
        let r = sc.w.send_as(&[ix], &[&creator]);
        sc.expect_err("C5: creator starts a wind-down on a fresh market (oracleNotStale 105): no early-kill lever", r, Some(perr::ORACLE_NOT_STALE));
        let ix = ix_resolve_market(sc.w.core, sc.w.dex, m);
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect("C6: ResolveMarket on an Active market is refused", r.is_err(), format!("{:?}", r.as_ref().err().map(|e| e.code)));

        // Launcher admin ops signed by the creator
        let feed = Keypair::new().pubkey();
        let ix = ix_register_feed(st.lp, st.cfg, st.registry, creator.pubkey(), feed, FEED_PYTH_V2, 0, 255);
        let r = sc.w.send_as(&[ix], &[&creator]);
        sc.expect_err("C7: creator registers a feed (notAuthorized 919)", r, Some(lerr::NOT_AUTHORIZED));
        let ix = ix_bind_vault(st.lp, st.cfg, l.rec(), m, Keypair::new().pubkey(), Keypair::new().pubkey(), creator.pubkey(), Keypair::new().pubkey());
        let r = sc.w.send_as(&[ix], &[&creator]);
        sc.expect_err("C8: creator binds a vault (notAuthorized 919)", r, Some(lerr::NOT_AUTHORIZED));
        // the Launcher has exactly ops 0..9: nothing above is a halt / pause / admin lever
        for op in [10u8, 11, 12, 255] {
            let ix = solana_instruction::Instruction {
                program_id: st.lp,
                accounts: vec![solana_instruction::AccountMeta::new_readonly(st.cfg, false), solana_instruction::AccountMeta::new_readonly(creator.pubkey(), true)],
                data: vec![op],
            };
            let r = sc.w.send_as(&[ix], &[&creator]);
            sc.expect(&format!("C9: Launcher op {op} does not exist (refused)"), r.is_err(), format!("{:?}", r.as_ref().err().map(|e| (e.code, e.text.clone()))));
        }
        // Distribute pays the creator only its remainder: his own Distribute run changes nothing about who is paid
        let toks = st.dist_tokens(&mut sc.w, &l);
        let creator_tok2 = sc.w.token_account(&creator.pubkey(), 0);
        let ix = st.distribute_ix(&sc.w, &l, (creator_tok2, toks.1, toks.2), Keypair::new().pubkey(), Keypair::new().pubkey());
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect_err("C10: creator's token account in the protocol slot (badDestination 908)", r, Some(lerr::BAD_DESTINATION));

        let after = snap(sc);
        sc.expect("market, record and cfg bytes unchanged by all refused attempts", before == after, String::new());
        // the legitimate path still works afterwards
        let r = st.distribute(&mut sc.w, &l, toks);
        sc.expect_ok("Distribute still works after the attempts", r);
        let _: &Keypair = &creator;
    });
}
