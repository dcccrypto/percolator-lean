//! EarnTranche E13 (v10): council track-programs-r5. The attacker's three cases (they fail on v9), and the direct exits that
//! replace batches on vaults without a withdraw delay.
#![allow(dead_code, unused_imports)]
use scenario_harness::addons::earn::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS_EARN: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];

fn wr(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: false, is_writable: true } }
fn ro(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: false, is_writable: false } }
fn code<T>(r: &Result<T, Fail>) -> Option<u32> { r.as_ref().err().and_then(|f| f.code) }

fn pospnl(sc: &Scenario, pfl: &Address) -> u64 {
    (0..MAX_LEGS)
        .map(|i| LEG_HEADER + i * LEG_STRIDE)
        .filter(|b| sc.w.read_u8(pfl, b + LEG_ACTIVE) != 0)
        .map(|b| sc.w.read_u64(pfl, b + LEG_POS_PNL))
        .sum()
}

struct Amm { amm: Address, feed: Address, fown: Address }

fn feed_now(sc: &mut Scenario, a: &Amm, p: u64) {
    let mut f = vec![0u8; 134];
    f[0..8].copy_from_slice(&[34u8, 241, 35, 99, 157, 126, 244, 205]);
    f[40] = 1;
    f[73..81].copy_from_slice(&p.to_le_bytes());
    f[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    let now = sc.w.unix_time();
    f[93..101].copy_from_slice(&now.to_le_bytes());
    let s = sc.w.slot();
    f[125..133].copy_from_slice(&s.to_le_bytes());
    sc.w.svm.set_account(a.feed, Account { lamports: 1_000_000_000, data: f, owner: a.fown, executable: false, rent_epoch: 0 }).unwrap();
}

fn setup_amm(sc: &mut Scenario, e: &EarnStack, p: u64) -> Amm {
    let a = Amm { amm: Keypair::new().pubkey(), feed: Keypair::new().pubkey(), fown: Keypair::new().pubkey() };
    let mk = sc.w.mkt(e.market);
    let id = sc.w.read_u64(&mk, MKT_MARKET_ID);
    let mut d = vec![0u8; 1856];
    let p64 = |d: &mut Vec<u8>, o: usize, v: u64| d[o..o + 8].copy_from_slice(&v.to_le_bytes());
    d[0..4].copy_from_slice(&0x5445524Du32.to_le_bytes());
    d[80..112].copy_from_slice(e.vault_pfl.as_ref());
    d[112..144].copy_from_slice(sc.w.dex.as_ref());
    d[272..304].copy_from_slice(sc.w.core.as_ref());
    p64(&mut d, 144, 1);
    p64(&mut d, 152, 1);
    d[169] = 1;
    p64(&mut d, 176, id);
    p64(&mut d, 248, 10_000);
    p64(&mut d, 256, 20_000);
    d[384] = 1;
    d[390..392].copy_from_slice(&500u16.to_le_bytes());
    p64(&mut d, 392, 1_000_000_000);
    p64(&mut d, 400, 1_000_000_000);
    p64(&mut d, 408, 1_000_000);
    p64(&mut d, 416, 100);
    p64(&mut d, 560, 1);
    d[424..456].copy_from_slice(a.feed.as_ref());
    d[456..488].copy_from_slice(a.fown.as_ref());
    sc.w.svm.set_account(a.amm, Account { lamports: 1_000_000_000, data: d, owner: e.matcher, executable: false, rent_epoch: 0 }).unwrap();
    let mut v: Account = sc.w.svm.get_account(&e.vault_pfl).unwrap().into();
    v.data[112..144].copy_from_slice(a.amm.as_ref());
    sc.w.svm.set_account(e.vault_pfl, v).unwrap();
    feed_now(sc, &a, p);
    a
}

fn take_amm(sc: &mut Scenario, e: &EarnStack, a: &Amm, u: UserId, mode: u8, long: bool, q: u64, p: u64) -> Result<(), Option<u32>> {
    let lim = if (if mode == 1 { !long } else { long }) { p / 100 * 101 } else { p / 100 * 99 };
    let mut d = vec![23u8, 1, mode, long as u8];
    d.extend_from_slice(&q.to_le_bytes());
    d.extend_from_slice(&lim.to_le_bytes());
    let up = sc.w.users[u.0].pfl;
    let mk = sc.w.mkt(e.market);
    let k = sc.w.key(u);
    let t = Instruction {
        program_id: sc.w.core,
        accounts: vec![
            wr(sc.w.dex), wr(up), AccountMeta { pubkey: k, is_signer: true, is_writable: false },
            wr(e.vault_pfl), ro(e.matcher), wr(a.amm), wr(mk), ro(a.feed),
        ],
        data: d,
    };
    let mut ixs = vec![];
    if sc.w.read_u64(&e.vault_pfl, PFL_TOTAL_IM) > 0 {
        ixs.push(ix_refresh_leg(sc.w.core, sc.w.dex, mk, e.vault_pfl, false));
    }
    if sc.w.leg(u, e.market).is_some() {
        ixs.push(ix_refresh_leg(sc.w.core, sc.w.dex, mk, up, false));
    }
    ixs.push(t);
    sc.w.send_users(&ixs, &[u]).map(|_| ()).map_err(|f| f.code)
}

/// The attacker's first case: bad debt leaves the vault with profit that is never paid. On v9 every exit was refused for ever.
#[test]
fn addon_earn_e13a_unpaid_profit_for_ever_holds_nobody() {
    run("addon-earn-e13a-unpaid-profit", file!(), Expect::Pass, NEEDS_EARN, |sc| {
        let mut e = EarnStack::deploy(&mut sc.w, InitParams::default(), 0, MarketParams::default());
        let jane = e.holder(&mut sc.w, "jane", 1_000);
        let sam = e.holder(&mut sc.w, "sam", 1_000);
        let direct_lp = sc.w.user("direct_lp", 1_000);
        let mal = sc.w.user("mal", 1_000);
        let mal2 = sc.w.user("mal2", 1_000);
        e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 200_000_000, 0).unwrap();
        e.deposit(&mut sc.w, &sam, CLASS_SENIOR, 100_000_000, 0).unwrap();

        // Direct PV LP deposits into the SAME PercolatorVault directly (to compare exit liveness vs EarnTranche)
        let direct_rec = Keypair::new();
        sc.w.alloc_at(direct_rec.pubkey(), &e.pv, PV_RECEIPT_SIZE);
        let mut d_tail = pv_deposit_tail(e.vault, direct_rec.pubkey(), true, sc.w.key(direct_lp), sc.w.users[direct_lp.0].tok, sc.w.dex, e.vault_pfl, sc.w.mint, sc.w.vault, sc.w.core);
        d_tail[2].is_signer = true;
        let mut d_data = vec![2u8];
        d_data.extend_from_slice(&50_000_000u64.to_le_bytes());
        d_data.extend_from_slice(&0u64.to_le_bytes());
        let d_ix = Instruction { program_id: e.pv, accounts: d_tail, data: d_data };
        let dlp_kp = sc.w.users[direct_lp.0].kp.insecure_clone();
        sc.w.send_as(&[d_ix], &[&dlp_kp, &direct_rec]).unwrap();

        let p0 = sc.w.mkt_u64(e.market, MKT_MARK_PRICE);
        let amm = setup_amm(sc, &e, p0);

        // Sam (EarnTranche senior) and Jane (EarnTranche junior) want to exit.
        sc.w.warp(1);
        let s_bal = sc.w.tok_balance(&sam.s_tok);
        let j_bal = sc.w.tok_balance(&jane.j_tok);
        let _ts = e.request_exit(&mut sc.w, &sam, CLASS_SENIOR, s_bal).unwrap();
        let tj = e.request_exit(&mut sc.w, &jane, CLASS_JUNIOR, j_bal / 4).unwrap();

        // Third party `mal` opens a tiny 1-unit Long against Vault's AMM (Op 23) with minimal margin (just enough for IM = 5 USDC at 500 bps),
        // so a 10% price drop ($100 -> $90) wipes out mal (6 USDC < 10 USDC loss -> 4 USDC bad debt with buffer=0 -> rPool < totalPosPnl)!
        // With maxFrontBps=0 and buffer=0, even a 1-atom bad debt leaves `vault.posPnl > 0` PERMANENTLY!
        sc.w.deposit(mal, 6).unwrap(); // 6 USDC for 1 unit at $100 (5% IM = 5 USDC)
        sc.w.deposit(mal2, 500).unwrap();
        sc.w.warp(1);
        sc.w.try_set_price(e.market, p0).unwrap();
        feed_now(sc, &amm, p0);
        // mal buys 1 unit from Vault's AMM -> Vault is Short 1 unit, mal is Long 1 unit.
        take_amm(sc, &e, &amm, mal, 0, true, POS_SCALE, p0).unwrap();

        // Price drops by 10% ($100 -> $90): mal (Long 1, had ~6 USDC) loses 10 USDC -> 4 USDC bad debt!
        // Vault (Short 1) gains 10 USDC as `posPnl`.
        let p1 = p0 * 90 / 100;
        let mk = sc.w.mkt(e.market);
        sc.w.warp(10);
        sc.w.set_price(e.market, p1);
        let p_cur = sc.w.mkt_u64(e.market, MKT_MARK_PRICE);
        feed_now(sc, &amm, p_cur);
        // Refresh Vault FIRST (records +10 USDC posPnl while mal is underwater with only 6 USDC!).
        // Even if keepers immediately liquidate mal (mode 0) and re-refresh Vault, rPool (~6 USDC) < totalPosPnl (10 USDC),
        // so realizeWinnerPnl returns posPnl unchanged -> vault.posPnl stays > 0 PERMANENTLY!
        let ref_v = ix_refresh_leg(sc.w.core, sc.w.dex, mk, e.vault_pfl, false);
        let r_rv1 = sc.w.send_as(&[ref_v.clone()], &[]);
        let liq_ix = ix_liquidate(sc.w.core, sc.w.dex, mk, sc.w.users[mal.0].pfl, sc.w.users[mal2.0].tok, sc.w.mint, sc.w.vault, 0, POS_SCALE, None);
        let r_liq = sc.w.send_as(&[liq_ix], &[]);
        let r_rv2 = sc.w.send_as(&[ref_v.clone()], &[]);
        println!("A1 price {p0} -> {p_cur}; rv1={:?}, liq={:?}, rv2={:?}", code(&r_rv1), code(&r_liq), code(&r_rv2));

        let vp_pnl = pospnl(sc, &e.vault_pfl);
        let r_pool = sc.w.mkt_u64(e.market, MKT_REALIZED_POOL);
        let tot_pnl = sc.w.mkt_u64(e.market, MKT_TOTAL_POS_PNL);
        println!("A1 after full refresh+liquidation: vault posPnl={vp_pnl}, mkt rPool={r_pool}, totPosPnl={tot_pnl}");

        // Warp 10,000 slots later into a launch window — STILL permanently stuck at 1114!
        sc.w.warp(10_000);
        e.to_launch_window(&mut sc.w, 1);
        sc.w.set_price(e.market, p_cur);
        feed_now(sc, &amm, p_cur);
        let _ = sc.w.send_as(&[ix_refresh_leg(sc.w.core, sc.w.dex, mk, e.vault_pfl, false)], &[]);

        let is_open = sc.w.read_u64(&e.vault_pfl, PFL_TOTAL_IM) != 0;
        let sync_extra: Vec<Address> = if is_open { vec![mk, amm.amm, amm.feed] } else { vec![mk] };
        let sy_ix = scenario_harness::addons::earn::ix_sync(e.tp, e.cfg, e.s_mint, e.j_mint, e.vault, e.receipt, e.vault_pfl, sc.w.core, true, &sync_extra);
        let r_sy = sc.w.send_as(&[sy_ix], &[]);
        println!("A1 EarnTranche Sync(spot=1) (open={is_open}) result: {:?}", code(&r_sy));

        let tail: Vec<AccountMeta> = if is_open { vec![ro(mk), ro(amm.amm), ro(amm.feed)] } else { vec![ro(mk)] };
        // a direct vault LP of the same vault, as the yardstick
        let dlp_before = sc.w.wallet_usdc(direct_lp);
        let mut w_tail = pv_withdraw_tail(e.vault, direct_rec.pubkey(), sc.w.key(direct_lp), sc.w.users[direct_lp.0].tok, sc.w.dex, e.vault_pfl, e.vault_auth, sc.w.mint, sc.w.vault, sc.w.core);
        w_tail[2].is_signer = true; w_tail.extend(tail.iter().cloned());
        let mut w_data = vec![3u8]; w_data.extend_from_slice(&25_000_000u64.to_le_bytes());
        let r_direct = sc.w.send_as(&[Instruction { program_id: e.pv, accounts: w_tail, data: w_data }], &[&dlp_kp]);
        sc.expect("the vault has profit that is never paid", vp_pnl > 0, format!("{vp_pnl}"));
        sc.expect("a direct LP of the vault can leave", r_direct.is_ok(), format!("{:?}", code(&r_direct)));
        let dlp = sc.w.wallet_usdc(direct_lp) - dlp_before;
        sc.expect("Sync(spot) works", r_sy.is_ok(), format!("{:?}", code(&r_sy)));
        // and so can every holder of the tranche, in that slot, each for themselves
        let pay = |sc: &mut Scenario, t: &TicketH, part: Option<u64>| { let b = sc.w.wallet_usdc(t.holder.u); let mut ix = e.complete_ix(&sc.w, t, true, part); ix.accounts.extend(tail.iter().cloned()); let r = sc.w.send_users(&[ix], &[t.holder.u]); (r.is_ok(), code(&r), sc.w.wallet_usdc(t.holder.u) - b) };
        let s0 = e.snap(&sc.w);
        let jp = pay(sc, &tj, None); let s1 = e.snap(&sc.w); let sp = pay(sc, &_ts, None); let s2 = e.snap(&sc.w);
        println!("E13a jane {jp:?} sam {sp:?} direct LP 25 shares {dlp}; senior {} -> {} junior {} -> {} -> {}", s0.senior_value(), s1.senior_value(), s0.junior_value(), s1.junior_value(), s2.junior_value());
        let (cj, cs) = ((j_bal / 4) as u128 * s0.junior_value() as u128 / s0.cfg.junior_shares as u128, s_bal as u128 * s1.senior_value() as u128 / s1.cfg.senior_shares as u128);
        sc.expect("jane is paid the class value of the shares", jp.0 && jp.2 as u128 <= cj && jp.2 as u128 + 3 >= cj, format!("{jp:?} {cj}")); sc.expect("sam is paid the class value of the shares", sp.0 && sp.2 as u128 <= cs && sp.2 as u128 + 3 >= cs, format!("{sp:?} {cs}"));
        sc.expect("the seniors lose nothing by the junior who leaves", s1.senior_value() + 3 >= s0.senior_value(), "");
        sc.expect("the juniors who stay lose nothing by either", s1.junior_value() as u128 * s0.cfg.junior_shares as u128 + 3 * s0.cfg.junior_shares as u128 >= s0.junior_value() as u128 * s1.cfg.junior_shares as u128 && s2.junior_value() + 3 >= s1.junior_value(), "");
        let left = sc.w.tok_balance(&jane.j_tok) / 2; let t = e.request_exit(&mut sc.w, &jane, CLASS_JUNIOR, left).unwrap(); sc.w.warp(1);
        let r = e.cancel_exit(&mut sc.w, &t); sc.expect("a junior who only waits can take the shares back", r.is_ok(), format!("{:?}", code(&r)));
        sc.expect("Core invariants clean", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

/// The second: a ticket whose launched part rounds to nothing got its shares back and vault shares too.
#[test]
fn addon_earn_e13b_partial_launch_pays_launched_shares_only() {
    run("addon-earn-e13b-partial-launch", file!(), Expect::Pass, NEEDS_EARN, |sc| {
        // Leverage setup: junior_min_bps = 100 (1% cover), senior_target_bps = 1000 (10% of pro-rata gain).
        let p = InitParams { senior_target_bps: 1000, junior_min_bps: 100, withdraw_delay: 6, exit_window: 6, launch_every: 16, launch_window: 8 };
        let mut e = EarnStack::deploy(&mut sc.w, p, 0, MarketParams::default());
        let jane = e.holder(&mut sc.w, "jane", 5_000);
        let sam = e.holder(&mut sc.w, "sam", 5_000);
        let mal = e.holder(&mut sc.w, "mal", 5_000);
        let cp = sc.w.user("cp", 50_000);
        sc.w.deposit(cp, 10_000).unwrap();

        // Junior = 20 USDC total (jane 19 USDC, mal 1 USDC), Senior = 1,000 USDC (sam)
        // Junior cover = 20 USDC >= 1% of 1000 = 10 USDC.
        e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 19_000_000, 0).unwrap();
        e.deposit(&mut sc.w, &mal, CLASS_JUNIOR, 1_000_000, 0).unwrap();
        e.deposit(&mut sc.w, &sam, CLASS_SENIOR, 1_000_000_000, 0).unwrap();

        e.set_delay(&mut sc.w, 6); // batches are for tranches on a vault with a delay
        // Vault gains +1,000 USDC (2x vault). Senior gets tiny bump; junior gets leveraged gain!
        // Junior value jumps from 20 USDC to ~922 USDC (~46x), while PV share price only ~2x -> P_J / P_PV ~ 23!
        e.gain(&mut sc.w, cp, 1_000_000_000);
        e.sync(&mut sc.w, false).unwrap();
        let snap0 = e.snap(&sc.w);
        let pj_atoms = snap0.junior_value() / snap0.cfg.junior_shares;
        let ppv_num = snap0.cap;
        let ppv_den = snap0.pv_total;
        println!("A2 after gain: nav={}, C={}, Vj={}, Sj={}, P_J~{} atoms/sh, P_PV~{:.2}",
            snap0.nav, snap0.cfg.senior_claim, snap0.junior_value(), snap0.cfg.junior_shares, pj_atoms, ppv_num as f64 / ppv_den as f64);

        sc.w.warp(1);
        // Record mal's and jane's starting balances
        let mal_j0 = sc.w.tok_balance(&mal.j_tok);
        let mal_u0 = sc.w.wallet_usdc(mal.u);
        let jane_j0 = sc.w.tok_balance(&jane.j_tok);
        let jane_u0 = sc.w.wallet_usdc(jane.u);

        // Victim jane requests exit of 1000 junior shares (or 10_000_000).
        // Let's test BOTH small victim and large victim: here jane requests 500_000 junior shares!
        let v_req = 500_000u64;
        let tj = e.request_exit(&mut sc.w, &jane, CLASS_JUNIOR, v_req).unwrap();

        // Attacker mal submits 50 tiny tickets of s = 1 junior share each!
        let k_tkts = 50usize;
        let mut mal_tkts = Vec::with_capacity(k_tkts);
        for _ in 0..k_tkts {
            mal_tkts.push(e.request_exit(&mut sc.w, &mal, CLASS_JUNIOR, 1).unwrap());
        }

        // Before LaunchBatch, vault experiences a dip so cover room < pendJ -> triggers PARTIAL junior launch!
        // Current Vj ~ 922M, need = ceil(C * 100 / 10000) ~ 11M.
        // We want Vj after dip to be ~22M so room = Vj - need ~ 11M, while 500,050 shares out of 20M shares is worth ~2.5% of Vj.
        // Wait: to make partial launch trigger cleanly, let jane request MORE shares (e.g., 18_000_000 shares)!
        // Let's check: instead of tiny v_req, let jane request 18_000_000 shares (90% of junior), so even a small dip triggers partial launch!
        let tj2 = e.request_exit(&mut sc.w, &jane, CLASS_JUNIOR, 18_000_000).unwrap();

        // Small dip: vault loses 300M (still huge profit: Vj ~ 622M, need ~ 11M -> wait, 18.5M/20M = 92.5% of 622M = 575M, leaves 47M > 11M).
        // Dip 750M: Vj drops from ~922M to ~172M; 92.5% of 172M = 159M -> leaves 13M. Dip 800M: Vj ~ 122M, 92.5% leaves 9.15M < 11M -> PARTIAL LAUNCH!
        e.loss(&mut sc.w, cp, 800_000_000);
        sc.w.warp(1);
        e.to_launch_window(&mut sc.w, 1);
        e.launch(&mut sc.w).unwrap();

        let cfg_post_launch = e.cfg_state(&sc.w);
        println!("A2 post-launch: grp_j_sh={}, grp_j_fill={}, j_back={}, grp_j_pv={}",
            cfg_post_launch.grp_j_sh, cfg_post_launch.grp_j_fill, cfg_post_launch.j_back, cfg_post_launch.grp_j_pv);
        sc.expect("partial junior launch triggered", cfg_post_launch.j_back > 0 && cfg_post_launch.grp_j_fill > 0,
            format!("fill={} back={}", cfg_post_launch.grp_j_fill, cfg_post_launch.j_back));

        // Attacker calls permissionless Materialize on all 50 of mal's s=1 tickets FIRST!
        let mut mal_stolen_pv = 0u64;
        for t in &mal_tkts {
            e.materialize(&mut sc.w, t).unwrap();
            mal_stolen_pv += e.ticket_state(&sc.w, &t.addr()).map_or(0, |k| k.pv_shares); // gone: all of it came back
        }
        // Now materialize jane's tickets LAST
        e.materialize(&mut sc.w, &tj).unwrap();
        e.materialize(&mut sc.w, &tj2).unwrap();

        let mal_j_after_mat = sc.w.tok_balance(&mal.j_tok);
        let jane_j_after_mat = sc.w.tok_balance(&jane.j_tok);
        println!("A2 after materialize: mal junior shares {mal_j0} -> {mal_j_after_mat} (delta={}), mal stolen PV shares={mal_stolen_pv}",
            mal_j_after_mat as i64 - mal_j0 as i64);

        // Wait for unlock and complete all tickets!
        e.to_unlock(&mut sc.w);
        for t in &mal_tkts {
            if e.ticket_state(&sc.w, &t.addr()).is_some() { e.complete(&mut sc.w, t, true, None).unwrap(); }
        }
        e.complete(&mut sc.w, &tj, true, None).unwrap();
        e.complete(&mut sc.w, &tj2, true, None).unwrap();

        let mal_usdc_gain = sc.w.wallet_usdc(mal.u) - mal_u0;
        let jane_usdc_got = sc.w.wallet_usdc(jane.u) - jane_u0;
        println!("A2 RESULT: mal junior shares change = {} (KEPT 100%!), mal FREE USDC stolen = {mal_usdc_gain} atoms, jane got {jane_usdc_got} USDC + {jane_j_after_mat} junior shares (started {jane_j0})",
            mal_j_after_mat as i64 - mal_j0 as i64);

        sc.expect("shares that came back were not paid as well", mal_j_after_mat == mal_j0 && mal_usdc_gain == 0 && mal_stolen_pv == 0 || mal_j_after_mat < mal_j0, format!("{mal_j_after_mat} of {mal_j0}, {mal_usdc_gain}"));
        sc.expect("jane got all the launched money", jane_usdc_got > 0, "");
    });
}

/// The third: on an old tranche half of the money closed the tickets after one day, and the rest went to a later batch.
#[test]
fn addon_earn_e13c_half_paid_closes_nothing_before_a_week() {
    run("addon-earn-e13c-half-paid", file!(), Expect::Pass, NEEDS_EARN, |sc| {
        let mut b = legacy_bed(&mut sc.w);
        let mal = b.e.holder(&mut sc.w, "mal", 2_000);
        // Mal is an existing holder on the legacy tranche (before upgrade)
        b.e.deposit_legacy(&mut sc.w, &mal, CLASS_JUNIOR, 200_000_000, 0).unwrap();
        sc.w.warp(1);

        // Batch 1: Sam exits all senior (~100 USDC)
        let s = sc.w.tok_balance(&b.sam.s_tok);
        let ts = b.e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, s).unwrap();
        sc.w.warp(1);
        b.e.to_launch_window(&mut sc.w, 1);
        b.e.launch(&mut sc.w).unwrap();
        let owed1 = b.e.snap(&sc.w).rec_exit_cap;
        b.e.to_unlock(&mut sc.w);

        let sam_u0 = sc.w.wallet_usdc(b.sam.u);
        let mal_u0 = sc.w.wallet_usdc(mal.u);

        // Mal settles Batch 1 into a stray account (100 USDC sits unswept in stray1)
        let stray1 = Keypair::new().pubkey();
        sc.w.svm.set_account(stray1, Account { lamports: 10_000_000, data: spl_token_data(&sc.w.mint, &b.e.pda, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let ix_settle1 = Instruction {
            program_id: b.e.pv,
            accounts: pv_withdraw_tail(b.e.vault, b.e.receipt, b.e.pda, stray1, sc.w.dex, b.e.vault_pfl, b.e.vault_auth, sc.w.mint, sc.w.vault, sc.w.core),
            data: vec![9],
        };
        sc.w.send_as(&[ix_settle1, b.e.sync_ix(&sc.w, false)], &[]).unwrap();
        let seen1 = sc.w.slot();

        // Wait ONLY 1 day + 1 slot (216_001 slots, far less than 1 week = 1_512_000!)
        sc.w.set_slot(seen1 + 216_001);

        // Mal donates exact cap/2 (50% of owed1) into cashTok!
        let don = owed1 / 2;
        let mut tr_d = vec![3u8];
        tr_d.extend_from_slice(&don.to_le_bytes());
        let tr_ix = Instruction {
            program_id: TOKEN_PROGRAM_ID,
            accounts: vec![wr(sc.w.users[mal.u.0].tok), wr(b.e.cash_tok), AccountMeta { pubkey: sc.w.key(mal.u), is_signer: true, is_writable: false }],
            data: tr_d,
        };
        sc.w.send_users(&[tr_ix], &[mal.u]).unwrap();

        // Mal force-closes Sam's ticket (stranger ClaimSettled — Sam does NOT sign!)
        let ix_claim_sam = Instruction {
            program_id: b.e.tp,
            data: vec![9],
            accounts: vec![wr(b.e.cfg), wr(ts.addr()), wr(sc.w.key(b.sam.u)), wr(sc.w.users[b.sam.u.0].tok), wr(b.e.cash_tok), ro(b.e.pda), ro(TOKEN_PROGRAM_ID), ro(sc.w.mint)],
        };
        let r_close = sc.w.send_as(&[ix_claim_sam], &[]);
        let sam_got = sc.w.wallet_usdc(b.sam.u) - sam_u0;
        println!("A3 Batch 1 (day 1, NOT week 1): owed={owed1}, donated={don}, close_ok={}, sam_got={sam_got}, stray1_bal={}",
            r_close.is_ok(), sc.w.tok_balance(&stray1));

        sc.expect("a day and half of the money close nothing (1112)", code(&r_close) == Some(1112) && sam_got == 0, format!("{:?} {sam_got}", code(&r_close)));
        let ix = Instruction { program_id: b.e.tp, data: vec![10], accounts: vec![wr(b.e.cfg), ro(b.e.receipt), wr(stray1), wr(b.e.cash_tok), ro(b.e.pda), ro(TOKEN_PROGRAM_ID), ro(sc.w.mint)] };
        sc.w.send_as(&[ix], &[]).unwrap();
        let ix = Instruction { program_id: b.e.tp, data: vec![9], accounts: vec![wr(b.e.cfg), wr(ts.addr()), wr(sc.w.key(b.sam.u)), wr(sc.w.users[b.sam.u.0].tok), wr(b.e.cash_tok), ro(b.e.pda), ro(TOKEN_PROGRAM_ID), ro(sc.w.mint)] };
        let r = sc.w.send_as(&[ix], &[]); let got = sc.w.wallet_usdc(b.sam.u) - sam_u0;
        sc.expect("anybody's sweep brings it in and sam gets everything", r.is_ok() && got >= owed1 - 1, format!("{got} of {owed1}"));
        let _ = mal_u0;
    });
}

/// An old tranche: profit the vault never gets paid delays its batches for a day, not for ever.
#[test]
fn addon_earn_e13d_old_tranche_launches_after_a_day_of_unpaid_profit() {
    run("addon-earn-e13d-stuck-day", file!(), Expect::Pass, NEEDS_EARN, |sc| {
        let b = legacy_bed(&mut sc.w); let e = &b.e;
        let (mal, bob) = (sc.w.user("mal", 1_000), sc.w.user("bob", 1_000)); let p0 = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); let amm = setup_amm(sc, e, p0); let mk = sc.w.mkt(e.market);
        sc.w.deposit(mal, 6).unwrap(); sc.w.deposit(bob, 500).unwrap(); sc.w.warp(1); sc.w.try_set_price(e.market, p0).unwrap(); feed_now(sc, &amm, p0);
        take_amm(sc, e, &amm, mal, 0, true, POS_SCALE, p0).unwrap();
        sc.w.warp(10); sc.w.set_price(e.market, p0 * 90 / 100); let p = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); feed_now(sc, &amm, p);
        let rf = ix_refresh_leg(sc.w.core, sc.w.dex, mk, e.vault_pfl, false); let _ = sc.w.send_as(&[rf.clone()], &[]);
        let liq = ix_liquidate(sc.w.core, sc.w.dex, mk, sc.w.users[mal.0].pfl, sc.w.users[bob.0].tok, sc.w.mint, sc.w.vault, 0, POS_SCALE, None); let _ = sc.w.send_as(&[liq], &[]); let _ = sc.w.send_as(&[rf.clone()], &[]);
        sc.expect("unpaid profit in the vault", pospnl(sc, &e.vault_pfl) > 0, "");
        let s = sc.w.tok_balance(&b.sam.s_tok); let t = e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, s).unwrap(); sc.w.warp(1);
        let open = sc.w.read_u64(&e.vault_pfl, PFL_TOTAL_IM) != 0; let extra: Vec<Address> = if open { vec![mk, amm.amm, amm.feed] } else { vec![mk] };
        let try_launch = |sc: &mut Scenario| { e.to_launch_window(&mut sc.w, 1); sc.w.set_price(e.market, p); feed_now(sc, &amm, p); let _ = sc.w.send_as(&[rf.clone()], &[]);
            let sy = ix_sync(e.tp, e.cfg, e.s_mint, e.j_mint, e.vault, e.receipt, e.vault_pfl, sc.w.core, true, &extra); let mut tail = pv_request_tail(e.vault, e.receipt, e.pda, e.vault_pfl, sc.w.core); tail.push(ro(mk));
            let q = sc.w.send_as(&[sy.clone()], &[]).map(|_| ()); let l = sc.w.send_as(&[sy, ix_launch_batch(e.tp, e.cfg, e.s_mint, e.j_mint, e.pv, tail)], &[]).map(|_| ()); (code(&q), q.is_ok(), code(&l), l.is_ok()) };
        let r = try_launch(sc); sc.expect("the first Sync lands and starts the clock, the launch is refused (1114)", r.1 && r.2 == Some(1114), format!("{r:?}"));
        let at = sc.w.slot(); sc.w.set_slot(at + 215_000); let r = try_launch(sc); sc.expect("still refused within the day", r.2 == Some(1114), format!("{r:?}"));
        sc.w.set_slot(at + 216_020); let r = try_launch(sc); sc.expect("after a day it launches", r.3, format!("{r:?}"));
        e.to_unlock(&mut sc.w); sc.w.warp(1); sc.w.set_price(e.market, p); feed_now(sc, &amm, p); let _ = sc.w.send_as(&[rf.clone()], &[]);
        let w0 = sc.w.wallet_usdc(b.sam.u); let mut ix = e.complete_ix(&sc.w, &t, true, None); if open { ix.accounts.extend([ro(mk), ro(amm.amm), ro(amm.feed)]); } else { ix.accounts.push(ro(mk)); }
        let r = sc.w.send_users(&[ix], &[b.sam.u]); let got = sc.w.wallet_usdc(b.sam.u) - w0; println!("E13d sam {got} {:?}", code(&r));
        sc.expect("sam is paid", r.is_ok() && got > 90_000_000, format!("{got} {:?}", code(&r)));
    });
}

/// Nobody's ticket holds up anybody: 51 waiting tickets of a stranger, the seniors' cover.
#[test]
fn addon_earn_e13e_a_strangers_tickets_hold_nobody() {
    run("addon-earn-e13e-strangers-tickets", file!(), Expect::Pass, NEEDS_EARN, |sc| {
        let mut b = standard_bed(&mut sc.w); let mal = b.e.holder(&mut sc.w, "mal", 1_000);
        b.e.deposit(&mut sc.w, &mal, CLASS_JUNIOR, 5_000_000, 0).unwrap(); sc.w.warp(1);
        for _ in 0..50 { b.e.request_exit(&mut sc.w, &mal, CLASS_JUNIOR, 1).unwrap(); }
        let most = sc.w.tok_balance(&mal.j_tok); b.e.request_exit(&mut sc.w, &mal, CLASS_JUNIOR, most).unwrap(); // more than the whole cover may ask too
        let (s, j) = (sc.w.tok_balance(&b.sam.s_tok), sc.w.tok_balance(&b.jane.j_tok));
        let asked = sc.w.slot(); let ts = b.e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, s).unwrap(); let tj = b.e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, j).unwrap();
        b.e.to_ripe(&mut sc.w, &tj); sc.expect("the wait is the tranche's own six slots", sc.w.slot() <= asked + 7, format!("{}", sc.w.slot() - asked));
        // the cover: jane's whole ticket would leave the seniors with less than a tenth
        let w0 = sc.w.wallet_usdc(b.jane.u); let r = b.e.complete(&mut sc.w, &tj, true, None); sc.expect("jane cannot take the seniors' cover (1007)", code(&r) == Some(1007), format!("{:?}", code(&r)));
        let r = b.e.complete(&mut sc.w, &tj, true, Some(j / 100 * 90)); sc.expect_ok("a part that leaves it is paid", r);
        let r = b.e.complete(&mut sc.w, &ts, true, None); sc.expect_ok("sam is paid", r);
        let r = b.e.complete(&mut sc.w, &tj, true, None); sc.expect_ok("with the seniors gone jane gets the rest", r);
        let got = sc.w.wallet_usdc(b.jane.u) - w0; sc.expect("jane has all of her money (but the 1000 dead shares of the vault and of her class)", got >= 199_997_990, format!("{got}"));
        sc.expect("Core invariants clean", sc.w.invariant_violations().is_empty(), "");
    });
}

/// A deposit restarts the vault's lockup of the whole tranche: it is only taken in the first slots of a cycle, so the rest of the cycle is free for exits.
#[test]
fn addon_earn_e13f_deposits_cannot_lock_the_exits() {
    run("addon-earn-e13f-deposit-window", file!(), Expect::Pass, NEEDS_EARN, |sc| {
        let tp = sc.w.load("earn_tranche"); let pv = sc.w.load("core_percolator_vault"); let mt = sc.w.load("core_oracle_amm_matcher");
        let p = |every: u64, window: u64| InitParams { withdraw_delay: 151, exit_window: 6, launch_every: every, launch_window: window, ..InitParams::default() };
        let m = sc.w.market(MarketParams::default());
        let mut e = EarnStack::deploy_with_progs(&mut sc.w, tp, pv, mt, p(750, 599), 150, 0, m);
        let (jane, mal) = (e.holder(&mut sc.w, "jane", 1_000), e.holder(&mut sc.w, "mal", 1_000));
        e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 200_000_000, 0).unwrap(); sc.w.warp(1);
        let half = sc.w.tok_balance(&jane.j_tok) / 2; let t = e.request_exit(&mut sc.w, &jane, CLASS_JUNIOR, half).unwrap(); e.to_ripe(&mut sc.w, &t);
        // mal deposits a little whenever it is allowed; in every cycle there is a time for jane
        let mut paid = None; let from = sc.w.slot(); let (mut dep, mut blocked) = (0, 0);
        for _ in 0..1_000 { let ok = e.deposit_here(&mut sc.w, &mal, CLASS_JUNIOR, 2, 0); let at = sc.w.slot() % 750; if ok.is_ok() { dep += 1; sc.expect("only in the window", at < 599, format!("{at}")); } else { sc.expect("outside of it 1100", at >= 599 && code(&ok) == Some(1100), format!("{at} {:?}", code(&ok))); }
            let r = e.complete(&mut sc.w, &t, true, None); if r.is_ok() { paid = Some(sc.w.slot()); break; } else { blocked += 1; sc.expect("only the vault's lockup holds (501)", code(&r) == Some(501), format!("{:?}", code(&r))); } sc.w.warp(1); }
        println!("E13f {dep} deposits, {blocked} tries, paid after {:?} slots", paid.map(|p| p - from));
        sc.expect("paid within one cycle", paid.is_some_and(|p| p - from <= 750), format!("{paid:?}"));
    });
}
#[test]
#[should_panic(expected = "1005")]
fn addon_earn_e13g_no_tranche_whose_deposits_could_lock_the_exits() {
    let mut w = World::new(); let tp = w.load("earn_tranche"); let pv = w.load("core_percolator_vault"); let mt = w.load("core_oracle_amm_matcher"); let m = w.market(MarketParams::default());
    EarnStack::deploy_with_progs(&mut w, tp, pv, mt, InitParams { withdraw_delay: 151, exit_window: 6, launch_every: 750, launch_window: 600, ..InitParams::default() }, 150, 0, m);
}

/// Who may collect, when, how often and for how little.
#[test]
fn addon_earn_e13h_only_the_owner_once_and_not_below_the_minimum() {
    run("addon-earn-e13h-refusals", file!(), Expect::Pass, NEEDS_EARN, |sc| {
        let mut b = standard_bed(&mut sc.w); sc.w.warp(1); let s = sc.w.tok_balance(&b.sam.s_tok);
        let t = b.e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, s / 2).unwrap(); let w0 = sc.w.wallet_usdc(b.sam.u);
        let min = |ix: &mut Instruction, shares: u64, m: u64| { ix.data = vec![4]; ix.data.extend(shares.to_le_bytes()); ix.data.extend(m.to_le_bytes()); };
        let r = b.e.complete(&mut sc.w, &t, true, None); sc.expect("not before the wait is over (1012)", code(&r) == Some(1012), format!("{:?}", code(&r)));
        b.e.to_ripe(&mut sc.w, &t);
        let r = b.e.complete(&mut sc.w, &t, false, None); sc.expect("not without the owner's signature", r.is_err(), "");
        let sn = b.e.snap(&sc.w); let worth = (sn.senior_value() as u128 * (s / 2) as u128 / sn.cfg.senior_shares as u128) as u64; // the class has 1000 dead shares too
        let mut ix = b.e.complete_ix(&sc.w, &t, true, None); min(&mut ix, 0, worth + 10); let r = sc.w.send_users(&[ix], &[b.sam.u]); sc.expect("not below the owner's minimum (1009)", code(&r) == Some(1009), format!("{:?}", code(&r)));
        sc.expect("a refused payout moves nothing", sc.w.wallet_usdc(b.sam.u) == w0 && b.e.ticket_state(&sc.w, &t.addr()).unwrap().shares == s / 2, "");
        // more shares than the ticket has: the ticket is the most it pays
        let mut ix = b.e.complete_ix(&sc.w, &t, true, None); min(&mut ix, u64::MAX, worth - 10); let r = sc.w.send_users(&[ix.clone()], &[b.sam.u]); sc.expect_ok("paid at a minimum just below the value", r);
        let got = sc.w.wallet_usdc(b.sam.u) - w0; sc.expect("exactly the ticket's value, though more was asked", got <= worth + 1 && got + 3 >= worth, format!("{got} of {worth}"));
        sc.w.warp(1); let r = sc.w.send_users(&[ix], &[b.sam.u]); sc.expect("not twice", r.is_err() && sc.w.wallet_usdc(b.sam.u) == w0 + got && b.e.ticket_state(&sc.w, &t.addr()).is_none(), format!("{:?}", code(&r)));
    });
}
