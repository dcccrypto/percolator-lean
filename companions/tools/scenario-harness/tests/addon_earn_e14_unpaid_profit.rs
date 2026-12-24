//! EarnTranche E14 (v11): council track-programs-r6. What an exit pays while the vault has profit it was not paid.
//! e14a-e14e are the Risk seat's five runs, e14f the Attacker's old-tranche case, e14g measures what others gain by an exit, e14z random paths.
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

/// One honest trader (bob) loses to the vault. The only difference between the two runs: a stranger's tiny account goes 4 USDC into bad debt.
/// Core pays winners all or nothing (rPool >= totalPosPnl), so ALL of the vault's gain stays unpaid then.
fn one(sc: &mut Scenario, stranger: bool, wait: u64, repair: bool) {
    let mut e = EarnStack::deploy(&mut sc.w, InitParams::default(), 0, MarketParams::default());
    let jane = e.holder(&mut sc.w, "jane", 1_000);
    let sam = e.holder(&mut sc.w, "sam", 1_000);
    let dlp = sc.w.user("dlp", 1_000);
    let (mal, bob, liq) = (sc.w.user("mal", 1_000), sc.w.user("bob", 1_000), sc.w.user("liq", 1_000));
    e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 200_000_000, 0).unwrap();
    e.deposit(&mut sc.w, &sam, CLASS_SENIOR, 100_000_000, 0).unwrap();
    let rec = Keypair::new();
    sc.w.alloc_at(rec.pubkey(), &e.pv, PV_RECEIPT_SIZE);
    let mut dt = pv_deposit_tail(e.vault, rec.pubkey(), true, sc.w.key(dlp), sc.w.users[dlp.0].tok, sc.w.dex, e.vault_pfl, sc.w.mint, sc.w.vault, sc.w.core);
    dt[2].is_signer = true;
    let mut dd = vec![2u8]; dd.extend_from_slice(&50_000_000u64.to_le_bytes()); dd.extend_from_slice(&0u64.to_le_bytes());
    let dk = sc.w.users[dlp.0].kp.insecure_clone();
    sc.w.send_as(&[Instruction { program_id: e.pv, accounts: dt, data: dd }], &[&dk, &rec]).unwrap();
    let p0 = sc.w.mkt_u64(e.market, MKT_MARK_PRICE);
    let amm = setup_amm(sc, &e, p0);
    let mk = sc.w.mkt(e.market);
    sc.w.warp(1);
    let sb = sc.w.tok_balance(&sam.s_tok);
    let ts = e.request_exit(&mut sc.w, &sam, CLASS_SENIOR, sb).unwrap();
    sc.w.deposit(bob, 500).unwrap(); sc.w.deposit(mal, 6).unwrap(); sc.w.deposit(liq, 500).unwrap();
    sc.w.warp(1); sc.w.try_set_price(e.market, p0).unwrap(); feed_now(sc, &amm, p0);
    take_amm(sc, &e, &amm, bob, 0, true, 5 * POS_SCALE, p0).unwrap();
    if stranger { take_amm(sc, &e, &amm, mal, 0, true, POS_SCALE, p0).unwrap(); }
    sc.w.warp(10); sc.w.set_price(e.market, p0 * 90 / 100);
    let p = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); feed_now(sc, &amm, p);
    let rf = ix_refresh_leg(sc.w.core, sc.w.dex, mk, e.vault_pfl, false);
    if wait != 101 { println!("bob refresh {:?}", sc.w.refresh_leg(e.market, bob, false).is_ok()); }
    if stranger { let l = ix_liquidate(sc.w.core, sc.w.dex, mk, sc.w.users[mal.0].pfl, sc.w.users[liq.0].tok, sc.w.mint, sc.w.vault, 0, POS_SCALE, None); println!("liq mal {:?}", sc.w.send_as(&[l], &[]).is_ok()); }
    sc.w.send_as(&[rf.clone()], &[]).unwrap();
    // time passes, every crank is run again
    sc.w.warp(wait); if !stranger { sc.w.try_set_price(e.market, p).unwrap(); } feed_now(sc, &amm, p);
    if wait != 101 { println!("bob refresh {:?}", sc.w.refresh_leg(e.market, bob, false).is_ok()); }
    sc.w.send_as(&[rf.clone()], &[]).unwrap();
    println!("stranger={stranger} price {p0}->{p} posPnl={} rPool={} tot={} cap={}", pospnl(sc, &e.vault_pfl), sc.w.mkt_u64(e.market, MKT_REALIZED_POOL), sc.w.mkt_u64(e.market, MKT_TOTAL_POS_PNL), e.vault_cap(&sc.w));
    println!("market status {}", sc.w.read_u8(&mk, MKT_STATUS));
    if repair {
        let fh = ix_refresh_leg(sc.w.core, sc.w.dex, mk, e.vault_pfl, true);
        println!("REPAIR force haircut: {:?} posPnl {} cap {}", code(&sc.w.send_as(&[fh], &[])), pospnl(sc, &e.vault_pfl), e.vault_cap(&sc.w));
        println!("REPAIR clear bob: {:?}", code(&sc.w.clear_dead_leg(e.market, bob)));
        let cd = ix_dex_mkt_pfl(sc.w.core, 13, sc.w.dex, mk, e.vault_pfl);
        println!("REPAIR clear vault: {:?} oi {} {} posPnl {}", code(&sc.w.send_as(&[cd], &[])), sc.w.mkt_u64(e.market, MKT_OI_LONG), sc.w.mkt_u64(e.market, MKT_OI_SHORT), pospnl(sc, &e.vault_pfl));
        println!("REPAIR resolve: {:?} status {}", code(&sc.w.resolve_market(e.market)), sc.w.read_u8(&mk, MKT_STATUS));
        let cl = ix_dex_mkt_pfl(sc.w.core, 17, sc.w.dex, mk, e.vault_pfl);
        println!("REPAIR claim resolved: {:?} posPnl {} cap {}", code(&sc.w.send_as(&[cl], &[])), pospnl(sc, &e.vault_pfl), e.vault_cap(&sc.w));
    }
    let open = sc.w.read_u64(&e.vault_pfl, PFL_TOTAL_IM) != 0;
    let extra = if open { vec![mk, amm.amm, amm.feed] } else { vec![mk] };
    let sy = ix_sync(e.tp, e.cfg, e.s_mint, e.j_mint, e.vault, e.receipt, e.vault_pfl, sc.w.core, true, &extra);
    sc.w.send_as(&[sy], &[]).unwrap();
    let s0 = e.snap(&sc.w);
    let tail: Vec<AccountMeta> = extra.iter().map(|a| ro(*a)).collect();
    // the direct LP: 5 vault shares
    let b = sc.w.wallet_usdc(dlp);
    let mut wt = pv_withdraw_tail(e.vault, rec.pubkey(), sc.w.key(dlp), sc.w.users[dlp.0].tok, sc.w.dex, e.vault_pfl, e.vault_auth, sc.w.mint, sc.w.vault, sc.w.core);
    wt[2].is_signer = true; wt.extend(tail.iter().cloned());
    let mut wd = vec![3u8]; wd.extend_from_slice(&5_000_000u64.to_le_bytes());
    sc.w.send_as(&[Instruction { program_id: e.pv, accounts: wt, data: wd }], &[&dk]).unwrap();
    let dgot = sc.w.wallet_usdc(dlp) - b;
    let share_val = 5_000_000u128 * s0.cap as u128 / s0.pv_total as u128;
    // sam with a minimum of 99% of the class value, then without
    let mut ix = e.complete_ix(&sc.w, &ts, true, None); ix.accounts.extend(tail.iter().cloned());
    let mut ixm = ix.clone(); ixm.data = vec![4u8]; ixm.data.extend_from_slice(&0u64.to_le_bytes()); ixm.data.extend_from_slice(&(s0.senior_value() / 100 * 99).to_le_bytes());
    let w0 = sc.w.wallet_usdc(sam.u);
    let rm = sc.w.send_users(&[ixm], &[sam.u]);
    let cm = code(&rm);
    if rm.is_err() { sc.w.send_users(&[ix], &[sam.u]).unwrap(); }
    let got = sc.w.wallet_usdc(sam.u) - w0;
    let s1 = e.snap(&sc.w);
    println!("RISK stranger={stranger} wait={wait}: sam class value {} paid {got} (min 99%: {cm:?}); junior {} -> {}; direct LP value {share_val} paid {dgot}", s0.senior_value(), s0.junior_value(), s1.junior_value());
    let share = s0.cap / s0.pv_total + 2; // the price of one vault share, rounded up
    let want = (sb as u128 * s0.senior_value() as u128 / s0.cfg.senior_shares as u128) as u64; // the class has 1000 dead shares too
    sc.expect("sam gets the class value of the shares", got <= want && got + share >= want, format!("{got} of {want}"));
    sc.expect("a minimum of 99 % is no obstacle", cm.is_none(), format!("{cm:?}"));
    sc.expect("a direct holder of the vault is paid the same way", dgot as u128 + 2 >= share_val && dgot as u128 <= share_val, format!("{dgot} of {share_val}"));
    sc.expect("the juniors neither gain nor lose", s1.junior_value() + share >= s0.junior_value() && s1.junior_value() <= s0.junior_value() + 2 + share, format!("{} -> {}", s0.junior_value(), s1.junior_value()));
}

#[test]
fn addon_earn_e14a_nothing_unpaid() { run("addon-earn-e14a-control", file!(), Expect::Pass, NEEDS_EARN, |sc| one(sc, false, 100, false)); }
#[test]
fn addon_earn_e14b_a_strangers_bad_debt() { run("addon-earn-e14b-bad-debt", file!(), Expect::Pass, NEEDS_EARN, |sc| one(sc, true, 100, false)); }
#[test]
fn addon_earn_e14c_a_month_later() { run("addon-earn-e14c-month", file!(), Expect::Pass, NEEDS_EARN, |sc| one(sc, true, 6_480_000, false)); }
#[test]
fn addon_earn_e14d_after_the_market_is_resolved() { run("addon-earn-e14d-resolved", file!(), Expect::Pass, NEEDS_EARN, |sc| one(sc, true, 1_000, true)); }
#[test]
fn addon_earn_e14e_a_loser_nobody_refreshed() { run("addon-earn-e14e-not-cranked", file!(), Expect::Pass, NEEDS_EARN, |sc| one(sc, false, 101, false)); }

/// An old tranche. `stale`: unpaid profit was seen once, a day ago. Otherwise it was seen all the time. Then a senior launches while 400 USDC are unpaid,
/// lets the batch expire, and they are paid before the ticket is.
fn old_tranche(sc: &mut Scenario, stale: bool) {
    let mut e = EarnStack::deploy(&mut sc.w, InitParams::default(), 0, MarketParams::default());
    let (sam, mal, tr) = (e.holder(&mut sc.w, "sam_junior", 5_000), e.holder(&mut sc.w, "mal_senior", 5_000), sc.w.user("trader", 5_000));
    e.deposit(&mut sc.w, &sam, CLASS_JUNIOR, 1_000_000_000, 0).unwrap(); e.deposit(&mut sc.w, &mal, CLASS_SENIOR, 1_000_000_000, 0).unwrap(); e.set_delay(&mut sc.w, 6);
    let p0 = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); let amm = setup_amm(sc, &e, p0); let mk = sc.w.mkt(e.market);
    let rv = ix_refresh_leg(sc.w.core, sc.w.dex, mk, e.vault_pfl, false); sc.w.deposit(tr, 1_500).unwrap();
    let rt = ix_refresh_leg(sc.w.core, sc.w.dex, mk, sc.w.users[tr.0].pfl, false);
    let sync = ix_sync(e.tp, e.cfg, e.s_mint, e.j_mint, e.vault, e.receipt, e.vault_pfl, sc.w.core, true, &[mk, amm.amm, amm.feed]);
    let price = |sc: &mut Scenario, p: u64| { sc.w.set_price(e.market, p); let p = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); feed_now(sc, &amm, p); p };
    let again = |sc: &mut Scenario, p: u64| { sc.w.try_set_price(e.market, p).unwrap(); feed_now(sc, &amm, p); sc.w.send_as(&[rv.clone()], &[]).unwrap(); };
    let launch = |sc: &mut Scenario, e: &EarnStack| { let mut tail = pv_request_tail(e.vault, e.receipt, e.pda, e.vault_pfl, sc.w.core); tail.push(ro(mk)); sc.w.send_as(&[sync.clone(), ix_launch_batch(e.tp, e.cfg, e.s_mint, e.j_mint, e.pv, tail)], &[]).map(|_| ()) };
    // one dollar of unpaid profit, seen by Sync(spot)
    sc.w.warp(1); sc.w.try_set_price(e.market, p0).unwrap(); feed_now(sc, &amm, p0); take_amm(sc, &e, &amm, tr, 0, true, if stale { POS_SCALE } else { 20 * POS_SCALE }, p0).unwrap();
    sc.w.warp(2); let mut p = price(sc, if stale { p0 / 100 * 99 } else { p0 / 100 * 80 }); sc.w.send_as(&[rv.clone()], &[]).unwrap();
    sc.expect("unpaid profit", pospnl(sc, &e.vault_pfl) > 0, ""); sc.w.send_as(&[sync.clone()], &[]).unwrap(); let t0 = sc.w.slot();
    if stale {
        sc.w.send_as(&[rt.clone(), rv.clone()], &[]).unwrap(); sc.expect("it is paid", pospnl(sc, &e.vault_pfl) == 0, ""); take_amm(sc, &e, &amm, tr, 1, true, POS_SCALE, p).unwrap();
        sc.w.set_slot(t0 + 216_001);
    } else { for i in 1..=3u64 { sc.w.set_slot(t0 + i * 72_001); again(sc, p); sc.w.send_as(&[sync.clone()], &[]).unwrap(); } }
    let b = sc.w.tok_balance(&mal.s_tok); let tm = e.request_exit(&mut sc.w, &mal, CLASS_SENIOR, b).unwrap();
    if stale { price(sc, p0); take_amm(sc, &e, &amm, tr, 0, true, 20 * POS_SCALE, p0).unwrap(); p = price(sc, p0 / 100 * 80); }
    e.to_launch_window(&mut sc.w, 2); again(sc, p);
    let pnl = pospnl(sc, &e.vault_pfl); sc.expect("400 USDC are not paid yet", pnl > 350_000_000, format!("{pnl}"));
    let r = launch(sc, &e);
    if stale { sc.expect("what was seen a day ago does not count (1114)", code(&r) == Some(1114), format!("{:?}", code(&r))); return; }
    sc.expect("after a day of it the batch is launched", r.is_ok(), format!("{:?}", code(&r)));
    let c = e.cfg_state(&sc.w); sc.w.set_slot(c.batch_unlock + c.exit_window + 1); again(sc, p);
    let r = sc.w.send_as(&[ix_close_batch(e.tp, e.cfg, e.pv, e.vault, e.receipt, e.pda, e.vault_pfl)], &[]); sc.expect("the batch expires", r.is_ok(), format!("{:?}", code(&r)));
    let j0 = e.snap(&sc.w).junior_value();
    sc.w.send_as(&[rt, rv.clone()], &[]).unwrap(); sc.expect("now it is paid", pospnl(sc, &e.vault_pfl) == 0, "");
    e.materialize(&mut sc.w, &tm).unwrap(); e.to_launch_window(&mut sc.w, 2); again(sc, p); launch(sc, &e).unwrap(); e.to_unlock(&mut sc.w); again(sc, p);
    let w0 = sc.w.wallet_usdc(mal.u); let mut ix = e.complete_ix(&sc.w, &tm, true, None); ix.accounts.extend([ro(mk), ro(amm.amm), ro(amm.feed)]); sc.w.send_users(&[ix], &[mal.u]).unwrap();
    let got = sc.w.wallet_usdc(mal.u) - w0; let j1 = e.snap(&sc.w).junior_value(); println!("E14f unpaid {pnl}: the senior gets {got}, the junior {j0} -> {j1}");
    sc.expect("the senior gets the class value of the launch and nothing of the juniors' profit", got <= 1_000_100_000 && got >= 999_000_000, format!("{got}"));
    sc.expect("the junior has the 1000 put in and the whole profit", j1 + 1_000_000 >= 1_000_000_000 + pnl, format!("{j0} -> {j1}"));
}
#[test]
fn addon_earn_e14f_old_tranche_a_stale_day() { run("addon-earn-e14f-stale", file!(), Expect::Pass, NEEDS_EARN, |sc| old_tranche(sc, true)); }
#[test]
fn addon_earn_e14f_old_tranche_a_real_day() { run("addon-earn-e14f-real-day", file!(), Expect::Pass, NEEDS_EARN, |sc| old_tranche(sc, false)); }

/// Whoever leaves gives up the unpaid profit of the burned vault shares, to all who hold vault shares. Measured: somebody else holds `d` in the vault
/// before the profit is made, a senior leaves while it is unpaid, it is paid, the other one leaves. Returns (sam, the junior's value at the end, the other one's gain).
fn outsider(sc: &mut Scenario, d: u64) -> (u64, u64, i64) {
    let mut e = EarnStack::deploy(&mut sc.w, InitParams::default(), 0, MarketParams::default());
    let (jane, sam) = (e.holder(&mut sc.w, "jane", 1_000), e.holder(&mut sc.w, "sam", 1_000)); let (out, bob) = (sc.w.user("out", 20_000), sc.w.user("bob", 5_000));
    e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 200_000_000, 0).unwrap(); e.deposit(&mut sc.w, &sam, CLASS_SENIOR, 100_000_000, 0).unwrap();
    let p0 = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); let amm = setup_amm(sc, &e, p0); let mk = sc.w.mkt(e.market); sc.w.warp(1);
    let (rec, ok) = (Keypair::new(), sc.w.users[out.0].kp.insecure_clone()); let w0 = sc.w.wallet_usdc(out);
    let tail = |sc: &Scenario| -> Vec<AccountMeta> { if sc.w.read_u64(&e.vault_pfl, PFL_TOTAL_IM) != 0 { vec![ro(mk), ro(amm.amm), ro(amm.feed)] } else { vec![ro(mk)] } };
    let put = |sc: &mut Scenario, rec: &Keypair, first: bool, d: u64| {
        let mut a = pv_deposit_tail(e.vault, rec.pubkey(), first, sc.w.key(out), sc.w.users[out.0].tok, sc.w.dex, e.vault_pfl, sc.w.mint, sc.w.vault, sc.w.core); a[2].is_signer = true; a.extend(tail(sc));
        let mut dd = vec![2u8]; dd.extend_from_slice(&d.to_le_bytes()); dd.extend_from_slice(&0u64.to_le_bytes()); sc.w.send_as(&[Instruction { program_id: e.pv, accounts: a, data: dd }], &[&ok, rec]).map(|_| ())
    };
    if d > 0 { sc.w.alloc_at(rec.pubkey(), &e.pv, PV_RECEIPT_SIZE); put(sc, &rec, true, d).unwrap(); }
    let b = sc.w.tok_balance(&sam.s_tok); let ts = e.request_exit(&mut sc.w, &sam, CLASS_SENIOR, b).unwrap();
    sc.w.deposit(bob, 1_000).unwrap(); sc.w.warp(1); sc.w.try_set_price(e.market, p0).unwrap(); feed_now(sc, &amm, p0); take_amm(sc, &e, &amm, bob, 0, true, 5 * POS_SCALE, p0).unwrap();
    sc.w.warp(10); sc.w.set_price(e.market, p0 / 100 * 88); let p = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); feed_now(sc, &amm, p);
    let rf = ix_refresh_leg(sc.w.core, sc.w.dex, mk, e.vault_pfl, false); sc.w.send_as(&[rf.clone()], &[]).unwrap(); let unpaid = pospnl(sc, &e.vault_pfl);
    if d > 0 { // nobody can come in now: the vault takes no deposit while it has unpaid profit
        let late = Keypair::new(); sc.w.alloc_at(late.pubkey(), &e.pv, PV_RECEIPT_SIZE); let r = put(sc, &late, true, 1_000_000); sc.expect("no deposit into the vault while profit is unpaid (119)", code(&r) == Some(119), format!("{:?}", code(&r)));
    }
    let s0 = e.snap(&sc.w); let w = sc.w.wallet_usdc(sam.u); let mut ix = e.complete_ix(&sc.w, &ts, true, None); ix.accounts.extend(tail(sc)); sc.w.send_users(&[ix], &[sam.u]).unwrap(); let got = sc.w.wallet_usdc(sam.u) - w;
    let s1 = e.snap(&sc.w); let burned = (s0.pv_total - s1.pv_total) as u128; let given = (unpaid as u128 * burned / s0.pv_total as u128) as i64;
    sc.w.refresh_leg(e.market, bob, false).unwrap(); sc.w.send_as(&[rf.clone()], &[]).unwrap(); sc.expect("the profit is paid now", pospnl(sc, &e.vault_pfl) == 0, "");
    if d > 0 {
        let sh = sc.w.read_u64(&rec.pubkey(), PVREC_SHARES); sc.w.warp(2); sc.w.try_set_price(e.market, p).unwrap(); feed_now(sc, &amm, p); sc.w.refresh_leg(e.market, bob, false).unwrap(); sc.w.send_as(&[rf], &[]).unwrap();
        let mut a = pv_withdraw_tail(e.vault, rec.pubkey(), sc.w.key(out), sc.w.users[out.0].tok, sc.w.dex, e.vault_pfl, e.vault_auth, sc.w.mint, sc.w.vault, sc.w.core); a[2].is_signer = true; a.extend(tail(sc));
        let mut dd = vec![3u8]; dd.extend_from_slice(&sh.to_le_bytes()); let r = sc.w.send_as(&[Instruction { program_id: e.pv, accounts: a, data: dd }], &[&ok]); sc.expect("the stranger leaves", r.is_ok(), format!("{:?}", code(&r)));
    }
    let s2 = e.snap(&sc.w); let gain = sc.w.wallet_usdc(out) as i64 - w0 as i64;
    println!("E14g stranger puts in {d}: unpaid {unpaid}, sam gets {got}, gives up {given}; the junior ends with {}; the stranger gains {gain}", s2.nav - s2.nav.min(s2.cfg.senior_claim));
    
    (got, s2.nav - s2.nav.min(s2.cfg.senior_claim), gain)
}
#[test]
fn addon_earn_e14g_what_the_other_holders_get() {
    for (i, d) in [0u64, 100_000_000, 300_000_000, 1_000_000_000].into_iter().enumerate() {
        run(Box::leak(format!("addon-earn-e14g-{i}").into_boxed_str()), file!(), Expect::Pass, NEEDS_EARN, |sc| { let (got, _, _) = outsider(sc, d); sc.expect("sam gets the class value whoever else is in the vault", got >= 99_990_000, format!("{got}")); });
    }
}

struct R(u64);
impl R { fn n(&mut self, n: u64) -> u64 { let x = &mut self.0; *x ^= *x << 13; *x ^= *x >> 7; *x ^= *x << 17; *x % n } }
/// Random paths: trades against the vault, price moves, losers nobody refreshed, small accounts in bad debt. Every exit pays the class value of the shares
/// at the vault's paid capital, whatever is unpaid, and nobody else's value falls by it.
fn storm(sc: &mut Scenario, seed: u64) -> (u64, u64, u64, u64, u64) {
    let mut r = R(seed.wrapping_mul(0xA24B_AED4_963E_E407) | 1); let mut e = EarnStack::deploy(&mut sc.w, InitParams::default(), 0, MarketParams::default());
    let hs: Vec<(Holder, u8)> = [("jane", CLASS_JUNIOR), ("jack", CLASS_JUNIOR), ("sam", CLASS_SENIOR), ("sue", CLASS_SENIOR)].into_iter().map(|(n, c)| (e.holder(&mut sc.w, n, 5_000), c)).collect();
    let (big, tiny, liq) = (sc.w.user("big", 50_000), sc.w.user("tiny", 1_000), sc.w.user("liq", 1_000)); sc.w.deposit(big, 20_000).unwrap(); sc.w.deposit(liq, 500).unwrap();
    for (i, a) in [(0usize, 400_000_000u64), (1, 300_000_000), (2, 200_000_000), (3, 100_000_000)] { e.deposit(&mut sc.w, &hs[i].0, hs[i].1, a + r.n(999), 0).unwrap(); }
    let mut p = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); let amm = setup_amm(sc, &e, p); let mk = sc.w.mkt(e.market); let rv = ix_refresh_leg(sc.w.core, sc.w.dex, mk, e.vault_pfl, false);
    // a holder of the vault itself, to compare refusals with
    let dir = sc.w.user("direct", 5_000); let (rec, dk) = (Keypair::new(), sc.w.users[dir.0].kp.insecure_clone()); sc.w.alloc_at(rec.pubkey(), &e.pv, PV_RECEIPT_SIZE);
    let mut a = pv_deposit_tail(e.vault, rec.pubkey(), true, sc.w.key(dir), sc.w.users[dir.0].tok, sc.w.dex, e.vault_pfl, sc.w.mint, sc.w.vault, sc.w.core); a[2].is_signer = true; a.push(ro(mk));
    let mut dd = vec![2u8]; dd.extend_from_slice(&1_000_000_000u64.to_le_bytes()); dd.extend_from_slice(&0u64.to_le_bytes()); sc.w.send_as(&[Instruction { program_id: e.pv, accounts: a, data: dd }], &[&dk, &rec]).unwrap();
    let mut tk: Vec<(usize, TicketH)> = vec![]; let (mut paid, mut with, mut waits, mut shut, mut gate) = (0u64, 0u64, 0u64, 0u64, 0u64);
    for _ in 0..60 {
        sc.w.warp(1 + r.n(8)); let live = sc.w.read_u8(&mk, MKT_STATUS) == 0; // after bad debt the market takes no more prices; exits go on
        if live && r.n(3) == 0 { sc.w.set_price(e.market, p / 1000 * (930 + r.n(140))); p = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); } else if live { let _ = sc.w.try_set_price(e.market, p); p = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); } feed_now(sc, &amm, p);
        if sc.w.read_u64(&e.vault_pfl, PFL_TOTAL_IM) != 0 && sc.w.send_as(&[rv.clone()], &[]).is_err() { continue; }
        match r.n(9) {
            0 | 1 => { let _ = take_amm(sc, &e, &amm, big, 0, r.n(4) != 0, (1 + r.n(4)) * POS_SCALE, p); }
            2 => { let l = r.n(2) == 0; let _ = take_amm(sc, &e, &amm, big, 1, l, (1 + r.n(3)) * POS_SCALE, p); }
            3 => { if sc.w.deposit(tiny, 6).is_ok() { let _ = take_amm(sc, &e, &amm, tiny, 0, true, POS_SCALE, p); } }
            4 => { if r.n(3) == 0 { let _ = sc.w.refresh_leg(e.market, big, false); } if r.n(2) == 0 { let l = ix_liquidate(sc.w.core, sc.w.dex, mk, sc.w.users[tiny.0].pfl, sc.w.users[liq.0].tok, sc.w.mint, sc.w.vault, 0, POS_SCALE, None); let _ = sc.w.send_as(&[l], &[]); } }
            5 | 6 => { let i = r.n(4) as usize; let b = sc.w.tok_balance(&hs[i].0.tok_of(hs[i].1)); if b > 1_000_000 { if let Ok(t) = e.request_exit(&mut sc.w, &hs[i].0, hs[i].1, b / (1 + r.n(4))) { tk.push((i, t)); } } }
            _ => {
                if tk.is_empty() { continue; } let k = r.n(tk.len() as u64) as usize; let i = tk[k].0;
                let open = sc.w.read_u64(&e.vault_pfl, PFL_TOTAL_IM) != 0; let extra = if open { vec![mk, amm.amm, amm.feed] } else { vec![mk] };
                let sy = ix_sync(e.tp, e.cfg, e.s_mint, e.j_mint, e.vault, e.receipt, e.vault_pfl, sc.w.core, true, &extra); let q = sc.w.send_as(&[sy], &[]); sc.expect("Sync works", q.is_ok(), format!("seed {seed} {:?}", code(&q))); if q.is_err() { return (paid, with, waits, shut, gate); }
                let (s0, unpaid, w0) = (e.snap(&sc.w), pospnl(sc, &e.vault_pfl), sc.w.wallet_usdc(hs[i].0.u)); let kt = e.ticket_state(&sc.w, &tk[k].1.addr()).unwrap();
                let mut ix = e.complete_ix(&sc.w, &tk[k].1, true, None); ix.accounts.extend(extra.iter().map(|a| ro(*a))); let q = sc.w.send_users(&[ix], &[hs[i].0.u]).map(|_| ());
                if q.is_err() { waits += 1; let c = code(&q); sc.expect("refused only before the wait is over, for the cover, or by the vault's own gate", matches!(c, Some(1012) | Some(510) | Some(107)) || c == Some(1007) && kt.cls == CLASS_JUNIOR, format!("seed {seed} {c:?}"));
                    if matches!(c, Some(510) | Some(107)) { // the vault refuses its own holders the same amount
                        let val = if kt.cls == CLASS_SENIOR { s0.senior_value() } else { s0.junior_value() }; let tot = if kt.cls == CLASS_SENIOR { s0.cfg.senior_shares } else { s0.cfg.junior_shares };
                        let sh = (kt.shares as u128 * val as u128 / tot as u128 * s0.pv_total as u128 / s0.cap as u128) as u64; let mut a = pv_withdraw_tail(e.vault, rec.pubkey(), sc.w.key(dir), sc.w.users[dir.0].tok, sc.w.dex, e.vault_pfl, e.vault_auth, sc.w.mint, sc.w.vault, sc.w.core); a[2].is_signer = true; a.extend(extra.iter().map(|x| ro(*x)));
                        let mut dd = vec![3u8]; dd.extend_from_slice(&sh.to_le_bytes()); let q = sc.w.send_as(&[Instruction { program_id: e.pv, accounts: a, data: dd }], &[&dk]); sc.expect("a direct holder is refused the same", code(&q) == c, format!("seed {seed} {:?} {c:?}", code(&q))); gate += 1;
                    }
                    continue; }
                let (val, tot) = if kt.cls == CLASS_SENIOR { (s0.senior_value(), s0.cfg.senior_shares) } else { (s0.junior_value(), s0.cfg.junior_shares) }; let want = (kt.shares as u128 * val as u128 / tot as u128) as u64; let got = sc.w.wallet_usdc(hs[i].0.u) - w0; let one = s0.cap / s0.pv_total + 2;
                sc.expect("paid the class value of the shares, with or without unpaid profit", got <= want && got + one >= want, format!("seed {seed} unpaid {unpaid}: {got} of {want}")); paid += 1; if unpaid > 0 { with += 1; } if !live { shut += 1; }
                let s1 = e.snap(&sc.w); let (js, ss) = if kt.cls == CLASS_SENIOR { (0, kt.shares) } else { (kt.shares, 0) };
                let per = |v: u64, left: u64, all: u64| v as u128 * left as u128 / all as u128; // what the shares that stay were worth
                sc.expect("no junior who stays loses", s1.junior_value() as u128 + 3 >= per(s0.junior_value(), s0.cfg.junior_shares - js, s0.cfg.junior_shares), format!("seed {seed}")); sc.expect("no senior who stays loses", s1.senior_value() as u128 + 3 >= per(s0.senior_value(), s0.cfg.senior_shares - ss, s0.cfg.senior_shares), format!("seed {seed}"));
                tk.remove(k);
            }
        }
    }
    (paid, with, waits, shut, gate)
}
#[test]
fn addon_earn_e14z_random_paths_with_unpaid_profit() {
    let n: u64 = std::env::var("N").ok().and_then(|x| x.parse().ok()).unwrap_or(40); let mut sum = (0, 0, 0, 0, 0);
    for seed in 0..n { run(Box::leak(format!("addon-earn-e14z-{seed}").into_boxed_str()), file!(), Expect::Pass, NEEDS_EARN, |sc| { let x = storm(sc, seed); sum = (sum.0 + x.0, sum.1 + x.1, sum.2 + x.2, sum.3 + x.3, sum.4 + x.4); }); }
    println!("E14z {n} paths: {} exits paid, {} of them while the vault had unpaid profit, {} in a market stopped by bad debt, {} refused for now ({} by the vault, a direct holder too)", sum.0, sum.1, sum.3, sum.2, sum.4);
    assert!(sum.1 >= n / 4, "too few exits with unpaid profit: {}", sum.1);
}
