//! EarnTranche E11 (council track-programs-r4): how long a stranger's batch can keep a user waiting, and the margin rule through Op 23.
//! e11a (Clerk) somebody launches a tiny batch just before a user asks. The user then waits for that batch too: its delay, and its exit
//!      window when nobody finishes it. Never longer, and whoever launches next sends Materialize for the left ticket first (1111).
//! e11b (Clerk) a gain, paid in or not, gives no margin for a new position through the real matcher (Core Op 23) either.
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
const NEEDS: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];
fn wr(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: false, is_writable: true } }
fn ro(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: false, is_writable: false } }
struct Amm { amm: Address, feed: Address, fown: Address }
fn feed_now(sc: &mut Scenario, a: &Amm, p: u64) {
    let mut f = vec![0u8; 134]; f[0..8].copy_from_slice(&[34u8, 241, 35, 99, 157, 126, 244, 205]); f[40] = 1;
    f[73..81].copy_from_slice(&p.to_le_bytes()); f[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    let now = sc.w.unix_time(); f[93..101].copy_from_slice(&now.to_le_bytes()); let s = sc.w.slot(); f[125..133].copy_from_slice(&s.to_le_bytes());
    sc.w.svm.set_account(a.feed, Account { lamports: 1_000_000_000, data: f, owner: a.fown, executable: false, rent_epoch: 0 }).unwrap();
}
fn setup(sc: &mut Scenario, e: &EarnStack, p: u64) -> Amm {
    let a = Amm { amm: Keypair::new().pubkey(), feed: Keypair::new().pubkey(), fown: Keypair::new().pubkey() };
    let mk = sc.w.mkt(e.market); let id = sc.w.read_u64(&mk, MKT_MARKET_ID);
    let mut d = vec![0u8; 1856];
    let p64 = |d: &mut Vec<u8>, o: usize, v: u64| d[o..o + 8].copy_from_slice(&v.to_le_bytes());
    d[0..4].copy_from_slice(&0x5445524Du32.to_le_bytes());
    d[80..112].copy_from_slice(e.vault_pfl.as_ref()); d[112..144].copy_from_slice(sc.w.dex.as_ref()); d[272..304].copy_from_slice(sc.w.core.as_ref());
    p64(&mut d, 144, 1); p64(&mut d, 152, 1); d[169] = 1; p64(&mut d, 176, id); p64(&mut d, 248, 10_000); p64(&mut d, 256, 20_000);
    d[384] = 1; d[390..392].copy_from_slice(&500u16.to_le_bytes()); p64(&mut d, 392, 1_000_000_000); p64(&mut d, 400, 1_000_000_000); p64(&mut d, 408, 1_000_000); p64(&mut d, 416, 100); p64(&mut d, 560, 1);
    d[424..456].copy_from_slice(a.feed.as_ref()); d[456..488].copy_from_slice(a.fown.as_ref());
    sc.w.svm.set_account(a.amm, Account { lamports: 1_000_000_000, data: d, owner: e.matcher, executable: false, rent_epoch: 0 }).unwrap();
    let mut v: Account = sc.w.svm.get_account(&e.vault_pfl).unwrap().into(); v.data[112..144].copy_from_slice(a.amm.as_ref()); sc.w.svm.set_account(e.vault_pfl, v).unwrap();
    feed_now(sc, &a, p); a
}
fn legs(sc: &Scenario, e: &EarnStack) -> Instruction { ix_refresh_leg(sc.w.core, sc.w.dex, sc.w.mkt(e.market), e.vault_pfl, false) }
fn im(sc: &Scenario, e: &EarnStack) -> u64 { sc.w.read_u64(&e.vault_pfl, PFL_TOTAL_IM) }
/// Core Op 23 through the real matcher, signed by the taker only.
fn take(sc: &mut Scenario, e: &EarnStack, a: &Amm, u: UserId, mode: u8, long: bool, q: u64, p: u64, other: MarketId) -> Result<(), Option<u32>> {
    let lim = if (if mode == 1 { !long } else { long }) { p / 100 * 101 } else { p / 100 * 99 };
    let mut d = vec![23u8, 1, mode, long as u8]; d.extend_from_slice(&q.to_le_bytes()); d.extend_from_slice(&lim.to_le_bytes());
    let up = sc.w.users[u.0].pfl; let mk = sc.w.mkt(e.market);
    let k = sc.w.key(u);
    let t = Instruction { program_id: sc.w.core, accounts: vec![wr(sc.w.dex), wr(up), AccountMeta { pubkey: k, is_signer: true, is_writable: false }, wr(e.vault_pfl), ro(e.matcher), wr(a.amm), wr(mk), ro(a.feed), ro(sc.w.mkt(other))], data: d };
    let mut ixs = vec![]; if im(sc, e) > 0 { ixs.push(legs(sc, e)); }
    if sc.w.leg(u, e.market).is_some() { ixs.push(ix_refresh_leg(sc.w.core, sc.w.dex, mk, up, false)); }
    ixs.push(t);
    sc.w.send_users(&ixs, &[u]).map(|_| ()).map_err(|f| { if std::env::var("V").is_ok() { println!("   take: slot {} {:?}", sc.w.slot(), f.code); } f.code })
}
fn tick(sc: &mut Scenario, e: &EarnStack, a: &Amm, p: u64) { sc.w.warp(1); sc.w.try_set_price(e.market, p).unwrap(); feed_now(sc, a, p); }

/// slots from the victim's request until the victim is paid. stranger: 0 none, 1 launches a dust batch and finishes at unlock, 2 never finishes
fn victim_wait(sc: &mut Scenario, stranger: u8) -> u64 {
    let p = InitParams { senior_target_bps: 3000, junior_min_bps: 1000, withdraw_delay: 750, exit_window: 750, launch_every: 50, launch_window: 25 };
    let mut e = EarnStack::deploy(&mut sc.w, p, 0, MarketParams::default());
    let (jane, sam, mal) = (e.holder(&mut sc.w, "jane", 1_000), e.holder(&mut sc.w, "sam", 1_000), e.holder(&mut sc.w, "mal", 1_000));
    e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 200_000_000, 0).unwrap(); e.deposit(&mut sc.w, &sam, CLASS_SENIOR, 100_000_000, 0).unwrap(); e.deposit(&mut sc.w, &mal, CLASS_SENIOR, 10, 0).unwrap();
    e.set_delay(&mut sc.w, 6); // batches are for tranches on a vault with a delay
    sc.w.warp(1); e.to_launch_window(&mut sc.w, 2);
    let m = (stranger > 0).then(|| { let m = e.request_exit(&mut sc.w, &mal, CLASS_SENIOR, 5).unwrap(); e.launch(&mut sc.w).unwrap_or_else(|f| panic!("{f}")); m });
    sc.w.warp(1);
    let asked = sc.w.slot();
    let half = sc.w.tok_balance(&sam.s_tok) / 2;
    let t = e.request_exit(&mut sc.w, &sam, CLASS_SENIOR, half).unwrap();
    let mut finished = false;
    loop {
        if stranger == 3 { if let Some(m) = &m { if sc.w.slot() >= asked + 749 { let _ = e.materialize(&mut sc.w, m); } } }
        if stranger == 1 && !finished { if let Some(m) = &m { if e.complete(&mut sc.w, m, true, None).is_ok() { finished = true; } } }
        let mut ixs: Vec<Instruction> = vec![];
        if m.is_some() { ixs.push(e.close_batch_ix()); }
        ixs.extend(e.launch_ixs(&sc.w, true));
        if sc.w.send_as(&ixs, &[]).is_ok() || sc.w.send_as(&e.launch_ixs(&sc.w, true), &[]).is_ok() { break; }
        let s = sc.w.slot() + 1;
        if s >= asked + 5_000 { let r = sc.w.send_as(&[vec![e.close_batch_ix()], e.launch_ixs(&sc.w, true)].concat(), &[]).map(|_|()).map_err(|f|(f.ix_index,f.code)); println!("E11   stuck without materialize: close+launch {r:?}");
            let r = e.materialize(&mut sc.w, m.as_ref().unwrap()).map(|_|()).map_err(|f|f.code); println!("E11   materialize stranger ticket: {r:?}"); assert!(s < asked + 6_000, "never launched"); }
        sc.w.set_slot(s);
    }
    e.to_unlock(&mut sc.w);
    e.complete(&mut sc.w, &t, true, None).unwrap_or_else(|f| panic!("{f}"));
    sc.w.slot() - asked
}

#[test]
fn addon_earn_e11a_a_strangers_batch_costs_at_most_its_delay_and_window() {
    let w: Vec<u64> = [0u8, 1, 3].iter().map(|st| victim_wait(&mut Scenario::fresh("e11a"), *st)).collect();
    println!("E11a slots until paid, delay = window = 750: nobody {}, a batch finished at its unlock {}, a batch left alone {}", w[0], w[1], w[2]);
    assert!(w[0] <= 750 && w[1] <= 2 * 750 && w[2] <= 3 * 750, "{w:?}");
}

/// alice has 30 USDC and a gain of 3 on another market, all of it paid in or only bob's half. Her largest position through Op 23.
#[test]
fn addon_earn_e11b_a_gain_gives_no_margin_through_the_matcher() { for funded in [true, false] {
    let (mut landed, mut refused, mut over) = (0u32, 0u32, vec![]);
    for k in (1..=40u64).filter(|k| std::env::var("K").map(|v| v.parse::<u64>().unwrap() == *k).unwrap_or(true)) {
        let mut sc = Scenario::fresh("e11b"); let sc = &mut sc;
        let b = standard_bed(&mut sc.w); let e = &b.e;
        let p = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); let a = setup(sc, e, p);
        let m = sc.w.market(MarketParams::default());
        let (alice, bob, eve) = (sc.w.user("alice", 5_000), sc.w.user("bob", 50_000), sc.w.user("eve", 50_000));
        sc.w.deposit(alice, CAP).unwrap(); sc.w.deposit(bob, 20_000).unwrap(); sc.w.deposit(eve, 20_000).unwrap();
        sc.w.trade(m, alice, bob, TRADE_OPEN, 5 * POS_SCALE / 10).unwrap(); sc.w.trade(m, alice, eve, TRADE_OPEN, 5 * POS_SCALE / 10).unwrap();
        sc.w.set_price(m, 103 * POS_SCALE); sc.w.refresh_leg(m, bob, false).unwrap(); if funded { sc.w.refresh_leg(m, eve, false).unwrap(); } sc.w.refresh_leg(m, alice, false).unwrap();
        tick(sc, e, &a, p); sc.w.try_set_price(m, 103 * POS_SCALE).unwrap(); let fresh = sc.w.refresh_leg(m, alice, false).map_err(|f| f.code); if std::env::var("V").is_ok() && k < 3 { println!("E11b refresh {:?} slot {}", fresh.is_ok(), sc.w.slot()); }
        let r = take(sc, e, &a, alice, 0, true, k * STEP, p, m);
        let pf = sc.w.users[alice.0].pfl; let (cap, im) = (sc.w.read_u64(&pf, PFL_CAPITAL) + sc.w.read_u64(&pf, PFL_TOTAL_LOCKED_MM), sc.w.read_u64(&pf, PFL_TOTAL_IM));
        if std::env::var("V").is_ok() { println!("E11b {k}: {r:?} money {cap} margin {im}"); }
        if r.is_ok() { landed += 1; if im > cap { over.push((k, cap, im)); } } else { refused += 1; }
    }
    println!("E11b through Op 23, gain paid in {funded}: {landed} landed, {refused} refused, with more margin than money: {over:?}");
    assert!(landed > 0 && refused > 0, "no boundary"); assert!(over.is_empty(), "{over:?}");
} }
const CAP: u64 = 30;
const STEP: u64 = POS_SCALE / 5;
