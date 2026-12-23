//! EarnTranche E9 (v8, council track-programs-r3): what can still make an exit wait on a vault without a withdraw delay, and for how long.
//! e9a a ticket that is worth nothing after a loss can be closed (Risk 2; stuck for good on v7, 1016)
//! e9b a tiny ticket that its owner leaves alone holds the next batch back for the exit window, never longer (Clerk 1, Risk 1)
//! e9c somebody who keeps the vault's market maker full holds back a part of a large exit (Attacker 1, Risk 3): nothing is lost, partial
//!     exits work, and the rest is paid when that position is gone. Upstream #388 is the fix. The vault with a queue is the control.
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
fn take(sc: &mut Scenario, e: &EarnStack, a: &Amm, u: UserId, mode: u8, long: bool, q: u64, p: u64) -> Result<(), Option<u32>> {
    let lim = if (if mode == 1 { !long } else { long }) { p / 100 * 101 } else { p / 100 * 99 };
    let mut d = vec![23u8, 1, mode, long as u8]; d.extend_from_slice(&q.to_le_bytes()); d.extend_from_slice(&lim.to_le_bytes());
    let up = sc.w.users[u.0].pfl; let mk = sc.w.mkt(e.market);
    let k = sc.w.key(u);
    let t = Instruction { program_id: sc.w.core, accounts: vec![wr(sc.w.dex), wr(up), AccountMeta { pubkey: k, is_signer: true, is_writable: false }, wr(e.vault_pfl), ro(e.matcher), wr(a.amm), wr(mk), ro(a.feed)], data: d };
    let mut ixs = vec![]; if im(sc, e) > 0 { ixs.push(legs(sc, e)); }
    if sc.w.leg(u, e.market).is_some() { ixs.push(ix_refresh_leg(sc.w.core, sc.w.dex, mk, up, false)); }
    ixs.push(t);
    sc.w.send_users(&ixs, &[u]).map(|_| ()).map_err(|f| { if std::env::var("V").is_ok() { println!("   take: slot {} {f} {:?}", sc.w.slot(), f.logs.iter().rev().take(6).collect::<Vec<_>>()); } f.code })
}
fn arm(sc: &mut Scenario, e: &EarnStack, a: &Amm) -> Result<(), Option<u32>> {
    let ix = Instruction { program_id: e.pv, accounts: vec![wr(e.vault), ro(e.vault_pfl), ro(e.vault_auth), ro(e.matcher), wr(a.amm)], data: vec![7] };
    sc.w.send_as(&[ix], &[]).map(|_| ()).map_err(|f| f.code)
}
fn tick(sc: &mut Scenario, e: &EarnStack, a: &Amm, p: u64) { sc.w.warp(1); sc.w.try_set_price(e.market, p).unwrap(); feed_now(sc, a, p); }
fn done(sc: &mut Scenario, e: &EarnStack, a: &Amm, t: &TicketH, max: Option<u64>) -> Result<u64, Option<u32>> {
    let mut ix = e.complete_ix(&sc.w, t, true, max); let mut ixs = vec![];
    if im(sc, e) > 0 { ix.accounts.extend([ro(sc.w.mkt(e.market)), ro(a.amm), ro(a.feed)]); ixs.push(legs(sc, e)); }
    ixs.push(ix); let b = sc.w.wallet_usdc(t.holder.u);
    sc.w.send_users(&ixs, &[t.holder.u]).map(|_| sc.w.wallet_usdc(t.holder.u) - b).map_err(|f| f.code)
}

fn code<T>(r: &Result<T, Fail>) -> Option<u32> { r.as_ref().err().and_then(|f| f.code) }

#[test]
fn addon_earn_e9a_worthless_ticket_closes() {
    run("addon-earn-e9a-worthless-ticket-closes", file!(), Expect::Pass, NEEDS, |sc| {
        let b = standard_bed(&mut sc.w);
        b.e.loss(&mut sc.w, b.cp, 30_000_000);
        sc.w.warp(1);
        let t = b.e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, 1).unwrap();
        sc.w.warp(1);
        b.e.to_launch_window(&mut sc.w, 1);
        let r = b.e.launch(&mut sc.w); sc.expect_ok("launch", r);
        b.e.to_unlock(&mut sc.w);
        let _ = b.e.materialize(&mut sc.w, &t);
        sc.expect("the ticket holds one vault share", b.e.ticket_state(&sc.w, &t.addr()).map(|k| k.pv_shares) == Some(1), "");
        let r = b.e.complete(&mut sc.w, &t, false, None);
        sc.expect("a stranger cannot close it: its value may come back", r.is_err(), format!("{:?}", r.as_ref().map(|_| ()).map_err(|f| f.code)));
        let w = sc.w.wallet_usdc(b.sam.u);
        let r = b.e.complete(&mut sc.w, &t, true, None);
        sc.expect_ok("its owner can", r);
        sc.expect("it pays 0 and is gone", sc.w.wallet_usdc(b.sam.u) == w && b.e.ticket_state(&sc.w, &t.addr()).is_none(), "");
        let r = b.e.close_batch(&mut sc.w);
        sc.expect_ok("and the batch closes at once", r);
        sc.expect("Core invariants clean", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

/// slots from the unlock to the next launch, with a second leaver waiting
fn next_launch(sc: &mut Scenario, tiny: bool, window: u64) -> u64 {
    let p = InitParams { senior_target_bps: 3000, junior_min_bps: 1000, withdraw_delay: 600, exit_window: window, launch_every: 50, launch_window: 25 };
    let mut e = EarnStack::deploy(&mut sc.w, p, 0, MarketParams::default());
    let (jane, sam, mal) = (e.holder(&mut sc.w, "jane", 1_000), e.holder(&mut sc.w, "sam", 1_000), e.holder(&mut sc.w, "mal", 1_000));
    e.deposit(&mut sc.w, &jane, CLASS_JUNIOR, 200_000_000, 0).unwrap(); e.deposit(&mut sc.w, &sam, CLASS_SENIOR, 100_000_000, 0).unwrap(); e.deposit(&mut sc.w, &mal, CLASS_SENIOR, 10, 0).unwrap();
    sc.w.warp(1);
    let half = sc.w.tok_balance(&sam.s_tok) / 2;
    let t = e.request_exit(&mut sc.w, &sam, CLASS_SENIOR, half).unwrap();
    let m = tiny.then(|| e.request_exit(&mut sc.w, &mal, CLASS_SENIOR, 5).unwrap());
    sc.w.warp(1); e.to_launch_window(&mut sc.w, 1); e.launch(&mut sc.w).unwrap_or_else(|f| panic!("{f}")); sc.w.warp(5);
    let j = sc.w.tok_balance(&jane.j_tok) / 2;
    e.request_exit(&mut sc.w, &jane, CLASS_JUNIOR, j).unwrap();
    e.to_unlock(&mut sc.w); let un = sc.w.slot();
    e.complete(&mut sc.w, &t, true, None).unwrap_or_else(|f| panic!("{f}"));
    if let Some(m) = &m { e.materialize(&mut sc.w, m).unwrap(); }
    loop {
        let ixs: Vec<Instruction> = std::iter::once(e.close_batch_ix()).chain(e.launch_ixs(&sc.w, true)).collect();
        if sc.w.send_as(&ixs, &[]).is_ok() { return sc.w.slot() - un; }
        let s = sc.w.slot() + 1; assert!(s < un + 5_000, "never launched"); sc.w.set_slot(s);
    }
}
#[test]
fn addon_earn_e9b_tiny_ticket_waits_one_window() {
    run("addon-earn-e9b-tiny-ticket", file!(), Expect::Pass, NEEDS, |sc| {
        for w in [100, 600] {
            let (a, b) = (next_launch(&mut Scenario::fresh("w"), false, w), next_launch(&mut Scenario::fresh("w"), true, w));
            println!("E9b exit window {w}: the next launch comes {a} slots after the unlock, {b} with a tiny ticket left open");
            sc.expect("never longer than the exit window and one launch period", a <= 50 && b <= w + 1 + 50, format!("{a} {b}"));
        }
    });
}

fn full_book(sc: &mut Scenario, queue: bool) {
    let b = if queue { legacy_bed(&mut sc.w) } else { standard_bed(&mut sc.w) }; let e = &b.e;
    let p = sc.w.mkt_u64(e.market, MKT_MARK_PRICE); let a = setup(sc, e, p);
    let (mal, rita, mal2) = (sc.w.user("mal", 5_000), sc.w.user("rita", 5_000), sc.w.user("mal2", 5_000));
    for u in [mal, rita, mal2] { sc.w.deposit(u, 1_000).unwrap(); }
    sc.w.warp(1);
    let j = sc.w.tok_balance(&b.jane.j_tok); let j0 = sc.w.wallet_usdc(b.jane.u);
    let t = e.request_exit(&mut sc.w, &b.jane, CLASS_JUNIOR, j / 10 * 9).unwrap();
    sc.w.warp(1); e.to_launch_window(&mut sc.w, 1); e.launch(&mut sc.w).unwrap_or_else(|f| panic!("launch {f}")); tick(sc, e, &a, p);
    let r = take(sc, e, &a, mal, 0, true, 5_800_000, p); sc.expect("mal fills the market maker", r.is_ok(), format!("{r:?}"));
    let r = arm(sc, e, &a); sc.expect("stopping new trades works only with a queue", r.is_ok() == queue, format!("{r:?}"));
    e.to_unlock(&mut sc.w); tick(sc, e, &a, p);
    let r = done(sc, e, &a, &t, None); sc.expect("the whole exit is refused: the vault's 20 % margin line (510)", r == Err(Some(510)), format!("{r:?}"));
    let r = take(sc, e, &a, rita, 4, false, 5_800_000, p); sc.expect("rita takes the position down", r.is_ok(), format!("{r:?}"));
    let r = take(sc, e, &a, mal2, 0, true, 5_800_000, p); sc.expect("mal can fill it again only without a queue", r.is_ok() != queue, format!("{r:?}"));
    if !queue {
        let r = done(sc, e, &a, &t, None); sc.expect("still refused", r == Err(Some(510)), format!("{r:?}"));
        let r = done(sc, e, &a, &t, Some(140_000_000)); sc.expect("a part of it is paid", r.is_ok(), format!("{r:?}"));
        let r = take(sc, e, &a, rita, 4, false, 5_800_000, p); sc.expect("the position goes away", r.is_ok() && im(sc, e) == 0, format!("{r:?}"));
    }
    let r = done(sc, e, &a, &t, None); sc.expect("jane gets the rest", r.is_ok(), format!("{r:?}"));
    let paid = sc.w.wallet_usdc(b.jane.u) - j0;
    sc.expect("nothing is lost", paid >= 179_990_000, format!("{paid}"));
    println!("E9c queue {queue}: jane paid {paid}");
    sc.expect("Core invariants clean", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
}
#[test] fn addon_earn_e9c_full_market_maker() { run("addon-earn-e9c-full-market-maker", file!(), Expect::Pass, NEEDS, |sc| full_book(sc, false)); }
#[test] fn addon_earn_e9c_control_queue() { run("addon-earn-e9c-control-queue", file!(), Expect::Pass, NEEDS, |sc| full_book(sc, true)); }
