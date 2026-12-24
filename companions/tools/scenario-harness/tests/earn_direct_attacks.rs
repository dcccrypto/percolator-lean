//! Every attack of council rounds track-programs r5, r6 and r7 on Earn, as one story that runs on the refused build it was found on
//! (v9, v10, v11: the named expectations FAIL there, `Expect::FailOn`) and on EarnDirect (every expectation holds).
//! The table is in docs/earn-direct.md.
mod earn_direct_common;
use earn_direct_common::*;
use scenario_harness::addons::earn::*;
use scenario_harness::addons::earn_direct::{M as M_, *};
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const V9: &[&str] = &[CORE, VAULT, AMM, "earn_tranche_v9"];
const V10: &[&str] = &[CORE, VAULT, AMM, "earn_tranche_v10"];
const V11: &[&str] = &[CORE, VAULT, AMM, "earn_tranche_v11"];
const B1: &[&str] = &[CORE, VAULT, AMM, "earn_direct_b1"]; // the first build of EarnDirect
const B2: &[&str] = &[CORE, VAULT, AMM, "earn_direct_b2"]; // the build that council earn-direct-1224-r1 refused
const B3: &[&str] = &[CORE, VAULT, AMM, "earn_direct_b3"]; // the build that council earn-direct-1224-r3 refused
const M: u64 = 1_000_000;
const S: u8 = CLASS_SENIOR;
const J: u8 = CLASS_JUNIOR;

/// The program under test: a refused build (its number) or EarnDirect.
#[allow(clippy::large_enum_variant)]
enum Earn { Old(EarnStack, u8), New(DirectStack) }
enum Tk { Old(TicketH), New(DTicket) }

impl Earn {
    fn make(w: &mut World, v: u8, target: u64, cover: u64, markets: &[MarketId]) -> Earn {
        if v == 0 {
            return Earn::New(DirectStack::deploy(w, DirectParams { senior_target_bps: target, junior_min_bps: cover, ..Default::default() }, 0, markets));
        }
        let p = InitParams { senior_target_bps: target, junior_min_bps: cover, ..Default::default() };
        let elf = format!("earn_tranche_v{v}");
        Earn::Old(EarnStack::deploy_multi(w, &elf, p, 0, 0, markets), v)
    }
    fn vref(&self) -> VaultRef {
        match self {
            Earn::Old(e, _) => VaultRef { pv: e.pv, vault: e.vault, vault_pfl: e.vault_pfl, vault_auth: e.vault_auth },
            Earn::New(e) => e.vref(),
        }
    }
    fn receipt(&self) -> Address { match self { Earn::Old(e, _) => e.receipt, Earn::New(e) => e.receipt } }
    fn pda(&self) -> Address { match self { Earn::Old(e, _) => e.pda, Earn::New(e) => e.pda } }
    fn amm(&self, w: &mut World, markets: &[MarketId]) -> Amm {
        let m = match self { Earn::Old(e, _) => e.matcher, Earn::New(e) => e.matcher };
        Amm::new(w, self.vref().vault_pfl, m, markets)
    }
    fn holder(&self, w: &mut World, name: &str, usdc: u64) -> Holder { match self { Earn::Old(e, _) => e.holder(w, name, usdc), Earn::New(e) => e.holder(w, name, usdc) } }
    fn dep(&mut self, w: &mut World, h: &Holder, cls: u8, a: u64) -> Result<(), Fail> {
        match self {
            Earn::Old(e, _) => { e.to_launch_window(w, 1); e.deposit(w, h, cls, a, 0).map(|_| ()) }
            Earn::New(e) => e.deposit(w, h, cls, a).map(|_| ()),
        }
    }
    fn ask(&self, w: &mut World, h: &Holder, cls: u8, x: u64) -> Tk {
        match self {
            Earn::Old(e, _) => Tk::Old(e.request_exit(w, h, cls, x).unwrap_or_else(|f| panic!("request: {f} {:?}", f.logs))),
            Earn::New(e) => Tk::New(e.request(w, h, cls, x).unwrap_or_else(|f| panic!("request: {f} {:?}", f.logs))),
        }
    }
    fn back(&self, w: &mut World, t: &Tk) -> Result<(), Fail> {
        match (self, t) { (Earn::Old(e, _), Tk::Old(t)) => e.cancel_exit(w, t).map(|_| ()), (Earn::New(e), Tk::New(t)) => e.cancel(w, t).map(|_| ()), _ => unreachable!() }
    }
    /// What `x` shares of a class are worth on the vault's paid capital: what the vault pays a direct holder of the same vault shares.
    fn worth(&self, w: &World, cls: u8, x: u64) -> u64 {
        match self {
            Earn::New(e) => e.m(w).value(cls, x) as u64,
            Earn::Old(e, _) => {
                let s = e.snap(w);
                let (v, n) = if cls == S { (s.senior_value(), s.cfg.senior_shares) } else { (s.junior_value(), s.cfg.junior_shares) };
                (v as u128 * x as u128 / n as u128) as u64
            }
        }
    }
    fn junior_value(&self, w: &World) -> u64 { match self { Earn::Old(e, _) => e.snap(w).junior_value(), Earn::New(e) => e.m(w).jv() as u64 } }
    fn delay(&self, w: &World) -> u64 { w.read_u64(&self.vref().vault, PV_WITHDRAW_DELAY) }
    /// The owner's way out, start to finish: wait what has to be waited for, prices fresh, the owner signs. What the wallet gained.
    fn cash(&self, w: &mut World, t: &Tk, min: u64, amm: &Amm) -> Result<u64, Fail> {
        match (self, t) {
            (Earn::New(e), Tk::New(t)) => {
                e.to_ripe(w, t);
                amm.fresh(w);
                let tail = amm.tail(w);
                e.exit(w, t, 0, min, &tail)
            }
            (Earn::Old(e, v), Tk::Old(t)) => {
                let before = w.wallet_usdc(t.holder.u);
                if *v >= 10 && self.delay(w) == 0 {
                    e.to_ripe(w, t);
                } else {
                    w.warp(1);
                    self.launch(w, amm)?;
                    e.to_unlock(w);
                }
                amm.fresh(w);
                let mut ix = e.complete_ix(w, t, true, None);
                ix.accounts.extend(amm.tail(w).into_iter().map(ro));
                if min > 0 {
                    ix.data = [vec![4u8], 0u64.to_le_bytes().to_vec(), min.to_le_bytes().to_vec()].concat();
                }
                w.send_users(&[ix], &[t.holder.u])?;
                Ok(w.wallet_usdc(t.holder.u) - before)
            }
            _ => unreachable!(),
        }
    }
    /// Old builds only: `[Sync(spot), LaunchBatch]`.
    fn launch(&self, w: &mut World, amm: &Amm) -> Result<(), Fail> {
        let Earn::Old(e, _) = self else { unreachable!() };
        e.to_launch_window(w, 2);
        amm.fresh(w);
        let (sy, open) = (self.old_sync(w, amm), amm.open(w));
        let mut rt = pv_request_tail(e.vault, e.receipt, e.pda, e.vault_pfl, w.core);
        rt.extend(open.into_iter().map(ro));
        w.send_as(&[sy, ix_launch_batch(e.tp, e.cfg, e.s_mint, e.j_mint, e.pv, rt)], &[]).map(|_| ())
    }
    fn old_sync(&self, w: &World, amm: &Amm) -> Instruction {
        let Earn::Old(e, _) = self else { unreachable!() };
        ix_sync(e.tp, e.cfg, e.s_mint, e.j_mint, e.vault, e.receipt, e.vault_pfl, w.core, true, &amm.tail(w))
    }
}
fn all(w: &World, h: &Holder, cls: u8) -> u64 { w.tok_balance(&h.tok_of(cls)) }
/// Paid in full: at most the price of a vault share and an atom under the value (here far below 1 / 10_000).
fn full(got: &Result<u64, Fail>, worth: u64) -> bool { matches!(got, Ok(g) if *g + worth / 10_000 >= worth && *g <= worth) }
fn market(sc: &mut Scenario) -> MarketId { sc.w.market(MarketParams::default()) }
/// `u` is long against the vault, the price falls to `pct` percent and only the vault's side is refreshed: the vault has profit nobody has paid.
fn loser(sc: &mut Scenario, amm: &Amm, m: MarketId, u: UserId, q: u64, pct: u64) {
    amm.fresh(&mut sc.w);
    amm.take(&mut sc.w, m, u, 0, true, q).unwrap_or_else(|f| panic!("take: {f} {:?}", f.logs));
    let p = sc.w.mkt_u64(m, MKT_MARK_PRICE);
    sc.w.set_price(m, p * pct / 100);
    amm.fresh(&mut sc.w);
}
/// `u` is liquidated; what its margin did not cover the vault is never paid.
fn liquidate(sc: &mut Scenario, amm: &Amm, m: MarketId, u: UserId, keeper: UserId, q: u64) {
    let ix = ix_liquidate(sc.w.core, sc.w.dex, sc.w.mkt(m), sc.w.users[u.0].pfl, sc.w.users[keeper.0].tok, sc.w.mint, sc.w.vault, 0, q, None);
    sc.w.send_as(&[ix], &[]).unwrap_or_else(|f| panic!("liquidate: {f}"));
    amm.refresh_vault(&mut sc.w);
}

// ---- r5-1 ----------------------------------------------------------------------------------------------------------------------------
/// A trader goes bankrupt against the vault, so some of its profit is never paid. v9 waited for that profit before every exit (1114) and gave
/// the junior no way back (1108), while a direct holder of the same vault was paid at once.
fn unpaid_forever(sc: &mut Scenario, v: u8) {
    let m = market(sc);
    let mut e = Earn::make(&mut sc.w, v, 3000, 1000, &[m]);
    let (jane, sam) = (e.holder(&mut sc.w, "jane", 1_000), e.holder(&mut sc.w, "sam", 1_000));
    e.dep(&mut sc.w, &jane, J, 200 * M).unwrap();
    e.dep(&mut sc.w, &sam, S, 100 * M).unwrap();
    let lp = DirectLp::new(&mut sc.w, e.vref(), "direct", 1_000);
    lp.deposit(&mut sc.w, 50 * M, &[]).unwrap();
    let amm = e.amm(&mut sc.w, &[m]);
    let (x, y) = (all(&sc.w, &sam, S), all(&sc.w, &jane, J) / 4);
    let (ts, tj) = (e.ask(&mut sc.w, &sam, S, x), e.ask(&mut sc.w, &jane, J, y));
    let (mal, keeper) = (sc.w.user("mal", 1_000), sc.w.user("keeper", 1_000));
    sc.w.deposit(mal, 6).unwrap();
    sc.w.deposit(keeper, 500).unwrap();
    loser(sc, &amm, m, mal, POS_SCALE, 90);
    liquidate(sc, &amm, m, mal, keeper, POS_SCALE);
    sc.w.warp(10_000);
    amm.fresh(&mut sc.w);
    let left = unpaid(&sc.w, &e.vref().vault_pfl);
    sc.expect("setup: the vault has profit that stays unpaid", left > 0, format!("{left}"));
    let tail = amm.tail(&sc.w);
    let r = lp.withdraw(&mut sc.w, 25 * M, &tail);
    sc.expect("a direct holder is paid", r.is_ok(), why(&r));
    let worth = e.worth(&sc.w, S, x);
    let r = e.cash(&mut sc.w, &ts, 0, &amm);
    sc.expect("the senior is paid in full", full(&r, worth), format!("{r:?} of {worth}"));
    let r = e.back(&mut sc.w, &tj);
    sc.expect("the junior can take the ticket back", r.is_ok(), why(&r));
}
#[test]
fn r5_1_unpaid_profit_v9_freezes() {
    run("ed-r5-1-v9", file!(), Expect::FailOn(&["the senior is paid in full", "the junior can take the ticket back"]), V9, |sc| unpaid_forever(sc, 9));
}
#[test]
fn r5_1_unpaid_profit_new() { run("ed-r5-1-new", file!(), Expect::Pass, NEW, |sc| unpaid_forever(sc, 0)); }

// ---- r5-2 ----------------------------------------------------------------------------------------------------------------------------
/// Fifty tickets of one junior share each beside a large one, and a dip that only lets a part of the juniors go. v9 rounded each ticket
/// twice: the dust tickets were paid from the large one and got their shares back as well.
fn dust_tickets(sc: &mut Scenario, v: u8) {
    let m = market(sc);
    let mut e = Earn::make(&mut sc.w, v, 1000, 100, &[m]);
    let (jane, sam, mal) = (e.holder(&mut sc.w, "jane", 5_000), e.holder(&mut sc.w, "sam", 5_000), e.holder(&mut sc.w, "mal", 5_000));
    let cp = sc.w.user("cp", 50_000);
    sc.w.deposit(cp, 10_000).unwrap();
    e.dep(&mut sc.w, &jane, J, 19 * M).unwrap();
    e.dep(&mut sc.w, &mal, J, M).unwrap();
    e.dep(&mut sc.w, &sam, S, 1_000 * M).unwrap();
    let amm = e.amm(&mut sc.w, &[m]);
    let (cpp, vp) = (sc.w.users[cp.0].pfl, e.vref().vault_pfl);
    let mv = |w: &mut World, a: &Address, b: &Address, d: u64| {
        for (k, add) in [(a, false), (b, true)] {
            let mut acc: Account = w.svm.get_account(k).unwrap().into();
            let c = u64::from_le_bytes(acc.data[PFL_CAPITAL..PFL_CAPITAL + 8].try_into().unwrap());
            acc.data[PFL_CAPITAL..PFL_CAPITAL + 8].copy_from_slice(&(if add { c + d } else { c - d }).to_le_bytes());
            w.svm.set_account(*k, acc).unwrap();
        }
    };
    mv(&mut sc.w, &cpp, &vp, 1_000 * M);
    let ix = match &e { Earn::New(d) => d.sync_ix(&sc.w, &[]), Earn::Old(..) => e.old_sync(&sc.w, &amm) };
    sc.w.send_as(&[ix], &[]).unwrap();
    sc.w.warp(1);
    let (shares0, cash0) = (all(&sc.w, &mal, J), sc.w.wallet_usdc(mal.u));
    let mut big = vec![e.ask(&mut sc.w, &jane, J, 500_000)];
    let dust: Vec<Tk> = (0..50).map(|_| e.ask(&mut sc.w, &mal, J, 1)).collect();
    big.push(e.ask(&mut sc.w, &jane, J, 18_000_000));
    mv(&mut sc.w, &vp, &cpp, 800 * M);
    sc.w.warp(1);
    let price = |e: &Earn, w: &World| e.worth(w, J, 1_000_000) as f64 / 1e6;
    let mut top = price(&e, &sc.w);
    match &e {
        Earn::New(_) => {
            for t in &dust {
                e.cash(&mut sc.w, t, 0, &amm).unwrap_or_else(|f| panic!("dust: {f} {:?}", f.logs));
                top = top.max(price(&e, &sc.w));
            }
        }
        Earn::Old(o, _) => {
            e.launch(&mut sc.w, &amm).unwrap();
            let olds: Vec<&TicketH> = dust.iter().chain(&big).map(|t| match t { Tk::Old(t) => t, _ => unreachable!() }).collect();
            for t in &olds { o.materialize(&mut sc.w, t).unwrap(); }
            o.to_unlock(&mut sc.w);
            for t in &olds { o.complete(&mut sc.w, t, true, None).unwrap(); }
        }
    }
    let (spent, got) = (shares0 - all(&sc.w, &mal, J), sc.w.wallet_usdc(mal.u) - cash0);
    sc.expect("dust tickets are paid no more than their shares are worth", got as f64 <= spent as f64 * top * 1.0001, format!("got {got} for {spent} shares at {top}"));
}
#[test]
fn r5_2_dust_tickets_v9_steal() { run("ed-r5-2-v9", file!(), Expect::FailOn(&["dust tickets are paid no more than their shares are worth"]), V9, |sc| dust_tickets(sc, 9)); }
#[test]
fn r5_2_dust_tickets_new() { run("ed-r5-2-new", file!(), Expect::Pass, NEW, |sc| dust_tickets(sc, 0)); }

// ---- r5-3 ----------------------------------------------------------------------------------------------------------------------------
/// A stranger ends the tranche's request at the vault (Op 9), sends the money past the program and closes the senior's ticket for half.
/// EarnDirect has no request at the vault: Op 9 finds nothing, and only the owner can use the ticket.
fn stranger_settles(sc: &mut Scenario, v: u8) {
    let m = market(sc);
    let mut e = Earn::make(&mut sc.w, v, 3000, 1000, &[m]);
    let (jane, sam, mal) = (e.holder(&mut sc.w, "jane", 1_000), e.holder(&mut sc.w, "sam", 1_000), e.holder(&mut sc.w, "mal", 2_000));
    e.dep(&mut sc.w, &jane, J, 200 * M).unwrap();
    e.dep(&mut sc.w, &sam, S, 100 * M).unwrap();
    e.dep(&mut sc.w, &mal, J, 200 * M).unwrap();
    let amm = e.amm(&mut sc.w, &[m]);
    if let Earn::Old(o, _) = &e { o.set_delay(&mut sc.w, 6) }
    sc.w.warp(1);
    let x = all(&sc.w, &sam, S);
    let ts = e.ask(&mut sc.w, &sam, S, x);
    let worth = e.worth(&sc.w, S, x);
    if v != 0 {
        sc.w.warp(1);
        e.launch(&mut sc.w, &amm).unwrap();
        let Earn::Old(o, _) = &e else { unreachable!() };
        o.to_unlock(&mut sc.w);
    } else {
        sc.w.warp(20);
    }
    let vr = e.vref();
    let stray = Keypair::new().pubkey();
    let mint = sc.w.mint;
    sc.w.svm.set_account(stray, Account { lamports: 10_000_000, data: spl_token_data(&mint, &e.pda(), 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let op9 = Instruction { program_id: vr.pv, accounts: pv_withdraw_tail(vr.vault, e.receipt(), e.pda(), stray, sc.w.dex, vr.vault_pfl, vr.vault_auth, mint, sc.w.vault, sc.w.core), data: vec![9] };
    let before = sc.w.wallet_usdc(sam.u);
    let got = match (&e, &ts) {
        (Earn::New(_), _) => {
            let r = sc.w.send_as(&[op9], &[]);
            sc.expect("there is nothing at the vault for a stranger to end", r.is_err(), why(&r));
            sc.w.warp(216_001);
            e.cash(&mut sc.w, &ts, 0, &amm)
        }
        (Earn::Old(o, _), Tk::Old(t)) => {
            let owed = o.snap(&sc.w).rec_exit_cap;
            sc.w.send_as(&[op9, o.sync_ix(&sc.w, false)], &[]).unwrap();
            sc.w.warp(216_001);
            let mut d = vec![3u8];
            d.extend_from_slice(&(owed / 2).to_le_bytes());
            let give = Instruction { program_id: TOKEN_PROGRAM_ID, accounts: vec![wr(sc.w.users[mal.u.0].tok), wr(o.cash_tok), AccountMeta { pubkey: sc.w.key(mal.u), is_signer: true, is_writable: false }], data: d };
            sc.w.send_users(&[give], &[mal.u]).unwrap();
            let close = Instruction { program_id: o.tp, data: vec![9], accounts: vec![wr(o.cfg), wr(t.addr()), wr(sc.w.key(sam.u)), wr(sc.w.users[sam.u.0].tok), wr(o.cash_tok), ro(o.pda), ro(TOKEN_PROGRAM_ID), ro(mint)] };
            sc.w.send_as(&[close], &[]).unwrap();
            Ok(sc.w.wallet_usdc(sam.u) - before)
        }
        _ => unreachable!(),
    };
    sc.expect("the leaver is paid in full", full(&got, worth), format!("{got:?} of {worth}"));
}
#[test]
fn r5_3_stranger_settles_v9_halves() { run("ed-r5-3-v9", file!(), Expect::FailOn(&["the leaver is paid in full"]), V9, |sc| stranger_settles(sc, 9)); }
#[test]
fn r5_3_stranger_settles_new() { run("ed-r5-3-new", file!(), Expect::Pass, NEW, |sc| stranger_settles(sc, 0)); }

// ---- r6-1, r6-2 ----------------------------------------------------------------------------------------------------------------------
/// The senior leaves while the vault has unpaid profit: of a trader who can pay (`margin` 1000), or who cannot (120, liquidated). v10
/// priced the ticket on the paid capital and then burned vault shares as if the unpaid profit were there too: the juniors kept the difference.
fn leave_beside_unpaid(sc: &mut Scenario, v: u8, margin: u64, pct: u64) {
    let m = market(sc);
    let mut e = Earn::make(&mut sc.w, v, 3000, 1000, &[m]);
    let (mal, sam) = (e.holder(&mut sc.w, "mal", 5_000), e.holder(&mut sc.w, "sam", 5_000));
    e.dep(&mut sc.w, &mal, J, 1_000 * M).unwrap();
    e.dep(&mut sc.w, &sam, S, 1_000 * M).unwrap();
    let lp = DirectLp::new(&mut sc.w, e.vref(), "direct", 5_000);
    lp.deposit(&mut sc.w, 200 * M, &[]).unwrap();
    let amm = e.amm(&mut sc.w, &[m]);
    let x = all(&sc.w, &sam, S);
    let ts = e.ask(&mut sc.w, &sam, S, x);
    let (tr, keeper) = (sc.w.user("trader", 5_000), sc.w.user("keeper", 5_000));
    sc.w.deposit(tr, margin).unwrap();
    sc.w.deposit(keeper, 500).unwrap();
    loser(sc, &amm, m, tr, 20 * POS_SCALE, pct);
    if margin < 400 { liquidate(sc, &amm, m, tr, keeper, 20 * POS_SCALE) }
    let left = unpaid(&sc.w, &e.vref().vault_pfl);
    sc.expect("setup: a lot of unpaid profit", left > 300 * M, format!("{left}"));
    let (tail, cap) = (amm.tail(&sc.w), lp.shares(&sc.w));
    let r = lp.withdraw(&mut sc.w, cap / 2, &tail);
    sc.expect("a direct holder is paid all of the paid value", matches!(r, Ok(g) if g >= 99_999_000), format!("{r:?}"));
    let (worth, jv) = (e.worth(&sc.w, S, x), e.junior_value(&sc.w));
    let mut r = e.cash(&mut sc.w, &ts, worth / 100 * 99, &amm);
    sc.expect("the owner's minimum of 99% is met", r.is_ok(), format!("{r:?}"));
    if r.is_err() { r = e.cash(&mut sc.w, &ts, 0, &amm) }
    sc.expect("the senior is paid in full", full(&r, worth), format!("{r:?} of {worth}"));
    let jv1 = e.junior_value(&sc.w);
    sc.expect("the juniors take nothing from it", jv1 <= jv + jv / 10_000, format!("{jv} -> {jv1}"));
}
const HAIRCUT: Expect = Expect::FailOn(&["the owner's minimum of 99% is met", "the senior is paid in full", "the juniors take nothing from it"]);
#[test]
fn r6_1_solvent_trader_v10_haircut() { run("ed-r6-1-v10", file!(), HAIRCUT, V10, |sc| leave_beside_unpaid(sc, 10, 1_000, 80)); }
#[test]
fn r6_1_solvent_trader_new() { run("ed-r6-1-new", file!(), Expect::Pass, NEW, |sc| leave_beside_unpaid(sc, 0, 1_000, 80)); }
#[test]
fn r6_2_bad_debt_v10_haircut() { run("ed-r6-2-v10", file!(), HAIRCUT, V10, |sc| leave_beside_unpaid(sc, 10, 120, 70)); }
#[test]
fn r6_2_bad_debt_new() { run("ed-r6-2-new", file!(), Expect::Pass, NEW, |sc| leave_beside_unpaid(sc, 0, 120, 70)); }

// ---- r6-3 ----------------------------------------------------------------------------------------------------------------------------
/// A senior asks to leave while the vault has unpaid profit, and the profit is paid afterwards. On v10 the vault shares of the ticket were
/// fixed at the low price and paid at the high one: about 100 USDC of the junior's gain. EarnDirect fixes nothing before the payment.
fn leave_low_paid_high(sc: &mut Scenario, v: u8) {
    let m = market(sc);
    let mut e = Earn::make(&mut sc.w, v, 3000, 1000, &[m]);
    let (sam, mal) = (e.holder(&mut sc.w, "sam", 5_000), e.holder(&mut sc.w, "mal", 5_000));
    let tr = sc.w.user("trader", 5_000);
    e.dep(&mut sc.w, &sam, J, 1_000 * M).unwrap();
    e.dep(&mut sc.w, &mal, S, 1_000 * M).unwrap();
    let amm = e.amm(&mut sc.w, &[m]);
    sc.w.deposit(tr, 1_500).unwrap();
    let x = all(&sc.w, &mal, S);
    let settle = |sc: &mut Scenario| { amm.fresh(&mut sc.w); amm.refresh_user(&mut sc.w, m, tr); amm.refresh_vault(&mut sc.w); };
    let mut fair = 0;
    let got = match &e {
        Earn::Old(o, _) => {
            o.set_delay(&mut sc.w, 6);
            // a slot with one dollar unpaid arms `stuckSlot`; a day later the launch no longer waits for unpaid profit
            loser(sc, &amm, m, tr, POS_SCALE, 99);
            let sy = e.old_sync(&sc.w, &amm);
            sc.w.send_as(&[sy], &[]).unwrap();
            let t0 = sc.w.slot();
            settle(sc);
            amm.take(&mut sc.w, m, tr, 1, true, POS_SCALE).unwrap();
            sc.w.set_slot(t0 + 216_001);
            let t = e.ask(&mut sc.w, &mal, S, x);
            loser(sc, &amm, m, tr, 20 * POS_SCALE, 80);
            fair += unpaid(&sc.w, &o.vault_pfl) / 4;
            e.launch(&mut sc.w, &amm).unwrap_or_else(|f| panic!("launch: {f}"));
            let c = o.cfg_state(&sc.w);
            sc.w.set_slot(c.batch_unlock + c.exit_window + 1);
            amm.fresh(&mut sc.w);
            o.close_batch(&mut sc.w).unwrap_or_else(|f| panic!("close: {f}"));
            settle(sc);
            let Tk::Old(tk) = &t else { unreachable!() };
            o.materialize(&mut sc.w, tk).unwrap();
            e.cash(&mut sc.w, &t, 0, &amm)
        }
        Earn::New(_) => {
            let t = e.ask(&mut sc.w, &mal, S, x);
            loser(sc, &amm, m, tr, 20 * POS_SCALE, 80);
            fair += unpaid(&sc.w, &e.vref().vault_pfl) / 4;
            settle(sc);
            e.cash(&mut sc.w, &t, 0, &amm)
        }
    };
    let most = 1_001 * M + fair;
    sc.expect("the senior takes nothing of the junior's gain", matches!(got, Ok(g) if g <= most && g >= 1_000 * M - 10), format!("{got:?}, fair at most {most}"));
}
#[test]
fn r6_3_stuck_slot_v10_overpays() { run("ed-r6-3-v10", file!(), Expect::FailOn(&["the senior takes nothing of the junior's gain"]), V10, |sc| leave_low_paid_high(sc, 10)); }
#[test]
fn r6_3_stuck_slot_new() { run("ed-r6-3-new", file!(), Expect::Pass, NEW, |sc| leave_low_paid_high(sc, 0)); }

// ---- r7-1a, r7-1b --------------------------------------------------------------------------------------------------------------------
/// r6-2 again on a tranche whose vault has a queue: v11 still divided by the unpaid profit there, and let a stranger finish the ticket.
/// `pulse`: the junior makes the unpaid profit themselves on a healthy market, a day after two one-slot pulses.
fn queue_haircut(sc: &mut Scenario, v: u8, pulse: bool) {
    let m = market(sc);
    let mut e = Earn::make(&mut sc.w, v, 3000, 1000, &[m]);
    let (jane, sam) = (e.holder(&mut sc.w, "jane", 5_000), e.holder(&mut sc.w, "sam", 5_000));
    e.dep(&mut sc.w, &jane, J, 1_000 * M).unwrap();
    e.dep(&mut sc.w, &sam, S, 1_000 * M).unwrap();
    if let Earn::Old(o, _) = &e { o.set_delay(&mut sc.w, 6) }
    let amm = e.amm(&mut sc.w, &[m]);
    let (tr, tiny, keeper) = (sc.w.user("trader", 5_000), sc.w.user("tiny", 1_000), sc.w.user("keeper", 1_000));
    sc.w.deposit(tr, 2_000).unwrap();
    sc.w.deposit(tiny, 6).unwrap();
    sc.w.deposit(keeper, 500).unwrap();
    let x = all(&sc.w, &sam, S);
    let sync = |sc: &mut Scenario, e: &Earn| {
        let ix = match e { Earn::New(d) => d.sync_ix(&sc.w, &amm.tail(&sc.w)), Earn::Old(..) => e.old_sync(&sc.w, &amm) };
        sc.w.send_as(&[ix], &[]).unwrap_or_else(|f| panic!("sync: {f} {:?}", f.logs));
    };
    let ts;
    if pulse {
        let t0 = sc.w.slot();
        for k in 0..2 {
            sc.w.set_slot(t0 + 1 + k * 100_000);
            loser(sc, &amm, m, tr, POS_SCALE, 99);
            sync(sc, &e);
            amm.refresh_user(&mut sc.w, m, tr);
            amm.refresh_vault(&mut sc.w);
            amm.take(&mut sc.w, m, tr, 1, true, POS_SCALE).unwrap();
        }
        ts = e.ask(&mut sc.w, &sam, S, x);
        sc.w.set_slot(t0 + 216_400);
        loser(sc, &amm, m, tr, 20 * POS_SCALE, 80);
    } else {
        amm.fresh(&mut sc.w);
        amm.take(&mut sc.w, m, tiny, 0, true, POS_SCALE).unwrap();
        loser(sc, &amm, m, tr, 20 * POS_SCALE, 80);
        liquidate(sc, &amm, m, tiny, keeper, POS_SCALE);
        for _ in 0..4 {
            sync(sc, &e);
            sc.w.warp(72_001);
            amm.fresh(&mut sc.w);
        }
        ts = e.ask(&mut sc.w, &sam, S, x);
    }
    let left = unpaid(&sc.w, &e.vref().vault_pfl);
    sc.expect("setup: a lot of unpaid profit", left > 300 * M, format!("{left}"));
    let (worth, before) = (e.worth(&sc.w, S, x), sc.w.wallet_usdc(sam.u));
    let (got, unsigned) = match (&e, &ts) {
        (Earn::Old(o, _), Tk::Old(t)) => {
            e.launch(&mut sc.w, &amm).unwrap_or_else(|f| panic!("launch: {f}"));
            if pulse {
                amm.refresh_user(&mut sc.w, m, tr);
                amm.refresh_vault(&mut sc.w);
            }
            o.to_unlock(&mut sc.w);
            amm.fresh(&mut sc.w);
            let mut ix = o.complete_ix(&sc.w, t, false, None);
            ix.accounts.extend(amm.tail(&sc.w).into_iter().map(ro));
            let r = sc.w.send_as(&[ix], &[]);
            (Ok(sc.w.wallet_usdc(sam.u) - before), r)
        }
        (Earn::New(d), Tk::New(t)) => {
            d.to_ripe(&mut sc.w, t);
            amm.fresh(&mut sc.w);
            let mut ix = d.exit_ix(&sc.w, t, 0, 0, &amm.tail(&sc.w));
            ix.accounts[2].is_signer = false;
            let r = sc.w.send_as(&[ix], &[]);
            (e.cash(&mut sc.w, &ts, worth / 1_000 * 999, &amm), r)
        }
        _ => unreachable!(),
    };
    sc.expect("nobody but the owner can finish the ticket", unsigned.is_err(), why(&unsigned));
    sc.expect("the senior is paid in full", full(&got, worth), format!("{got:?} of {worth}"));
}
const FORCED: Expect = Expect::FailOn(&["nobody but the owner can finish the ticket", "the senior is paid in full"]);
#[test]
fn r7_1a_bad_debt_v11_haircut() { run("ed-r7-1a-v11", file!(), FORCED, V11, |sc| queue_haircut(sc, 11, false)); }
#[test]
fn r7_1a_bad_debt_new() { run("ed-r7-1a-new", file!(), Expect::Pass, NEW, |sc| queue_haircut(sc, 0, false)); }
#[test]
fn r7_1b_pulses_v11_haircut() { run("ed-r7-1b-v11", file!(), FORCED, V11, |sc| queue_haircut(sc, 11, true)); }
#[test]
fn r7_1b_pulses_new() { run("ed-r7-1b-new", file!(), Expect::Pass, NEW, |sc| queue_haircut(sc, 0, true)); }

// ---- r7-2 ----------------------------------------------------------------------------------------------------------------------------
/// A stranger opens dust in every market the vault may trade. A withdrawal then needs `12 + 2k` accounts and v11 forwards 16, so with three
/// markets no ticket could be paid (1018). EarnDirect makes no tranche on such a vault (1118) and pays with both of two open.
fn every_market_open(sc: &mut Scenario, v: u8, k: usize) {
    let ms: Vec<MarketId> = (0..k).map(|_| market(sc)).collect();
    let mut e = Earn::make(&mut sc.w, v, 3000, 1000, &ms);
    let (jane, sam) = (e.holder(&mut sc.w, "jane", 2_000), e.holder(&mut sc.w, "sam", 2_000));
    e.dep(&mut sc.w, &jane, J, 200 * M).unwrap();
    e.dep(&mut sc.w, &sam, S, 100 * M).unwrap();
    let lp = DirectLp::new(&mut sc.w, e.vref(), "direct", 2_000);
    lp.deposit(&mut sc.w, 100 * M, &[]).unwrap();
    let amm = e.amm(&mut sc.w, &ms);
    let x = all(&sc.w, &sam, S);
    let ts = e.ask(&mut sc.w, &sam, S, x);
    let mal = sc.w.user("mal", 2_000);
    sc.w.deposit(mal, 100).unwrap();
    for m in &ms {
        amm.fresh(&mut sc.w);
        amm.take(&mut sc.w, *m, mal, 0, true, POS_SCALE / 100).unwrap_or_else(|f| panic!("dust: {f} {:?}", f.logs));
    }
    sc.expect_eq("setup: every market is open", amm.open(&sc.w).len(), k);
    amm.fresh(&mut sc.w);
    let tail = amm.tail(&sc.w);
    let r = lp.withdraw(&mut sc.w, 50 * M, &tail);
    sc.expect("a direct holder is paid", r.is_ok(), why(&r));
    let worth = e.worth(&sc.w, S, x);
    let r = e.cash(&mut sc.w, &ts, 0, &amm);
    sc.expect("the senior is paid in full", full(&r, worth), format!("{r:?} of {worth}"));
}
#[test]
fn r7_2_three_markets_v11_freezes() { run("ed-r7-2-v11", file!(), Expect::FailOn(&["the senior is paid in full"]), V11, |sc| every_market_open(sc, 11, 3)); }
#[test]
fn r7_2_two_markets_new() { run("ed-r7-2-new", file!(), Expect::Pass, NEW, |sc| every_market_open(sc, 0, 2)); }
#[test]
fn r7_2_no_tranche_on_three_markets() {
    run("ed-r7-2-new-refused", file!(), Expect::Pass, NEW, |sc| {
        let ms: Vec<MarketId> = (0..3).map(|_| market(sc)).collect();
        let progs = ed_programs(&mut sc.w);
        let r = DirectStack::try_make(&mut sc.w, progs, DirectParams::default(), 0, 0, &ms, |_, _| {});
        sc.expect_err("a vault with three markets", r, Some(derr::MANY_MARKETS));
        let r = DirectStack::try_make(&mut sc.w, progs, DirectParams::default(), 0, 6, &ms[..1], |_, _| {});
        sc.expect_err("a vault with a queue", r, Some(derr::QUEUED_VAULT));
    });
}

// ---- r7-3 ----------------------------------------------------------------------------------------------------------------------------
/// Alice asks first. Eve then deposits as a junior and as a senior up to the limit, asks as well and is paid first: on v11 Alice then waits
/// for as long as Eve's senior money stays (1007). On EarnDirect she waits `juniorNotice` slots at most.
fn junior_race(sc: &mut Scenario, v: u8) {
    let m = market(sc);
    let mut e = Earn::make(&mut sc.w, v, 3000, 2000, &[m]);
    let (alice, bob, eve) = (e.holder(&mut sc.w, "alice", 5_000), e.holder(&mut sc.w, "bob", 5_000), e.holder(&mut sc.w, "eve", 5_000));
    e.dep(&mut sc.w, &alice, J, 100 * M).unwrap();
    e.dep(&mut sc.w, &bob, S, 100 * M).unwrap();
    let amm = e.amm(&mut sc.w, &[m]);
    let s = sc.w.slot();
    sc.w.set_slot(s + 16 - s % 16);
    let ta = e.ask(&mut sc.w, &alice, J, 80 * M);
    let asked = sc.w.slot();
    e.dep(&mut sc.w, &eve, J, 400 * M).unwrap();
    e.dep(&mut sc.w, &eve, S, 1_990 * M).unwrap_or_else(|f| panic!("eve senior: {f}"));
    let te = e.ask(&mut sc.w, &eve, J, 80 * M);
    sc.expect_eq("setup: all in the slot of Alice's request", sc.w.slot(), asked);
    e.cash(&mut sc.w, &te, 0, &amm).unwrap_or_else(|f| panic!("eve exit: {f}"));
    let r = e.cash(&mut sc.w, &ta, 0, &amm);
    sc.expect_err("setup: Eve took the room that was there", r, Some(terr::COVER_VIOLATED));
    let worth = e.worth(&sc.w, J, 80 * M);
    sc.w.set_slot(asked + DirectParams::default().junior_notice - 1);
    let r = e.cash(&mut sc.w, &ta, 0, &amm);
    sc.expect("Alice is paid when her notice is over", full(&r, worth), format!("{r:?} of {worth}"));
}
#[test]
fn r7_3_junior_race_v11_blocks() { run("ed-r7-3-v11", file!(), Expect::FailOn(&["Alice is paid when her notice is over"]), V11, |sc| junior_race(sc, 11)); }
#[test]
fn r7_3_junior_race_new() { run("ed-r7-3-new", file!(), Expect::Pass, NEW, |sc| junior_race(sc, 0)); }

// ---- r6-4 and the lows ---------------------------------------------------------------------------------------------------------------
/// r6-4 (v10): the only junior asks to leave and never does; senior deposits stop (1007). That is kept on purpose: to ask counts as gone
/// for NEW senior money, because a junior may really leave after the notice. What the test pins is how far it reaches: nobody's exit, no
/// deposit that other juniors cover, and anybody who brings cover opens it again.
#[test]
fn r6_4_parked_junior_holds_back_only_its_own_cover() {
    run("ed-r6-4-new", file!(), Expect::Pass, NEW, |sc| {
        let m = market(sc);
        let mut e = Earn::make(&mut sc.w, 0, 3000, 1000, &[m]);
        let (mal, sam, jane) = (e.holder(&mut sc.w, "mal", 5_000), e.holder(&mut sc.w, "sam", 5_000), e.holder(&mut sc.w, "jane", 5_000));
        e.dep(&mut sc.w, &mal, J, 200 * M).unwrap();
        e.dep(&mut sc.w, &sam, S, 100 * M).unwrap();
        let amm = e.amm(&mut sc.w, &[m]);
        let x = all(&sc.w, &mal, J);
        let _parked = e.ask(&mut sc.w, &mal, J, x);
        let r = e.dep(&mut sc.w, &sam, S, 50 * M);
        sc.expect_err("no new senior money on cover that is leaving", r, Some(terr::COVER_VIOLATED));
        let y = all(&sc.w, &sam, S) / 2;
        let t = e.ask(&mut sc.w, &sam, S, y);
        let worth = e.worth(&sc.w, S, y);
        let r = e.cash(&mut sc.w, &t, 0, &amm);
        sc.expect("a senior exit does not care", full(&r, worth), format!("{r:?} of {worth}"));
        e.dep(&mut sc.w, &jane, J, 11 * M).unwrap();
        let r = e.dep(&mut sc.w, &sam, S, 50 * M);
        sc.expect("eleven dollars of anybody's cover open it again", r.is_ok(), why(&r));
        // a stranger with twenty times the money parks it: the room for seniors stays what Jane covers
        let eve = e.holder(&mut sc.w, "eve", 5_000);
        let Earn::New(d) = &e else { unreachable!() };
        let firm = |w: &World| { let s = d.m(w); (s.j - s.pj) * s.jv() / s.j };
        let f0 = firm(&sc.w);
        d.deposit(&mut sc.w, &eve, J, 220 * M).unwrap();
        let z = all(&sc.w, &eve, J);
        d.request(&mut sc.w, &eve, J, z).unwrap();
        let f1 = firm(&sc.w);
        sc.expect("a stranger's parked shares take away no cover", f1 + 1 >= f0, format!("{f0} -> {f1}"));
    });
}

/// The lows of r5 to r7: a ticket nobody ever uses, a ticket worth nothing, shares burned with the token program, a mark that stays up
/// after an impaired senior left, a partial exit, the owner's minimum.
#[test]
fn lows_tickets_do_not_touch_each_other() {
    run("ed-lows", file!(), Expect::Pass, NEW, |sc| {
        let m = market(sc);
        let d = DirectStack::deploy(&mut sc.w, DirectParams::default(), 0, &[m]);
        let (jane, sam, ann) = (d.holder(&mut sc.w, "jane", 5_000), d.holder(&mut sc.w, "sam", 5_000), d.holder(&mut sc.w, "ann", 5_000));
        let cp = sc.w.user("cp", 5_000);
        sc.w.deposit(cp, 2_000).unwrap();
        d.deposit(&mut sc.w, &jane, J, 250 * M).unwrap();
        d.deposit(&mut sc.w, &sam, S, 1_000 * M).unwrap();
        d.deposit(&mut sc.w, &ann, S, 1_000 * M).unwrap();
        let _abandoned = d.request(&mut sc.w, &sam, S, 1).unwrap();
        let dust = d.request(&mut sc.w, &jane, J, 1).unwrap();
        let (cpp, w) = (sc.w.users[cp.0].pfl, all(&sc.w, &sam, S) / 2);
        let t = d.request(&mut sc.w, &sam, S, w).unwrap();
        d.to_ripe(&mut sc.w, &t);
        // the juniors lose everything and the seniors a fifth
        d.move_value(&mut sc.w, &d.vault_pfl, &cpp, 650 * M);
        let r = d.exit(&mut sc.w, &dust, 0, 0, &[]);
        sc.expect_err("a ticket worth nothing pays nothing", r, Some(terr::EXIT_TOO_SMALL));
        let r = d.cancel(&mut sc.w, &dust);
        sc.expect("and is closed by taking the share back", r.is_ok(), why(&r));
        let r = d.exit(&mut sc.w, &t, 0, w, &[]);
        sc.expect_err("the owner's minimum counts", r, Some(terr::SLIPPAGE));
        let m0 = d.m(&sc.w);
        let (want, m1) = m0.exit(S, w / 4);
        let r = d.exit(&mut sc.w, &t, w / 4, want, &[]);
        sc.expect("a part of a ticket pays its part to the atom", matches!(r, Ok(g) if g == want), format!("{r:?} want {want}"));
        sc.expect_eq("the books are the model's", d.m(&sc.w), m1.clone());
        let (want, m2) = m1.exit(S, w - w / 4);
        let r = d.exit(&mut sc.w, &t, 0, 0, &[]);
        sc.expect("the rest too", matches!(r, Ok(g) if g == want), format!("{r:?} want {want}"));
        sc.expect_eq("the books are the model's again", d.m(&sc.w), m2);
        sc.expect("the ticket is closed", d.ticket(&sc.w, &t.addr()).is_none(), "");
        // the mark is a price: who leaves with a loss leaves it where it was
        let c = d.m(&sc.w);
        sc.expect("the exits did not move the mark", (c.mc, c.mt) == (m0.mc, m0.mt), format!("{m0:?} {c:?}"));
        // ann burns half of her shares with the token program: she gives up that value and nobody else's number moves
        let half = all(&sc.w, &ann, S) / 2;
        let before = d.m(&sc.w);
        let mut bd = vec![8u8];
        bd.extend_from_slice(&half.to_le_bytes());
        let burn = Instruction { program_id: TOKEN_PROGRAM_ID, accounts: vec![wr(ann.s_tok), wr(d.s_mint), AccountMeta { pubkey: sc.w.key(ann.u), is_signer: true, is_writable: false }], data: bd };
        sc.w.send_users(&[burn], &[ann.u]).unwrap();
        sc.expect_eq("a burn outside the program changes no price", d.m(&sc.w), before.clone());
        let t = d.request(&mut sc.w, &ann, S, half).unwrap();
        d.to_ripe(&mut sc.w, &t);
        let want = before.exit(S, half).0;
        let r = d.exit(&mut sc.w, &t, 0, want, &[]);
        sc.expect("and stops nobody", matches!(r, Ok(g) if g == want), format!("{r:?} want {want}"));
    });
}

// ---- found by the builder (after upstream #392): records without lamports --------------------------------------------------------------------

/// `key` becomes an account of `owner` with `size` bytes and no lamports: the runtime drops it when the transaction ends.
fn ghost(w: &mut World, key: Address, owner: Address, size: usize) -> Vec<Instruction> {
    w.svm.set_account(key, Account::default()).unwrap();
    let alloc = [8u32.to_le_bytes().to_vec(), (size as u64).to_le_bytes().to_vec()].concat();
    let assign = [1u32.to_le_bytes().to_vec(), owner.as_ref().to_vec()].concat();
    [alloc, assign].map(|d| Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &d, vec![AccountMeta::new(key, true)])).to_vec()
}
fn unfunded(f: &Fail, at: usize) -> bool { f.text.contains("AccountNotRentExempt") && f.ix_index == Some(at) }

/// Mal makes a tranche over a vault of a token of their own, in one transaction with a deposit of it and a ticket. The config has no lamports, so
/// it is gone afterwards; the ticket has, so it stays. Then the same config key makes an honest looking tranche of real money.
fn vanished_tranche(sc: &mut Scenario, elf: &str) {
    let m = market(sc);
    let progs = ed_programs_of(&mut sc.w, elf);
    let real = (sc.w.mint, sc.w.dex, sc.w.vault);
    // Mal's token and dex
    sc.w.auto_check = false; // the harness adds up one dex at a time
    let mint = Keypair::new().pubkey();
    let data = sc.w.svm.get_account(&real.0).unwrap().data.clone();
    sc.w.set_data(&mint, &TOKEN_PROGRAM_ID, data);
    let (core, admin) = (sc.w.core, sc.w.admin.insecure_clone());
    let dex = sc.w.alloc(&core, DEX_SIZE);
    let (dv, bump) = derive_dex_vault(&core, &dex);
    sc.w.send_raw(&[ix_init_dex(core, dex, admin.pubkey(), mint, dv, bump, 6)], &[&admin]).unwrap();
    (sc.w.mint, sc.w.dex, sc.w.vault) = (mint, dex, dv);
    let (d1, init, cfg) = DirectStack::prepare(&mut sc.w, progs, DirectParams { junior_min_bps: 0, ..Default::default() }, 0, 0, &[m]);
    let mal = d1.holder(&mut sc.w, "mal", 1_000);
    d1.to_window(&mut sc.w);
    let x = 900 * M;
    let t = DTicket { kp: Keypair::new(), cls: S, holder: mal };
    sc.w.alloc_at(t.addr(), &d1.tp, ED_TICKET_SIZE);
    let mut ixs = ghost(&mut sc.w, d1.cfg, d1.tp, ED_CFG_SIZE);
    ixs.push(init);
    ixs.extend(d1.deposit_ixs(&sc.w, &mal, S, x + 2 * ED_DEAD, 0, &[]));
    ixs.push(d1.request_ix(&sc.w, &mal, t.addr(), S, x));
    let (uk, tk, rk) = (sc.w.users[mal.u.0].kp.insecure_clone(), t.kp.insecure_clone(), d1.receipt_kp.insecure_clone());
    let r = sc.w.send_raw(&ixs, &[&cfg, &uk, &rk, &tk]);
    sc.expect("a config without lamports is refused", matches!(&r, Err(f) if unfunded(f, 2)), why(&r));
    // back to real money
    (sc.w.mint, sc.w.dex, sc.w.vault) = real;
    sc.w.extra_portfolios.clear();
    sc.w.auto_check = true;
    let owner = sc.w.key(mal.u);
    sc.w.users[mal.u.0].tok = sc.w.token_account(&owner, 0);
    sc.expect("the config is gone", sc.w.svm.get_account(&d1.cfg).is_none_or(|a| a.lamports == 0), String::new());
    let id = sc.w.markets[m.0].id;
    let v = make_pv_vault_multi(&mut sc.w, &progs.1, &progs.2, &[id], 0, 0);
    let (d, init, cfg) = DirectStack::prepare_as(&mut sc.w, progs, DirectParams::default(), v, &[m], cfg, (d1.s_mint, d1.j_mint));
    sc.w.send_as(&[init], &[&cfg]).unwrap_or_else(|f| panic!("InitTranche: {f} {:?}", f.logs));
    let (jane, sam) = (d.holder(&mut sc.w, "jane", 5_000), d.holder(&mut sc.w, "sam", 5_000));
    d.deposit(&mut sc.w, &jane, J, 200 * M).unwrap();
    d.deposit(&mut sc.w, &sam, S, 1_000 * M).unwrap();
    let s = sc.w.slot() + 100;
    sc.w.set_slot(s);
    sc.expect("no ticket from before the tranche", d.ticket(&sc.w, &t.addr()).is_none(), format!("{:?}", d.ticket(&sc.w, &t.addr())));
    // one share less than the ticket: closing it would count down a counter that is 0
    let r = d.exit(&mut sc.w, &t, x - 1, 0, &[]);
    sc.expect("Mal, who paid nothing, is paid nothing", r.is_err(), format!("{r:?}").chars().take(300).collect::<String>());
    let n = all(&sc.w, &sam, S);
    let ts = d.request(&mut sc.w, &sam, S, n).unwrap();
    d.to_ripe(&mut sc.w, &ts);
    let r = d.exit(&mut sc.w, &ts, 0, 0, &[]);
    sc.expect("Sam gets the money back", full(&r, 1_000 * M), format!("{r:?}"));
}
#[test]
fn s1_ticket_of_a_vanished_tranche_b1() { run("ed-s1-vanished-b1", file!(), Expect::FailOn(&["a config without lamports is refused", "no ticket from before the tranche", "Mal, who paid nothing, is paid nothing", "Sam gets the money back"]), B1, |sc| vanished_tranche(sc, "earn_direct_b1")); }
#[test]
fn s1_ticket_of_a_vanished_tranche_new() { run("ed-s1-vanished-new", file!(), Expect::Pass, NEW, |sc| vanished_tranche(sc, "earn_direct")); }

/// Every other record that a tranche is bound to, or that an instruction writes, without lamports.
fn unfunded_records(sc: &mut Scenario, elf: &str) {
    let m = market(sc);
    let progs = ed_programs_of(&mut sc.w, elf);
    let (pv, core, id) = (progs.1, sc.w.core, sc.w.markets[m.0].id);
    let p = DirectParams::default;
    // the receipt
    let (d, init, cfg) = DirectStack::prepare(&mut sc.w, progs, p(), 0, 0, &[m]);
    let mut ixs = ghost(&mut sc.w, d.receipt, pv, PV_RECEIPT_SIZE);
    ixs.push(init);
    let r = sc.w.send_raw(&ixs, &[&cfg, &d.receipt_kp]);
    sc.expect("receipt", matches!(&r, Err(f) if unfunded(f, 2)), why(&r));
    // the vault, then its portfolio: made in the same transaction. Its address could come back with a delay or a third market.
    for k in 0..2 {
        let (d, init, cfg) = DirectStack::prepare(&mut sc.w, progs, p(), 0, 0, &[m]);
        let (vk, pk) = (Keypair::new(), Keypair::new());
        sc.w.alloc_at(vk.pubkey(), &pv, PV_VAULT_SIZE);
        sc.w.alloc_at(pk.pubkey(), &core, PFL_SIZE);
        let g = if k == 0 { ghost(&mut sc.w, vk.pubkey(), pv, PV_VAULT_SIZE) } else { ghost(&mut sc.w, pk.pubkey(), core, PFL_SIZE) };
        let auth = derive_vault_authority(&pv, &vk.pubkey()).0;
        let fee = sc.w.token_account(&auth, 0);
        let iv = ix_pv_init_vault(pv, vk.pubkey(), sc.w.payer.pubkey(), sc.w.dex, pk.pubkey(), fee, core, progs.2, 0, 0, 1_000_000, &[id], 0);
        let mut it = init;
        (it.accounts[5].pubkey, it.accounts[10].pubkey) = (vk.pubkey(), pk.pubkey());
        let _ = d;
        let mut signers = vec![&cfg, &vk];
        if k == 1 { signers.push(&pk) }
        let r = sc.w.send_raw(&[g, vec![iv, it]].concat(), &signers);
        sc.expect(["vault: its own program refuses", "vault portfolio: Core refuses"][k], matches!(&r, Err(f) if unfunded(f, 2)), why(&r));
    }
    // the dex, with a vault on it
    let (_, init, cfg) = DirectStack::prepare(&mut sc.w, progs, p(), 0, 0, &[m]);
    let (dk, vk, admin) = (Keypair::new(), Keypair::new(), sc.w.admin.insecure_clone());
    sc.w.alloc_at(vk.pubkey(), &pv, PV_VAULT_SIZE);
    let pk = sc.w.alloc(&core, PFL_SIZE);
    let auth = derive_vault_authority(&pv, &vk.pubkey()).0;
    let fee = sc.w.token_account(&auth, 0);
    let (dv, bump) = derive_dex_vault(&core, &dk.pubkey());
    let mut ixs = ghost(&mut sc.w, dk.pubkey(), core, DEX_SIZE);
    ixs.push(ix_init_dex(core, dk.pubkey(), admin.pubkey(), sc.w.mint, dv, bump, 6));
    ixs.push(ix_pv_init_vault(pv, vk.pubkey(), sc.w.payer.pubkey(), dk.pubkey(), pk, fee, core, progs.2, 0, 0, 1_000_000, &[id], 0));
    let mut it = init;
    (it.accounts[2].pubkey, it.accounts[5].pubkey, it.accounts[10].pubkey) = (dk.pubkey(), vk.pubkey(), pk);
    ixs.push(it);
    let r = sc.w.send_raw(&ixs, &[&cfg, &dk, &vk, &admin]);
    sc.expect("dex: Core refuses", matches!(&r, Err(f) if unfunded(f, 2)), why(&r));
    // the market maker's context: bound to the vault once, it could come back with more markets than the 16 accounts of an exit can carry
    let ck = Keypair::new();
    let quote_init = |w: &World, ctx: Address| Instruction { program_id: progs.2, accounts: vec![AccountMeta::new(ctx, true), ro(pk), ro(core), ro(w.mint), ro(w.vault), ro(dv)], data: vec![0; 64] };
    let mut ixs = ghost(&mut sc.w, ck.pubkey(), progs.2, 1856);
    ixs.push(quote_init(&sc.w, ck.pubkey()));
    let r = sc.w.send_raw(&ixs, &[&ck]);
    sc.expect("matcher context: the matcher refuses", matches!(&r, Err(f) if unfunded(f, 2)), why(&r));
    sc.w.alloc_at(ck.pubkey(), &progs.2, 1856);
    let ix = quote_init(&sc.w, ck.pubkey());
    let r = sc.w.send_raw(&[ix], &[&ck]);
    sc.expect("and only for that: with lamports the same call gets past the check", matches!(&r, Err(f) if !f.text.contains("AccountNotRentExempt")), why(&r));
    // a ticket: the shares would be gone with it
    let d = DirectStack::try_make(&mut sc.w, progs, p(), 0, 0, &[m], |_, _| {}).unwrap();
    let jane = d.holder(&mut sc.w, "jane", 5_000);
    d.deposit(&mut sc.w, &jane, J, 200 * M).unwrap();
    let tk = Keypair::new();
    let mut ixs = ghost(&mut sc.w, tk.pubkey(), d.tp, ED_TICKET_SIZE);
    ixs.push(d.request_ix(&sc.w, &jane, tk.pubkey(), J, 100 * M));
    let uk = sc.w.users[jane.u.0].kp.insecure_clone();
    let r = sc.w.send_raw(&ixs, &[&uk, &tk]);
    sc.expect("ticket", matches!(&r, Err(f) if unfunded(f, 2)), why(&r));
}
#[test]
fn s1_no_record_without_lamports_b1() { run("ed-s1-records-b1", file!(), Expect::FailOn(&["receipt", "ticket"]), B1, |sc| unfunded_records(sc, "earn_direct_b1")); }
#[test]
fn s1_no_record_without_lamports_new() { run("ed-s1-records-new", file!(), Expect::Pass, NEW, |sc| unfunded_records(sc, "earn_direct")); }

/// The receipt's key is the maker's: before anybody is in, Mal makes a deposit of their own with it, lets the tranche take that as its mark, and
/// takes it out again. The seniors who come later would get nothing of a gain until the tranche is worth more than that.
fn foreign_receipt(sc: &mut Scenario, elf: &str) {
    let m = market(sc);
    let progs = ed_programs_of(&mut sc.w, elf);
    let d = DirectStack::try_make(&mut sc.w, progs, DirectParams::default(), 0, 0, &[m], |_, _| {}).unwrap();
    let mal = DirectLp::with_receipt(&mut sc.w, d.vref(), "mal", 50_000, d.receipt_kp.insecure_clone());
    mal.deposit(&mut sc.w, 40_000 * M, &[]).unwrap();
    let ix = d.sync_ix(&sc.w, &[]);
    let r = sc.w.send_as(&[ix], &[]);
    sc.expect_err("a receipt of somebody else is no part of the tranche", r, Some(terr::PV_MISMATCH));
    let n = mal.shares(&sc.w);
    mal.withdraw(&mut sc.w, n, &[]).unwrap();
    sc.w.alloc_at(d.receipt, &d.pv, PV_RECEIPT_SIZE);
    let (jane, sam) = (d.holder(&mut sc.w, "jane", 5_000), d.holder(&mut sc.w, "sam", 5_000));
    d.deposit(&mut sc.w, &jane, J, 1_000 * M).unwrap();
    d.deposit(&mut sc.w, &sam, S, 1_000 * M).unwrap();
    // the vault earns 10%
    let rich = sc.w.user("rich", 5_000);
    sc.w.deposit(rich, 5_000).unwrap();
    let (from, cap) = (sc.w.users[rich.0].pfl, sc.w.read_u64(&d.vault_pfl, PFL_CAPITAL));
    d.move_value(&mut sc.w, &from, &d.vault_pfl, cap / 10);
    let n = all(&sc.w, &sam, S);
    let ts = d.request(&mut sc.w, &sam, S, n).unwrap();
    d.to_ripe(&mut sc.w, &ts);
    let r = d.exit(&mut sc.w, &ts, 0, 0, &[]);
    // 30% of their half of the gain: 1,000 + 30
    sc.expect("Sam gets the seniors' part of the gain", full(&r, 1_030 * M), format!("{r:?}").chars().take(200).collect::<String>());
}
#[test]
fn s2_mark_of_somebody_elses_deposit_b1() { run("ed-s2-mark-b1", file!(), Expect::FailOn(&["a receipt of somebody else is no part of the tranche", "Sam gets the seniors' part of the gain"]), B1, |sc| foreign_receipt(sc, "earn_direct_b1")); }
#[test]
fn s2_mark_of_somebody_elses_deposit_new() { run("ed-s2-mark-new", file!(), Expect::Pass, NEW, |sc| foreign_receipt(sc, "earn_direct")); }

// ---- council earn-direct-1224-r1: the loss of a junior who has left stays in the mark ----------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Debug)]
enum Mal { Absent, Stays, Leaves }

/// Sam (senior 1,000) and Jane (junior 200). Mal may bring 40,000 as a junior. Tess trades with the vault and wins, so the vault loses; Mal leaves or
/// stays. Then Rita trades and loses, so the vault earns, and Sam and Jane leave: what they made. (Jane's number depends on how much of the loss other
/// juniors bore, so only Sam's is compared.)
fn mark_story(elf: &str, mal: Mal, rounds: usize) -> (i64, i64) {
    let mut sc = Scenario::fresh("ed-mark");
    let m = sc.w.market(MarketParams::default());
    let progs = ed_programs_of(&mut sc.w, elf);
    let d = DirectStack::try_make(&mut sc.w, progs, DirectParams::default(), 0, 0, &[m], |_, _| {}).unwrap();
    let amm = Amm::new(&mut sc.w, d.vault_pfl, d.matcher, &[m]);
    let (jane, sam, big) = (d.holder(&mut sc.w, "jane", 5_000), d.holder(&mut sc.w, "sam", 5_000), d.holder(&mut sc.w, "mal", 100_000));
    let (tess, rita) = (sc.w.user("tess", 100_000), sc.w.user("rita", 100_000));
    for u in [tess, rita] { sc.w.deposit(u, 50_000).unwrap(); }
    d.deposit(&mut sc.w, &jane, J, 200 * M).unwrap();
    d.deposit(&mut sc.w, &sam, S, 1_000 * M).unwrap();
    let lp = DirectLp::new(&mut sc.w, d.vref(), "lp", 5_000);
    lp.deposit(&mut sc.w, 1_000 * M, &[]).unwrap();
    // `u` goes long as large as the vault allows, the price moves by `pct` percent, and `u` closes: the vault is paid, not only owed
    let trade = |sc: &mut Scenario, u: UserId, pct: u64| {
        let p = sc.w.mkt_u64(m, MKT_MARK_PRICE);
        let q = (d.m(&sc.w).cap * 18 / 10 * POS_SCALE as u128 / p as u128) as u64;
        amm.fresh(&mut sc.w);
        amm.take(&mut sc.w, m, u, 0, true, q).unwrap_or_else(|f| panic!("open: {f} {:?}", f.logs));
        sc.w.set_price(m, p / 100 * pct);
        amm.fresh(&mut sc.w);
        amm.refresh_user(&mut sc.w, m, u);
        amm.refresh_vault(&mut sc.w);
        amm.take(&mut sc.w, m, u, 1, true, q).unwrap_or_else(|f| panic!("close: {f} {:?}", f.logs));
        amm.fresh(&mut sc.w);
    };
    for _ in 0..rounds {
        if mal != Mal::Absent { d.deposit(&mut sc.w, &big, J, 40_000 * M).unwrap(); }
        trade(&mut sc, tess, 101);
        if mal == Mal::Leaves {
            let x = all(&sc.w, &big, J);
            let t = d.request(&mut sc.w, &big, J, x).unwrap();
            d.to_ripe(&mut sc.w, &t);
            amm.fresh(&mut sc.w);
            let tail = amm.tail(&sc.w);
            d.exit(&mut sc.w, &t, 0, 0, &tail).unwrap_or_else(|f| panic!("mal leaves: {f} {:?}", f.logs));
        }
    }
    trade(&mut sc, rita, 95);
    let mut got = [0i64; 2];
    for (i, (h, c, put)) in [(&sam, S, 1_000 * M), (&jane, J, 200 * M)].into_iter().enumerate() {
        let x = all(&sc.w, h, c);
        let t = d.request(&mut sc.w, h, c, x).unwrap();
        sc.w.warp(d.params.junior_notice);
        amm.fresh(&mut sc.w);
        let tail = amm.tail(&sc.w);
        got[i] = d.exit(&mut sc.w, &t, 0, 0, &tail).unwrap_or_else(|f| panic!("exit {i}: {f} {:?}", f.logs)) as i64 - put as i64;
    }
    (got[0], got[1])
}
fn mark_compare(sc: &mut Scenario, elf: &str) {
    let [a, b, c, a2, c2] = [(Mal::Absent, 1), (Mal::Stays, 1), (Mal::Leaves, 1), (Mal::Absent, 2), (Mal::Leaves, 2)].map(|(m, n)| mark_story(elf, m, n));
    println!("RESULT {elf}: (Sam, Jane) absent {a:?} stays {b:?} leaves {c:?} absent x2 {a2:?} leaves x2 {c2:?}");
    let same = |x: (i64, i64), y: (i64, i64)| (x.0 - y.0).abs() < 1_000;
    sc.expect("control: Sam gets part of the gain when Mal was never there", a.0 > 20 * M as i64, format!("{a:?}"));
    sc.expect("and the same when Mal stays", same(a, b), format!("{a:?} {b:?}"));
    sc.expect("Sam gets the same after Mal has left", same(a, c), format!("absent {a:?} leaves {c:?}"));
    sc.expect("the same after two rounds", same(a2, c2) && a2.0 > 0, format!("absent {a2:?} leaves {c2:?}"));
}
#[test]
fn m1_junior_leaves_with_a_loss_b2() { run("ed-m1-b2", file!(), Expect::FailOn(&["Sam gets the same after Mal has left", "the same after two rounds"]), B2, |sc| mark_compare(sc, "earn_direct_b2")); }
#[test]
fn m1_junior_leaves_with_a_loss_new() { run("ed-m1-new", file!(), Expect::Pass, NEW, |sc| mark_compare(sc, "earn_direct")); }

/// Two tranches on one vault with the same deposits and the same gain. Before anybody was in, the maker of A was its only junior while the vault lost to
/// the maker's own trade, and left.
fn mark_twins(sc: &mut Scenario, elf: &str) {
    let w = &mut sc.w;
    let m = w.market(MarketParams::default());
    let progs = ed_programs_of(w, elf);
    let a = DirectStack::try_make(w, progs, DirectParams::default(), 0, 0, &[m], |_, _| {}).unwrap();
    let amm = Amm::new(w, a.vault_pfl, a.matcher, &[m]);
    let mk = a.holder(w, "maker", 100_000);
    let (tr, st) = (w.user("maker_trader", 50_000), w.user("stranger", 5_000));
    w.deposit(tr, 50_000).unwrap();
    w.deposit(st, 5_000).unwrap();
    let trade = |w: &mut World, u: UserId, q: u64, to: u64| {
        amm.fresh(w);
        amm.take(w, m, u, 0, true, q).unwrap_or_else(|e| panic!("open: {e}"));
        w.set_price(m, to);
        amm.fresh(w);
        amm.refresh_user(w, m, u);
        amm.take(w, m, u, 1, true, q).unwrap_or_else(|e| panic!("close: {e}"));
        amm.fresh(w);
    };
    a.deposit(w, &mk, J, 50_000 * M).unwrap();
    trade(w, tr, 900 * POS_SCALE, 102 * POS_SCALE);
    let x = all(w, &mk, J);
    let t = a.request(w, &mk, J, x).unwrap();
    a.to_ripe(w, &t);
    amm.fresh(w);
    let tail = amm.tail(w);
    a.exit(w, &t, 0, 0, &tail).unwrap_or_else(|e| panic!("maker exit: {e}"));
    let b = DirectStack::try_make_at(w, progs, DirectParams::default(), (a.vault, a.vault_pfl, a.vault_auth, a.fee_tok), &[m]).unwrap();
    let (sa, ja, sb, jb) = (a.holder(w, "alice", 1_000), a.holder(w, "junior_a", 200), b.holder(w, "bob", 1_000), b.holder(w, "junior_b", 200));
    for (d, h, cls, x) in [(&a, &ja, J, 200), (&b, &jb, J, 200), (&a, &sa, S, 1_000), (&b, &sb, S, 1_000)] {
        amm.fresh(w);
        d.to_window(w);
        let tail = amm.tail(w);
        d.deposit_here(w, h, cls, x * M, 0, &tail).unwrap_or_else(|e| panic!("deposit: {e}"));
    }
    trade(w, st, 40 * POS_SCALE, 96 * POS_SCALE);
    let got = [(&a, &sa, S), (&b, &sb, S), (&a, &ja, J), (&b, &jb, J)].map(|(d, h, cls)| {
        let x = all(w, h, cls);
        let t = d.request(w, h, cls, x).unwrap();
        w.warp(d.params.junior_notice);
        amm.fresh(w);
        let tail = amm.tail(w);
        d.exit(w, &t, 0, 0, &tail).unwrap_or_else(|e| panic!("exit: {e}"))
    });
    println!("RESULT {elf}: seniors {} and {}, juniors {} and {}", got[0], got[1], got[2], got[3]);
    sc.expect("control: the clean tranche's senior earns", got[1] > 1_015 * M, format!("{got:?}"));
    sc.expect("the senior of the tranche with a past earns as much", got[0].abs_diff(got[1]) < 10_000, format!("{got:?}"));
}
#[test]
fn m2_twin_tranches_b2() { run("ed-m2-b2", file!(), Expect::FailOn(&["the senior of the tranche with a past earns as much"]), B2, |sc| mark_twins(sc, "earn_direct_b2")); }
#[test]
fn m2_twin_tranches_new() { run("ed-m2-new", file!(), Expect::Pass, NEW, |sc| mark_twins(sc, "earn_direct")); }

/// The maker loses 700 contracts' worth to their own trader as the only junior and leaves; then Jane and Sam come and the vault earns a tenth.
fn mark_of_the_maker(sc: &mut Scenario, elf: &str) {
    let m = market(sc);
    let progs = ed_programs_of(&mut sc.w, elf);
    let d = DirectStack::try_make(&mut sc.w, progs, DirectParams::default(), 0, 0, &[m], |_, _| {}).unwrap();
    let amm = Amm::new(&mut sc.w, d.vault_pfl, d.matcher, &[m]);
    let mal = d.holder(&mut sc.w, "mal", 50_000);
    let tr = sc.w.user("mal-trader", 20_000);
    sc.w.deposit(tr, 15_000).unwrap();
    d.deposit(&mut sc.w, &mal, J, 40_000 * M).unwrap();
    amm.fresh(&mut sc.w);
    amm.take(&mut sc.w, m, tr, 0, true, 700 * POS_SCALE).unwrap();
    let p = sc.w.mkt_u64(m, MKT_MARK_PRICE);
    sc.w.set_price(m, p * 110 / 100);
    amm.fresh(&mut sc.w);
    amm.refresh_user(&mut sc.w, m, tr);
    amm.take(&mut sc.w, m, tr, 1, true, 700 * POS_SCALE).unwrap();
    amm.fresh(&mut sc.w);
    let x = all(&sc.w, &mal, J);
    let t = d.request(&mut sc.w, &mal, J, x).unwrap();
    d.to_ripe(&mut sc.w, &t);
    amm.fresh(&mut sc.w);
    let tail = amm.tail(&sc.w);
    d.exit(&mut sc.w, &t, 0, 0, &tail).unwrap();
    let (jane, sam) = (d.holder(&mut sc.w, "jane", 5_000), d.holder(&mut sc.w, "sam", 5_000));
    d.deposit(&mut sc.w, &jane, J, 1_000 * M).unwrap();
    d.deposit(&mut sc.w, &sam, S, 1_000 * M).unwrap();
    let rich = sc.w.user("rich", 5_000);
    sc.w.deposit(rich, 5_000).unwrap();
    let (from, cap) = (sc.w.users[rich.0].pfl, sc.w.read_u64(&d.vault_pfl, PFL_CAPITAL));
    d.move_value(&mut sc.w, &from, &d.vault_pfl, cap / 10);
    let n = all(&sc.w, &sam, S);
    let ts = d.request(&mut sc.w, &sam, S, n).unwrap();
    d.to_ripe(&mut sc.w, &ts);
    let r = d.exit(&mut sc.w, &ts, 0, 0, &[]);
    sc.expect("Sam gets the seniors' part of the gain", matches!(r, Ok(g) if g >= 1_029_800_000), format!("{r:?}").chars().take(120).collect::<String>());
}
#[test]
fn m3_mark_of_the_maker_b2() { run("ed-m3-b2", file!(), Expect::FailOn(&["Sam gets the seniors' part of the gain"]), B2, |sc| mark_of_the_maker(sc, "earn_direct_b2")); }
#[test]
fn m3_mark_of_the_maker_new() { run("ed-m3-new", file!(), Expect::Pass, NEW, |sc| mark_of_the_maker(sc, "earn_direct")); }

/// What is left of the mark on purpose: seniors get nothing of a gain up to the old price while some of them stay. A newcomer is told (1119), may
/// come all the same, and the first senior after all have left starts at the price of the day.
#[test]
fn m4_a_senior_knows_the_mark() {
    run("ed-m4-new", file!(), Expect::Pass, NEW, |sc| {
        let m = market(sc);
        let d = DirectStack::deploy(&mut sc.w, DirectParams::default(), 0, &[m]);
        let (mal, jane, sam, ann) = (d.holder(&mut sc.w, "mal", 5_000), d.holder(&mut sc.w, "jane", 5_000), d.holder(&mut sc.w, "sam", 5_000), d.holder(&mut sc.w, "ann", 5_000));
        let cp = sc.w.user("cp", 5_000);
        sc.w.deposit(cp, 2_000).unwrap();
        let cpp = sc.w.users[cp.0].pfl;
        d.deposit(&mut sc.w, &jane, J, 1_000 * M).unwrap();
        d.deposit(&mut sc.w, &mal, S, 10_000).unwrap(); // a cent
        // the vault loses a fifth, then a senior wants in
        let cap = d.m(&sc.w).cap as u64;
        d.move_value(&mut sc.w, &d.vault_pfl, &cpp, cap / 5);
        d.to_window(&mut sc.w);
        let need = d.m(&sc.w).below() as u64;
        sc.expect("the price is a fifth below the mark: a quarter up to it", (2_500..=2_501).contains(&need), format!("{need}"));
        for below in [0, 100, need - 1] {
            let r = d.deposit_below(&mut sc.w, &sam, S, 100 * M, 0, &[], below);
            sc.expect_err(&format!("refused at {below} bps"), r, Some(derr::BELOW_MARK));
        }
        let r = d.deposit_below(&mut sc.w, &jane, J, 100 * M, 0, &[], 0);
        sc.expect("no junior is asked", r.is_ok(), why(&r));
        let r = d.deposit_below(&mut sc.w, &sam, S, 100 * M, 0, &[], u64::MAX);
        sc.expect("a number that does not fit is refused, not wrapped", r.is_err(), why(&r));
        let r = d.deposit_below(&mut sc.w, &sam, S, 100 * M, 0, &[], need);
        sc.expect("who accepts it comes in", r.is_ok(), why(&r));
        let c0 = d.m(&sc.w).c;
        let cap = d.m(&sc.w).cap as u64;
        d.move_value(&mut sc.w, &cpp, &d.vault_pfl, cap / 10);
        let ix = d.sync_ix(&sc.w, &[]);
        sc.w.send_as(&[ix], &[]).unwrap();
        sc.expect_eq("and gets nothing below the old price", d.m(&sc.w).c, c0);
        // both seniors leave: the mark stays, so Ann is told as well
        let m0 = d.m(&sc.w);
        for h in [&sam, &mal] {
            let x = all(&sc.w, h, S);
            let t = d.request(&mut sc.w, h, S, x).unwrap();
            d.to_ripe(&mut sc.w, &t);
            d.exit(&mut sc.w, &t, 0, 0, &[]).unwrap();
        }
        d.to_window(&mut sc.w);
        let r = d.deposit_below(&mut sc.w, &ann, S, 100 * M, 0, &[], 100);
        sc.expect_err("the next senior finds the old mark", r, Some(derr::BELOW_MARK));
        // the price passes the mark while there is no senior: Ann starts at the price she pays, not at the mark
        let cap = d.m(&sc.w).cap as u64;
        d.move_value(&mut sc.w, &cpp, &d.vault_pfl, cap / 2);
        let ix = d.sync_ix(&sc.w, &[]);
        sc.w.send_as(&[ix], &[]).unwrap();
        let s = d.m(&sc.w);
        sc.expect("a price nobody was a senior at is no mark", (s.mc, s.mt) == (m0.mc, m0.mt) && s.nav() > s.hw(), format!("{s:?}"));
        let r = d.deposit_below(&mut sc.w, &ann, S, 100 * M, 0, &[], 0);
        let s = d.m(&sc.w);
        sc.expect("Ann starts at today's price", r.is_ok() && (s.mc, s.mt) == (s.cap, s.t), format!("{} {s:?}", why(&r)));
        let cap = s.cap as u64;
        d.move_value(&mut sc.w, &cpp, &d.vault_pfl, cap / 10);
        let x = all(&sc.w, &ann, S);
        let t = d.request(&mut sc.w, &ann, S, x).unwrap();
        d.to_ripe(&mut sc.w, &t);
        let r = d.exit(&mut sc.w, &t, 0, 0, &[]);
        sc.expect("and earns her part of a tenth: 3%", matches!(r, Ok(g) if g.abs_diff(103 * M) < 1_000), format!("{r:?}"));
    });
}

/// How much of the seniors' part anybody can round away with a Sync after every few atoms of gain: at most three atoms a Sync (`gain_by_price`). With seven
/// atoms a step that is all of it (the two hundred transactions cost far more than the 209 atoms); with 1,000 a step they get nine tenths and more.
#[test]
fn m5_sync_after_every_atom() {
    run("ed-m5-new", file!(), Expect::Pass, NEW, |sc| {
        for (step, least) in [(7u64, 0u128), (1_000, 90), (100_000, 99)] {
            let mut w2 = Scenario::fresh("ed-m5");
            let w = &mut w2.w;
            let m = w.market(MarketParams::default());
            let d = DirectStack::deploy(w, DirectParams::default(), 0, &[m]);
            let (jane, sam, cp) = (d.holder(w, "jane", 5_000), d.holder(w, "sam", 5_000), w.user("cp", 5_000));
            d.deposit(w, &jane, J, 1_000 * M).unwrap();
            d.deposit(w, &sam, S, 1_000 * M).unwrap();
            w.deposit(cp, 1_000).unwrap();
            let cpp = w.users[cp.0].pfl;
            let (c0, n0) = (d.m(w).c, d.m(w).nav());
            for _ in 0..200 {
                d.move_value(w, &cpp, &d.vault_pfl, step);
                let ix = d.sync_ix(w, &[]);
                w.send_as(&[ix], &[]).unwrap();
            }
            let gain = d.m(w).nav() - n0;
            // what is due whoever syncs: the floor `(price / mark) ^ 30%`
            let (got, due) = (d.m(w).c - c0, (c0 as f64 * ((1.0 + gain as f64 / n0 as f64).powf(0.3) - 1.0)) as u128);
            println!("RESULT m5: 200 steps of {step} atoms, a Sync each: due {due}, got {got}");
            sc.expect(&format!("{step} atoms a step: at most three atoms lost a Sync"), gain >= 199 * step as u128 && got + 600 >= due, format!("due {due} got {got} of {gain}"));
            sc.expect(&format!("{step} atoms a step: at least {least}% of what is due"), got * 100 >= due * least, format!("due {due} got {got}"));
        }
    });
}

/// The only senior leaves after a loss, paid in full because the juniors bear it, and comes back at the low price. The recovery belongs to the
/// juniors first, whether Sam sat it out inside or outside. (Fails on 988751b6, a build that was never merged: Sam took 25 USDC of the recovery there.)
#[test]
fn m6_leaving_and_coming_back_buys_nothing() {
    run("ed-m6-new", file!(), Expect::Pass, NEW, |sc| {
        let story = |back: bool| {
            let mut sc = Scenario::fresh("ed-m6");
            let m = sc.w.market(MarketParams::default());
            let d = DirectStack::deploy(&mut sc.w, DirectParams { senior_target_bps: 10_000, junior_min_bps: 100, ..DirectParams::default() }, 0, &[m]);
            let (jane, sam) = (d.holder(&mut sc.w, "jane", 5_000), d.holder(&mut sc.w, "sam", 5_000));
            let cp = sc.w.user("cp", 5_000);
            sc.w.deposit(cp, 2_000).unwrap();
            let cpp = sc.w.users[cp.0].pfl;
            d.deposit(&mut sc.w, &jane, J, 1_000 * M).unwrap();
            d.deposit(&mut sc.w, &sam, S, 100 * M).unwrap();
            d.move_value(&mut sc.w, &d.vault_pfl, &cpp, 220 * M);
            if back {
                let x = all(&sc.w, &sam, S);
                let t = d.request(&mut sc.w, &sam, S, x).unwrap();
                d.to_ripe(&mut sc.w, &t);
                let got = d.exit(&mut sc.w, &t, 0, 0, &[]).unwrap();
                d.deposit(&mut sc.w, &sam, S, got).unwrap();
            }
            d.move_value(&mut sc.w, &cpp, &d.vault_pfl, 220 * M);
            let s = d.m(&sc.w);
            (s.sv() as i64, s.jv() as i64)
        };
        let (stays, back) = (story(false), story(true));
        sc.expect("Sam has the same either way", (stays.0 - back.0).abs() < 5_000, format!("stays {stays:?} back {back:?}"));
        sc.expect("and Jane is whole", back.1 > 999_990_000, format!("{back:?}"));
    });
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Visit { Nobody, Sync, Junior, Senior }
/// Sam 1,000 senior, Jane 1,000 junior, target 30%. The vault rises by `pct` percent of its first price in `n` equal steps, and after each step somebody acts
/// or nobody does. What the two are paid at the end, and the price then over the price at the start.
fn rise(pct: u64, n: u64, who: Visit) -> (f64, f64, f64) {
    let mut sc = Scenario::fresh("ed-m7");
    let w = &mut sc.w;
    let m = w.market(MarketParams::default());
    let d = DirectStack::deploy(w, DirectParams::default(), 0, &[m]);
    let (jane, sam, eve, cp) = (d.holder(w, "jane", 5_000), d.holder(w, "sam", 5_000), d.holder(w, "eve", 5_000), w.user("cp", 9_000));
    w.deposit(cp, 8_000).unwrap();
    let cpp = w.users[cp.0].pfl;
    d.deposit(w, &jane, J, 1_000 * M).unwrap();
    d.deposit(w, &sam, S, 1_000 * M).unwrap();
    let p0 = d.m(w).cap as f64 / d.m(w).t as f64;
    for _ in 0..n {
        d.move_value(w, &cpp, &d.vault_pfl, 2_000 * M * pct / 100 / n);
        match who {
            Visit::Nobody => {}
            Visit::Sync => { let ix = d.sync_ix(w, &[]); w.send_as(&[ix], &[]).unwrap(); }
            Visit::Junior | Visit::Senior => {
                let c = if who == Visit::Junior { J } else { S };
                d.deposit(w, &eve, c, 10_000).unwrap();
                let x = all(w, &eve, c);
                let t = d.request(w, &eve, c, x).unwrap();
                d.to_ripe(w, &t);
                d.exit(w, &t, 0, 0, &[]).unwrap();
            }
        }
    }
    let p1 = d.m(w).cap as f64 / d.m(w).t as f64;
    let paid = [(&sam, S), (&jane, J)].map(|(h, c)| {
        let x = all(w, h, c);
        let t = d.request(w, h, c, x).unwrap();
        w.warp(d.params.junior_notice);
        d.exit(w, &t, 0, 0, &[]).unwrap() as f64 / M as f64
    });
    (paid[0], paid[1], p1 / p0)
}
/// The rule for the seniors' part (council earn-direct-1224-r2): it compounds at every action. So one and the same rise gives them the more the fewer people act in
/// between, but never less than `(price / mark) ^ 30%`, whoever acts and however often (`gain_floor`), and never more than 30% of the rise. Juniors get the rest.
#[test]
fn m7_nobody_gets_the_seniors_below_the_floor() {
    run("ed-m7-new", file!(), Expect::Pass, NEW, |sc| {
        for (pct, n) in [(10u64, 1u64), (10, 10), (30, 30), (100, 100)] {
            let r = [Visit::Nobody, Visit::Sync, Visit::Junior, Visit::Senior].map(|v| (v, rise(pct, n, v)));
            let whole = r[0].1;
            for (v, (sam, jane, x)) in r {
                let (floor, most) = (1_000.0 * x.powf(0.3), 1_000.0 * (1.0 + 0.3 * (x - 1.0)));
                println!("RESULT m7: +{pct}% in {n} steps, {v:?}: Sam {:.2} (floor {:.2}, most {:.2}), Jane {:.2}", sam - 1_000.0, floor - 1_000.0, most - 1_000.0, jane - 1_000.0);
                sc.expect(&format!("+{pct}% in {n}, {v:?}: not under the floor"), sam >= floor - 0.002, format!("{sam} {floor}"));
                sc.expect(&format!("+{pct}% in {n}, {v:?}: not over the target"), sam <= most + 0.000_01, format!("{sam} {most}"));
                sc.expect(&format!("+{pct}% in {n}, {v:?}: the juniors have the rest"), (sam + jane - whole.0 - whole.1).abs() < 0.01, format!("{sam} {jane} {whole:?}"));
            }
            sc.expect(&format!("+{pct}% in {n}: nobody acts, 30% of the rise"), (whole.0 - 1_000.0 - 3.0 * pct as f64).abs() < 0.01, format!("{whole:?}"));
        }
    });
}

/// The amounts that docs/earn-direct.md names for the known limits (measured by the seats of council earn-direct-1224-r2).
#[test]
fn m8_the_known_limits_cost_what_the_doc_says() {
    run("ed-m8-new", file!(), Expect::Pass, NEW, |sc| {
        // a stranger's 0.002 USDC as the only senior: the mark follows a high that no real senior saw
        for dust in [false, true] {
            let mut s2 = Scenario::fresh("ed-m8a");
            let w = &mut s2.w;
            let m = w.market(MarketParams::default());
            let d = DirectStack::deploy(w, DirectParams::default(), 0, &[m]);
            let (jane, eve, sam, cp) = (d.holder(w, "jane", 5_000), d.holder(w, "eve", 1), d.holder(w, "sam", 5_000), w.user("cp", 5_000));
            w.deposit(cp, 3_000).unwrap();
            let cpp = w.users[cp.0].pfl;
            d.deposit(w, &jane, J, 1_000 * M).unwrap();
            if dust { d.deposit(w, &eve, S, 2_000).unwrap(); }
            d.move_value(w, &cpp, &d.vault_pfl, 200 * M);
            let ix = d.sync_ix(w, &[]);
            w.send_as(&[ix], &[]).unwrap();
            d.move_value(w, &d.vault_pfl, &cpp, 200 * M);
            d.to_window(w);
            let r = d.deposit_below(w, &sam, S, 1_000 * M, 0, &[], 10);
            sc.expect(&format!("dust {dust}: at the client's default Sam is told"), if dust { code(&r) == Some(derr::BELOW_MARK) } else { r.is_ok() }, why(&r));
            if dust { d.deposit_below(w, &sam, S, 1_000 * M, 0, &[], 2_000).unwrap(); }
            let cap = d.m(w).cap as u64;
            d.move_value(w, &cpp, &d.vault_pfl, cap / 5);
            let x = all(w, &sam, S);
            let earned = d.m(w).value(S, x) as i64 - 1_000 * M as i64;
            sc.expect(&format!("dust {dust}: of the next 20% Sam earns 0 or 60"), (earned - if dust { 0 } else { 60 * M as i64 }).abs() < 5_000, format!("{earned}"));
        }
        // no junior left: the juniors' part of a gain makes the locked shares dear, and a new junior is rounded down to whole shares
        let mut s3 = Scenario::fresh("ed-m8b");
        let w = &mut s3.w;
        let m = w.market(MarketParams::default());
        let d = DirectStack::deploy(w, DirectParams { junior_min_bps: 0, ..DirectParams::default() }, 0, &[m]);
        let (sam, new, cp) = (d.holder(w, "sam", 200_000), d.holder(w, "new", 5_000), w.user("cp", 50_000));
        w.deposit(cp, 40_000).unwrap();
        let cpp = w.users[cp.0].pfl;
        let jane = d.holder(w, "jane", 5_000);
        d.deposit(w, &jane, J, 100 * M).unwrap();
        d.deposit(w, &sam, S, 100_000 * M).unwrap();
        let x = all(w, &jane, J);
        let t = d.request(w, &jane, J, x).unwrap();
        w.warp(d.params.junior_notice);
        d.exit(w, &t, 0, 0, &[]).unwrap();
        d.move_value(w, &cpp, &d.vault_pfl, 10_000 * M);
        let mut got = vec![];
        for a in [6 * M, 13_900_000, 100 * M] {
            let (j0, quote) = (all(w, &new, J), d.m(w).deposit_quote(J, a));
            d.to_window(w);
            let r = d.deposit_here(w, &new, J, a, 0, &[]);
            let n = all(w, &new, J) - j0;
            got.push((r.is_ok(), n, d.m(w).value(J, n) as u64 / 10_000));
            sc.expect(&format!("the client's quote for {a} says it before"), quote.0 as u64 == n && (n == 0 || quote.1.abs_diff(d.m(w).value(J, n)) < 10), format!("{quote:?} {got:?}"));
        }
        sc.expect("6 USDC is refused, 13.90 buys 7.00, 100 buys 98", got[0] == (false, 0, 0) && got[1].0 && (699..=701).contains(&got[1].2) && got[2].0 && (9_800..=9_820).contains(&got[2].2), format!("{got:?}"));
    });
}

/// The senior is the vault's trader too: the vault earns while the price falls 5%, Mal sends `Sync`, and the price comes back. The vault ends where it began and
/// the juniors have paid the seniors' part of that high, once. It needs the market to make the high.
#[test]
fn m9_a_high_is_paid_once() {
    run("ed-m9-new", file!(), Expect::Pass, NEW, |sc| {
        let story = |rounds: u32, syncs: bool| {
            let mut s2 = Scenario::fresh("ed-m9");
            let w = &mut s2.w;
            let m = w.market(MarketParams::default());
            let d = DirectStack::deploy(w, DirectParams::default(), 0, &[m]);
            let amm = Amm::new(w, d.vault_pfl, d.matcher, &[m]);
            let (jane, mal, tr) = (d.holder(w, "jane", 5_000), d.holder(w, "mal", 5_000), w.user("mal-trader", 50_000));
            w.deposit(tr, 50_000).unwrap();
            d.deposit(w, &jane, J, 200 * M).unwrap();
            d.deposit(w, &mal, S, 1_000 * M).unwrap();
            for _ in 0..rounds {
                let p = w.mkt_u64(m, MKT_MARK_PRICE);
                let q = (d.m(w).cap * 17 / 10 * POS_SCALE as u128 / p as u128) as u64;
                for to in [p / 100 * 95, p] {
                    amm.fresh(w);
                    amm.take(w, m, tr, 0, true, q).unwrap_or_else(|f| panic!("open: {f} {:?}", f.logs));
                    w.set_price(m, to);
                    amm.fresh(w);
                    amm.refresh_user(w, m, tr);
                    amm.refresh_vault(w);
                    amm.take(w, m, tr, 1, true, q).unwrap_or_else(|f| panic!("close: {f} {:?}", f.logs));
                    amm.fresh(w);
                    if syncs { let ix = d.sync_ix(w, &amm.tail(w)); w.send_as(&[ix], &[]).unwrap(); }
                }
            }
            d.m(w).jv() as f64 / M as f64 - 200.0
        };
        let (quiet, once, twice) = (story(1, false), story(1, true), story(2, true));
        println!("RESULT m9: Jane's 200 after the price went down 5% and back: {quiet:.2} without a Sync at the high, {once:.2} with one, {twice:.2} after a second time");
        sc.expect("the high costs the juniors an eighth", (-25.5..-24.0).contains(&once) && quiet > 0.0, format!("{quiet} {once}"));
        sc.expect("the same high again costs nothing", twice >= once - 0.01, format!("{once} {twice}"));
    });
}

/// A low of r5 (v9): on a vault without a delay a ticket that was launched and never collected keeps the batch open. Nobody else may close it, and it holds
/// the deposits of every later cycle back.
fn abandoned(sc: &mut Scenario, v: u8) {
    let m = market(sc);
    let mut e = Earn::make(&mut sc.w, v, 3000, 1000, &[m]);
    let (jane, mal) = (e.holder(&mut sc.w, "jane", 5_000), e.holder(&mut sc.w, "mal", 5_000));
    e.dep(&mut sc.w, &jane, J, 200 * M).unwrap();
    e.dep(&mut sc.w, &mal, J, M).unwrap();
    let amm = e.amm(&mut sc.w, &[m]);
    let _never = e.ask(&mut sc.w, &mal, J, 1_000);
    sc.w.warp(1);
    if v > 0 { e.launch(&mut sc.w, &amm).unwrap(); }
    let every = match &e { Earn::Old(s, _) => s.params.launch_every, Earn::New(d) => d.params.deposit_every };
    let mut landed = 0;
    for _ in 0..3 {
        sc.w.warp(every);
        if e.dep(&mut sc.w, &jane, J, M).is_ok() { landed += 1 }
    }
    sc.expect_eq("deposits go on beside a ticket nobody collects", landed, 3);
}
#[test]
fn lows_abandoned_ticket_v9_stops_deposits() { run("ed-low1-v9", file!(), Expect::FailOn(&["deposits go on beside a ticket nobody collects"]), V9, |sc| abandoned(sc, 9)); }
#[test]
fn lows_abandoned_ticket_new() { run("ed-low1-new", file!(), Expect::Pass, NEW, |sc| abandoned(sc, 0)); }

/// Junior deposits of just under two vault shares: the vault mints one and keeps the rest of the money.
fn odd_deposits(w: &mut World, d: &DirectStack, h: &Holder, most: u64, go_on: impl Fn(&M_) -> bool) -> u64 {
    let mut n = 0;
    while n < most && go_on(&d.m(w)) {
        let m = d.m(w);
        let a = ((2 * m.cap - 1) / m.t) as u64;
        d.to_window(w);
        d.deposit_here(w, h, J, a, 0, &[]).unwrap_or_else(|e| panic!("deposit {n}: {e}"));
        n += 1;
    }
    n
}
/// Two tranches on one vault with dear shares, the same deposits in both; Mal makes 200 odd deposits through the first. They lift the vault's price for both, so
/// both seniors get their part of that rise.
fn rounding_twins(sc: &mut Scenario, elf: &str) {
    for each in [10_000u64, 100_000, 1_000_000] {
        let mut s2 = Scenario::fresh("ed-n1");
        let w = &mut s2.w;
        let m = w.market(MarketParams::default());
        let progs = ed_programs_of(w, elf);
        let a = DirectStack::try_make(w, progs, DirectParams::default(), 0, 0, &[m], |_, _| {}).unwrap();
        let b = DirectStack::try_make_at(w, progs, DirectParams::default(), (a.vault, a.vault_pfl, a.vault_auth, a.fee_tok), &[m]).unwrap();
        dear(w, &a, 0, each);
        let mal = a.holder(w, "mal", 5_000);
        let sams = [&a, &b].map(|d| {
            let (jane, sam) = (d.holder(w, "jane", 5_000), d.holder(w, "sam", 5_000));
            d.deposit(w, &jane, J, 1_000 * M).unwrap();
            d.deposit(w, &sam, S, 1_000 * M).unwrap();
            sam
        });
        let sync = |w: &mut World| for d in [&a, &b] { let ix = d.sync_ix(w, &[]); w.send_as(&[ix], &[]).unwrap(); };
        let now = |w: &World| [(&a, &sams[0]), (&b, &sams[1])].map(|(d, h)| d.m(w).value(S, all(w, h, S)) as f64);
        sync(w);
        let (m0, v0) = (a.m(w), now(w));
        odd_deposits(w, &a, &mal, 200, |_| true);
        sync(w);
        let (m1, v1) = (a.m(w), now(w));
        let x = (m1.cap * m0.t) as f64 / (m0.cap * m1.t) as f64;
        println!("RESULT n1 {elf}: share {each}, price x{x:.6}: Sam {:.6} with Mal's deposits, {:.6} without, floor x{:.6}", v1[0] / 1e6, v1[1] / 1e6, x.powf(0.3));
        for k in [0, 1] {
            let (lo, hi) = (v0[k] * x.powf(0.3) - 610.0, v0[k] * (1.0 + 0.3 * (x - 1.0)) + 4.0);
            sc.expect(&format!("share {each}, tranche {k}: the senior is between the floor and the target"), lo <= v1[k] && v1[k] <= hi, format!("{lo} {} {hi}", v1[k]));
        }
    }
}
#[test]
fn n1_dear_vault_shares_b3() { run("ed-n1-b3", file!(), Expect::FailOn(&["share 10000, tranche 0: the senior is between the floor and the target", "share 100000, tranche 0: the senior is between the floor and the target", "share 1000000, tranche 0: the senior is between the floor and the target"]), B3, |sc| rounding_twins(sc, "earn_direct_b3")); }
#[test]
fn n1_dear_vault_shares_new() { run("ed-n1-new", file!(), Expect::Pass, NEW, |sc| rounding_twins(sc, "earn_direct")); }

/// The vault has lost 10%. Until it is back at the mark its gains are the juniors'. Mal closes the gap with odd deposits, leaves, and the vault earns the loss back.
fn gap_by_rounding(sc: &mut Scenario, elf: &str) {
    for each in [200_000u64, 1_000_000] {
        let got = [false, true].map(|attack| {
            let mut s2 = Scenario::fresh("ed-n2");
            let w = &mut s2.w;
            let m = w.market(MarketParams::default());
            let progs = ed_programs_of(w, elf);
            let d = DirectStack::try_make(w, progs, DirectParams::default(), 0, 0, &[m], |_, _| {}).unwrap();
            dear(w, &d, 0, each);
            let (jane, sam, mal, cp) = (d.holder(w, "jane", 5_000), d.holder(w, "sam", 5_000), d.holder(w, "mal", 50_000), w.user("cp", 5_000));
            w.deposit(cp, 4_000).unwrap();
            let cpp = w.users[cp.0].pfl;
            d.deposit(w, &jane, J, 1_000 * M).unwrap();
            d.deposit(w, &sam, S, 1_000 * M).unwrap();
            let ix = d.sync_ix(w, &[]);
            w.send_as(&[ix], &[]).unwrap();
            let loss = d.m(w).cap as u64 / 10;
            d.move_value(w, &d.vault_pfl, &cpp, loss);
            let out = |w: &mut World, h: &Holder, c: u8| {
                let x = all(w, h, c);
                let t = d.request(w, h, c, x).unwrap();
                w.warp(d.params.junior_notice);
                d.exit(w, &t, 0, 0, &[]).unwrap() as i64
            };
            let (usdc, mut n) = (w.wallet_usdc(mal.u) as i64, 0);
            if attack { n = odd_deposits(w, &d, &mal, 5_000, |m| m.below() > 0); out(w, &mal, J); }
            let cost = usdc - w.wallet_usdc(mal.u) as i64;
            d.move_value(w, &cpp, &d.vault_pfl, loss);
            let s = out(w, &sam, S);
            (s, out(w, &jane, J), cost, n)
        });
        let (q, a) = (got[0], got[1]);
        println!("RESULT n2 {elf}: share {each}: quiet Sam {} Jane {}; after {} deposits Sam {} Jane {}, they cost Mal {}", q.0, q.1, a.3, a.0, a.1, a.2);
        sc.expect(&format!("share {each}: the gap was closed"), a.3 > 100 && a.3 < 5_000, format!("{a:?}"));
        sc.expect(&format!("share {each}: Jane has no less for it"), a.1 >= q.1 - each as i64, format!("{got:?}"));
        sc.expect(&format!("share {each}: Mal and Sam together have no more"), a.0 - q.0 <= a.2 + each as i64, format!("{got:?}"));
    }
}
#[test]
fn n2_gap_closed_by_rounding_b3() { run("ed-n2-b3", file!(), Expect::FailOn(&["share 200000: Jane has no less for it", "share 1000000: Jane has no less for it", "share 200000: Mal and Sam together have no more"]), B3, |sc| gap_by_rounding(sc, "earn_direct_b3")); }
#[test]
fn n2_gap_closed_by_rounding_new() { run("ed-n2-new", file!(), Expect::Pass, NEW, |sc| gap_by_rounding(sc, "earn_direct")); }

/// The quote says what a deposit on a vault with dear shares gets, to the share; the first of a class included.
#[test]
fn n3_quote_with_dear_vault_shares() {
    run("ed-n3-new", file!(), Expect::Pass, NEW, |sc| {
        let w = &mut sc.w;
        let m = w.market(MarketParams::default());
        let d = DirectStack::deploy(w, DirectParams::default(), 0, &[m]);
        dear(w, &d, 0, M);
        let h = d.holder(w, "sam", 5_000);
        let mut bad = vec![];
        let mut worst = 0;
        for (c, a) in [(J, 1_000 * M + 700_000), (S, 100 * M + 999_999), (J, 1_999_999), (S, 10_900_000), (J, 999_999), (S, 999_999), (J, 100_900_000), (S, 3)] {
            let (m0, had) = (d.m(w), all(w, &h, c));
            let (x, v) = m0.deposit_quote(c, a);
            d.to_window(w);
            let r = d.deposit_here(w, &h, c, a, 0, &[]);
            let got = all(w, &h, c) - had;
            let worth = d.m(w).value(c, got);
            worst = worst.max(a as u128 - worth.min(a as u128));
            if got as u128 != x || worth != v || r.is_ok() != (x > 0) { bad.push(format!("{c} {a}: quote {x} {v}, got {got} {worth} {}", why(&r))) }
        }
        sc.expect("every quote is what happens", bad.is_empty(), format!("{bad:?}"));
        sc.expect("some of these lose most of a vault share", worst > 900_000, format!("{worst}"));
    });
}
