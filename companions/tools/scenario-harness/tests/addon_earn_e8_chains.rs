//! EarnTranche E8 (from council track-programs-r2, Risk seat): many batches in a row on a tranche whose vault HAS a withdraw delay
//! (made before v7; closed for deposits), honest users in every batch, dips, strays, donations, early owner claims. And Core margin at the edge.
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
fn settle(e: &EarnStack, w: &World, d: Address) -> Instruction { Instruction { program_id: e.pv, accounts: pv_withdraw_tail(e.vault, e.receipt, e.pda, d, w.dex, e.vault_pfl, e.vault_auth, w.mint, w.vault, w.core), data: vec![9] } }
fn claim(e: &EarnStack, w: &World, t: &TicketH, min: Option<u64>) -> Instruction {
    let mut i = Instruction { program_id: e.tp, data: vec![9], accounts: vec![wr(e.cfg), wr(t.addr()), wr(w.key(t.holder.u)), wr(w.users[t.holder.u.0].tok), wr(e.cash_tok), ro(e.pda), ro(TOKEN_PROGRAM_ID), ro(w.mint)] };
    if let Some(m) = min { i.data.extend_from_slice(&m.to_le_bytes()); i.accounts[2].is_signer = true; }
    i
}
fn sweep(e: &EarnStack, w: &World, s: Address) -> Instruction { Instruction { program_id: e.tp, data: vec![10], accounts: vec![wr(e.cfg), ro(e.receipt), wr(s), wr(e.cash_tok), ro(e.pda), ro(TOKEN_PROGRAM_ID), ro(w.mint)] } }
fn stray(e: &EarnStack, w: &mut World) -> Address {
    let k = Keypair::new().pubkey();
    let d = spl_token_data(&w.mint, &e.pda, 0);
    w.svm.set_account(k, Account { lamports: 10_000_000, data: d, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    k
}
fn give(sc: &mut Scenario, u: UserId, to: Address, amt: u64) {
    let from = sc.w.users[u.0].tok;
    let mut d = vec![3u8]; d.extend_from_slice(&amt.to_le_bytes());
    let ix = Instruction { program_id: TOKEN_PROGRAM_ID, accounts: vec![wr(from), wr(to), AccountMeta { pubkey: sc.w.key(u), is_signer: true, is_writable: false }], data: d };
    sc.w.send_users(&[ix], &[u]).unwrap_or_else(|f| panic!("donate: {f}"));
}
/// (active, open, sharesRem, cash, cashRem, cap)
fn ext(e: &EarnStack, w: &World) -> [u64; 6] { [624, 632, 640, 648, 656, 664].map(|o| w.read_u64(&e.cfg, o)) }

struct Tk { h: usize, t: TicketH, x: u64, fair: u64, most: u64, early: bool }

fn chain(sc: &mut Scenario, seed: u64, dips: bool, lapse: bool, delay: u64) {
    let mut x = seed.wrapping_mul(0xD134_2543_DE82_EF95) | 1;
    let mut rnd = move |n: u64| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x % n };
    let mut e = EarnStack::deploy(&mut sc.w, InitParams::default(), 0, MarketParams::default());
    let hs = [e.holder(&mut sc.w, "jane", 3_000), e.holder(&mut sc.w, "sam", 3_000), e.holder(&mut sc.w, "mal", 5_000)];
    let cp = sc.w.user("cp", 3_000);
    sc.w.deposit(cp, 2_000).unwrap();
    e.deposit(&mut sc.w, &hs[0], CLASS_JUNIOR, 700_000_000, 0).unwrap();
    e.deposit(&mut sc.w, &hs[1], CLASS_SENIOR, 300_000_000, 0).unwrap();
    e.deposit(&mut sc.w, &hs[2], CLASS_JUNIOR, 50_000_000 + rnd(200_000_000), 0).unwrap();
    e.set_delay(&mut sc.w, delay);
    let cls = [CLASS_JUNIOR, CLASS_SENIOR, CLASS_JUNIOR];
    let mut strays: Vec<Address> = vec![];
    let (mut donated, mut mal_got, mut mal_fair, mut arrived, mut paid_all) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let (mut honest_gap, mut lapsed) = (0i64, false);
    let mut carry: Vec<Tk> = vec![];
    for batch in 0..4 {
        sc.w.warp(1);
        let mut tks: Vec<Tk> = std::mem::take(&mut carry);
        for (i, h) in hs.iter().enumerate() {
            let tok = if cls[i] == CLASS_SENIOR { h.s_tok } else { h.j_tok };
            let b = sc.w.tok_balance(&tok);
            let s = if rnd(9) == 0 { 1 + rnd(5) } else { b / (3 + rnd(4)) + rnd(1000) };
            if let Ok(t) = e.request_exit(&mut sc.w, h, cls[i], s.max(1)) { tks.push(Tk { h: i, t, x: 0, fair: 0, most: 0, early: false }); }
        }
        if tks.is_empty() { continue; }
        sc.w.warp(1);
        e.to_launch_window(&mut sc.w, 1);
        if let Err(f) = e.launch(&mut sc.w) { sc.expect("launch is never blocked by an old batch", false, format!("seed {seed} b{batch}: {f}")); return; }
        for t in &tks { let r = e.materialize(&mut sc.w, &t.t); if let Err(f) = r { println!("RISK2 materialize refused {:?} skipSeq {}", f.code, e.cfg_state(&sc.w).j_skip_seq); } }
        let mut keep = vec![]; for mut t in tks.drain(..) { match e.ticket_state(&sc.w, &t.t.addr()) { Some(s) if s.state == 1 => { t.x = s.pv_shares; keep.push(t); } Some(_) => carry.push(t), None => {} } } tks = keep;
        let q = e.snap(&sc.w).rec_pending;
        let cap0 = e.snap(&sc.w).rec_exit_cap;
        if q == 0 { continue; }
        if dips && rnd(2) == 0 { let sz = [50_000, 5_000_000, 60_000_000][rnd(3) as usize]; let l = 1 + rnd(sz); e.loss(&mut sc.w, cp, l); }
        else if rnd(3) == 0 { e.gain(&mut sc.w, cp, 1 + rnd(40_000_000)); }
        e.to_unlock(&mut sc.w);
        sc.w.warp(1);
        let dest = if rnd(3) == 0 { e.cash_tok } else { let k = stray(&e, &mut sc.w); strays.push(k); k };
        let b0 = sc.w.tok_balance(&dest);
        let ixs = [settle(&e, &sc.w, dest), e.sync_ix(&sc.w, false)];
        let r = sc.w.send_as(&ixs, &[]);
        if let Err(f) = &r { sc.expect("settle", false, format!("seed {seed} b{batch}: {f}")); return; }
        let a = sc.w.tok_balance(&dest) - b0;
        arrived += a;
        sc.expect("PV pays at most the snapshot; extCap is the snapshot", a <= cap0 && ext(&e, &sc.w)[5] == cap0, format!("{a} {cap0} {:?}", ext(&e, &sc.w)));
        for t in tks.iter_mut() { t.fair = (t.x as u128 * a as u128 / q as u128) as u64; t.most = (t.x as u128 * cap0 as u128 / q as u128) as u64; }
        let mut day = false;
        let mut open = tks;
        let mut steps = 0;
        while !open.is_empty() {
            steps += 1;
            let endgame = steps > 10;
            let what = if endgame { 9 } else { rnd(6) };
            if what == 2 && std::env::var("NODON").is_ok() { continue; }
            let mut todo: Vec<(usize, bool)> = vec![];
            match what {
                0 => todo.push((rnd(open.len() as u64) as usize, false)),
                1 => if let Some(i) = open.iter().position(|t| t.h == 2) { todo.push((i, true)) },
                2 => { let k = [e.cash_tok, *strays.last().unwrap_or(&e.cash_tok)][rnd(2) as usize]; let amt = [cap0 / 10 * 9, cap0 - cap0 / 10_000, 1 + rnd(cap0.max(1)), cap0 / 2][rnd(4) as usize].min(sc.w.wallet_usdc(hs[2].u) / 4); if amt > 0 { give(sc, hs[2].u, k, amt); donated += amt; } }
                3 => if !strays.is_empty() { let k = strays[rnd(strays.len() as u64) as usize]; let i = sweep(&e, &sc.w, k); let _ = sc.w.send_as(&[i], &[]); },
                4 => { let s = sc.w.slot() + 1 + rnd(40); sc.w.set_slot(s); }
                5 => if lapse && rnd(3) == 0 { let s = sc.w.slot() + 1_512_050; sc.w.set_slot(s); day = true; lapsed = true; },
                _ => {
                    // an honest keeper sweeps everything, then waits the day only if the cash is short, then anybody closes
                    for k in &strays { if sc.w.tok_balance(k) > 0 { let i = sweep(&e, &sc.w, *k); if let Err(f) = sc.w.send_as(&[i], &[]) { sc.expect("a sweep works while a ticket is open", false, format!("{f}")); return; } } }
                    let i = claim(&e, &sc.w, &open[0].t, None);
                    let got = one(sc, &e, i, hs[open[0].h].u, &mut paid_all);
                    if let Some(g) = got { let t = open.remove(0); acct(sc, seed, batch, &t, g, day, &mut mal_got, &mut mal_fair, &mut honest_gap); }
                    else { let s = sc.w.slot() + 1_512_050; sc.w.set_slot(s); if steps > 30 { sc.expect("a batch never stays blocked", false, format!("seed {seed} b{batch}")); return; } }
                }
            }
            for (i, own) in todo {
                open[i].early = own;
                let ix = claim(&e, &sc.w, &open[i].t, if own { Some(0) } else { None });
                let u = hs[open[i].h].u;
                let got = if own { let b = sc.w.wallet_usdc(u); sc.w.send_users(&[ix], &[u]).ok().map(|_| sc.w.wallet_usdc(u) - b).inspect(|g| paid_all += g) } else { one(sc, &e, ix, u, &mut paid_all) };
                if let Some(g) = got { let t = open.remove(i); acct(sc, seed, batch, &t, g, day, &mut mal_got, &mut mal_fair, &mut honest_gap); }
            }
            let s = ext(&e, &sc.w);
            let bal = sc.w.tok_balance(&e.cash_tok);
            sc.expect("extCashRem <= extCap and <= cash account", s[4] <= s[5] && s[4] <= bal, format!("seed {seed} b{batch} {s:?} bal {bal}"));
        }
        let s = ext(&e, &sc.w);
        sc.expect("a closed batch leaves nothing in its counters", s[0] == 0 && s[1] == 0 && s[2] == 0 && s[4] == 0 && s[5] == 0, format!("seed {seed} b{batch} {s:?}"));
    }
    let left: u64 = strays.iter().map(|k| sc.w.tok_balance(k)).sum::<u64>() + sc.w.tok_balance(&e.cash_tok);
    sc.expect("conservation", arrived + donated == paid_all + left, format!("seed {seed}: {arrived}+{donated} vs {paid_all}+{left}"));
    let extra = mal_got as i64 - mal_fair as i64 - donated as i64;
    println!("RISK2 seed {seed} dips {dips} lapsed {lapsed} delay {delay}: arrived {arrived} donated {donated} mal extra {extra} honest gap {honest_gap} left {left}");
    if !lapsed { sc.expect("no unswept day: the stranger has no profit over the fair part (4 atoms)", extra <= 4 + (arrived / 10_000) as i64, format!("seed {seed}: {extra}")); }
}
fn one(sc: &mut Scenario, _e: &EarnStack, ix: Instruction, u: UserId, paid: &mut u64) -> Option<u64> { let b = sc.w.wallet_usdc(u); sc.w.send_as(&[ix], &[]).ok().map(|_| { let g = sc.w.wallet_usdc(u) - b; *paid += g; g }) }
#[allow(clippy::too_many_arguments)]
fn acct(sc: &mut Scenario, seed: u64, batch: i32, t: &Tk, g: u64, day: bool, mg: &mut u64, mf: &mut u64, gap: &mut i64) {
    sc.expect("no ticket is paid above its snapshot part (2 atoms)", g <= t.most + 2, format!("seed {seed} b{batch} h{} {g} > {}", t.h, t.most));
    if t.h == 2 { *mg += g; *mf += t.fair; } else {
        *gap += g as i64 - t.fair as i64;
        if !day { sc.expect("a swept honest ticket gets its fair part (1/10_000 and 3 atoms)", g + 3 + t.most / 10_000 >= t.fair, format!("seed {seed} b{batch} h{} got {g} fair {} most {}", t.h, t.fair, t.most)); }
    }
}
fn many(name: &str, dips: bool, lapse: bool, delay: u64) {
    let n: u64 = std::env::var("N").ok().and_then(|v| v.parse().ok()).unwrap_or(40);
    std::thread::scope(|s| for w in 0..6u64 { s.spawn(move || for i in (w..n).step_by(6) { let id: &'static str = Box::leak(format!("risk-{name}-{i}").into_boxed_str()); run(id, file!(), Expect::Pass, NEEDS, |sc| chain(sc, i + 1, dips, lapse, delay)); }); });
}
#[test] fn chain_dips() { many("dips", true, false, 6) }
#[test] fn chain_flat() { many("flat", false, false, 6) }
#[test] fn chain_dips_lapse() { many("lapse", true, true, 6) }

/// Core margin at the edge: winner of market A (flat leg with waiting profit, or open leg with paid gain) opens on B.
fn sibling(sc: &mut Scenario, close_a: bool) {
    let w = &mut sc.w;
    let p = MarketParams::default();
    let (a, b) = (w.market(p.clone()), w.market(p));
    let (t, l, mm) = (w.user("t", 1_000), w.user("l", 5_000), w.user("mm", 100_000));
    w.deposit(t, 30).unwrap(); w.deposit(l, 3_000).unwrap(); w.deposit(mm, 50_000).unwrap();
    let l2 = w.user("l2", 5_000); w.deposit(l2, 3_000).unwrap();
    w.trade(a, t, l, 0, POS_SCALE).unwrap();
    w.trade(a, t, l2, 0, POS_SCALE).unwrap();
    w.set_price(a, 110 * POS_SCALE);
    w.refresh_leg(a, t, false).unwrap();
    w.refresh_leg(a, l, false).unwrap(); // half of the gain is funded, the winner is not refreshed again
    if close_a { let r = w.trade(a, t, l2, 1, POS_SCALE); println!("close {:?}", r.map(|_| ()).map_err(|f| f.code)); }
    let pfl = w.users[t.0].pfl;
    let real = w.equity_in_core(t);
    let pool = w.mkt_u64(a, MKT_REALIZED_POOL);
    let im0 = w.read_u64(&pfl, PFL_TOTAL_IM);
    println!("SIB close {close_a} real {real} im {im0} posPnl {} pool {pool}", w.pos_pnl(t, a));
    // IM on B is 10% of 100 = 10 per unit
    let room = real - im0;
    let max = room / 5;
    let cur = w.slot() + 1; w.set_slot(cur);
    w.set_price(b, 100 * POS_SCALE + POS_SCALE / 100); w.set_price(b, 100 * POS_SCALE);
    let over = w.trade(b, t, mm, 0, max + max / 1000 + 10).map(|_| ()).map_err(|f| f.code);
    let far = w.trade(b, t, mm, 0, max * 3 / 2).map(|_| ()).map_err(|f| f.code);
    let (r1, i1) = (w.equity_in_core(t), w.read_u64(&pfl, PFL_TOTAL_IM));
    println!("SIB over {over:?} far {far:?} real {r1} im {i1}");
    let fit = w.trade(b, t, mm, 0, max - max / 1000).map(|_| ()).map_err(|f| f.code);
    let (r2, i2) = (w.equity_in_core(t), w.read_u64(&pfl, PFL_TOTAL_IM));
    println!("SIB fit {fit:?} real {r2} im {i2}");
    // closed leg: the pre-trade refresh turned the fully funded gain into capital, so only the invariant IM <= real money is asserted
    let good = far == Err(Some(107)) && i1 <= r1 && i2 <= r2 && (close_a || (over == Err(Some(107)) && fit.is_ok()));
    let waiting = sc.w.pos_pnl(t, a);
    sc.expect("over real money refused, inside real money accepted", good && (close_a || waiting > 0), format!("{over:?} {far:?} {fit:?} {i2} {r2} waiting {waiting}"));
}
#[test] fn sibling_open_leg() { run("risk-sib-open", file!(), Expect::Pass, &["core_percolator"], |sc| sibling(sc, false)); }
#[test] fn sibling_closed_leg() { run("risk-sib-closed", file!(), Expect::Pass, &["core_percolator"], |sc| sibling(sc, true)); }
