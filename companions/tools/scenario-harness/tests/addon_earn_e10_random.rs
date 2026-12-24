//! e10: random paths through an Earn tranche on a vault without a delay (v10: every ticket paid by itself), with its own bookkeeping of what every holder owns.
//! Written by the Risk seat of council track-programs-r3. N=300 for the long run.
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
fn sg(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: true, is_writable: true } }
fn code<T>(r: &Result<T, Fail>) -> Option<u32> { r.as_ref().err().and_then(|f| f.code) }
struct R(u64);
impl R { fn n(&mut self, n: u64) -> u64 { let x = &mut self.0; *x ^= *x << 13; *x ^= *x >> 7; *x ^= *x << 17; *x % n } }
fn rng(seed: u64) -> R { R(seed.wrapping_mul(0xA24B_AED4_963E_E407) | 1) }
struct W2 { hs: Vec<(Holder, u8)>, tk: Vec<(usize, TicketH, u64)> }
fn share_vals(sc: &Scenario, e: &EarnStack, x: &W2) -> Vec<u64> {
    let s = e.snap(&sc.w);
    let (sv, jv) = (s.nav.min(s.cfg.senior_claim), s.nav - s.nav.min(s.cfg.senior_claim));
    x.hs.iter().enumerate().map(|(i, (h, c))| {
        let mut sh = sc.w.tok_balance(&h.tok_of(*c));
        let mut v = 0u128;
        for (o, t, _) in &x.tk { if *o == i { if let Some(k) = e.ticket_state(&sc.w, &t.addr()) {
            let g = if k.cls == CLASS_SENIOR { s.cfg.grp_seq_s } else { s.cfg.grp_seq_j };
            if k.state == 1 { v += k.pv_shares as u128 * s.cap as u128 / s.pv_total as u128; sh += k.back; } else if k.ticket_no <= g { // launched, not materialised
                let (rs, rp, fill) = if k.cls == CLASS_SENIOR { (s.cfg.grp_s_sh, s.cfg.grp_s_pv, s.cfg.grp_s_sh) } else { (s.cfg.grp_j_sh, s.cfg.grp_j_pv, s.cfg.grp_j_fill) };
                v += k.shares as u128 * rp as u128 / rs as u128 * s.cap as u128 / s.pv_total as u128; sh += k.shares - (k.shares as u128 * fill as u128 / rs as u128) as u64;
            } else { sh += k.shares; } } } }
        let (cv, tot) = if *c == CLASS_SENIOR { (sv, s.cfg.senior_shares) } else { (jv, s.cfg.junior_shares) };
        (v + if tot == 0 { 0 } else { sh as u128 * cv as u128 / tot as u128 }) as u64
    }).collect()
}
fn waterfall(sc: &mut Scenario, seed: u64) {
    let mut r = rng(seed);
    let mut e = EarnStack::deploy(&mut sc.w, InitParams::default(), 0, MarketParams::default());
    let mut x = W2 { hs: vec![], tk: vec![] };
    for (n, c) in [("jane", CLASS_JUNIOR), ("sam", CLASS_SENIOR), ("mal", CLASS_JUNIOR), ("sue", CLASS_SENIOR)] { let h = e.holder(&mut sc.w, n, 5_000); x.hs.push((h, c)); }
    let cp = sc.w.user("cp", 5_000); sc.w.deposit(cp, 4_000).unwrap();
    let whale = sc.w.user("whale", 5_000);
    let wrec = Keypair::new(); sc.w.alloc_at(wrec.pubkey(), &e.pv, PV_RECEIPT_SIZE); let mut wfirst = true;
    for (i, a) in [(0usize, 200_000_000u64), (1, 100_000_000), (2, 90_000_000), (3, 60_000_000)] { let (h, c) = x.hs[i]; e.deposit(&mut sc.w, &h, c, a + r.n(999), 0).unwrap_or_else(|f| panic!("dep {f}")); }
    let tot0 = e.total_tokens(&sc.w);
    let mut fed = [0u64; 12]; let mut worst = 0i64; let mut refused = 0;
    for step in 0..70 {
        let before = share_vals(sc, &e, &x);
        let w0: Vec<u64> = x.hs.iter().map(|h| sc.w.wallet_usdc(h.0.u)).collect();
        let s0 = e.snap(&sc.w);
        let mut actor: Option<usize> = None; let mut price = false; let k = r.n(12) as usize; let mut ok = false;
        match k {
            0 => { let c = e.vault_cap(&sc.w); let d = 1 + r.n(c / 6); e.loss(&mut sc.w, cp, d); price = true; ok = true }
            1 => { let d = 1 + r.n(50_000_000); if sc.w.capital(cp) > d { e.gain(&mut sc.w, cp, d); price = true; ok = true } }
            2 => { let i = r.n(4) as usize; let (h, c) = x.hs[i]; actor = Some(i); let a = 1 + r.n(80_000_000); ok = e.deposit(&mut sc.w, &h, c, a, 0).is_ok() }
            3 | 4 => { let i = r.n(4) as usize; let (h, c) = x.hs[i]; let b = sc.w.tok_balance(&h.tok_of(c)); if b > 3 { actor = Some(i); let n = if r.n(6) == 0 { 1 + r.n(3) } else { b / (1 + r.n(5)) }; if let Ok(t) = e.request_exit(&mut sc.w, &h, c, n) { x.tk.push((i, t, 0)); ok = true } } }
            5 => { let n = 1 + r.n(14); let s = sc.w.slot() + n; sc.w.set_slot(s); ok = true; let q = e.launch(&mut sc.w); sc.expect("there is no batch (1117)", code(&q) == Some(1117), format!("seed {seed} {:?}", code(&q))); }
            6 => { if !x.tk.is_empty() { let i = r.n(x.tk.len() as u64) as usize; let o = x.tk[i].0; actor = Some(o); let t = &x.tk[i].1; let kt = e.ticket_state(&sc.w, &t.addr()).unwrap();
                let early = sc.w.slot() < kt.request_slot + 6; if early && r.n(2) == 0 { let q = e.complete(&mut sc.w, t, true, None); sc.expect("not before the wait is over (1012)", code(&q) == Some(1012), format!("seed {seed} {:?}", code(&q))); }
                e.to_ripe(&mut sc.w, t); let s = e.snap(&sc.w); let b0 = sc.w.wallet_usdc(x.hs[o].0.u);
                let part = if r.n(3) == 0 { Some(1 + kt.shares / 2) } else { None }; let q = e.complete(&mut sc.w, t, true, part);
                if q.is_ok() { ok = true; let sh = part.unwrap_or(kt.shares).min(kt.shares); let (cv, tot) = if kt.cls == CLASS_SENIOR { (s.nav.min(s.cfg.senior_claim), s.cfg.senior_shares) } else { (s.nav - s.nav.min(s.cfg.senior_claim), s.cfg.junior_shares) };
                    let v = sh as u128 * cv as u128 / tot as u128; let want = (v * s.pv_total as u128 / s.cap as u128 * s.cap as u128 / s.pv_total as u128) as u64; let got = sc.w.wallet_usdc(x.hs[o].0.u) - b0; sc.expect("payout = the class value of the shares, in whole vault shares", got == want, format!("seed {seed} {got} {want}")); }
                else { refused += 1; sc.expect("refused only for the seniors' cover, or a part worth nothing", kt.cls == CLASS_JUNIOR && code(&q) == Some(1007) || part.is_some() && code(&q) == Some(1016), format!("seed {seed} {:?}", code(&q))); } } }
            7 => { if !x.tk.is_empty() { let i = r.n(x.tk.len() as u64) as usize; e.to_ripe(&mut sc.w, &x.tk[i].1); let q = e.complete(&mut sc.w, &x.tk[i].1, false, None); sc.expect("nobody else can pay a ticket out", q.is_err(), format!("seed {seed}")); let q = e.close_batch(&mut sc.w); sc.expect("nothing to close", q.is_err(), format!("seed {seed}")); } }
            8 => { if !x.tk.is_empty() { let i = r.n(x.tk.len() as u64) as usize; actor = Some(x.tk[i].0); ok = e.cancel_exit(&mut sc.w, &x.tk[i].1).is_ok() } }
            9 => { for (_, t, _) in &x.tk { let q = e.materialize(&mut sc.w, t); sc.expect("nothing to materialise", q.is_err(), format!("seed {seed}")); } }
            10 => { let us = &sc.w.users[whale.0]; let mut d = vec![2u8]; let a = 1_000_000 + r.n(400_000_000); d.extend_from_slice(&a.to_le_bytes());
                let mut acc = pv_deposit_tail(e.vault, wrec.pubkey(), wfirst, us.kp.pubkey(), us.tok, sc.w.dex, e.vault_pfl, sc.w.mint, sc.w.vault, sc.w.core); acc[2].is_signer = true;
                let ix = Instruction { program_id: e.pv, accounts: acc, data: d }; let u = us.kp.insecure_clone(); let q = if wfirst { sc.w.send_as(&[ix], &[&u, &wrec]) } else { sc.w.send_as(&[ix], &[&u]) }; if q.is_ok() { wfirst = false; ok = true } }
            _ => { if !wfirst { sc.w.warp(1); let sh = sc.w.read_u64(&wrec.pubkey(), PVREC_SHARES); let us = &sc.w.users[whale.0]; let mut d = vec![if r.n(4) == 0 { 5u8 } else { 3u8 }]; d.extend_from_slice(&(1 + r.n(sh.max(2) - 1)).to_le_bytes());
                let mut acc = if d[0] == 3 { pv_withdraw_tail(e.vault, wrec.pubkey(), us.kp.pubkey(), us.tok, sc.w.dex, e.vault_pfl, e.vault_auth, sc.w.mint, sc.w.vault, sc.w.core) } else { pv_request_tail(e.vault, wrec.pubkey(), us.kp.pubkey(), e.vault_pfl, sc.w.core) }; acc[2] = sg(us.kp.pubkey());
                let u = us.kp.insecure_clone(); ok = sc.w.send_as(&[Instruction { program_id: e.pv, accounts: acc, data: d }], &[&u]).is_ok() } }
        }
        if ok { fed[k] += 1; }
        let _ = e.sync(&mut sc.w, false);
        x.tk.retain(|(_, t, _)| e.ticket_state(&sc.w, &t.addr()).is_some());
        let after = share_vals(sc, &e, &x); let s1 = e.snap(&sc.w);
        for i in 0..4 {
            let paid = sc.w.wallet_usdc(x.hs[i].0.u) as i64 - w0[i] as i64;
            let d = after[i] as i64 + paid - before[i] as i64;
            if !price { let lim = 12; worst = worst.min(d); // junior classes can also take the rounding gain, never lose real money
                if actor != Some(i) { sc.expect("no action of others moves a holder's value", (-lim..=lim).contains(&d), format!("seed {seed} step {step} op {k} holder {i}: {d} ({} -> {})", before[i], after[i])); }
                else { sc.expect("an action never gives its own actor money", d <= lim, format!("seed {seed} step {step} op {k} holder {i}: +{d}")); sc.expect("nor takes more than rounding", d >= -lim, format!("seed {seed} step {step} op {k} holder {i}: {d}")); } }
        }
        if price && k == 0 && s1.nav >= s1.cfg.senior_claim { sc.expect("junior takes the loss first", s1.senior_value() >= s0.senior_value(), format!("seed {seed} step {step}")); }
        let tv = s1.cfg.tkt_pv as u128 * s1.cap as u128 / s1.pv_total as u128;
        sc.expect("claims covered by the tranche's vault shares", s1.nav as u128 + tv <= s1.rec_shares as u128 * s1.cap as u128 / s1.pv_total as u128, format!("seed {seed}"));
        sc.expect("no vault queue", s1.rec_pending == 0 && s1.cfg.pv_queued == 0 && s1.rec_shares == s1.cfg.rec_exp, format!("seed {seed}"));
    }
    // everybody holding a ticket can finish, each at once and in any order; a junior held by the cover rule can cancel
    for (_, t, _) in &x.tk { let k = e.ticket_state(&sc.w, &t.addr()).unwrap(); e.to_ripe(&mut sc.w, t); sc.w.warp(1); let q = e.complete(&mut sc.w, t, true, None);
        if q.is_err() { sc.expect("only the seniors' cover can refuse", k.cls == CLASS_JUNIOR && code(&q) == Some(1007), format!("seed {seed} cls {} {:?}", k.cls, code(&q))); let q = e.cancel_exit(&mut sc.w, t); sc.expect("then the junior can cancel", q.is_ok(), format!("seed {seed} {:?}", code(&q))); } }
    sc.expect("tokens conserved", e.total_tokens(&sc.w) == tot0, format!("seed {seed}"));
    println!("WF seed {seed} landed {fed:?} worst {worst} refused for cover {refused}");
}
fn spread(n: u64, f: impl Fn(u64) + Sync) { let f = &f; std::thread::scope(|s| for w in 0..6u64 { s.spawn(move || for i in (w..n).step_by(6) { f(i) }); }); }
fn runs() -> u64 { std::env::var("N").ok().and_then(|v| v.parse().ok()).unwrap_or(40) }
#[test] fn addon_earn_e10_waterfall_random() { spread(runs(), |i| { let id: &'static str = Box::leak(format!("addon-earn-e10-{i}").into_boxed_str()); run(id, file!(), Expect::Pass, NEEDS, |sc| waterfall(sc, i + 1)); }) }
