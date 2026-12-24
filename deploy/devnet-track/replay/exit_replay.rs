//! exit_replay SNAP.tsv PROGRAMS.tsv OLD_DIR NEW_DIR MIGRATOR.so : can everybody still get out, on the real devnet accounts?
//! Written by the risk seat of council 2026-12-23-track-devnet-upgrade-r1; trades on real positions and the exit code added later.
//! Every script runs on the old programs, after each single step of the cutover, begun on old and finished on new, and
//! begun on new, rolled back and finished on old. The result, the payout and the watched accounts must be the same.
//! Prices are set fresh. Signature checks are off, so real owners can "sign".
use litesvm::LiteSVM;
use live_svm::{live_svm, Net};
use scenario_harness::addons::{buffertranche as bt, earn};
use scenario_harness::core::*;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::collections::{BTreeMap, HashMap};
use std::str::FromStr;

const AUTH: &str = "D7nJbvUtW5hpWkUHY2qf4Xb69WLG72bUkoNjparfeYMm";
fn u(b: &[u8], o: usize) -> u64 { u64::from_le_bytes(b[o..o + 8].try_into().unwrap()) }
fn pk(b: &[u8], o: usize) -> Address { Address::new_from_array(b[o..o + 32].try_into().unwrap()) }
fn unhex(s: &str) -> Vec<u8> { if s == "-" { vec![] } else { (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect() } }
fn w_(k: Address, s: bool) -> AccountMeta { AccountMeta::new(k, s) }
fn r_(k: Address, s: bool) -> AccountMeta { AccountMeta::new_readonly(k, s) }

type Snap = Vec<(Address, Address, u64, String, Vec<u8>)>;
/// snapshot program name -> ELF file name in the harness ELF directories
const ELF: &[(&str, &str)] = &[
    ("percolator", "core_percolator"), ("oracle_adapter", "core_oracle_adapter"), ("reward_module", "core_reward_module"),
    ("insurance_module", "core_insurance_module"), ("oracle_amm_matcher", "core_oracle_amm_matcher"), ("percolator_vault", "core_percolator_vault"),
    ("launcher", "launcher"), ("feed_relay", "feed_relay"), ("risk_controller", "risk_controller_optb"),
    ("position_custody", "position_custody"), ("earn_tranche", "earn_tranche"), ("buffer_tranche", "buffer_tranche"),
];

struct W { svm: LiteSVM, payer: Address }
impl W {
    fn new(snap: &Snap, slot: u64, time: i64) -> W {
        let mut svm = live_svm(Net::Devnet).with_sigverify(false).with_blockhash_check(false);
        let payer = Keypair::new().pubkey();
        svm.airdrop(&payer, 1_000_000_000_000).unwrap();
        svm.airdrop(&Address::from_str(AUTH).unwrap(), 1_000_000_000_000).unwrap();
        for (k, owner, lam, _, data) in snap {
            svm.set_account(*k, Account { lamports: *lam, data: data.clone(), owner: *owner, executable: false, rent_epoch: u64::MAX }).unwrap();
        }
        let mut c: Clock = svm.get_sysvar();
        c.slot = slot; c.unix_timestamp = time;
        svm.set_sysvar(&c);
        W { svm, payer }
    }
    fn send(&mut self, ixs: &[Instruction]) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let msg = Message::new(ixs, Some(&self.payer));
        let n = msg.header.num_required_signatures as usize;
        let mut tx = Transaction::new_unsigned(msg);
        // distinct dummy signatures: LiteSVM rejects a repeated signature as AlreadyProcessed
        tx.signatures = (0..n).map(|_| { let k = Keypair::new(); k.sign_message(k.pubkey().as_ref()) }).collect();
        match self.svm.send_transaction(tx) {
            Ok(m) => Ok(m.compute_units_consumed),
            Err(e) => Err(format!("{:?}", e.err)),
        }
    }
    fn data(&self, k: &Address) -> Vec<u8> { self.svm.get_account(k).map(|a| a.data).unwrap_or_default() }
    fn set_slot(&mut self, d: u64) { let mut c: Clock = self.svm.get_sysvar(); c.slot += d; c.unix_timestamp += (d * 2 / 5) as i64; self.svm.set_sysvar(&c); }
    fn tok(&mut self, mint: &Address, owner: &Address, amt: u64) -> Address {
        let k = Keypair::new().pubkey();
        let mut d = vec![0u8; 165];
        d[..32].copy_from_slice(mint.as_ref()); d[32..64].copy_from_slice(owner.as_ref()); d[64..72].copy_from_slice(&amt.to_le_bytes()); d[108] = 1;
        self.svm.set_account(k, Account { lamports: 10_000_000, data: d, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: u64::MAX }).unwrap();
        k
    }
}


fn main() {
    let a: Vec<String> = std::env::args().collect(); // SNAP PROGRAMS OLD NEW MIG
    let (mut snap, mut slot, mut time): (Snap, u64, i64) = (vec![], 0, 0);
    for l in std::fs::read_to_string(&a[1]).unwrap().lines() {
        let f: Vec<&str> = l.split('\t').collect();
        if f[0] == "slot" { slot = f[1].parse().unwrap(); time = f[2].parse().unwrap(); continue; }
        snap.push((Address::from_str(f[0]).unwrap(), Address::from_str(f[1]).unwrap(), f[2].parse().unwrap(), f[3].into(), unhex(f[4])));
    }
    let pid: HashMap<String, Address> = std::fs::read_to_string(&a[2]).unwrap().lines().map(|l| { let (n, p) = l.split_once('\t').unwrap(); (n.to_string(), Address::from_str(p).unwrap()) }).collect();
    let find = |dir: &str, f: &str| std::fs::read(format!("{dir}/{f}.so")).unwrap();
    for x in snap.iter_mut() { if x.3 == "percolator" && x.4.len() == MKT_SIZE { x.4[MKT_LAST_ORACLE_SLOT..MKT_LAST_ORACLE_SLOT + 8].copy_from_slice(&slot.to_le_bytes()); } }
    let have: std::collections::HashSet<Address> = snap.iter().map(|x| x.0).collect();
    for (_, _, _, p, d) in snap.clone() { if p == "percolator" && d.len() == DEX_SIZE { let v = pk(&d, 40); if !have.contains(&v) {
        let mut t = vec![0u8; 165]; t[..32].copy_from_slice(&d[8..40]); t[32..64].copy_from_slice(v.as_ref()); t[64..72].copy_from_slice(&d[DEX_VAULT_BALANCE..DEX_VAULT_BALANCE + 8]); t[108] = 1;
        snap.push((v, TOKEN_PROGRAM_ID, 10_000_000, "made".into(), t)); } } }
    let by: HashMap<Address, Vec<u8>> = snap.iter().map(|x| (x.0, x.4.clone())).collect();
    let dexinfo = |dex: &Address| { let d = &by[dex]; (pk(d, 8), pk(d, 40)) };
    let (core, im, bp, et, pv) = (pid["percolator"], pid["insurance_module"], pid["buffer_tranche"], pid["earn_tranche"], pid["percolator_vault"]);
    let vaults: Vec<Address> = snap.iter().filter(|x| x.3 == "percolator_vault" && x.4.len() == 304).map(|x| x.0).collect();
    let auth = Address::from_str(AUTH).unwrap(); let mig = std::fs::read(&a[5]).unwrap();
    let resize = |w: &mut W, op: u8| { if vaults.is_empty() { return; } /* already upgraded: nothing to migrate */ w.svm.add_program(pv, &mig).unwrap(); let mut ix: Vec<Instruction> = vec![];
        if op == 0 { for v in &vaults { let mut d = vec![2u8, 0, 0, 0]; d.extend(200_000u64.to_le_bytes()); ix.push(Instruction { program_id: SYSTEM_PROGRAM_ID, accounts: vec![w_(w.payer, true), w_(*v, false)], data: d }); } }
        ix.push(Instruction { program_id: pv, data: vec![op], accounts: std::iter::once(r_(auth, true)).chain(vaults.iter().map(|v| w_(*v, false))).collect() }); w.send(&ix).unwrap(); };
    // cutover order; stage k = the first k programs are new
    let order = ["buffer_tranche", "percolator", "oracle_adapter", "oracle_amm_matcher", "insurance_module", "reward_module", "percolator_vault", "earn_tranche", "launcher", "risk_controller", "feed_relay", "position_custody"];
    let elf: HashMap<&str, &str> = ELF.iter().cloned().collect();
    let set = |w: &mut W, n: &str, new: bool| { if n == "percolator_vault" { resize(w, if new { 0 } else { 1 }); } w.svm.add_program(pid[n], &find(if new { &a[4] } else { &a[3] }, elf[n])).unwrap(); };
    let world = |k: usize| { let mut w = W::new(&snap, slot, time); for (n, f) in ELF { w.svm.add_program(pid[*n], &find(&a[3], f)).unwrap(); } for n in &order[..k] { set(&mut w, n, true); } w };
    let clone = |w: &W| W { svm: w.svm.clone(), payer: w.payer };
    let bal = |w: &W, t: &Address| u(&w.data(t), 64);
    // a script: (name, first part, second part); first runs on world A, then the world moves to B, then second runs. Returns text + payout
    type Step = Box<dyn Fn(&mut W, &mut Vec<Address>) -> (u64, Vec<Instruction>)>;
    let mut scripts: Vec<(String, Vec<Step>, usize)> = vec![]; // usize: how many steps belong to the first part
    for (k, _, _, p, d) in &snap { let k = *k;
        if p == "buffer_tranche" && d.len() == 104 { let Ok(rc) = bt::parse_tr_receipt(d) else { continue }; if rc.shares == 0 && rc.pending == 0 { continue; }
            let t = bt::parse_tr_cfg(&by[&rc.cfg]).unwrap(); let pd = &by[&t.pool]; let (dex, mint) = (pk(pd, 56), pk(pd, 120)); let (_, dv) = dexinfo(&dex);
            let env = bt::TrEnv { prog: bp, cfg: rc.cfg, staging: t.staging, im_receipt: t.im_receipt, pool: t.pool, dex, market: t.market, mint, dex_vault: dv, im_prog: im, perc_prog: core };
            let own = rc.owner; let del = t.exit_delay;
            let comp = |env: bt::TrEnv, wait: u64| -> Step { Box::new(move |w, pay| { let s = w.tok(&mint, &own, 0); pay.push(s); (wait, vec![bt::ix_complete_exit(&env, k, own, s)]) }) };
            let req = |env: bt::TrEnv| -> Step { Box::new(move |_, _| (0, vec![bt::ix_request_exit(&env, k, own, rc.shares)])) };
            let cn: fn(Address, Address, Address, Address) -> Step = |p, c, k, o| Box::new(move |_, _| (0, vec![bt::ix_cancel_exit(p, c, k, o)]));
            if rc.pending > 0 { scripts.push((format!("BT queued exit {} complete", k), vec![comp(env.clone(), 0)], 0));
                scripts.push((format!("BT queued exit {} cancel, request, complete", k), vec![cn(bp, rc.cfg, k, own), req(env.clone()), comp(env.clone(), del + 1)], 2)); }
            else { scripts.push((format!("BT senior {} request, complete", k), vec![req(env.clone()), comp(env.clone(), del + 1)], 1)); } }
        if p == "buffer_tranche" && d.len() == 480 { let Ok(t) = bt::parse_tr_cfg(d) else { continue }; if t.jv == 0 { continue; } let pd = &by[&t.pool]; let (dex, mint) = (pk(pd, 56), pk(pd, 120)); let (_, dv) = dexinfo(&dex);
            let env = bt::TrEnv { prog: bp, cfg: k, staging: t.staging, im_receipt: t.im_receipt, pool: t.pool, dex, market: t.market, mint, dex_vault: dv, im_prog: im, perc_prog: core }; let amt = t.jv / 10; let j = t.juniors;
            println!("tranche {k} sv {} jv {} delay {} jpend {}", t.sv, t.jv, t.exit_delay, t.j_pending);
            scripts.push((format!("BT junior {} notice, withdraw 10%", k), vec![Box::new(move |_, _| (0, vec![bt::ix_junior_notice(bp, k, j, amt)])), Box::new(move |w, pay| { let s = w.tok(&mint, &j, 0); pay.push(s); (t.exit_delay + 1, vec![bt::ix_junior_withdraw(&env, j, s, amt)]) })], 1)); }
        if p == "earn_tranche" && d.len() == 128 { let Some(tk) = earn::parse_ticket(d) else { continue }; let e = earn::parse_cfg(&by[&tk.cfg]).unwrap(); let c = tk.cfg; let (_, dv) = dexinfo(&e.dex); let pda = earn::derive_tranche_pda(&et, &c).0; let va = earn::derive_vault_authority(&pv, &e.pv_vault).0;
            println!("ticket {k} {tk:?}\n   cfg v{} batch_active {} unlock {} elig {} seq {} grp_s {} grp_j {} pv_queued {} pend_s {} pend_j {} every {} win {} vault {}", e.version, e.batch_active, e.batch_unlock, e.batch_eligible, e.batch_launch_seq, e.grp_seq_s, e.grp_seq_j, e.pv_queued, e.pend_s, e.pend_j, e.launch_every, e.launch_window, e.pv_vault);
            let sm = if tk.cls == 0 { e.senior_mint } else { e.junior_mint }; let own = tk.owner; let delay = u(&by[&e.pv_vault], 264);
            let e1 = e.clone(); let comp = move |wait: u64| -> Step { let e = e1.clone(); Box::new(move |w, pay| { let s = w.tok(&e.quote_mint, &own, 0); pay.push(s); (wait, vec![earn::ix_complete_exit(et, c, k, own, true, sm, e.pv_program, earn::pv_withdraw_tail(e.pv_vault, e.pv_receipt, pda, s, e.dex, e.pv_portfolio, va, e.quote_mint, dv, core), None)]) }) };
            let e2 = e.clone(); let launch = move || -> Step { let e = e2.clone(); Box::new(move |w, _| { let c0: Clock = w.svm.get_sysvar(); let mut s = c0.slot + 1; while e.launch_every > 0 && s % e.launch_every >= e.launch_window.max(1) { s += 1; }
                (s - c0.slot, vec![earn::ix_sync(et, c, e.senior_mint, e.junior_mint, e.pv_vault, e.pv_receipt, e.pv_portfolio, core, true, &[]), earn::ix_launch_batch(et, c, e.senior_mint, e.junior_mint, e.pv_program, earn::pv_request_tail(e.pv_vault, e.pv_receipt, pda, e.pv_portfolio, core))]) }) };
            let e3 = e.clone(); let close = move || -> Step { let e = e3.clone(); Box::new(move |_, _| (0, vec![earn::ix_close_batch(et, c, e.pv_program, e.pv_vault, e.pv_receipt, pda, e.pv_portfolio)])) };
            let jm = e.junior_mint; let _ = jm;
            scripts.push((format!("Earn ticket {} complete", k), vec![comp(0)], 0));
            scripts.push((format!("Earn ticket {} complete, close batch", k), vec![comp(0), close()], 1));
            scripts.push((format!("Earn ticket {} launch, complete", k), vec![launch(), comp(delay + 1)], 1));
            scripts.push((format!("Earn ticket {} cancel", k), vec![Box::new(move |w, pay| { let s = w.tok(&sm, &own, 0); pay.push(s); (0, vec![earn::ix_cancel_exit(et, c, k, own, sm, s, pda)]) })], 0)); }
        // a NEW earn depositor of every live tranche: deposit, ask, launch, complete
        if p == "earn_tranche" && d.len() == 768 { let Ok(e) = earn::parse_cfg(d) else { continue }; if !by.contains_key(&e.pv_vault) { continue; } let (_, dv) = dexinfo(&e.dex); let pda = earn::derive_tranche_pda(&et, &k).0; let va = earn::derive_vault_authority(&pv, &e.pv_vault).0; let delay = u(&by[&e.pv_vault], 264);
            let user = Keypair::new().pubkey(); let st = Keypair::new().pubkey(); let tkt = Keypair::new().pubkey(); let e = std::rc::Rc::new(e);
            let (e1, e2, e3, e4) = (e.clone(), e.clone(), e.clone(), e.clone());
            scripts.push((format!("Earn new senior in {}: deposit, request, launch, complete", k), vec![
                Box::new(move |w, _| { let e = &e1; let t = w.tok(&e.quote_mint, &user, 5_000_000); let x = w.tok(&e.senior_mint, &user, 0); let ac = w.svm.get_account(&x).unwrap(); w.svm.set_account(st, ac).unwrap(); let mut v = vec![earn::ix_sync(et, k, e.senior_mint, e.junior_mint, e.pv_vault, e.pv_receipt, e.pv_portfolio, core, true, &[])];
                    v.extend(earn::ix_deposit(et, k, user, t, e.senior_mint, st, e.pv_program, pda, earn::pv_deposit_tail(e.pv_vault, e.pv_receipt, false, pda, t, e.dex, e.pv_portfolio, e.quote_mint, dv, core), 0, 5_000_000, 0)); (0, v) }),
                Box::new(move |w, _| { let sh = u(&w.data(&st), 64); w.svm.set_account(tkt, Account { lamports: 10_000_000, data: vec![0; 128], owner: et, executable: false, rent_epoch: u64::MAX }).unwrap(); (1, vec![earn::ix_request_exit(et, k, tkt, user, st, e2.senior_mint, 0, sh, None)]) }),
                Box::new(move |w, _| { let e = &e3; let c0: Clock = w.svm.get_sysvar(); let mut s = c0.slot + 1; while e.launch_every > 0 && s % e.launch_every >= e.launch_window.max(1) { s += 1; } (s - c0.slot, vec![earn::ix_sync(et, k, e.senior_mint, e.junior_mint, e.pv_vault, e.pv_receipt, e.pv_portfolio, core, true, &[]), earn::ix_launch_batch(et, k, e.senior_mint, e.junior_mint, e.pv_program, earn::pv_request_tail(e.pv_vault, e.pv_receipt, pda, e.pv_portfolio, core))]) }),
                Box::new(move |w, pay| { let e = &e4; let s = w.tok(&e.quote_mint, &user, 0); pay.push(s); (delay + 1, vec![earn::ix_complete_exit(et, k, tkt, user, true, e.senior_mint, e.pv_program, earn::pv_withdraw_tail(e.pv_vault, e.pv_receipt, pda, s, e.dex, e.pv_portfolio, va, e.quote_mint, dv, core), None)]) }),
            ], 3)); }
    }
    for (k, _, _, p, d) in &snap { let k = *k; if p != "insurance_module" || d.len() != 168 || u(d, 152) == 0 { continue; } let (dex, mkt, mint, delay) = (pk(d, 56), pk(d, 88), pk(d, 120), u(d, 152)); if !by.contains_key(&dex) { continue; } let (_, dv) = dexinfo(&dex);
        let (o, rc) = (Keypair::new().pubkey(), Keypair::new().pubkey());
        let deal = move |op: u8, n: u64, t: Address| { let mut da = vec![op]; da.extend(n.to_le_bytes()); if op == 1 { da.extend(0u64.to_le_bytes()); } Instruction { program_id: im, data: da, accounts: vec![w_(k, false), w_(rc, op == 1), r_(o, true), w_(dex, false), w_(mkt, false), w_(t, false), r_(mint, false), w_(dv, false), r_(TOKEN_PROGRAM_ID, false), r_(core, false)] } };
        scripts.push((format!("INS queued pool {k} deposit, request, withdraw"), vec![
            Box::new(move |w, _| { w.svm.set_account(rc, Account { lamports: 10_000_000, data: vec![0; 136], owner: im, executable: false, rent_epoch: u64::MAX }).unwrap(); let t = w.tok(&mint, &o, 5_000_000); (0, vec![deal(1, 5_000_000, t)]) }),
            Box::new(move |w, _| { let n = u(&w.data(&rc), 8); let mut da = vec![4u8]; da.extend(n.to_le_bytes()); (0, vec![Instruction { program_id: im, data: da, accounts: vec![r_(k, false), w_(rc, false), r_(o, true), r_(mkt, false)] }]) }),
            Box::new(move |w, pay| { let n = u(&w.data(&rc), 8); let t = w.tok(&mint, &o, 0); pay.push(t); (delay + 1, vec![deal(2, n, t)]) })], 2)); }
    // the insurance and vault receipts that exist now, with everything they hold
    for (k, _, _, p, d) in &snap { let k = *k; if p != "insurance_module" || d.len() != 136 || u(d, 0) as u32 == 0 || u(d, 8) == 0 { continue; } let (pool, own, sh) = (pk(d, 16), pk(d, 48), u(d, 8)); let pd = &by[&pool]; let (dex, mkt, mint) = (pk(pd, 56), pk(pd, 88), pk(pd, 120)); let (_, dv) = dexinfo(&dex); let delay = u(pd, 152).max(u(pd, 8));
        let wd = move |wait: u64| -> Step { Box::new(move |w, pay| { let t = w.tok(&mint, &own, 0); pay.push(t); let mut da = vec![2u8]; da.extend(sh.to_le_bytes()); (wait, vec![Instruction { program_id: im, data: da, accounts: vec![w_(pool, false), w_(k, false), r_(own, true), w_(dex, false), w_(mkt, false), w_(t, false), r_(mint, false), w_(dv, false), r_(TOKEN_PROGRAM_ID, false), r_(core, false)] }]) }) };
        let req: Step = Box::new(move |_, _| { let mut da = vec![4u8]; da.extend(sh.to_le_bytes()); (0, vec![Instruction { program_id: im, data: da, accounts: vec![r_(pool, false), w_(k, false), r_(own, true), r_(mkt, false)] }]) });
        scripts.push((format!("INS receipt {k} withdraw now"), vec![wd(0)], 0)); scripts.push((format!("INS receipt {k} request, withdraw"), vec![req, wd(delay + 1)], 1)); }
    for (k, _, _, p, d) in &snap { let k = *k; if p != "percolator_vault" || d.len() != 152 || u(d, 0) as u32 == 0 || u(d, 72) + u(d, 88) == 0 { continue; } let (vault, own, sh, pend) = (pk(d, 8), pk(d, 40), u(d, 72), u(d, 88)); let vd = &by[&vault]; let (dex, pfl, delay) = (pk(vd, 40), pk(vd, 72), u(vd, 264)); let (mint, dv) = dexinfo(&dex); let va = earn::derive_vault_authority(&pv, &vault).0;
        let wd = move |n: u64, wait: u64| -> Step { Box::new(move |w, pay| { let t = w.tok(&mint, &own, 0); pay.push(t); let mut da = vec![3u8]; da.extend(n.to_le_bytes()); (wait, vec![Instruction { program_id: pv, data: da, accounts: vec![w_(vault, false), w_(k, false), w_(own, true), w_(t, false), w_(dex, false), w_(pfl, false), r_(va, false), r_(mint, false), w_(dv, false), r_(TOKEN_PROGRAM_ID, false), r_(core, false)] }]) }) };
        let req = move |n: u64| -> Step { Box::new(move |_, _| { let mut da = vec![5u8]; da.extend(n.to_le_bytes()); (0, vec![Instruction { program_id: pv, data: da, accounts: vec![w_(vault, false), w_(k, false), r_(own, true), r_(pfl, false), r_(core, false)] }]) }) };
        let can = move || -> Step { Box::new(move |_, _| (0, vec![Instruction { program_id: pv, data: vec![6], accounts: vec![w_(vault, false), w_(k, false), r_(own, true)] }])) };
        if pend > 0 { scripts.push((format!("VAULT receipt {k} complete the queued {pend}"), vec![wd(pend, delay + 1)], 0)); scripts.push((format!("VAULT receipt {k} cancel the queued exit, request, withdraw"), vec![can(), req(pend), wd(pend, delay + 1)], 2)); }
        else { let n = sh / 10; scripts.push((format!("VAULT receipt {k} request, withdraw {n}"), vec![req(n), wd(n, delay + 1)], 1)); scripts.push((format!("VAULT receipt {k} request, cancel, request, withdraw all"), vec![req(n), can(), req(sh), wd(sh, delay + 1)], 3)); } }
    // a real long and a real short of every market trade a little more with each other, trade it back, and the long takes money out
    let legs = |d: &[u8]| -> Vec<(Address, u8)> { (0..MAX_LEGS).filter(|i| { let b = LEG_HEADER + i * LEG_STRIDE; d[b] != 0 && d[b + 1] != 0 }).map(|i| (pk(d, LEG_HEADER + i * LEG_STRIDE + 16), d[LEG_HEADER + i * LEG_STRIDE + LEG_SIDE])).collect() };
    let mut watch: HashMap<String, Vec<Address>> = HashMap::new();
    let pfls: Vec<(Address, Vec<(Address, u8)>)> = snap.iter().filter(|x| x.3 == "percolator" && x.4.len() == PFL_SIZE && u(&x.4, 0) as u32 != 0).map(|x| (x.0, legs(&x.4))).collect();
    for (m, _, _, p, d) in &snap { let m = *m; if p != "percolator" || d.len() != MKT_SIZE { continue; }
        let side = |s: u8| pfls.iter().filter(|(k, l)| l.contains(&(m, s)) && u(&by[k], PFL_CAPITAL) > 2_000_000).map(|x| x.0).max_by_key(|k| u(&by[k], PFL_CAPITAL));
        let sides: std::collections::BTreeSet<u8> = pfls.iter().flat_map(|(_, l)| l.iter().filter(|x| x.0 == m).map(|x| x.1)).collect(); if sides.len() != 2 { continue; }
        let v: Vec<u8> = sides.into_iter().collect(); let (Some(l), Some(s)) = (side(v[0]), side(v[1])) else { println!("note: market {m} has no pair with free money"); continue };
        let dex = pk(&by[&l], 24); if pk(&by[&s], 24) != dex || !by.contains_key(&dex) { continue; } let (mint, dv) = dexinfo(&dex); let (lo, so) = (pk(&by[&l], 56), pk(&by[&s], 56));
        let (ll, sl) = (legs(&by[&l]), legs(&by[&s])); let qty = (20_000_000u128 * 1_000_000 / u(d, MKT_MARK_PRICE).max(1) as u128 / 10).max(1) as u64;
        let tr = move |buy: (Address, Address), sell: (Address, Address), mode: u8| -> Step { let (ll, sl) = (ll.clone(), sl.clone()); Box::new(move |_, _| {
            let mut v: Vec<Instruction> = ll.iter().map(|x| ix_refresh_leg(core, dex, x.0, l, false)).chain(sl.iter().map(|x| ix_refresh_leg(core, dex, x.0, s, false))).collect();
            let mut t = ix_trade(core, dex, m, buy.0, buy.1, sell.0, sell.1, mode, qty, 0); let mut o: Vec<Address> = ll.iter().chain(sl.iter()).map(|x| x.0).filter(|x| *x != m).collect(); o.sort(); o.dedup(); t.accounts.extend(o.iter().map(|x| r_(*x, false))); v.push(t); (0, v) }) };
        let l3 = legs(&by[&l]); let n = format!("Core pair in market {m}: open, close, withdraw"); watch.insert(n.clone(), vec![l, s, m, dex]);
        scripts.push((n, vec![tr((l, lo), (s, so), 4), tr((s, so), (l, lo), 4), Box::new(move |w, pay| { let t = w.tok(&mint, &lo, 0); pay.push(t); let mut v: Vec<Instruction> = l3.iter().map(|x| ix_refresh_leg(core, dex, x.0, l, false)).collect(); let mut i = ix_collateral(core, dex, l, lo, t, mint, dv, 1_000_000, true); i.accounts.extend(l3.iter().map(|x| r_(x.0, false))); v.push(i); (0, v) })], 1)); }
    let run = |name: &str, base: &W, st: &[Step], split: usize, mv: Option<&dyn Fn(&mut W)>| -> String { let mut w = clone(base); let mut pay = vec![]; let mut r = String::new();
        for (i, f) in st.iter().enumerate() { if i == split { if let Some(m) = mv { m(&mut w); } } let (d, ixs) = f(&mut w, &mut pay); if d > 0 { w.set_slot(d); } match w.send(&ixs) { Ok(_) => r += "ok ", Err(e) => { r += &e.replace("InstructionError", ""); break; } } }
        let st = watch.get(name).map(|k| { use std::hash::{Hash, Hasher}; let mut h = std::collections::hash_map::DefaultHasher::new(); for x in k { w.data(x).hash(&mut h); } format!(" state {:08x}", h.finish() as u32) }).unwrap_or_default();
        format!("{} paid {}{st}", r.trim(), pay.last().map(|t| bal(&w, t)).unwrap_or(0)) };
    let worlds: Vec<W> = (0..=order.len()).map(|k| world(k)).collect(); let full = order.len();
    for (k, w) in worlds.iter().enumerate() { let l: Vec<usize> = vaults.iter().map(|v| w.data(v).len()).collect(); if k == 6 || k == 7 || k == 0 { println!("control: stage {k} vault sizes {:?}", l); } }
    if !vaults.is_empty() { // control: old BufferTranche with only the new insurance module must fail; and an arm during the rollback
        let c = snap.iter().find(|x| x.3 == "buffer_tranche" && x.4.len() == 480 && x.0.to_string().starts_with("AMPx")).unwrap(); let t = bt::parse_tr_cfg(&c.4).unwrap(); let pd = &by[&t.pool]; let (dex, mint) = (pk(pd, 56), pk(pd, 120)); let (_, dv) = dexinfo(&dex);
        let env = bt::TrEnv { prog: bp, cfg: c.0, staging: t.staging, im_receipt: t.im_receipt, pool: t.pool, dex, market: t.market, mint, dex_vault: dv, im_prog: im, perc_prog: core };
        for (n, prog) in [("old BT + new insurance", "insurance_module"), ("new BT + old insurance", "buffer_tranche")] { let mut w = clone(&worlds[0]); set(&mut w, prog, true); let s = w.tok(&mint, &t.juniors, 5_000_000); println!("control: {n}: junior deposit {:?}", w.send(&[bt::ix_deposit_junior(&env, t.juniors, s, 5_000_000, false)])); }
        let mut w = clone(&worlds[full]); println!("arm race: can-shrink passes now; then one vault arms (epoch 1)"); for n in ["position_custody", "feed_relay", "risk_controller", "launcher", "earn_tranche"] { set(&mut w, n, false); }
        let mut x = w.svm.get_account(&vaults[0]).unwrap(); x.data[304] = 1; w.svm.set_account(vaults[0], x).unwrap(); w.svm.add_program(pv, &mig).unwrap();
        println!("arm race: shrink -> {:?}", w.send(&[Instruction { program_id: pv, data: vec![1], accounts: std::iter::once(r_(auth, true)).chain(vaults.iter().map(|v| w_(*v, false))).collect() }]));
        for (n, st, sp) in &scripts { if n.starts_with("Earn ticket 2EcQ") && n.ends_with("complete") && !n.contains("launch") { println!("arm race: {n} with the migrator left at the vault id: {}", { let mut q = vec![]; let (_, i) = st[0](&mut w, &mut q); let _ = sp; format!("{:?}", w.send(&i)) }); } } }
    // in the middle of the vault step only the migrator is there: kept out, every vault call fails by design
    let (mut diff, mut paid) = (0, 0);
    // Earn v7 takes no deposit into a tranche whose vault has a withdraw delay. Only that result of only that script is not a difference
    let mut closed = 0; let shut = |n: &str, r: &str| n.starts_with("Earn new senior in ") && r == "(2, Custom(1116)) paid 0";
    for (n, st, split) in &scripts { let base = run(n, &worlds[0], st, *split, None); println!("\n{n}\n   old: {base}");
        let mut last = base.clone(); for k in 1..=full { let r = run(n, &worlds[k], st, *split, None); if r != last { println!("   from stage {k} ({}): {r}", order[k - 1]); last = r; } }
        if !base.contains("Custom") && !base.contains("paid 0") { paid += 1; }
        println!("   all new: {last}{}", if last == base { "  = old" } else if shut(n, &last) { closed += 1; "  closed on purpose (1116)" } else { diff += 1; "  DIFFERS" });
        { // begun on old, upgrade in between, finished on new; and begun on new, rolled back, finished on old
            if *split > 0 { let up = run(n, &worlds[0], st, *split, Some(&|w: &mut W| for x in order { set(w, x, true) })); println!("   begun old, finished new: {up}{}", if up == base { "  = old" } else if shut(n, &up) { closed += 1; "  closed on purpose (1116)" } else { diff += 1; "  DIFFERS" }); }
            let back = run(n, &worlds[full], st, *split, Some(&|w: &mut W| for x in order.iter().rev() { set(w, x, false) })); println!("   begun new, rolled back, finished old: {back}{}", if back == base { "  = old" } else if shut(n, &back) { closed += 1; "  closed on purpose (1116)" } else { diff += 1; "  DIFFERS" }); } }
    println!("\nscripts {}, of which {paid} pay out on the old programs; Earn deposits closed on purpose {closed}; differences {diff}", scripts.len());
    std::process::exit(if diff == 0 && paid > 0 { 0 } else { 1 });
}
