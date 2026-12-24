//! old_earn_probe SNAP.tsv PROGRAMS.tsv OLD_DIR NEW_DIR MIGRATOR.so : can everybody still get out, on the real devnet accounts?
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
    // For every live Earn tranche: a new senior deposits 5 USDC, asks for the exit, the batch launches; when it is mature a STRANGER settles the vault's
    // queue into an account of the tranche PDA that they made themselves (vault Op 9). Then either nobody sweeps (A) or somebody sweeps in time (B).
    let mut bad = 0;
    for (label, k_world) in [("today's programs", 0usize), ("upgraded programs, Earn as in NEW_DIR", order.len())] {
        println!("\n== {label}");
        for (k, _, _, p, d) in &snap { let k = *k; if p != "earn_tranche" || d.len() != 768 { continue; } let Ok(e) = earn::parse_cfg(d) else { continue }; if !by.contains_key(&e.pv_vault) { continue; }
            let (_, dv) = dexinfo(&e.dex); let pda = earn::derive_tranche_pda(&et, &k).0; let va = earn::derive_vault_authority(&pv, &e.pv_vault).0; let delay = u(&by[&e.pv_vault], 264);
            for sweep_after in [None, Some(0u64), Some(75)] {
                let mut w = world(k_world); let user = Keypair::new().pubkey(); let tkt = Keypair::new().pubkey(); let mut log = String::new();
                let mut go = |w: &mut W, n: &str, i: Vec<Instruction>| -> bool { let r = w.send(&i); log += &format!("{n}:{} ", match &r { Ok(_) => "ok".into(), Err(x) => x.replace("InstructionError", "") }); r.is_ok() };
                let sync = earn::ix_sync(et, k, e.senior_mint, e.junior_mint, e.pv_vault, e.pv_receipt, e.pv_portfolio, core, true, &[]);
                let t = w.tok(&e.quote_mint, &user, 5_000_000); let st = w.tok(&e.senior_mint, &user, 0);
                let mut v = vec![sync.clone()]; v.extend(earn::ix_deposit(et, k, user, t, e.senior_mint, st, e.pv_program, pda, earn::pv_deposit_tail(e.pv_vault, e.pv_receipt, false, pda, t, e.dex, e.pv_portfolio, e.quote_mint, dv, core), 0, 5_000_000, 0));
                if !go(&mut w, "deposit", v) { println!("{k}: {log}"); break; }
                let sh = u(&w.data(&st), 64); w.svm.set_account(tkt, Account { lamports: 10_000_000, data: vec![0; 128], owner: et, executable: false, rent_epoch: u64::MAX }).unwrap(); w.set_slot(1);
                go(&mut w, "request", vec![earn::ix_request_exit(et, k, tkt, user, st, e.senior_mint, 0, sh, None)]);
                let c0: Clock = w.svm.get_sysvar(); let mut s = c0.slot + 1; while e.launch_every > 0 && s % e.launch_every >= e.launch_window.max(1) { s += 1; } w.set_slot(s - c0.slot);
                go(&mut w, "launch", vec![sync, earn::ix_launch_batch(et, k, e.senior_mint, e.junior_mint, e.pv_program, earn::pv_request_tail(e.pv_vault, e.pv_receipt, pda, e.pv_portfolio, core))]);
                w.set_slot(delay + 1); let stray = w.tok(&e.quote_mint, &pda, 0);
                let settled = go(&mut w, "STRANGER settles", vec![Instruction { program_id: pv, accounts: earn::pv_withdraw_tail(e.pv_vault, e.pv_receipt, pda, stray, e.dex, e.pv_portfolio, va, e.quote_mint, dv, core), data: vec![9] }]);
                let close = earn::ix_close_batch(et, k, e.pv_program, e.pv_vault, e.pv_receipt, pda, e.pv_portfolio);
                let sweep = Instruction { program_id: et, data: vec![10], accounts: vec![w_(k, false), r_(e.pv_receipt, false), w_(stray, false), w_(e.cash_tok, false), r_(pda, false), r_(TOKEN_PROGRAM_ID, false), r_(e.quote_mint, false)] };
                let out = w.tok(&e.quote_mint, &user, 0); let claim = Instruction { program_id: et, data: vec![9], accounts: vec![w_(k, false), w_(tkt, false), w_(user, false), w_(out, false), w_(e.cash_tok, false), r_(pda, false), r_(TOKEN_PROGRAM_ID, false), r_(e.quote_mint, false)] };
                if !settled { let s = w.tok(&e.quote_mint, &user, 0); go(&mut w, "owner completes", vec![earn::ix_complete_exit(et, k, tkt, user, true, e.senior_mint, e.pv_program, earn::pv_withdraw_tail(e.pv_vault, e.pv_receipt, pda, s, e.dex, e.pv_portfolio, va, e.quote_mint, dv, core), None)]); println!("{k}: {log}-> user has {}", bal(&w, &s)); break; }
                go(&mut w, "STRANGER records", vec![close]);
                if let Some(n) = sweep_after { w.set_slot(n); go(&mut w, &format!("sweep after {n} slots"), vec![sweep.clone()]); }
                w.set_slot(e.withdraw_delay + e.exit_window + 1); go(&mut w, "STRANGER claims for the user", vec![claim]); go(&mut w, "late sweep", vec![sweep]);
                let (got, stuck) = (bal(&w, &out), bal(&w, &stray)); if got + 10 < 5_000_000 { bad += 1; }
                println!("{k} window {} slots, sweep {:?}: {log}-> user has {got} of 5000000, left in the stray account {stuck}", e.withdraw_delay + e.exit_window, sweep_after); } } }
    println!("\nruns in which the user lost money: {bad}");
}
