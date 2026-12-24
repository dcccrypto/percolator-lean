//! Before/after replay on the real devnet accounts.
//! devnet_replay SNAP.tsv PROGRAMS.tsv OLD_DIR NEW_DIR MIGRATOR.so OUT.tsv
//! OLD world: snapshot + the ELFs that are on devnet. NEW world: the same snapshot, the vault migration run for real
//! (migrator at the vault id, one tx, then the new vault ELF), and all new ELFs at the same program ids.
//! Every probe runs on a clone of each world; signature checks are off, so real owners can "sign".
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

struct Ctx { pid: HashMap<String, Address>, rows: BTreeMap<String, BTreeMap<String, usize>>, out: String, bad: usize }

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (mut snap, mut slot, mut time): (Snap, u64, i64) = (vec![], 0, 0);
    for l in std::fs::read_to_string(&a[1]).unwrap().lines() {
        let f: Vec<&str> = l.split('\t').collect();
        if f[0] == "slot" { slot = f[1].parse().unwrap(); time = f[2].parse().unwrap(); continue; }
        snap.push((Address::from_str(f[0]).unwrap(), Address::from_str(f[1]).unwrap(), f[2].parse().unwrap(), f[3].into(), unhex(f[4])));
    }
    let pid: HashMap<String, Address> = std::fs::read_to_string(&a[2]).unwrap().lines().map(|l| { let (n, p) = l.split_once('\t').unwrap(); (n.to_string(), Address::from_str(p).unwrap()) }).collect();
    let find = |dir: &str, f: &str| std::fs::read(format!("{dir}/{f}.so")).unwrap_or_else(|e| panic!("{dir}/{f}.so: {e}"));
    // the DEX token vaults are not program accounts: rebuild any that the snapshot lacks from the DEX's own balance
    let have: std::collections::HashSet<Address> = snap.iter().map(|x| x.0).collect();
    let mut made = 0;
    for (k, _, _, p, d) in snap.clone() {
        if p == "percolator" && d.len() == DEX_SIZE {
            let v = pk(&d, 40);
            if !have.contains(&v) {
                let mut t = vec![0u8; 165];
                t[..32].copy_from_slice(&d[8..40]); t[32..64].copy_from_slice(v.as_ref()); t[64..72].copy_from_slice(&d[DEX_VAULT_BALANCE..DEX_VAULT_BALANCE + 8]); t[108] = 1;
                snap.push((v, TOKEN_PROGRAM_ID, 10_000_000, "made".into(), t)); made += 1;
            }
            let _ = k;
        }
    }
    println!("snapshot slot {slot}: {} accounts ({made} DEX token vaults rebuilt from the DEX balance)", snap.len());
    let mut c = Ctx { pid: pid.clone(), rows: BTreeMap::new(), out: String::new(), bad: 0 };

    let load = |w: &mut W, dir: &str, skip_vault: bool| for (n, f) in ELF { if !(skip_vault && *n == "percolator_vault") { w.svm.add_program(pid[*n], &find(dir, f)).unwrap(); } };
    let mk_old = || { let mut w = W::new(&snap, slot, time); load(&mut w, &a[3], false); w };
    let vaults: Vec<Address> = snap.iter().filter(|x| x.3 == "percolator_vault" && x.4.len() == 304).map(|x| x.0).collect();
    let pv = pid["percolator_vault"];
    let migrator = std::fs::read(&a[5]).unwrap();
    let mig_ix = |op: u8, auth: Address, sign: bool, vs: &[Address]| Instruction { program_id: pv, data: vec![op], accounts: std::iter::once(r_(auth, sign)).chain(vs.iter().map(|v| w_(*v, false))).collect() };
    let pay = |w: &W, v: &Address, lam: u64| { let mut d = vec![2u8, 0, 0, 0]; d.extend(lam.to_le_bytes()); Instruction { program_id: SYSTEM_PROGRAM_ID, accounts: vec![w_(w.payer, true), w_(*v, false)], data: d } };
    let auth = Address::from_str(AUTH).unwrap();
    // ---- migration (only while devnet still has 304-byte vaults) ----
    let mut w = W::new(&snap, slot, time);
    load(&mut w, &a[4], true);
    let migrate = !vaults.is_empty();
    if !migrate { println!("vaults already have the new size: no migration"); }
    if migrate {
    w.svm.add_program(pv, &migrator).unwrap();
    let before: Vec<Account> = vaults.iter().map(|v| w.svm.get_account(v).unwrap()).collect();
    let need = w.svm.minimum_balance_for_rent_exemption(320);
    let mut chk = |n: &str, ok: bool, d: String| { println!("{} migrate: {n} {d}", if ok { "PASS" } else { "FAIL" }); if !ok { c.bad += 1; } };
    let r = w.send(&[mig_ix(0, auth, true, &vaults)]); chk("no rent top-up is refused by the runtime", r.is_err(), format!("{r:?}"));
    let stranger = w.payer; let r = w.send(&[mig_ix(0, stranger, true, &vaults)]); chk("another signer is refused", matches!(&r, Err(e) if e.contains("Custom(1)")), format!("{r:?}"));
    let r = w.send(&[mig_ix(0, auth, false, &vaults)]); chk("authority without signature is refused", matches!(&r, Err(e) if e.contains("Custom(1)")), format!("{r:?}"));
    let rc = snap.iter().find(|x| x.3 == "percolator_vault" && x.4.len() == 152).unwrap().0;
    let r = w.send(&[mig_ix(0, auth, true, &[rc])]); chk("a receipt is refused", matches!(&r, Err(e) if e.contains("Custom(2)")), format!("{r:?}"));
    let foreign = snap.iter().find(|x| x.3 == "percolator" && x.4.len() == MKT_SIZE).unwrap().0;
    let mut fake = w.svm.get_account(&foreign).unwrap(); let keep = fake.clone(); fake.data = before[0].data.clone(); w.svm.set_account(foreign, fake).unwrap();
    let r = w.send(&[mig_ix(0, auth, true, &[foreign])]); chk("a vault-shaped account of another program is refused", matches!(&r, Err(e) if e.contains("InstructionError(0, IllegalOwner)") || e.contains("InvalidAccountOwner")), format!("{r:?}"));
    w.svm.set_account(foreign, keep).unwrap();
    let odd = Keypair::new().pubkey(); let mut o = before[0].clone(); o.data.truncate(296); o.lamports = 10_000_000; w.svm.set_account(odd, o).unwrap();
    let r = w.send(&[mig_ix(0, auth, true, &[odd])]); chk("any other length is refused", matches!(&r, Err(e) if e.contains("Custom(3)")), format!("{r:?}"));
    let r = w.send(&[mig_ix(2, auth, true, &vaults)]); chk("an unknown op is refused", matches!(&r, Err(e) if e.contains("InvalidInstructionData")), format!("{r:?}"));
    let mut ro = mig_ix(0, auth, true, &vaults[..1]); ro.accounts[1].is_writable = false; let r = w.send(&[pay(&w, &payer_only(&vaults), 0), ro]); chk("a read-only vault is refused", matches!(&r, Err(e) if e.contains("InstructionError(1, InvalidAccountData)")), format!("{r:?}"));
    chk("nothing changed so far", vaults.iter().zip(&before).all(|(v, b)| w.data(v) == b.data), String::new());
    let mut ixs: Vec<Instruction> = vaults.iter().zip(&before).map(|(v, b)| pay(&w, v, need.saturating_sub(b.lamports))).collect();
    ixs.push(mig_ix(0, auth, true, &vaults));
    let r = w.send(&ixs); chk("grow all vaults in one tx", r.is_ok(), format!("{r:?}, {} vaults, {} lamports each", vaults.len(), need - before[0].lamports));
    let same = vaults.iter().zip(&before).all(|(v, b)| { let d = w.data(v); d.len() == 320 && d[..304] == b.data[..] && d[304..].iter().all(|x| *x == 0) });
    chk("bytes 0..304 kept, 304..320 zero", same, String::new());
    let r = w.send(&[mig_ix(0, auth, true, &vaults)]); chk("second run is a no-op", r.is_ok() && vaults.iter().all(|v| w.data(v).len() == 320), format!("{r:?}"));
    {
        let mut b = W { svm: w.svm.clone(), payer: w.payer };
        let r = b.send(&[mig_ix(1, auth, true, &vaults)]);
        chk("rollback shrink restores the exact old bytes", r.is_ok() && vaults.iter().zip(&before).all(|(v, x)| b.data(v) == x.data), format!("{r:?}"));
        let mut b = W { svm: w.svm.clone(), payer: w.payer };
        let mut x = b.svm.get_account(&vaults[0]).unwrap(); x.data[312] = 1; b.svm.set_account(vaults[0], x).unwrap();
        let r = b.send(&[mig_ix(1, auth, true, &vaults)]); chk("shrink is refused once a new field is used", matches!(&r, Err(e) if e.contains("Custom(4)")), format!("{r:?}"));
    }
    }
    w.svm.add_program(pv, &find(&a[4], "core_percolator_vault")).unwrap();
    let neu = w;
    let old = mk_old();
    // control: the new vault program without the migration
    let mut un = W::new(&snap, slot, time); load(&mut un, &a[4], false);

    // ---- probes ----
    let core = pid["percolator"]; let im = pid["insurance_module"]; let et = pid["earn_tranche"]; let bp = pid["buffer_tranche"];
    let by: HashMap<Address, &Vec<u8>> = snap.iter().map(|x| (x.0, &x.4)).collect();
    let dexinfo = |dex: &Address| { let d = by[dex]; (pk(d, 8), pk(d, 40)) };
    let legs = |d: &[u8]| -> Vec<Address> { (0..MAX_LEGS).filter(|i| { let b = LEG_HEADER + i * LEG_STRIDE; d[b] != 0 && d[b + 1] != 0 }).map(|i| pk(d, LEG_HEADER + i * LEG_STRIDE + 16)).collect() };
    type Mk<'a> = Box<dyn Fn(&mut W) -> Vec<(u64, Vec<Instruction>)> + 'a>;
    let mut probe = |kind: &str, who: Address, watch: Vec<Address>, mk: Mk| {
        let run = |base: &W| {
            let mut w = W { svm: base.svm.clone(), payer: base.payer };
            let steps = mk(&mut w);
            let mut res = String::new();
            for (d, ixs) in &steps {
                if *d > 0 { w.set_slot(*d); }
                match w.send(ixs) { Ok(_) => res += "ok ", Err(e) => { res += &e.replace("InstructionError", ""); break; } }
            }
            let st: Vec<Vec<u8>> = watch.iter().map(|k| { let mut d = w.data(k); if d.len() == 320 { d.truncate(304); } d }).collect();
            (res.trim().to_string(), st)
        };
        let (a1, s1) = run(&old); let (b1, s2) = run(&neu);
        let state = if s1 == s2 { "same state".to_string() } else {
            let i = s1.iter().zip(&s2).position(|(x, y)| x != y).unwrap();
            let o: Vec<usize> = s1[i].iter().zip(&s2[i]).enumerate().filter(|(_, (x, y))| x != y).map(|(j, _)| j & !7).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
            format!("state differs: watched #{i} words {:?}", &o[..o.len().min(8)])
        };
        let key = format!("old [{a1}] new [{b1}] {state}");
        c.out += &format!("{kind}\t{who}\t{a1}\t{b1}\t{state}\n");
        *c.rows.entry(kind.to_string()).or_default().entry(key).or_insert(0) += 1;
    };
    for (k, _, _, p, d) in &snap {
        if p == "percolator" && d.len() == PFL_SIZE && u(d, 0) as u32 != 0 {
            let (dex, owner) = (pk(d, 24), pk(d, 56));
            if !by.contains_key(&dex) { continue; }
            let (mint, dv) = dexinfo(&dex);
            let lg = legs(d);
            let mut watch = vec![*k, dex]; watch.extend(lg.iter());
            let refr: Vec<Instruction> = lg.iter().map(|m| ix_refresh_leg(core, dex, *m, *k, false)).collect();
            if !lg.is_empty() { let r2 = refr.clone(); probe("core refresh all legs", *k, watch.clone(), Box::new(move |_| vec![(0, r2.clone())])); }
            for m in &lg {
                let m = *m; let kk = *k;
                probe("core liquidate (full, no takeover)", *k, watch.clone(), Box::new(move |w| { let t = w.tok(&mint, &owner, 0); let mut i = ix_liquidate(core, dex, m, kk, t, mint, dv, 0, u64::MAX, None); let others: Vec<Address> = lg_other(w, &kk, &m); let mut v: Vec<Instruction> = others.iter().map(|o| ix_refresh_leg(core, dex, *o, kk, false)).collect(); i.accounts.extend(others.iter().map(|o| r_(*o, false))); v.push(i); vec![(0, v)] }));
            }
            if u(d, PFL_CAPITAL) > 0 {
                for (n, amt) in [("core withdraw 1 unit", 1), ("core withdraw all free capital", u(d, PFL_CAPITAL))] {
                    let (r2, lg2, kk) = (refr.clone(), lg.clone(), *k);
                    probe(n, *k, watch.clone(), Box::new(move |w| { let t = w.tok(&mint, &owner, 0); let mut i = ix_collateral(core, dex, kk, owner, t, mint, dv, amt, true); i.accounts.extend(lg2.iter().map(|m| r_(*m, false))); let mut v = r2.clone(); v.push(i); vec![(0, v)] }));
                }
            }
            let kk = *k;
            probe("core deposit 1 USDC", *k, watch, Box::new(move |w| { let t = w.tok(&mint, &owner, 1_000_000); vec![(0, vec![ix_collateral(core, dex, kk, owner, t, mint, dv, 1_000_000, false)])] }));
        }
        if p == "insurance_module" && d.len() == 136 && u(d, 0) as u32 != 0 {
            let (pool, owner, sh) = (pk(d, 16), pk(d, 48), u(d, 8)); let pd = by[&pool];
            let (dex, mkt, mint) = (pk(pd, 56), pk(pd, 88), pk(pd, 120)); let (_, dv) = dexinfo(&dex); let delay = u(pd, 152).max(u(pd, 8));
            let watch = vec![*k, pool, mkt, dex]; let kk = *k;
            let deal = move |op: u8, n: u64, t: Address| { let mut da = vec![op]; da.extend(n.to_le_bytes()); if op == 1 { da.extend(0u64.to_le_bytes()); } Instruction { program_id: im, data: da, accounts: vec![w_(pool, false), w_(kk, false), r_(owner, true), w_(dex, false), w_(mkt, false), w_(t, false), r_(mint, false), w_(dv, false), r_(TOKEN_PROGRAM_ID, false), r_(core, false)] } };
            let req = move |n: u64| { let mut da = vec![4u8]; da.extend(n.to_le_bytes()); Instruction { program_id: im, data: da, accounts: vec![r_(pool, false), w_(kk, false), r_(owner, true), r_(mkt, false)] } };
            probe("insurance deposit into old receipt", *k, watch.clone(), Box::new(move |w| { let t = w.tok(&mint, &owner, 5_000_000); vec![(0, vec![deal(1, 5_000_000, t)])] }));
            if sh > 0 {
                probe("insurance instant withdraw", *k, watch.clone(), Box::new(move |w| { let t = w.tok(&mint, &owner, 0); vec![(0, vec![deal(2, sh, t)])] }));
                probe("insurance request, wait, withdraw", *k, watch.clone(), Box::new(move |w| { let t = w.tok(&mint, &owner, 0); vec![(0, vec![req(sh)]), (delay + 1, vec![deal(2, sh, t)])] }));
            }
        }
        if p == "percolator_vault" && d.len() == 152 && u(d, 0) as u32 != 0 {
            let (vault, owner, sh, pend) = (pk(d, 8), pk(d, 40), u(d, 72), u(d, 88)); let vd = by[&vault];
            let (dex, pfl, delay) = (pk(vd, 40), pk(vd, 72), u(vd, 264)); let (mint, dv) = dexinfo(&dex);
            let va = Address::find_program_address(&[b"pvlt", vault.as_ref()], &pv).0; let kk = *k;
            let watch = vec![*k, vault, pfl, dex];
            let mk = move |op: u8, n: u64| { let mut da = vec![op]; if op != 6 { da.extend(n.to_le_bytes()); } da };
            let dep = move |t: Address| Instruction { program_id: pv, data: mk(2, 5_000_000), accounts: vec![w_(vault, false), w_(kk, false), r_(owner, true), w_(t, false), w_(dex, false), w_(pfl, false), r_(mint, false), w_(dv, false), r_(TOKEN_PROGRAM_ID, false), r_(core, false)] };
            let wd = move |n: u64, t: Address| Instruction { program_id: pv, data: mk(3, n), accounts: vec![w_(vault, false), w_(kk, false), w_(owner, true), w_(t, false), w_(dex, false), w_(pfl, false), r_(va, false), r_(mint, false), w_(dv, false), r_(TOKEN_PROGRAM_ID, false), r_(core, false)] };
            let req = move |n: u64| Instruction { program_id: pv, data: mk(5, n), accounts: vec![w_(vault, false), w_(kk, false), r_(owner, true), r_(pfl, false), r_(core, false)] };
            let can = Instruction { program_id: pv, data: mk(6, 0), accounts: vec![w_(vault, false), w_(kk, false), r_(owner, true)] };
            let tag = if pend > 0 { " (exit queued before the upgrade)" } else { "" };
            probe(&format!("vault deposit{tag}"), *k, watch.clone(), Box::new(move |w| { let t = w.tok(&mint, &owner, 5_000_000); vec![(0, vec![dep(t)])] }));
            if migrate { let mut x = W { svm: un.svm.clone(), payer: un.payer }; let t = x.tok(&mint, &owner, 5_000_000); let r = x.send(&[dep(t)]); if r.is_ok() { println!("FAIL control: the new vault took a deposit without the migration"); } }
            if pend > 0 {
                probe("vault complete the queued exit", *k, watch.clone(), Box::new(move |w| { let t = w.tok(&mint, &owner, 0); vec![(delay + 1, vec![wd(pend, t)])] }));
                probe("vault cancel the queued exit", *k, watch.clone(), Box::new(move |_| vec![(0, vec![can.clone()])]));
            } else if sh > 0 {
                probe("vault request, wait, withdraw all", *k, watch.clone(), Box::new(move |w| { let t = w.tok(&mint, &owner, 0); vec![(0, vec![req(sh)]), (delay + 1, vec![wd(sh, t)])] }));
                probe("vault request, cancel", *k, watch.clone(), Box::new(move |_| vec![(0, vec![req(sh / 2)]), (0, vec![can.clone()])]));
            }
        }
        if p == "earn_tranche" && d.len() == 768 {
            let Ok(e) = earn::parse_cfg(d) else { continue }; let kk = *k; if !by.contains_key(&e.pv_vault) { println!("note: earn {k} has no vault in the snapshot"); continue; }
            let lg = legs(by[&e.pv_portfolio]); let sy = earn::ix_sync(et, kk, e.senior_mint, e.junior_mint, e.pv_vault, e.pv_receipt, e.pv_portfolio, core, true, &lg);
            let s2 = sy.clone(); probe("earn sync", *k, vec![*k], Box::new(move |_| vec![(0, vec![s2.clone()])]));
            let user = Keypair::new().pubkey(); let (_, dv) = dexinfo(&e.dex); let pda = earn::derive_tranche_pda(&et, k).0;
            for cls in [0u8, 1] {
                let (sy, e) = (sy.clone(), e.clone());
                probe(if cls == 0 { "earn senior deposit" } else { "earn junior deposit" }, *k, vec![*k, e.pv_vault, e.pv_receipt, e.pv_portfolio], Box::new(move |w| { let sm = if cls == 0 { e.senior_mint } else { e.junior_mint }; let t = w.tok(&e.quote_mint, &user, 5_000_000); let st = w.tok(&sm, &user, 0); let mut v = vec![sy.clone()]; v.extend(earn::ix_deposit(et, kk, user, t, sm, st, e.pv_program, pda, earn::pv_deposit_tail(e.pv_vault, e.pv_receipt, false, pda, t, e.dex, e.pv_portfolio, e.quote_mint, dv, core), cls, 5_000_000, 0)); vec![(0, v)] }));
            }
        }
        if p == "buffer_tranche" && d.len() == 480 {
            let Ok(t) = bt::parse_tr_cfg(d) else { continue }; let kk = *k; let Some(pd) = by.get(&t.pool) else { println!("note: tranche {k} has no pool in the snapshot"); continue };
            let (dex, mint) = (pk(pd, 56), pk(pd, 120)); let (_, dv) = dexinfo(&dex); let kc = *k;
            let env = move || bt::TrEnv { prog: bp, cfg: kc, staging: t.staging, im_receipt: t.im_receipt, pool: t.pool, dex, market: t.market, mint, dex_vault: dv, im_prog: im, perc_prog: core };
            let watch = vec![*k, t.im_receipt, t.pool, t.market, dex]; let e2 = env.clone(); let e3 = env.clone(); let j = t.juniors;
            probe("buffer sync", *k, watch.clone(), Box::new(move |_| vec![(0, vec![bt::ix_sync(&env())])]));
            let fresh = by.get(&t.im_receipt).map(|x| x.iter().all(|b| *b == 0)).unwrap_or(true);
            probe("buffer junior deposit", *k, watch.clone(), Box::new(move |w| { let s = w.tok(&mint, &j, 5_000_000); let _ = kk; vec![(0, vec![bt::ix_deposit_junior(&e2(), j, s, 5_000_000, fresh)])] }));
            let user = Keypair::new().pubkey();
            probe("buffer senior deposit (new receipt)", *k, watch, Box::new(move |w| { let s = w.tok(&mint, &user, 5_000_000); let rc = Keypair::new().pubkey(); w.svm.set_account(rc, Account { lamports: 10_000_000, data: vec![0; 104], owner: bp, executable: false, rent_epoch: u64::MAX }).unwrap(); vec![(0, vec![bt::ix_deposit_senior(&e3(), rc, true, user, s, 5_000_000, 0, 0, fresh)])] }));
        }
        if p == "buffer_tranche" && d.len() == 104 && u(d, 0) as u32 != 0 && u(d, 0) as u32 == 0x4352_5442 { let _ = d; }
    }
    // ---- rollback: use the new programs, then go back to the old ones, then exit with the old ones ----
    let mut rb = |n: &str, who: &Address, f: &dyn Fn(&mut W, Address) -> (Instruction, u64, Vec<Instruction>)| {
        let mut w = W { svm: neu.svm.clone(), payer: neu.payer };
        let (dep, wait, exits) = f(&mut w, *who);
        let a1 = w.send(&[dep]).map(|_| "ok".to_string()).unwrap_or_else(|e| e);
        let m = if migrate { w.svm.add_program(pv, &migrator).unwrap(); w.send(&[mig_ix(1, auth, true, &vaults)]).map(|_| "ok".to_string()).unwrap_or_else(|e| e) } else { "not needed".into() };
        for (n, f) in ELF { w.svm.add_program(pid[*n], &find(&a[3], f)).unwrap(); }
        let mut r = String::new();
        for i in exits { w.set_slot(wait); r += &w.send(&[i]).map(|_| "ok ".to_string()).unwrap_or_else(|e| e); }
        *c.rows.entry(format!("rollback: {n}")).or_default().entry(format!("new op [{a1}] shrink [{m}] old exits [{}]", r.trim())).or_insert(0) += 1;
    };
    for (k, _, _, p, d) in &snap {
        if p == "insurance_module" && d.len() == 136 && u(d, 0) as u32 != 0 {
            let (pool, owner, sh) = (pk(d, 16), pk(d, 48), u(d, 8)); let pd = by[&pool];
            let (dex, mkt, mint) = (pk(pd, 56), pk(pd, 88), pk(pd, 120)); let (_, dv) = dexinfo(&dex); let delay = u(pd, 152).max(u(pd, 8));
            rb("insurance deposit on new, withdraw on old", k, &|w, k| { let t = w.tok(&mint, &owner, 5_000_000);
                let mk = |op: u8, n: u64| { let mut da = vec![op]; da.extend(n.to_le_bytes()); if op == 1 { da.extend(0u64.to_le_bytes()); } Instruction { program_id: im, data: da, accounts: vec![w_(pool, false), w_(k, false), r_(owner, true), w_(dex, false), w_(mkt, false), w_(t, false), r_(mint, false), w_(dv, false), r_(TOKEN_PROGRAM_ID, false), r_(core, false)] } };
                (mk(1, 5_000_000), delay + 1, vec![mk(2, sh)]) });
        }
        if p == "percolator_vault" && d.len() == 152 && u(d, 0) as u32 != 0 {
            let (vault, owner, sh, pend) = (pk(d, 8), pk(d, 40), u(d, 72), u(d, 88)); let vd = by[&vault];
            if pend > 0 || sh == 0 { continue; }
            let (dex, pfl, delay) = (pk(vd, 40), pk(vd, 72), u(vd, 264)); let (mint, dv) = dexinfo(&dex);
            let va = Address::find_program_address(&[b"pvlt", vault.as_ref()], &pv).0;
            rb("vault request on new, withdraw on old", k, &|w, k| { let t = w.tok(&mint, &owner, 0);
                let da = |op: u8| { let mut x = vec![op]; x.extend(sh.to_le_bytes()); x };
                let req = Instruction { program_id: pv, data: da(5), accounts: vec![w_(vault, false), w_(k, false), r_(owner, true), r_(pfl, false), r_(core, false)] };
                let wd = Instruction { program_id: pv, data: da(3), accounts: vec![w_(vault, false), w_(k, false), w_(owner, true), w_(t, false), w_(dex, false), w_(pfl, false), r_(va, false), r_(mint, false), w_(dv, false), r_(TOKEN_PROGRAM_ID, false), r_(core, false)] };
                (req, delay + 1, vec![wd]) });
        }
    }
    // ---- first cutover step: only BufferTranche is new, the insurance module is still the old one ----
    for (label, bt_dir) in [("old BufferTranche + old insurance", &a[3]), ("new BufferTranche + old insurance", &a[4])] {
        let mut mid = mk_old(); mid.svm.add_program(bp, &find(bt_dir, "buffer_tranche")).unwrap();
        for (k, _, _, p, d) in &snap {
            if p != "buffer_tranche" || d.len() != 480 { continue; }
            let Ok(t) = bt::parse_tr_cfg(d) else { continue }; let Some(pd) = by.get(&t.pool) else { continue };
            let (dex, mint) = (pk(pd, 56), pk(pd, 120)); let (_, dv) = dexinfo(&dex);
            let env = bt::TrEnv { prog: bp, cfg: *k, staging: t.staging, im_receipt: t.im_receipt, pool: t.pool, dex, market: t.market, mint, dex_vault: dv, im_prog: im, perc_prog: core };
            let fresh = by.get(&t.im_receipt).map(|x| x.iter().all(|b| *b == 0)).unwrap_or(true);
            let mut w = W { svm: mid.svm.clone(), payer: mid.payer }; let s = w.tok(&mint, &t.juniors, 5_000_000);
            let r = w.send(&[bt::ix_deposit_junior(&env, t.juniors, s, 5_000_000, fresh)]).map(|_| "ok".to_string()).unwrap_or_else(|e| e);
            *c.rows.entry("step 1: junior deposit".into()).or_default().entry(format!("{label}: {r}")).or_insert(0) += 1;
        }
    }
    println!();
    for (k, v) in &c.rows { println!("## {k}"); for (r, n) in v { println!("  {n:4} {r}"); } }
    std::fs::write(&a[6], &c.out).unwrap();
    println!("\nmigration failures: {}; programs {}", c.bad, c.pid.len());
    std::process::exit(if c.bad == 0 { 0 } else { 1 });
}

fn payer_only(v: &[Address]) -> Address { v[1] }
fn lg_other(w: &W, pfl: &Address, m: &Address) -> Vec<Address> {
    let d = w.data(pfl);
    (0..MAX_LEGS).filter(|i| { let b = LEG_HEADER + i * LEG_STRIDE; d[b] != 0 && d[b + 1] != 0 }).map(|i| pk(&d, LEG_HEADER + i * LEG_STRIDE + 16)).filter(|x| x != m).collect()
}
