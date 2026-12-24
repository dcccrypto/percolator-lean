//! Every guard of EarnDirect by its own error: one account or number is wrong, all the rest is right, and the program must stop with exactly the
//! error of the guard that is meant for it (not with one that a later check or the vault would give). ci/earndirect-mutants.py deletes the
//! guards one by one and this file has to notice.
mod earn_direct_common;
use earn_direct_common::*;
use scenario_harness::addons::earn::*;
use scenario_harness::addons::earn_direct::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use scenario_harness::world::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

const M: u64 = 1_000_000;
const S: u8 = CLASS_SENIOR;
const J: u8 = CLASS_JUNIOR;
const ALIAS: &str = "109";
const MAGIC: &str = "100";
const DATA: &str = "InvalidAccountData";
const OWNER: &str = "IllegalOwner";
const SIG: &str = "MissingRequiredSignature";
const USED: &str = "AccountAlreadyInitialized";
const IX: &str = "InvalidInstructionData";

/// One way to make an instruction wrong.
enum Do {
    /// account `i` is another key: a copy of what is there
    Twin(usize),
    /// account `i` is the same account as the first one
    Alias(usize),
    /// account `i` is not writable / does not sign / signs although it must not
    Ro(usize),
    NoSig(usize),
    /// bytes `at` of account `i` are others
    Bytes(usize, usize, Vec<u8>),
    /// account `i` is that long
    Len(usize, usize),
    /// account `i` belongs to another program
    Foreign(usize),
    /// account `i` is not a program
    NotExec(usize),
    /// account `i` is that key
    Key(usize, Address),
    /// byte `at` of the data is that; the data is that long; that many accounts are left
    Arg(usize, Vec<u8>),
    Cut(usize),
    Accounts(usize),
}
use Do::*;

struct Case<'a> { name: &'a str, ix: Instruction, before: Vec<Instruction>, keys: Vec<Keypair> }
impl Case<'_> {
    /// Simulates the instruction with one thing wrong, and puts the world back.
    fn try_it(&self, w: &mut World, d: &Do) -> String {
        let mut ix = self.ix.clone();
        let mut saved: Option<(Address, Account)> = None;
        let mut edit = |w: &mut World, i: usize, f: &dyn Fn(&mut Account)| {
            let k = self.ix.accounts[i].pubkey;
            let a: Account = w.svm.get_account(&k).unwrap().into();
            let mut b = a.clone();
            f(&mut b);
            w.svm.set_account(k, b).unwrap_or_else(|e| panic!("account {i}: {e:?}"));
            saved = Some((k, a));
        };
        match d {
            Twin(i) => {
                let n = Keypair::new().pubkey();
                if let Some(a) = w.svm.get_account(&ix.accounts[*i].pubkey) { if !a.executable { w.svm.set_account(n, a).unwrap() } }
                ix.accounts[*i].pubkey = n;
                ix.accounts[*i].is_signer = false;
            }
            Alias(i) => ix.accounts[*i] = ix.accounts[0].clone(),
            Ro(i) => ix.accounts[*i].is_writable = false,
            NoSig(i) => ix.accounts[*i].is_signer = false,
            Bytes(i, at, b) => edit(w, *i, &|a| a.data[*at..*at + b.len()].copy_from_slice(b)),
            Len(i, n) => edit(w, *i, &|a| a.data.resize(*n, 0)),
            Foreign(i) => edit(w, *i, &|a| a.owner = Address::new_from_array([7; 32])),
            NotExec(i) => ix.accounts[*i].pubkey = w.mint,
            Key(i, k) => ix.accounts[*i].pubkey = *k,
            Arg(at, b) => ix.data[*at..*at + b.len()].copy_from_slice(b),
            Cut(n) => ix.data.truncate(*n),
            Accounts(n) => ix.accounts.truncate(*n),
        }
        let mut ixs = self.before.clone();
        ixs.push(ix);
        let keys: Vec<&Keypair> = self.keys.iter().collect();
        let r = simulate_keys(w, &ixs, &keys);
        if let Some((k, a)) = saved { w.svm.set_account(k, a).unwrap() }
        r.err().unwrap_or("landed".into())
    }
    fn check(&self, sc: &mut Scenario, cases: Vec<(&str, Do, &str)>) {
        let keys: Vec<&Keypair> = self.keys.iter().collect();
        let mut ixs = self.before.clone();
        ixs.push(self.ix.clone());
        let r = simulate_keys(&sc.w, &ixs, &keys);
        sc.expect(&format!("{}: right as built", self.name), r.is_ok(), format!("{r:?}"));
        for (n, d, want) in cases {
            let got = self.try_it(&mut sc.w, &d);
            let want = if want.parse::<u32>().is_ok() { format!("InstructionError({}, Custom({want}))", self.before.len()) } else { format!("InstructionError({}, {want})", self.before.len()) };
            sc.expect(&format!("{}: {n}", self.name), got == want, format!("got {got}, want {want}"));
        }
    }
    fn aliases(&self, sc: &mut Scenario, named: usize) {
        for i in 1..named {
            let got = self.try_it(&mut sc.w, &Alias(i));
            sc.expect(&format!("{}: account {i} is the first one again", self.name), got == format!("InstructionError({}, Custom({ALIAS}))", self.before.len()), got.clone());
        }
    }
}
fn u(v: u64) -> Vec<u8> { v.to_le_bytes().to_vec() }

/// A tranche with both classes, a ripe senior and a ripe junior ticket, an open position of the vault, and the deposit window open.
struct Bed { d: DirectStack, jane: Holder, sam: Holder, ts: DTicket, tj: DTicket, tail: Vec<Address>, m: MarketId }
fn bed(sc: &mut Scenario) -> Bed {
    let w = &mut sc.w;
    let m = w.market(MarketParams::default());
    let d = DirectStack::deploy(w, DirectParams::default(), 0, &[m]);
    let (jane, sam) = (d.holder(w, "jane", 5_000), d.holder(w, "sam", 5_000));
    d.deposit(w, &jane, J, 300 * M).unwrap();
    d.deposit(w, &sam, S, 1_000 * M).unwrap();
    let amm = Amm::new(w, d.vault_pfl, d.matcher, &[m]);
    let tr = w.user("trader", 1_000);
    w.deposit(tr, 500).unwrap();
    let ts = d.request(w, &sam, S, 100 * M).unwrap();
    let tj = d.request(w, &jane, J, 10 * M).unwrap();
    amm.fresh(w);
    amm.take(w, m, tr, 0, true, POS_SCALE).unwrap();
    d.to_ripe(w, &ts);
    d.to_window(w);
    amm.fresh(w);
    let tail = amm.tail(w);
    Bed { d, jane, sam, ts, tj, tail, m }
}
fn key(w: &World, h: &Holder) -> Keypair { w.users[h.u.0].kp.insecure_clone() }

/// The checks of the config, the vault's accounts and the tranche's PDA are the same in several instructions: `at` says where they are.
fn cfg_cases<'a>() -> Vec<(&'a str, Do, &'a str)> {
    vec![("config of another program", Foreign(0), OWNER), ("config too long", Len(0, 456), DATA), ("config without its magic", Bytes(0, 0, vec![0]), MAGIC), ("config read only", Ro(0), DATA)]
}
fn vault_cases<'a>(vault: usize, receipt: usize, pfl: usize, core: usize) -> Vec<(&'a str, Do, &'a str)> {
    vec![("another vault", Twin(vault), "1003"), ("vault of another program", Foreign(vault), "1003"), ("another receipt", Twin(receipt), "1003"), ("receipt of another program", Foreign(receipt), "1003"),
        ("another portfolio", Twin(pfl), "1003"), ("another Core", Twin(core), "1000")]
}
fn tok_cases<'a>(i: usize) -> Vec<(&'a str, Do, &'a str)> {
    vec![("token account of another program", Foreign(i), "1013"), ("token account cut short", Len(i, 164), "1013"), ("token account of another mint", Bytes(i, 0, vec![1; 32]), "1013"),
        ("token account of somebody else", Bytes(i, 32, vec![1; 32]), "1013"), ("token account frozen", Bytes(i, 108, vec![2]), "1013")]
}

#[test]
fn exit_guards() {
    run("ed-guards-exit", file!(), Expect::Pass, NEW, |sc| {
        let b = bed(sc);
        for (t, h, n) in [(&b.ts, &b.sam, "senior exit"), (&b.tj, &b.jane, "junior exit")] {
            let c = Case { name: n, ix: b.d.exit_ix(&sc.w, t, 0, 0, &b.tail), before: vec![], keys: vec![key(&sc.w, h)] };
            c.aliases(sc, 18); // the 15 named accounts and the market, AMM and feed behind them
            c.check(sc, cfg_cases());
            c.check(sc, vault_cases(4, 5, 9, 14));
            c.check(sc, tok_cases(7));
            c.check(sc, vec![
                ("ticket read only", Ro(1), DATA), ("owner read only", Ro(2), DATA), ("owner does not sign", NoSig(2), SIG), ("ticket of another program", Foreign(1), OWNER), ("ticket too long", Len(1, 112), DATA),
                ("ticket without its magic", Bytes(1, 0, vec![0]), MAGIC), ("ticket of another tranche", Bytes(1, 8, vec![1; 32]), "1011"), ("ticket of somebody else", Bytes(1, 40, vec![1; 32]), "1011"),
                ("another vault program", Twin(3), "1003"), ("another dex", Twin(8), "1001"), ("another quote mint", Twin(11), "1002"), ("another PDA", Twin(6), "1004"), ("another token program", Twin(13), "120"),
                ("data cut short", Cut(16), IX), ("14 accounts", Accounts(14), IX), ("a minimum nobody can meet", Arg(9, u(u64::MAX)), "1009"),
            ]);
        }
        // one more account than two markets need
        let mut ix = b.d.exit_ix(&sc.w, &b.ts, 0, 0, &b.tail);
        for _ in 0..3 { ix.accounts.push(solana_instruction::AccountMeta::new_readonly(Keypair::new().pubkey(), false)) }
        let k = key(&sc.w, &b.sam);
        sc.expect_eq("exit: 17 accounts for the vault", simulate_keys(&sc.w, &[ix], &[&k]), Err("InstructionError(0, Custom(1018))".into()));
        // the wait, one slot short
        let t = b.d.request(&mut sc.w, &b.sam, S, 5).unwrap();
        let s = sc.w.slot() + b.d.params.withdraw_delay - 1;
        sc.w.set_slot(s);
        let ix = b.d.exit_ix(&sc.w, &t, 0, 0, &b.tail);
        sc.expect_eq("exit: one slot early", simulate_keys(&sc.w, &[ix], &[&k]), Err("InstructionError(0, Custom(1012))".into()));
    });
}

#[test]
fn deposit_guards() {
    run("ed-guards-deposit", file!(), Expect::Pass, NEW, |sc| {
        let b = bed(sc);
        for (h, cls, n) in [(&b.sam, S, "senior deposit"), (&b.jane, J, "junior deposit")] {
            let mut ixs = b.d.deposit_ixs(&sc.w, h, cls, 50 * M, 0, &b.tail);
            let ix = ixs.pop().unwrap();
            let c = Case { name: n, ix, before: ixs, keys: vec![key(&sc.w, h)] };
            c.aliases(sc, 18); // the 15 named accounts and the market, AMM and feed behind them
            c.check(sc, cfg_cases());
            c.check(sc, vault_cases(5, 6, 10, 14));
            c.check(sc, vec![
                ("a class that is none", Arg(1, vec![2]), "1005"), ("nothing", Arg(8, u(0)), "1005"), ("more shares than it buys", Arg(16, u(u64::MAX)), "1009"),
                ("another vault program", Twin(4), "1003"), ("another dex", Twin(9), "1001"), ("another quote mint", Twin(11), "1002"), ("another PDA", Twin(7), "1004"), ("another token program", Twin(13), "120"),
                ("the other class's mint", Key(2, b.d.mint_of(1 - cls)), "1002"), ("data cut short", Cut(23), IX), ("14 accounts", Accounts(14), IX),
            ]);
            // the approval in front has the same signer and checks the token account too, so these come without it
            let c = Case { name: n, before: vec![], ix: c.ix.clone(), keys: vec![key(&sc.w, h)] };
            for (n2, d, want) in tok_cases(8) {
                let got = c.try_it(&mut sc.w, &d);
                sc.expect(&format!("{n}: {n2}"), got == format!("InstructionError(0, Custom({want}))"), got.clone());
            }
            let got = c.try_it(&mut sc.w, &NoSig(1));
            sc.expect(&format!("{n}: user does not sign"), got == format!("InstructionError(0, {SIG})"), got.clone());
        }
        // the first slot after the window
        let p = &b.d.params;
        let s = sc.w.slot() - sc.w.slot() % p.deposit_every + p.deposit_every + p.deposit_window;
        sc.w.set_slot(s);
        let ixs = b.d.deposit_ixs(&sc.w, &b.jane, J, M, 0, &b.tail);
        let k = key(&sc.w, &b.jane);
        sc.expect_eq("deposit: the window is over", simulate_keys(&sc.w, &ixs, &[&k]), Err("InstructionError(1, Custom(1100))".into()));
    });
}

#[test]
fn request_cancel_sync_guards() {
    run("ed-guards-request", file!(), Expect::Pass, NEW, |sc| {
        let b = bed(sc);
        for (h, cls, n) in [(&b.sam, S, "senior request"), (&b.jane, J, "junior request")] {
            let tk = Keypair::new();
            sc.w.alloc_at(tk.pubkey(), &b.d.tp, ED_TICKET_SIZE);
            let c = Case { name: n, ix: b.d.request_ix(&sc.w, h, tk.pubkey(), cls, 5), before: vec![], keys: vec![key(&sc.w, h), tk] };
            c.aliases(sc, 6);
            c.check(sc, cfg_cases());
            c.check(sc, vec![
                ("user does not sign", NoSig(2), SIG), ("ticket does not sign", NoSig(1), SIG), ("ticket read only", Ro(1), DATA), ("ticket of another program", Foreign(1), OWNER), ("ticket too long", Len(1, 112), DATA),
                ("ticket in use", Bytes(1, 0, vec![1]), USED), ("a class that is none", Arg(1, vec![2]), "1005"), ("no shares", Arg(8, u(0)), "1005"), ("another token program", Twin(5), "120"),
                ("the other class's mint", Key(4, b.d.mint_of(1 - cls)), "1002"), ("data cut short", Cut(15), IX), ("5 accounts", Accounts(5), IX),
            ]);
        }
        for (t, h, n) in [(&b.ts, &b.sam, "senior cancel"), (&b.tj, &b.jane, "junior cancel")] {
            let c = Case { name: n, ix: b.d.cancel_ix(&sc.w, t), before: vec![], keys: vec![key(&sc.w, h)] };
            c.aliases(sc, 7);
            c.check(sc, cfg_cases());
            c.check(sc, vec![
                ("ticket of another tranche", Bytes(1, 8, vec![1; 32]), "1011"), ("ticket of somebody else", Bytes(1, 40, vec![1; 32]), "1011"), ("owner does not sign", NoSig(2), SIG),
                ("the other class's mint", Key(3, b.d.mint_of(1 - t.cls)), "1002"), ("another token program", Twin(5), "120"), ("another PDA", Twin(6), "1004"), ("6 accounts", Accounts(6), "NotEnoughAccountKeys"),
            ]);
        }
        let c = Case { name: "sync", ix: b.d.sync_ix(&sc.w, &b.tail), before: vec![], keys: vec![] };
        c.aliases(sc, 5);
        c.check(sc, cfg_cases());
        c.check(sc, vault_cases(1, 2, 3, 4));
        c.check(sc, vec![("no data", Cut(0), IX), ("an opcode that does not exist", Arg(0, vec![6]), "123"), ("4 accounts", Accounts(4), "NotEnoughAccountKeys"), ("a feed short", Accounts(7), "1018"), ("only the market", Accounts(6), "1018")]);
        // a feed that says another price than the mark: the vault's own rule for a deposit
        let feed = b.tail[2];
        let mut a: Account = sc.w.svm.get_account(&feed).unwrap().into();
        let p = sc.w.mkt_u64(b.m, MKT_MARK_PRICE);
        a.data[73..81].copy_from_slice(&(p / 10 * 11).to_le_bytes());
        sc.w.svm.set_account(feed, a).unwrap();
        let r = simulate_keys(&sc.w, &[c.ix.clone()], &[]);
        sc.expect("sync: the feed says 10% more than the mark", r.is_err(), format!("{r:?}"));
    });
}

#[test]
fn init_guards() {
    run("ed-guards-init", file!(), Expect::Pass, NEW, |sc| {
        let m = sc.w.market(MarketParams::default());
        let (progs, pins_ix) = ed_programs_unpinned(&mut sc.w);
        let admin = sc.w.admin.insecure_clone();
        let c = Case { name: "InitPins", ix: pins_ix.clone(), before: vec![], keys: vec![admin.insecure_clone()] };
        c.aliases(sc, 7);
        c.check(sc, vec![
            ("authority does not sign", NoSig(1), SIG), ("authority read only", Ro(1), DATA), ("pins read only", Ro(0), DATA), ("6 accounts", Accounts(6), IX), ("no bump", Cut(1), IX),
            ("another system program", Twin(6), "IncorrectProgramId"), ("another program as itself", Key(2, progs.2), "1102"), ("other program data", Twin(3), "1102"),
            ("program data of another loader", Foreign(3), "1102"), ("program data too short", Len(3, 44), "1102"), ("program data without its tag", Bytes(3, 0, vec![2]), "1102"),
            ("program without an authority", Bytes(3, 12, vec![0]), "1102"), ("another authority", Bytes(3, 13, vec![1; 32]), "1102"), ("the last byte of the authority", Bytes(3, 44, vec![admin.pubkey().as_ref()[31] ^ 1]), "1102"),
            ("Core is not a program", NotExec(4), "1000"), ("the vault is not a program", NotExec(5), "1000"),
        ]);
        // somebody signs as the upgrade authority of a program of their own
        let mal = sc.w.user("mal", 1);
        let mk = sc.w.key(mal);
        set_upgrade_authority(&mut sc.w, &progs.2, &mk);
        let mut ix = pins_ix.clone();
        (ix.accounts[1].pubkey, ix.accounts[2].pubkey, ix.accounts[3].pubkey) = (mk, progs.2, program_data_of(&progs.2));
        let k = sc.w.users[mal.0].kp.insecure_clone();
        sc.expect_eq("InitPins: by the authority of another program", simulate_keys(&sc.w, &[ix], &[&k]), Err("InstructionError(0, Custom(1102))".into()));
        sc.w.send_as(&[pins_ix.clone()], &[&admin]).unwrap();
        sc.w.svm.expire_blockhash();
        sc.expect_eq("InitPins: twice", simulate_keys(&sc.w, &[pins_ix], &[&admin]), Err(format!("InstructionError(0, {USED})")));
        let (_, ix, cfg) = DirectStack::prepare(&mut sc.w, progs, DirectParams::default(), 0, 0, &[m]);
        let c = Case { name: "InitTranche", ix, before: vec![], keys: vec![cfg] };
        c.aliases(sc, 12);
        c.check(sc, vec![
            ("config does not sign", NoSig(0), SIG), ("config read only", Ro(0), DATA), ("config of another program", Foreign(0), OWNER), ("config too long", Len(0, 456), DATA), ("config in use", Bytes(0, 0, vec![1]), USED),
            ("11 accounts", Accounts(11), IX), ("data cut short", Cut(55), IX),
            ("pins of another program", Foreign(11), "1103"), ("pins too long", Len(11, 80), "1103"), ("pins without their magic", Bytes(11, 0, vec![0]), "1103"), ("pins with another Core", Bytes(11, 8, vec![1; 32]), "1103"), ("pins with another vault program", Bytes(11, 40, vec![1; 32]), "1103"),
            ("dex of another program", Foreign(2), OWNER), ("dex too long", Len(2, 144), DATA), ("dex without its magic", Bytes(2, 0, vec![0]), MAGIC), ("another quote mint", Twin(3), "1002"),
            ("vault of another program", Foreign(5), OWNER), ("vault with a delay", Bytes(5, PV_WITHDRAW_DELAY, u(1)), "1116"), ("vault with three markets", Bytes(5, 5, vec![3]), "1118"), ("vault whose matcher is not bound", Bytes(10, 112, vec![0; 32]), "1120"),
            ("vault of another Core", Bytes(5, 8, vec![1; 32]), "1003"), ("vault of another dex", Bytes(5, 40, vec![1; 32]), "1003"), ("another portfolio", Twin(10), "1003"),
            ("receipt of another program", Foreign(6), OWNER), ("receipt too long", Len(6, 160), DATA), ("receipt in use", Bytes(6, 0, vec![1]), USED), ("another PDA", Twin(9), "1004"), ("another bump", Arg(1, vec![1]), "1004"),
        ]);
        for i in [7, 8] {
            c.check(sc, vec![
                ("share mint of another program", Foreign(i), "1002"), ("share mint too long", Len(i, 83), "1002"), ("share mint without authority", Bytes(i, 0, vec![0]), "1002"), ("share mint of somebody else", Bytes(i, 4, vec![1; 32]), "1002"),
                ("share mint with supply", Bytes(i, 36, vec![1]), "1002"), ("share mint with other decimals", Bytes(i, 44, vec![7]), "1002"), ("share mint not initialised", Bytes(i, 45, vec![0]), "1002"), ("share mint with a freeze authority", Bytes(i, 46, vec![1]), "1002"),
            ]);
        }
    });
}

/// An exit worth one atom while a vault share is worth less than one: the vault burns the share, pays nothing and does not complain, so the program has to.
#[test]
fn an_exit_that_would_be_paid_nothing() {
    run("ed-guards-nothing", file!(), Expect::Pass, NEW, |sc| {
        let m = sc.w.market(MarketParams::default());
        let d = DirectStack::deploy(&mut sc.w, DirectParams::default(), 0, &[m]);
        let (jane, sam) = (d.holder(&mut sc.w, "jane", 5_000), d.holder(&mut sc.w, "sam", 5_000));
        d.deposit(&mut sc.w, &jane, J, 1_000 * M).unwrap();
        d.deposit(&mut sc.w, &sam, S, 1_000 * M).unwrap();
        let cp = sc.w.user("cp", 100);
        sc.w.deposit(cp, 50).unwrap();
        let cpp = sc.w.users[cp.0].pfl;
        d.move_value(&mut sc.w, &d.vault_pfl, &cpp, 800 * M); // a vault share is worth 0.6
        for (h, cls) in [(&sam, S), (&jane, J)] {
            let s = d.m(&sc.w);
            let x = (1..100).find(|x| s.value(cls, *x) == 1).expect("an amount worth one atom");
            sc.expect_eq("the vault would burn a share and pay 0", (s.t / s.cap, s.exit(cls, x).0), (1, 0));
            let t = d.request(&mut sc.w, h, cls, x).unwrap();
            d.to_ripe(&mut sc.w, &t);
            let s = d.m(&sc.w);
            let r = d.exit(&mut sc.w, &t, 0, 0, &[]);
            sc.expect_err("refused", r, Some(terr::EXIT_TOO_SMALL));
            sc.expect_eq("nothing changed", d.m(&sc.w), s);
            let r = d.cancel(&mut sc.w, &t);
            sc.expect("the shares can be taken back", r.is_ok(), why(&r));
        }
    });
}

/// A deposit too small for one share is refused, so nobody pays for nothing; the first deposit of a class must be more than the dead shares.
#[test]
fn dust_deposits() {
    run("ed-guards-dust", file!(), Expect::Pass, NEW, |sc| {
        let m = sc.w.market(MarketParams::default());
        let d = DirectStack::deploy(&mut sc.w, DirectParams::default(), 0, &[m]);
        let (jane, sam) = (d.holder(&mut sc.w, "jane", 5_000), d.holder(&mut sc.w, "sam", 5_000));
        // somebody else is in the vault first, so that its own minimum for a first deposit is not in the way
        let lp = DirectLp::new(&mut sc.w, d.vref(), "direct", 5_000);
        lp.deposit(&mut sc.w, 1_000 * M, &[]).unwrap();
        let zero = Some(terr::SHARES_ZERO);
        for a in [1, 1_000] {
            let r = d.deposit(&mut sc.w, &jane, J, a);
            sc.expect_err("the first junior with no more than the dead shares", r, zero);
        }
        d.deposit(&mut sc.w, &jane, J, 300 * M).unwrap();
        for a in [1, 1_000] {
            let r = d.deposit(&mut sc.w, &sam, S, a);
            sc.expect_err("the first senior with no more than the dead shares", r, zero);
        }
        d.deposit(&mut sc.w, &sam, S, 1_000 * M).unwrap();
        let cp = sc.w.user("cp", 9_000);
        sc.w.deposit(cp, 8_000).unwrap();
        let (cpp, v) = (sc.w.users[cp.0].pfl, d.vault_pfl);
        d.move_value(&mut sc.w, &cpp, &v, 2_300 * M); // the vault's share is worth 2, a junior share 4.3
        let r = d.deposit(&mut sc.w, &jane, J, 4);
        sc.expect_err("a junior deposit for less than a share", r, zero);
        let ix = d.sync_ix(&sc.w, &[]);
        sc.w.send_as(&[ix], &[]).unwrap();
        d.move_value(&mut sc.w, &v, &cpp, 2_299 * M); // back to a little over 1; the seniors' claim stays at 1.3
        let r = d.deposit(&mut sc.w, &sam, S, 2);
        sc.expect_err("a senior deposit for less than a share", r, zero);
    });
}
