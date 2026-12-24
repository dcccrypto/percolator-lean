//! EarnDirect: limits of a new tranche, wrong accounts, the vault's own rules as a direct holder meets them, the lockup, and random
//! sequences of everybody's actions compared to the whole-number model of `EarnDirectModel.lean` after every step.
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
const DAY: u64 = 216_000;

fn all(w: &World, h: &Holder, cls: u8) -> u64 { w.tok_balance(&h.tok_of(cls)) }
fn real() -> DirectParams {
    // near the numbers meant for devnet: wait 30 min, deposits for an hour of every 4 hours, notice 1 day
    DirectParams { senior_target_bps: 3000, junior_min_bps: 1000, withdraw_delay: 4_500, junior_notice: DAY, deposit_every: 36_000, deposit_window: 9_000 }
}

#[test]
fn init_limits() {
    run("ed-init-limits", file!(), Expect::Pass, NEW, |sc| {
        let m = sc.w.market(MarketParams::default());
        let progs = ed_programs(&mut sc.w);
        let d = DirectParams::default;
        let p = |f: &dyn Fn(&mut DirectParams)| { let mut x = d(); f(&mut x); x };
        let bad: Vec<(&str, DirectParams, u64)> = vec![
            ("target over 100%", p(&|x| x.senior_target_bps = 10_001), 0),
            ("cover over 100%", p(&|x| x.junior_min_bps = 10_001), 0),
            ("wait 0", p(&|x| x.withdraw_delay = 0), 0),
            ("wait not above the lockup", DirectParams { withdraw_delay: 150, deposit_every: 400, deposit_window: 10, junior_notice: 5_000, ..d() }, 150),
            ("wait over a week", DirectParams { withdraw_delay: 1_512_001, junior_notice: 6_480_000, ..d() }, 0),
            ("cycle over a week", DirectParams { deposit_every: 1_512_001, junior_notice: 6_480_000, ..d() }, 0),
            ("notice over 30 days", p(&|x| x.junior_notice = 6_480_001), 0),
            ("notice too short", p(&|x| x.junior_notice = 43), 0),
            ("window 0", p(&|x| x.deposit_window = 0), 0),
            ("window over half the cycle", p(&|x| x.deposit_window = 9), 0),
            ("window and lockup over half the cycle", DirectParams { withdraw_delay: 151, deposit_every: 319, deposit_window: 10, junior_notice: 5_000, ..d() }, 150),
            ("window that would wrap", p(&|x| x.deposit_window = 1 << 63), 0),
            ("cycle 0", p(&|x| x.deposit_every = 0), 0),
            ("everything at the top", DirectParams { senior_target_bps: u64::MAX, junior_min_bps: u64::MAX, withdraw_delay: u64::MAX, junior_notice: u64::MAX, deposit_every: u64::MAX, deposit_window: u64::MAX }, 0),
        ];
        for (n, q, lockup) in bad {
            let r = DirectStack::try_make(&mut sc.w, progs, q, lockup, 0, &[m], |_, _| {});
            sc.expect_err(n, r, Some(terr::BAD_PARAMS));
        }
        for (n, q, lockup) in [("the shortest", DirectParams { withdraw_delay: 1, junior_notice: 6, deposit_every: 2, deposit_window: 1, ..d() }, 0), ("exactly half with a lockup", DirectParams { withdraw_delay: 151, deposit_every: 320, deposit_window: 10, junior_notice: 942, ..d() }, 150), ("the longest", DirectParams { withdraw_delay: 1_512_000, deposit_every: 1_512_000, deposit_window: 756_000, junior_notice: 6_048_000, ..d() }, 0)] {
            let r = DirectStack::try_make(&mut sc.w, progs, q, lockup, 0, &[m], |_, _| {});
            sc.expect(n, r.is_ok(), r.err().map_or("made".into(), |f| f.text));
        }
        // every account replaced by its twin at another address (same owner, same bytes)
        // (5 and 11: only the vault program and InitPins write such accounts, each at one address, so a twin that is valid cannot exist)
        for i in [1, 2, 3, 4, 6, 7, 8, 9, 10] {
            let r = DirectStack::try_make(&mut sc.w, progs, d(), 0, 0, &[m], |w, ix| { let t = twin(w, &ix.accounts[i].pubkey); ix.accounts[i].pubkey = t; });
            // the receipt and the two mints are the maker's choice: a fresh twin is as good (the cfg records which)
            sc.expect(&format!("init account {i} replaced"), r.is_err() != [6, 7, 8].contains(&i), why(&r.map(|_| ())));
        }
        for (i, code) in [(5, None), (11, Some(terr::BAD_PINS))] {
            let r = DirectStack::try_make(&mut sc.w, progs, d(), 0, 0, &[m], |w, ix| {
                let t = twin(w, &ix.accounts[i].pubkey);
                let mut a: Account = w.svm.get_account(&t).unwrap().into();
                a.owner = progs.2;
                w.svm.set_account(t, a).unwrap();
                ix.accounts[i].pubkey = t;
            });
            let got = why(&r.as_ref().map(|_| ()).map_err(|f| f.clone()));
            sc.expect(&format!("init account {i} written by another program"), r.is_err() && (code.is_none() || r.err().unwrap().code == code), got);
        }
        let mint_edit = |o: usize, b: Vec<u8>| move |w: &mut World, ix: &mut Instruction| {
            let k = ix.accounts[7].pubkey;
            let mut a: Account = w.svm.get_account(&k).unwrap().into();
            a.data[o..o + b.len()].copy_from_slice(&b);
            w.svm.set_account(k, a).unwrap();
        };
        for (n, o, b) in [("senior mint with supply", 36, vec![1u8]), ("senior mint with other decimals", 44, vec![5]), ("senior mint with a freeze authority", 46, vec![1]), ("senior mint of somebody else", 4, vec![9]), ("senior mint without authority", 0, vec![0])] {
            let r = DirectStack::try_make(&mut sc.w, progs, d(), 0, 0, &[m], mint_edit(o, b));
            sc.expect_err(n, r, Some(terr::MINT_MISMATCH));
        }
        let r = DirectStack::try_make(&mut sc.w, progs, d(), 0, 0, &[m], |w, ix| { let k = ix.accounts[6].pubkey; let mut a: Account = w.svm.get_account(&k).unwrap().into(); a.data[0] = 1; w.svm.set_account(k, a).unwrap(); });
        sc.expect("a receipt in use", r.is_err(), "");
        // one time only
        let mut again = None;
        let e = DirectStack::try_make(&mut sc.w, progs, d(), 0, 0, &[m], |_, ix| again = Some(ix.clone())).unwrap();
        let mut ix = again.unwrap();
        ix.accounts[0].is_signer = false;
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect("a second InitTranche", r.is_err(), why(&r));
        // pins: once, by the upgrade authority
        let (pins, bump) = Address::find_program_address(&[ED_PINS_SEED], &e.tp);
        let (admin, mal) = (sc.w.admin.insecure_clone(), sc.w.user("mal", 1));
        let ix = ix_ed_pins(e.tp, admin.pubkey(), sc.w.core, e.matcher, pins, bump);
        let r = sc.w.send_as(&[ix], &[&admin]);
        sc.expect("pins cannot be written again", r.is_err(), why(&r));
        let ix = ix_ed_pins(e.tp, sc.w.key(mal), sc.w.core, e.matcher, pins, bump);
        let r = sc.w.send_users(&[ix], &[mal]);
        sc.expect("nor by somebody else", r.is_err(), why(&r));
    });
}

/// A copy of account `k` at a new address.
fn twin(w: &mut World, k: &Address) -> Address {
    let n = Keypair::new().pubkey();
    let a: Account = w.svm.get_account(k).map(|a| a.into()).unwrap_or_default();
    if a.lamports > 0 { w.svm.set_account(n, a).unwrap() }
    n
}

struct Bed2 { d: DirectStack, jane: Holder, sam: Holder, lp: DirectLp, amm: Amm, m: MarketId }
fn bed(sc: &mut Scenario, p: DirectParams, lockup: u64) -> Bed2 { bed_at(sc, p, lockup, 0) }
/// `each`: what one share of the vault costs before anybody comes, in atoms (0: a new vault, one atom).
fn bed_at(sc: &mut Scenario, p: DirectParams, lockup: u64, each: u64) -> Bed2 {
    let m = sc.w.market(MarketParams::default());
    let d = DirectStack::deploy(&mut sc.w, p, lockup, &[m]);
    if each > 0 { dear(&mut sc.w, &d, lockup, each) }
    let (jane, sam) = (d.holder(&mut sc.w, "jane", 5_000), d.holder(&mut sc.w, "sam", 5_000));
    d.deposit(&mut sc.w, &jane, J, 200 * M).unwrap_or_else(|f| panic!("jane: {f} {:?}", f.logs));
    d.deposit(&mut sc.w, &sam, S, 1_000 * M).unwrap_or_else(|f| panic!("sam: {f} {:?}", f.logs));
    let lp = DirectLp::new(&mut sc.w, d.vref(), "direct", 5_000);
    lp.deposit(&mut sc.w, 1_200 * M, &[]).unwrap();
    let amm = Amm::new(&mut sc.w, d.vault_pfl, d.matcher, &[m]);
    Bed2 { d, jane, sam, lp, amm, m }
}

/// Every account of every instruction, replaced by a twin, by another account of the list, or without its signature.
#[test]
fn wrong_accounts() {
    run("ed-wrong-accounts", file!(), Expect::Pass, NEW, |sc| {
        let b = bed(sc, DirectParams::default(), 0);
        let mal = b.d.holder(&mut sc.w, "mal", 5_000);
        let tr = sc.w.user("trader", 1_000);
        sc.w.deposit(tr, 500).unwrap();
        let (x, y) = (all(&sc.w, &b.sam, S) / 4, all(&sc.w, &b.jane, J) / 100);
        let ts = b.d.request(&mut sc.w, &b.sam, S, x).unwrap();
        let tj = b.d.request(&mut sc.w, &b.jane, J, y).unwrap();
        b.amm.fresh(&mut sc.w);
        b.amm.take(&mut sc.w, b.m, tr, 0, true, POS_SCALE).unwrap();
        b.d.to_ripe(&mut sc.w, &ts);
        b.d.to_window(&mut sc.w);
        b.amm.fresh(&mut sc.w);
        let tail = b.amm.tail(&sc.w);
        sc.expect_eq("setup: the vault has an open position", tail.len(), 3);
        let tk = Keypair::new();
        sc.w.alloc_at(tk.pubkey(), &b.d.tp, ED_TICKET_SIZE);
        let mut req = b.d.request_ix(&sc.w, &b.sam, tk.pubkey(), S, 5);
        req.accounts[1].is_signer = false; // simulated without the ticket's key: checked on its own below
        // (name, instructions, index of ours, signer, accounts whose twin is as good, with the reason)
        let good: Vec<(&str, Vec<Instruction>, usize, UserId, Vec<usize>)> = vec![
            // 3: any share account the user names; 7: own quote account, but the approval is for the first one, so its twin fails too
            ("deposit", b.d.deposit_ixs(&sc.w, &b.sam, S, 50 * M, 0, &tail), 1, b.sam.u, vec![3]),
            // 0: a config's twin cannot exist (only InitTranche writes one, and its own key signs)
            ("sync", vec![b.d.sync_ix(&sc.w, &tail)], 0, tr, vec![0]),
            // 1: a ticket's twin cannot exist (only this program writes such accounts); 7: any quote account of the owner
            ("exit senior", vec![b.d.exit_ix(&sc.w, &ts, 0, 0, &tail)], 0, b.sam.u, vec![1, 7]),
            ("exit junior", vec![b.d.exit_ix(&sc.w, &tj, 0, 0, &tail)], 0, b.jane.u, vec![1, 7]),
            // 4: any share account the owner names
            ("cancel", vec![b.d.cancel_ix(&sc.w, &ts)], 0, b.sam.u, vec![1, 4]),
        ];
        for (n, ixs, k, u, free) in &good {
            let r = simulate(&sc.w, ixs, &[*u]);
            sc.expect(&format!("{n}: lands as built"), r.is_ok(), format!("{r:?}"));
            let len = ixs[*k].accounts.len();
            for i in 0..len {
                if free.contains(&i) { continue }
                // cfg: a twin of the program's own state cannot exist either, and has another PDA; the owner's twin is not a wallet
                let mut v = ixs.clone();
                let t = twin(&mut sc.w, &v[*k].accounts[i].pubkey);
                v[*k].accounts[i].pubkey = t;
                v[*k].accounts[i].is_signer = false;
                let r = simulate(&sc.w, &v, &[*u]);
                sc.expect(&format!("{n}: account {i} is a twin"), r.is_err(), format!("{r:?}"));
                if ixs[*k].accounts[i].is_signer {
                    let mut v = ixs.clone();
                    v[*k].accounts[i].is_signer = false;
                    let r = simulate(&sc.w, &v[*k..], &[]);
                    sc.expect(&format!("{n}: account {i} does not sign"), r.is_err(), format!("{r:?}"));
                }
                let mut v = ixs.clone();
                v[*k].accounts[i] = v[*k].accounts[(i + 1) % len].clone();
                let r = simulate(&sc.w, &v, &[*u]);
                sc.expect(&format!("{n}: account {i} is the next one"), r.is_err(), format!("{r:?}"));
            }
            for cut in 1..len {
                let mut v = ixs.clone();
                v[*k].accounts.truncate(len - cut);
                let r = simulate(&sc.w, &v, &[*u]);
                sc.expect(&format!("{n}: {cut} accounts short"), r.is_err(), format!("{r:?}"));
            }
            let mut v = ixs.clone();
            v[*k].data.pop();
            if v[*k].data.len() > 1 { sc.expect(&format!("{n}: a byte short"), simulate(&sc.w, &v, &[*u]).is_err(), "") }
        }
        let r = sc.w.send_users(&[req], &[b.sam.u]);
        sc.expect("request without the ticket's signature", r.is_err(), why(&r));
        // somebody else's ticket, with every signature mal can give
        for t in [&ts, &tj] {
            let stolen = DTicket { kp: t.kp.insecure_clone(), cls: t.cls, holder: mal };
            sc.expect_err("mal exits it", simulate(&sc.w, &[b.d.exit_ix(&sc.w, &stolen, 0, 0, &tail)], &[mal.u]).map_err(|c| Fail { code: c, ix_index: None, text: String::new(), logs: vec![] }), Some(terr::TICKET_MISMATCH));
            sc.expect_err("mal cancels it", simulate(&sc.w, &[b.d.cancel_ix(&sc.w, &stolen)], &[mal.u]).map_err(|c| Fail { code: c, ix_index: None, text: String::new(), logs: vec![] }), Some(terr::TICKET_MISMATCH));
        }
        // the owner signs, but the money goes to mal
        let mut ix = b.d.exit_ix(&sc.w, &ts, 0, 0, &tail);
        ix.accounts[7].pubkey = sc.w.users[mal.u.0].tok;
        sc.expect_eq("paid to somebody else", simulate(&sc.w, &[ix], &[b.sam.u]), Err(Some(terr::BAD_DESTINATION)));
        // a second tranche of the same program: its config with this one's accounts and the other way round
        let o = DirectStack::try_make(&mut sc.w, (b.d.tp, b.d.pv, b.d.matcher, b.d.pins), DirectParams::default(), 0, 0, &[b.m], |_, _| {}).unwrap();
        let mut ix = b.d.exit_ix(&sc.w, &ts, 0, 0, &tail);
        ix.accounts[0].pubkey = o.cfg;
        sc.expect_eq("a ticket at another tranche", simulate(&sc.w, &[ix], &[b.sam.u]), Err(Some(terr::TICKET_MISMATCH)));
        // opcodes of the queue programs do not exist
        for op in [6u8, 7, 9, 10, 11, 12, 255] {
            let mut ix = b.d.exit_ix(&sc.w, &ts, 0, 0, &tail);
            ix.data[0] = op;
            sc.expect(&format!("opcode {op}"), simulate(&sc.w, &[ix], &[b.sam.u]).is_err(), "");
        }
        // used once
        let r = b.d.exit(&mut sc.w, &ts, 0, 0, &tail);
        sc.expect("the exit lands", r.is_ok(), format!("{r:?}"));
        let r = b.d.exit(&mut sc.w, &ts, 0, 0, &tail);
        sc.expect("not twice", r.is_err(), format!("{r:?}"));
        let r = b.d.cancel(&mut sc.w, &ts);
        sc.expect("nor back afterwards", r.is_err(), why(&r));
    });
}

/// Split of a gain and of losses, by hand. 200 junior and 1000 senior, half of the vault; target 30%.
#[test]
fn waterfall() {
    run("ed-waterfall", file!(), Expect::Pass, NEW, |sc| {
        let b = bed(sc, DirectParams::default(), 0);
        let cp = sc.w.user("cp", 5_000);
        sc.w.deposit(cp, 4_000).unwrap();
        let (cpp, v) = (sc.w.users[cp.0].pfl, b.d.vault_pfl);
        let near = |a: u128, b: u64| a.abs_diff(b as u128) <= 2_000; // the first deposit leaves 1,000 dead vault shares
        let sync = |sc: &mut Scenario| { let ix = b.d.sync_ix(&sc.w, &[]); sc.w.send_as(&[ix], &[]).unwrap(); };
        // the vault earns 240: the tranche's half is 120, the seniors' part of it 100, of which they get 30
        b.d.move_value(&mut sc.w, &cpp, &v, 240 * M);
        let m = b.d.m(&sc.w);
        sync(sc);
        let c = b.d.m(&sc.w);
        sc.expect("gain: 30 of 120 to the seniors", near(c.sv(), 1_030 * M) && near(c.jv(), 290 * M), format!("{c:?}"));
        sc.expect("a sync moves no value", m.sv() == c.sv() && m.jv() == c.jv(), "");
        sync(sc);
        sc.expect_eq("a second sync does nothing", b.d.m(&sc.w), c);
        // it loses 400: the tranche's 200 come from the juniors alone
        b.d.move_value(&mut sc.w, &v, &cpp, 400 * M);
        let c = b.d.m(&sc.w);
        sc.expect("loss: juniors first", near(c.sv(), 1_030 * M) && near(c.jv(), 90 * M), format!("{c:?}"));
        // and 400 more: 90 from the juniors, 110 from the seniors
        b.d.move_value(&mut sc.w, &v, &cpp, 400 * M);
        let c = b.d.m(&sc.w);
        sc.expect("then the seniors", near(c.sv(), 920 * M) && c.jv() == 0, format!("{c:?}"));
        let r = b.d.deposit(&mut sc.w, &b.jane, J, 10 * M);
        sc.expect_err("no deposit into an impaired tranche", r, Some(terr::IMPAIRED));
        // 300 come back: the seniors are whole first, nothing is shared out below the old mark
        b.d.move_value(&mut sc.w, &cpp, &v, 300 * M);
        sync(sc);
        let c = b.d.m(&sc.w);
        sc.expect("recovery: seniors first, no new claim", near(c.sv(), 1_030 * M) && near(c.jv(), 40 * M) && near(c.c, 1_030 * M), format!("{c:?}"));
        let r = b.d.deposit(&mut sc.w, &b.sam, S, 10 * M);
        sc.expect_err("no senior deposit without cover", r, Some(terr::COVER_VIOLATED));
        let r = { let s = sc.w.slot(); sc.w.set_slot(s + 16 - s % 16 + 8); b.d.deposit_here(&mut sc.w, &b.jane, J, 100 * M, 0, &[]) };
        sc.expect_err("a deposit outside the window", r, Some(terr::DEPOSIT_WINDOW));
        b.d.to_window(&mut sc.w);
        let r = b.d.deposit_here(&mut sc.w, &b.jane, J, 100 * M, u64::MAX, &[]);
        sc.expect_err("a deposit for fewer shares than asked", r, Some(terr::SLIPPAGE));
        let r = b.d.deposit(&mut sc.w, &b.jane, J, 100 * M);
        sc.expect("a junior may bring cover", r.is_ok(), why(&r));
        let r = b.d.deposit(&mut sc.w, &b.sam, S, 10 * M);
        sc.expect("and then a senior may come", r.is_ok(), why(&r));
    });
}

/// **What a direct holder can take out, a ticket of the same value can too** (`direct_same`), and nothing else is refused, with positions open
/// from none to the AMM's limit and prices moved both ways.
#[test]
fn same_gate_as_a_direct_holder() {
    run("ed-same-gate", file!(), Expect::Pass, NEW, |sc| {
        let (mut both, mut neither, mut edge) = (0, std::collections::BTreeMap::<u32, u32>::new(), 0);
        // `big`: a direct holder of 5,000 more makes room for a larger position and leaves again, so the rest of the vault stands at its limit
        for (q, pct, big) in [(1u64, 100u64, false), (12, 100, false), (23, 100, false), (23, 97, false), (23, 104, false), (70, 100, true), (70, 97, true), (70, 103, true)] {
            let mut s2 = Scenario::fresh("gate");
            let b = bed(&mut s2, DirectParams::default(), 0);
            let w = &mut s2.w;
            let tr = w.user("trader", 5_000);
            w.deposit(tr, 4_000).unwrap();
            let whale = DirectLp::new(w, b.d.vref(), "whale", 6_000);
            if big { whale.deposit(w, 5_000 * M, &[]).unwrap(); }
            let x = all(w, &b.sam, S);
            let t = b.d.request(w, &b.sam, S, x).unwrap();
            b.amm.fresh(w);
            b.amm.take(w, b.m, tr, 0, true, q * POS_SCALE).unwrap_or_else(|f| panic!("take {q}: {f} {:?}", f.logs));
            let p = w.mkt_u64(b.m, MKT_MARK_PRICE);
            w.set_price(b.m, p * pct / 100);
            b.d.to_ripe(w, &t);
            b.amm.fresh(w);
            b.amm.refresh_user(w, b.m, tr);
            b.amm.refresh_vault(w);
            let tail = b.amm.tail(w);
            if big { let q = whale.shares(w); whale.withdraw(w, q, &tail).unwrap_or_else(|f| panic!("whale: {f}")); }
            let st = b.d.m(w);
            for pct in (2..=100).step_by(7) {
                let part = x / 100 * pct;
                let v = st.value(S, part);
                // the direct holder asks for at least as much money
                let qd = (v * st.t / st.cap + 1) as u64;
                let direct = b.lp.would_withdraw(w, qd, &tail);
                let ours = simulate(w, &[b.d.exit_ix(w, &t, part, 0, &tail)], &[b.sam.u]);
                match (&direct, &ours) {
                    (Ok(()), Ok(())) => both += 1,
                    (Err(a), Err(c)) if a == c => *neither.entry(a.expect("a code of the vault or Core")).or_default() += 1,
                    // one vault share of rounding at the edge may only favour the ticket
                    (Err(_), Ok(())) => edge += 1,
                    _ => sc.expect(&format!("q {q} price {pct} part {pct}%"), false, format!("direct {direct:?}, ticket {ours:?}")),
                }
            }
            let half = simulate(w, &[b.d.exit_ix(w, &t, x, 0, &tail)], &[b.sam.u]);
            if pct == 100 && !big { sc.expect(&format!("half of the vault's capital can leave (q {q}, price {pct}%)"), half.is_ok(), format!("{half:?}")) }
        }
        println!("same gate: {both} land for both, refused for both by code {neither:?}, {edge} at the edge");
        sc.expect("both outcomes were met", both > 20 && neither.values().sum::<u32>() > 0, format!("{both} land, refused for both by code {neither:?}, {edge} at the edge"));
    });
}

/// The known limit of docs/earn-direct.md: a stranger brings money, fills the vault's market maker, and takes the money out again. Now the vault
/// refuses everybody (510), direct holders and tickets alike, until the position is closed. Then everybody is paid in full.
#[test]
fn a_full_market_maker_holds_everybody_alike() {
    run("ed-full-amm", file!(), Expect::Pass, NEW, |sc| {
        let b = bed(sc, DirectParams::default(), 0);
        let w = &mut sc.w;
        let tr = w.user("trader", 5_000);
        w.deposit(tr, 4_000).unwrap();
        let whale = DirectLp::new(w, b.d.vref(), "whale", 6_000);
        whale.deposit(w, 5_000 * M, &[]).unwrap();
        let x = all(w, &b.sam, S);
        let t = b.d.request(w, &b.sam, S, x).unwrap();
        b.amm.fresh(w);
        b.amm.take(w, b.m, tr, 0, true, 70 * POS_SCALE).unwrap();
        b.d.to_ripe(w, &t);
        b.amm.fresh(w);
        let tail = b.amm.tail(w);
        let q = whale.shares(w);
        whale.withdraw(w, q, &tail).unwrap();
        b.lp.withdraw(w, 600 * M, &tail).unwrap();
        let direct = b.lp.would_withdraw(w, 500 * M, &tail);
        let ours = simulate(w, &[b.d.exit_ix(w, &t, x / 2, 0, &tail)], &[b.sam.u]);
        sc.expect("a direct holder is refused with 510", direct == Err(Some(510)), format!("{direct:?}"));
        sc.expect("a ticket for as much with the same code", ours == Err(Some(510)), format!("{ours:?}"));
        b.amm.take(&mut sc.w, b.m, tr, 1, true, 70 * POS_SCALE).unwrap();
        b.amm.fresh(&mut sc.w);
        let (tail, want) = (b.amm.tail(&sc.w), b.d.m(&sc.w).exit(S, x).0);
        let r = b.d.exit(&mut sc.w, &t, 0, want, &tail);
        sc.expect("the position is closed: paid in full", matches!(r, Ok(g) if g == want), format!("{r:?} want {want}"));
    });
}

/// A vault with a lockup: everybody's deposit locks the tranche's whole receipt. Strangers deposit in the last slot of every window; the owner
/// still gets out `window + lockup` slots after the cycle began, in every cycle.
#[test]
fn lockup_strangers_cannot_hold_an_exit() {
    run("ed-lockup", file!(), Expect::Pass, NEW, |sc| {
        let p = DirectParams { withdraw_delay: 151, deposit_every: 400, deposit_window: 40, junior_notice: 1_102, ..DirectParams::default() };
        let b = bed(sc, p, 150);
        let eve = b.d.holder(&mut sc.w, "eve", 5_000);
        let tr = sc.w.user("trader", 1_000);
        sc.w.deposit(tr, 500).unwrap();
        b.amm.fresh(&mut sc.w);
        b.amm.take(&mut sc.w, b.m, tr, 0, true, POS_SCALE).unwrap();
        let x = all(&sc.w, &b.sam, S) / 8;
        for k in 0..4 {
            let t = b.d.request(&mut sc.w, &b.sam, S, x).unwrap();
            let s = sc.w.slot();
            sc.w.set_slot(s - s % 400 + 400 + 38);
            b.amm.fresh(&mut sc.w);
            let tail = b.amm.tail(&sc.w);
            let r = b.d.deposit_here(&mut sc.w, &eve, J, 20 * M, 0, &tail);
            sc.expect(&format!("cycle {k}: eve deposits in the last slot"), r.is_ok() && sc.w.slot() % 400 == 39, why(&r));
            b.d.to_ripe(&mut sc.w, &t);
            let c = sc.w.slot() - sc.w.slot() % 400;
            sc.w.set_slot((c + 187).max(sc.w.slot()));
            b.amm.fresh(&mut sc.w);
            let tail = b.amm.tail(&sc.w);
            let r = b.d.exit(&mut sc.w, &t, 0, 0, &tail);
            sc.expect(&format!("cycle {k}: locked until window + lockup"), r.is_err() == (sc.w.slot() % 400 < 189), format!("{r:?} at {}", sc.w.slot() % 400));
            if r.is_ok() { continue }
            sc.w.set_slot(c + 189);
            b.amm.fresh(&mut sc.w);
            let tail = b.amm.tail(&sc.w);
            let r = b.d.exit(&mut sc.w, &t, 0, 0, &tail);
            sc.expect(&format!("cycle {k}: paid in slot window + lockup of the cycle"), r.is_ok() && sc.w.slot() % 400 == 190, format!("{r:?} at {}", sc.w.slot() % 400));
        }
        let t = b.d.request(&mut sc.w, &b.sam, S, 1_000).unwrap();
        let r = b.d.exit(&mut sc.w, &t, 0, 0, &[]);
        sc.expect_err("not before the tranche's own wait", r, Some(derr::DELAY_ACTIVE));
    });
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

/// What one senior share claims, from the vault's price at each action that landed: no amount, class size or receipt goes into it. `err` bounds the rounding of the
/// program's whole numbers: four atoms of the class for every action. `from` is the claim and the mark when the seniors last came in: whatever happened since, the
/// claim lies between the floor `(mark / mark0) ^ target` and `1 + target * (mark / mark0 - 1)`; that check does not know who acted when.
#[derive(Debug)]
struct Path { claim: f64, mark: f64, err: f64, from: (f64, f64) }
impl Path {
    fn new(m: &M_) -> Path {
        let (claim, mark) = (m.c as f64 / m.s as f64, m.mc as f64 / m.mt as f64);
        Path { claim, mark, err: 4.0 / m.s as f64, from: (claim, mark) }
    }
    fn step(&mut self, m0: &M_, m1: &M_, bps: u64, synced: bool) {
        if !synced { return }
        let (mut p0, p1) = (m0.cap as f64 / m0.t as f64, m1.cap as f64 / m1.t as f64);
        if m1.r > m0.r { p0 = p1 } // a deposit: what it does to the vault's price is shared out too
        if m0.s > m0.sd && p0 > self.mark {
            let k = 1.0 + (p0 / self.mark - 1.0) * bps as f64 / 10_000.0;
            (self.claim, self.err) = (self.claim * k, self.err * k);
        }
        // it rises only while somebody is a senior, before the action or after it
        if m0.s > m0.sd { self.mark = self.mark.max(p0) }
        if m1.s > m1.sd { self.mark = self.mark.max(p1) }
        self.err += 4.0 / m0.s.min(m1.s) as f64 + self.claim * 1e-12;
        if m0.s <= m0.sd { *self = Path { mark: self.mark, from: (m1.c as f64 / m1.s as f64, self.mark), ..Path::new(m1) } } // only dead shares so far: their claim is dust
    }
    fn fits(&self, m: &M_) -> bool { (m.c as f64 / m.s as f64 - self.claim).abs() <= self.err }
    fn bounds(&self, bps: u64) -> (f64, f64) {
        let (x, b) = (self.mark / self.from.1, bps as f64 / 10_000.0);
        (self.from.0 * x.powf(b) * (1.0 - 1e-9) - self.err, self.from.0 * (1.0 + b * (x - 1.0)) * (1.0 + 1e-9) + self.err)
    }
}

/// The whole cast at random. After every landed action the books on chain equal the model's step, `Inv` holds, and unless the vault itself
/// lost money no class's share price fell. At the end everybody asks and everybody is out.
fn storm(sc: &mut Scenario, seed: u64, steps: usize, trade: bool) -> [u64; 6] {
    let mut g = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    // short waits, the numbers meant for devnet, or those on a vault with a lockup
    let (p, lockup) = match g.below(3) { 0 => (DirectParams::default(), 0), 1 => (real(), 0), _ => (real(), 4_400) };
    // every third run on a vault with dear shares, from 0.001 to 1 USDC: there a deposit moves the vault's price
    let each = if seed % 3 == 2 { [1_000, 30_000, 1_000_000][g.below(3) as usize] } else { 0 };
    let b = bed_at(sc, p.clone(), lockup, each);
    let d = &b.d;
    let mut hs = vec![b.jane, b.sam];
    for n in ["a", "b", "c"] { hs.push(d.holder(&mut sc.w, n, 5_000)) }
    let (cp, tr) = (sc.w.user("cp", 100_000), sc.w.user("trader", 100_000));
    sc.w.deposit(cp, 50_000).unwrap();
    sc.w.deposit(tr, 50_000).unwrap();
    let cpp = sc.w.users[cp.0].pfl;
    let whale = DirectLp::new(&mut sc.w, d.vref(), "whale", 5_000); // only compared with
    whale.deposit(&mut sc.w, 3_000 * M, &[]).unwrap();
    // another tranche on the same vault, with a holder of its own
    let d2 = DirectStack::try_make_at(&mut sc.w, (d.tp, d.pv, d.matcher, d.pins), p.clone(), (d.vault, d.vault_pfl, d.vault_auth, d.fee_tok), &[b.m]).unwrap_or_else(|f| panic!("second tranche: {f}"));
    let eve = d2.holder(&mut sc.w, "eve", 50_000);
    d2.deposit(&mut sc.w, &eve, J, 300 * M).unwrap();
    let mut t2: Vec<DTicket> = vec![];
    let mut tk: Vec<DTicket> = vec![];
    let mut path = Path::new(&d.m(&sc.w));
    let mut pos = 0u64;
    let (mut landed, mut refused, mut other, mut held, mut empty, mut back) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    for i in 0..steps {
        let dt = [0, 1, 3, p.withdraw_delay / 2, p.deposit_every / 3, p.deposit_window][g.below(6) as usize];
        let s = sc.w.slot() + dt;
        sc.w.set_slot(s);
        if trade { b.amm.fresh(&mut sc.w) }
        let tail = if trade { b.amm.tail(&sc.w) } else { vec![] };
        let m0 = d.m(&sc.w);
        let mut h = hs[g.below(hs.len() as u64) as usize];
        let mut cls = g.below(2) as u8;
        // in every other run there are times when all seniors leave
        let drain = seed % 2 == 1 && (i / 40) % 3 == 1;
        let mut lost = false;
        let act = g.below(12);
        let (name, want): (String, Option<Result<M_, Fail>>) = match act {
            0 | 1 => {
                if drain { cls = J }
                let a = 1 + g.below(400 * M);
                let bal = all(&sc.w, &h, cls);
                // a senior says how far below the mark the price may be
                let below = [0, 100, ANY_MARK][g.below(3) as usize];
                let far = cls == S && m0.below() > below as u128;
                let r = d.deposit_below(&mut sc.w, &h, cls, a, 0, &tail, below);
                sc.expect(&format!("{i} the mark is no further above the price than the senior accepts"), match &r { Ok(_) => !far, Err(f) => far || f.code != Some(derr::BELOW_MARK) }, format!("{r:?} below {} accepts {below}", m0.below()).chars().take(200).collect::<String>());
                let r = r.map(|_| {
                    let (mint, w) = m0.deposit(cls, a).expect("the model takes it too");
                    sc.expect_eq(&format!("{i} minted"), (all(&sc.w, &h, cls) - bal) as u128, mint);
                    w
                });
                (format!("deposit {cls} {a}"), Some(r))
            }
            2 | 3 => {
                if drain { if let Some(s) = hs.iter().find(|h| all(&sc.w, h, S) > 0) { (h, cls) = (*s, S) } }
                let bal = all(&sc.w, &h, cls);
                if bal == 0 { continue }
                let x = if drain { bal } else { 1 + g.below(bal) };
                let r = d.request(&mut sc.w, &h, cls, x);
                sc.expect(&format!("{i} a request always lands"), r.is_ok(), "");
                tk.push(r.unwrap_or_else(|f| panic!("{f}")));
                (format!("ask {cls} {x}"), Some(Ok(M_ { pj: m0.pj + if cls == J { x as u128 } else { 0 }, ..m0.clone() })))
            }
            4 if !tk.is_empty() && !drain => {
                let t = tk.swap_remove(g.below(tk.len() as u64) as usize);
                let x = d.ticket(&sc.w, &t.addr()).unwrap().shares as u128;
                let r = d.cancel(&mut sc.w, &t);
                sc.expect(&format!("{i} a ticket can always be taken back"), r.is_ok(), why(&r));
                ("back".into(), Some(Ok(M_ { pj: m0.pj - if t.cls == J { x } else { 0 }, ..m0.clone() })))
            }
            5..=7 if !tk.is_empty() => {
                let mut k = g.below(tk.len() as u64) as usize;
                if drain { k = tk.iter().position(|t| t.cls == S).unwrap_or(k) }
                let st = d.ticket(&sc.w, &tk[k].addr()).unwrap();
                let ask = if drain || g.below(2) == 0 { 0 } else { 1 + g.below(st.shares) };
                let x = if ask == 0 { st.shares } else { ask };
                let (pay, m1) = m0.exit(st.cls, x);
                let now = sc.w.slot();
                let ripe = now >= st.request_slot + p.withdraw_delay;
                let cover = (m1.c * p.junior_min_bps as u128).div_ceil(10_000);
                let room = st.cls == S || now >= st.request_slot + p.junior_notice || m1.nav().saturating_sub(m1.c) >= cover;
                let r = d.exit(&mut sc.w, &tk[k], ask, pay, &tail);
                if let Ok(got) = &r {
                    sc.expect(&format!("{i} paid what the model says, not early, not over the cover"), *got == pay && ripe && room, format!("{got} {pay} {ripe} {room}"));
                    if x == st.shares { tk.swap_remove(k); }
                } else if ripe && room && pay > 0 {
                    // only the vault can be in the way, and then it is for a direct holder too
                    let q = (m0.value(st.cls, x) * m0.t / m0.cap) as u64 + 1;
                    let locked = sc.w.slot() < sc.w.read_u64(&d.receipt, PVREC_LAST_DEPOSIT) + lockup;
                    if locked { held += 1; sc.expect(&format!("{i} the vault's lockup, and that only"), r.as_ref().err().unwrap().code == Some(501), format!("{r:?}")); }
                    sc.expect(&format!("{i} the control holds enough"), whale.shares(&sc.w) >= q, format!("{q}"));
                    let dr = whale.would_withdraw(&sc.w, q, &tail);
                    if !locked { println!("refused for both: {:?}", r.as_ref().err().unwrap().code); }
                    sc.expect(&format!("{i} refused, and a direct holder too, with the same code"), locked || dr == Err(r.as_ref().err().unwrap().code), format!("{r:?} direct {dr:?}"));
                }
                (format!("exit {} {x}", st.cls), Some(r.map(|_| m1)))
            }
            8 if g.below(2) == 0 => {
                // the other tranche: all of it is just another holder of the vault to this one
                let r = match (g.below(3), all(&sc.w, &eve, J)) {
                    (0, _) => { let a = M + g.below(200 * M); let c = if g.below(3) == 0 { S } else { J }; d2.deposit_here(&mut sc.w, &eve, c, a, 0, &tail).map(|_| ()) }
                    (1, h) if h > 0 => { let x = 1 + g.below(h); d2.request(&mut sc.w, &eve, J, x).map(|t| t2.push(t)) }
                    _ if !t2.is_empty() => { let k = g.below(t2.len() as u64) as usize; let r = d2.exit(&mut sc.w, &t2[k], 0, 0, &tail).map(|_| ()); if r.is_ok() { t2.swap_remove(k); } r }
                    _ => continue,
                };
                if r.is_ok() { other += 1 }
                ("other tranche".into(), Some(r.map(|_| { let m1 = d.m(&sc.w); M_ { t: m1.t, cap: m1.cap, ..m0.clone() } })))
            }
            8 => {
                let have = b.lp.shares(&sc.w); // one share stays: the vault closes an empty receipt
                let r = if have < 2 || g.below(2) == 0 { let a = M + g.below(300 * M); b.lp.deposit(&mut sc.w, a, &tail).map(|_| 0) } else { let q = 1 + g.below(have - 1); b.lp.withdraw(&mut sc.w, q, &tail) };
                ("direct holder".into(), Some(r.map(|_| { let m1 = d.m(&sc.w); M_ { t: m1.t, cap: m1.cap, ..m0.clone() } })))
            }
            9 => {
                let ix = d.sync_ix(&sc.w, &tail);
                let r = sc.w.send_as(&[ix], &[]);
                ("sync".into(), Some(r.map(|_| m0.sync())))
            }
            _ if trade => {
                let q = POS_SCALE * (1 + g.below(8));
                let r = if pos > 0 && g.below(2) == 0 { let q = pos; b.amm.take(&mut sc.w, b.m, tr, 1, true, q).map(|_| pos = 0) } else { b.amm.take(&mut sc.w, b.m, tr, 0, true, q).map(|_| pos += q) };
                if r.is_err() { refused += 1 }
                let px = sc.w.mkt_u64(b.m, MKT_MARK_PRICE);
                sc.w.set_price(b.m, px / 100 * (97 + g.below(7)));
                b.amm.fresh(&mut sc.w);
                b.amm.refresh_user(&mut sc.w, b.m, tr);
                b.amm.refresh_vault(&mut sc.w);
                lost = true;
                ("trade".into(), None)
            }
            _ => {
                let cap = m0.cap as u64;
                lost = g.below(2) == 0;
                let a = 1 + g.below(cap / 12);
                if lost { d.move_value(&mut sc.w, &d.vault_pfl, &cpp, a) } else { d.move_value(&mut sc.w, &cpp, &d.vault_pfl, a) }
                (format!("result {} {a}", if lost { "-" } else { "+" }), None)
            }
        };
        let m1 = d.m(&sc.w);
        if m1.s == m1.sd && m0.s > m0.sd { empty += 1 }
        if m1.s > m1.sd && m0.s == m0.sd && m0.sync().below() > 0 { back += 1 }
        match &want {
            Some(Ok(w)) => { landed += 1; sc.expect(&format!("{i} {name}: the books are the model's"), m1 == *w, format!("{m1:?} want {w:?}")) }
            Some(Err(_)) => { refused += 1; sc.expect(&format!("{i} {name}: refused changes nothing"), m1 == m0, "") }
            None => {}
        }
        sc.expect(&format!("{i} {name}: Inv"), m1.r <= m1.t && m1.t > 0 && 0 < m1.sd && m1.sd <= m1.s && 0 < m1.jd && m1.pj + m1.jd <= m1.j, format!("{m1:?}"));
        // the claim of a senior share follows the vault's price and nothing else (council earn-direct-1224-r1): `path` knows only the price at each action
        path.step(&m0, &m1, p.senior_target_bps, ["deposit", "exit", "sync"].iter().any(|n| name.starts_with(n)) && matches!(want, Some(Ok(_))));
        sc.expect(&format!("{i} {name}: a senior share's claim is what the prices at each action give"), path.fits(&m1), format!("{path:?} {m1:?}"));
        let (lo, hi, c1) = { let (lo, hi) = path.bounds(p.senior_target_bps); (lo, hi, m1.c as f64 / m1.s as f64) };
        sc.expect(&format!("{i} {name}: between the floor and the target, whoever acted when"), m1.s <= m1.sd || (lo <= c1 && c1 <= hi), format!("{lo} {c1} {hi} {path:?} {m1:?}"));
        sc.expect(&format!("{i} {name}: the claim is not above the mark (gain_by_price)"), m1.s <= m1.sd || m1.c <= m1.hw() + 2 * i as u128 + 2, format!("{m1:?}"));
        if !lost {
            sc.expect(&format!("{i} {name}: nobody's price fell"), m0.sv() * m1.s <= m1.sv() * m0.s && m0.jv() * m1.j <= m1.jv() * m0.j, format!("{m0:?} -> {m1:?}"));
        }
        let shares: u64 = hs.iter().map(|h| all(&sc.w, h, S)).sum::<u64>() + tk.iter().filter(|t| t.cls == S).map(|t| d.ticket(&sc.w, &t.addr()).unwrap().shares).sum::<u64>();
        sc.expect(&format!("{i} {name}: every senior share has an owner"), shares as u128 + m1.sd == m1.s, "");
    }
    // the end: the trader is gone, everybody asks for everything and waits for the notice
    if pos > 0 {
        b.amm.fresh(&mut sc.w);
        b.amm.take(&mut sc.w, b.m, tr, 1, true, pos).unwrap_or_else(|f| panic!("close: {f} {:?}", f.logs));
    }
    for h in &hs { for cls in [S, J] { let x = all(&sc.w, h, cls); if x > 0 { tk.push(d.request(&mut sc.w, h, cls, x).unwrap()) } } }
    for cls in [S, J] { let x = all(&sc.w, &eve, cls); if x > 0 { t2.push(d2.request(&mut sc.w, &eve, cls, x).unwrap()) } }
    let s = sc.w.slot() + p.junior_notice;
    sc.w.set_slot(s);
    b.amm.fresh(&mut sc.w);
    b.amm.refresh_user(&mut sc.w, b.m, tr);
    b.amm.refresh_vault(&mut sc.w);
    while !tk.is_empty() {
        let t = tk.swap_remove(g.below(tk.len() as u64) as usize);
        let (st, m) = (d.ticket(&sc.w, &t.addr()).unwrap(), d.m(&sc.w));
        let tail = b.amm.tail(&sc.w);
        let (pay, _) = m.exit(st.cls, st.shares);
        let r = if pay == 0 { d.cancel(&mut sc.w, &t).map(|_| 0) } else { d.exit(&mut sc.w, &t, 0, pay, &tail) };
        sc.expect("the end: everybody is out at the model's price", matches!(r, Ok(x) if x == pay), format!("{r:?} want {pay}"));
    }
    for t in t2 {
        let (st, m) = (d2.ticket(&sc.w, &t.addr()).unwrap(), d2.m(&sc.w));
        let tail = b.amm.tail(&sc.w);
        let (pay, _) = m.exit(st.cls, st.shares);
        let r = if pay == 0 { d2.cancel(&mut sc.w, &t).map(|_| 0) } else { d2.exit(&mut sc.w, &t, 0, pay, &tail) };
        sc.expect("the end: and the other tranche too", matches!(r, Ok(x) if x == pay), format!("{r:?} want {pay}"));
    }
    [landed, refused, other, held, empty, back]
}
use scenario_harness::addons::earn_direct::M as M_;

/// `EARN_DIRECT_SKIP`: start after this many seeds, so that a long run can be split over processes.
fn skip() -> u64 { std::env::var("EARN_DIRECT_SKIP").ok().and_then(|s| s.parse().ok()).unwrap_or(0) }
fn seeds() -> u64 { std::env::var("EARN_DIRECT_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(6) }
fn storms(id: &'static str, trade: bool, from: u64) {
    run(id, file!(), Expect::Pass, NEW, |sc| {
        let mut n = [0u64; 6];
        let unit = if trade { 1 } else { 10 }; // a run without trades takes a hundredth of the time
        let (runs, from) = (seeds() * unit, from + skip() * unit);
        for k in 0..runs {
            let mut s = Scenario::fresh("storm");
            let k4 = storm(&mut s, from + k, 300, trade);
            for i in 0..6 { n[i] += k4[i] }
            let v = s.verdict();
            sc.expect(&format!("seed {}", from + k), v == scenario_harness::scenario::Verdict::Pass, format!("{v:?}").chars().take(900).collect::<String>());
        }
        println!("{id}: {} actions landed, {} refused, {} of the other tranche, {} exits held by the lockup, {} times no senior left, {} times one came back below the mark", n[0], n[1], n[2], n[3], n[4], n[5]);
        sc.expect("the storm did something", seeds() < 6 || (n[0] > 100 * runs && n[1] > 0 && n[2] > 3 * runs && n[4] > 0 && (trade || n[3] > 0 && n[5] > 0)) /* six runs with trades may miss the lockup */, format!("{n:?}"));
    });
}
#[test]
fn storm_flat_a() { storms("ed-storm-flat-a", false, 1) }
#[test]
fn storm_flat_b() { storms("ed-storm-flat-b", false, 100_001) }
#[test]
fn storm_with_trades_a() { storms("ed-storm-trades-a", true, 2_001) }
#[test]
fn storm_with_trades_b() { storms("ed-storm-trades-b", true, 3_001) }

/// The bytes and account orders of every instruction, by role, and exit quotes for random states: `client/earn-direct.vectors.txt`. The
/// TypeScript client is checked against the same file (ci/check-earndirect-client.sh). `EARN_DIRECT_VECTORS=write` rewrites it.
#[test]
fn client_vectors() {
    run("ed-client-vectors", file!(), Expect::Pass, NEW, |sc| {
        let b = bed(sc, DirectParams::default(), 0);
        let (d, w) = (&b.d, &sc.w);
        let tk = DTicket { kp: Keypair::new(), cls: S, holder: b.sam };
        let x: Vec<Address> = (0..3).map(|_| Keypair::new().pubkey()).collect();
        let bump = Address::find_program_address(&[ED_SEED, d.cfg.as_ref()], &d.tp).1;
        let pb = Address::find_program_address(&[ED_PINS_SEED], &d.tp).1;
        let u = &w.users[b.sam.u.0];
        let roles: Vec<(Address, &str)> = vec![(d.cfg, "cfg"), (w.core, "percolator"), (w.dex, "dex"), (w.mint, "quoteMint"), (d.pv, "pvProgram"), (d.vault, "vault"), (d.receipt, "receipt"), (d.s_mint, "seniorMint"), (d.j_mint, "juniorMint"), (d.pda, "pda"),
            (d.vault_pfl, "vaultPfl"), (d.pins, "pins"), (tk.addr(), "ticket"), (u.kp.pubkey(), "user"), (u.tok, "userTok"), (b.sam.s_tok, "userShareTok"), (d.vault_auth, "vaultAuth"), (w.vault, "dexVault"), (TOKEN_PROGRAM_ID, "tokenProgram"), (SYSTEM_PROGRAM_ID, "system"),
            (w.admin_key(), "authority"), (d.tp, "program"), (program_data_of(&d.tp), "programData"), (x[0], "market"), (x[1], "ammCtx"), (x[2], "feed")];
        let show = |n: &str, ix: &Instruction, bump_at: Option<(usize, u8)>| {
            let mut data = ix.data.clone();
            if let Some((o, v)) = bump_at { assert_eq!(data[o], v); data[o] = 0 }
            let hex: String = data.iter().map(|b| format!("{b:02x}")).collect();
            let a: Vec<String> = ix.accounts.iter().map(|m| format!("{}{}{}", roles.iter().find(|(k, _)| *k == m.pubkey).map(|r| r.1).unwrap_or("?"), if m.is_writable { ":w" } else { "" }, if m.is_signer { ":s" } else { "" })).collect();
            format!("ix {n} {hex} {}\n", a.join(","))
        };
        let p = DirectParams { senior_target_bps: 3001, junior_min_bps: 1002, withdraw_delay: 4503, junior_notice: 216_004, deposit_every: 36_005, deposit_window: 9_006 };
        let mut out = String::from("# written by tests/earn_direct_core.rs client_vectors; read by e2e/earn-direct-client-unit.ts\n");
        out += &show("initPins", &ix_ed_pins(d.tp, w.admin_key(), w.core, d.pv, d.pins, pb), Some((1, pb)));
        out += &show("initTranche", &ix_ed_init(d.tp, &[d.cfg, w.core, w.dex, w.mint, d.pv, d.vault, d.receipt, d.s_mint, d.j_mint, d.pda, d.vault_pfl, d.pins], bump, &p), Some((1, bump)));
        out += &show("sync", &d.sync_ix(w, &x), None);
        let dep = d.deposit_ixs_below(w, &b.sam, S, 1_234_567, 89, &x, 90);
        out += &show("approve", &dep[0], None);
        out += &show("deposit", &dep[1], None);
        out += &show("requestExit", &d.request_ix(w, &b.sam, tk.addr(), S, 777), None);
        out += &show("cancelExit", &d.cancel_ix(w, &tk), None);
        out += &show("exit", &d.exit_ix(w, &tk, 555, 444, &x), None);
        let mut g = Rng(0x5EED_0F_EA51);
        for i in 0..200 {
            let t = 1_000 + g.below(if i % 4 == 0 { 1 << 22 } else { 1 << 50 }) as u128; // every fourth: few, dear shares
            let r = 1 + g.below(t as u64) as u128;
            let cap = 1 + g.below(1 << 50) as u128;
            let mt = 1_000 + g.below(1 << 50) as u128;
            let mc = 1 + mt * cap / t * (50 + g.below(100) as u128) / 100;
            let c = r * mc / mt * g.below(121) as u128 / 100;
            let (s, j) = (2_000 + g.below(1 << 48) as u128, 2_000 + g.below(1 << 48) as u128);
            let m = M_ { r, t, cap, c, mc, mt, s, sd: 1_000, j, jd: 1_000, pj: j - 1_000, bps: g.below(10_001) as u128 };
            let (cls, min) = (g.below(2) as u8, g.below(10_001) as u128);
            let q = 1 + g.below(if cls == S { (s - 1_000) as u64 } else { (j - 1_000) as u64 });
            let (paid, n) = m.exit(cls, q);
            let held = cls == S || n.nav().saturating_sub(n.c) >= (n.c * min).div_ceil(10_000);
            out += &format!("quote {r} {t} {cap} {c} {mc} {mt} {s} {j} {} {min} {cls} {q} = {} {} {} {} {held} {} {} {}\n", m.bps, m.nav(), m.claim(), m.value(cls, q), paid, m.below(), m.deposit_quote(cls, q).0, m.deposit_quote(cls, q).1);
        }
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../client/earn-direct.vectors.txt");
        if std::env::var("EARN_DIRECT_VECTORS").as_deref() == Ok("write") { std::fs::write(&path, &out).unwrap() }
        sc.expect("the committed vectors are the driver's", std::fs::read_to_string(&path).unwrap_or_default() == out, "client/earn-direct.vectors.txt");
    });
}
