//! #392 in OUR RiskController Split: the holder portfolio `holderPfl` must hold lamports.
//! A closed portfolio leaves a stale RC taker record (magnitude X). The same key comes back in ONE transaction (System Allocate + Assign, never
//! funded), a P2P leg of X+1 makes the record bigger than the leg, and RC Split moves the 3 atoms in excess into the shared receiver. On a pre-fix
//! RC the receiver keeps the leg while the runtime deletes the holder at the end of the transaction: 3 atoms with no holder (vault grows by the deposit).
//! Control: the same sequence with the holder funded lands, the receiver takes 3 atoms and the record falls by 3.
//! Which check refuses: the release Core refuses the ghost at InitPortfolio (ixs[1], early); with ADDON392_STRICT=1 (pre-392 Core) only the RC
//! Split instruction itself may refuse. Red-first: old RC + pre-392 Core accepts the ghost (3 atoms stay in the receiver).
//! Adapted from the council risk seat round 2 (split_case).
mod ghost_common;
use ghost_common::*;
use scenario_harness::addons::risk::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const ELF: &str = "risk_controller_optb";
const X: u64 = 20 * POS_SCALE;
const DEP: u64 = 5_000 * 1_000_000;

fn transfer(from: Address, to: Address, lamports: u64) -> Instruction {
    let mut d = 2u32.to_le_bytes().to_vec();
    d.extend_from_slice(&lamports.to_le_bytes());
    Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &d, vec![AccountMeta::new(from, true), AccountMeta::new(to, false)])
}

/// `funded = true`: control (holder funded in the same tx); `false`: ghost holder.
fn split_case(sc: &mut Scenario, funded: bool) {
    let tag = if funded { "Split control (funded holder)" } else { "Split ghost holder" };
    let (core, dex, mint, vault, payer) = (sc.w.core, sc.w.dex, sc.w.mint, sc.w.vault, sc.w.payer.pubkey());
    let rc = RiskStack::deploy(&mut sc.w, ELF, RiskParams::default());
    let (u, b, d) = (sc.w.user("holder", 50_000), sc.w.user("buyer", 50_000), sc.w.user("seller", 50_000));
    for x in [b, d] {
        let r = sc.w.deposit(x, 20_000);
        sc.expect_ok("counterparty deposit", r);
    }
    let kp = Keypair::new();
    let p = kp.pubkey();
    let (uk, ut) = (sc.w.users[u.0].kp.insecure_clone(), sc.w.users[u.0].tok);
    let owner = uk.pubkey();
    let mkt = sc.w.mkt(rc.market);
    let bk = rc.book(&sc.w);
    let mark = sc.w.mkt_u64(rc.market, MKT_MARK_PRICE);
    let birth = |fund: bool| {
        let mut v = vec![];
        if fund {
            v.push(transfer(payer, p, 1_000_000_000));
        }
        v.push(ix_init_portfolio(core, dex, p, owner));
        v.push(ix_collateral(core, dex, p, owner, ut, mint, vault, DEP, false));
        v
    };
    // 1. funded life: RC long X, P2P hand-off of the leg, withdraw all, Core CloseAccount -> the record keeps mag X
    let mut ixs = birth(true);
    ixs.push(cu_limit(1_400_000));
    ixs.push(ix_trade_rc(&bk, p, owner, true, X, 0, false, &[]));
    let r = send_ghost_ok(sc, &[(&kp, core, PFL_SIZE)], ixs, &[&uk]);
    sc.expect_ok(&format!("{tag}: funded life, RC long X"), r);
    let bkp = sc.w.users[b.0].kp.insecure_clone();
    let bp = sc.w.users[b.0].pfl;
    let r = sc.w.send_raw(&[cu_limit(1_400_000), ix_trade(core, dex, mkt, bp, bkp.pubkey(), p, owner, TRADE_NETTED, X, mark)], &[&bkp, &uk]);
    sc.expect_ok(&format!("{tag}: P2P hand-off"), r);
    let cap = sc.w.read_u64(&p, PFL_CAPITAL);
    let r = sc.w.send_raw(&[ix_collateral(core, dex, p, owner, ut, mint, vault, cap, true), ix_close_account(core, p, owner, payer)], &[&uk]);
    sc.expect_ok(&format!("{tag}: withdraw all + CloseAccount"), r);
    let rk = derive_taker_rec(&rc.prog, &rc.cfg, &p).0;
    let rec = |sc: &Scenario| parse_taker_rec(&sc.w.svm.get_account(&rk).unwrap().data).unwrap().mag;
    let m0 = rec(sc);
    sc.expect(&format!("{tag}: portfolio gone, record stale"), m0 == X && sc.w.svm.get_account(&p).map(|a| a.lamports).unwrap_or(0) == 0, format!("mag {m0}"));
    // 2. one transaction: same key again, P2P leg of X+1, RC Split
    let dk = sc.w.users[d.0].kp.insecure_clone();
    let dp = sc.w.users[d.0].pfl;
    let mut ixs = birth(funded);
    ixs.insert(0, cu_limit(1_400_000));
    ixs.push(ix_trade(core, dex, mkt, p, owner, dp, dk.pubkey(), TRADE_NETTED, X + 1, mark));
    ixs.push(ix_split(&bk, p, owner, Some((ut, mint, vault))));
    let before = (sc.w.svm.get_account(&rc.cfg).unwrap().data, leg_in(&sc.w, &rc.rx_long, sc.w.markets[rc.market.0].id), rc.lp_leg(&sc.w), sc.w.tok_balance(&vault), sc.w.tok_balance(&ut));
    if funded {
        let r = send_ghost_ok(sc, &[(&kp, core, PFL_SIZE)], ixs, &[&uk, &dk]);
        sc.expect_ok(&format!("{tag}: lands"), r);
        sc.w.extra_portfolios.push(p); // test bookkeeping: count the re-created portfolio in the conservation sum
        let rx = leg_in(&sc.w, &rc.rx_long, sc.w.markets[rc.market.0].id);
        let m = rec(sc);
        sc.expect(&format!("{tag}: receiver took 3 atoms, record fell by 3"), rx == Some((SIDE_LONG, 3)) && m == X - 3, format!("rx {rx:?} rec {m}"));
    } else {
        // release Core refuses the ghost at InitPortfolio (ixs[1], after the cu_limit); ADDON392_STRICT=1 demands the refusal at RC Split itself
        expect_ghost_refused_early(sc, "Split ghost holder: refused with AccountNotRentExempt at RC Split", &[(&kp, core, PFL_SIZE)], ixs, &[&uk, &dk], &[1]);
        let after = (sc.w.svm.get_account(&rc.cfg).unwrap().data, leg_in(&sc.w, &rc.rx_long, sc.w.markets[rc.market.0].id), rc.lp_leg(&sc.w), sc.w.tok_balance(&vault), sc.w.tok_balance(&ut));
        sc.expect("Split ghost holder: cfg bytes, receiver leg, LP leg, vault, wallet unchanged", before == after, format!("rx {:?} -> {:?}, vault {} -> {}", before.1, after.1, before.3, after.3));
        let m = rec(sc);
        sc.expect_eq("Split ghost holder: stale record unchanged", m, X);
    }
}

#[test]
fn addon_392_risk_split_control() {
    run("addon-392-risk-split-control", file!(), Expect::Pass, &["core_percolator", ELF], |sc| split_case(sc, true));
}

#[test]
fn addon_392_risk_split_ghost_holder() {
    run("addon-392-risk-split-ghost", file!(), Expect::Pass, &["core_percolator", ELF], |sc| split_case(sc, false));
}
