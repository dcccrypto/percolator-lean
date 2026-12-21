//! Shared fixture for the custody scenarios: one market, alice opens a custody position, funds it and goes long against bob.
#![allow(dead_code)]
use scenario_harness::addons::custody::*;
use scenario_harness::core::*;
use scenario_harness::scenario::Scenario;
use scenario_harness::world::{MarketId, UserId};

pub const NEED: &[&str] = &["core_percolator", "position_custody"];
pub const U: u64 = 1_000_000;

pub struct Fx {
    pub m: MarketId,
    pub st: CustodyStack,
    pub alice: UserId,
    pub bob: UserId,
    pub carol: UserId,
    pub eve: UserId,
    pub pos: Position,
}

/// Market (`mp`), users alice / bob / carol / eve (10,000 USDC each), custody deployed, alice's position opened (NFT in her wallet).
/// bob holds 3,000 USDC in Core as the counterparty. No deposit into the custody portfolio and no trade yet.
pub fn opened(sc: &mut Scenario, mp: MarketParams) -> Fx {
    let m = sc.w.market(mp);
    let alice = sc.w.user("alice", 10_000);
    let bob = sc.w.user("bob", 10_000);
    let carol = sc.w.user("carol", 10_000);
    let eve = sc.w.user("eve", 10_000);
    sc.w.deposit(bob, 3_000).unwrap();
    let st = CustodyStack::deploy(&mut sc.w);
    let pos = st.open(&mut sc.w, alice).unwrap_or_else(|e| panic!("Open: {e} {:?}", e.logs));
    Fx { m, st, alice, bob, carol, eve, pos }
}

/// `opened` + alice deposits `dep` USDC into the custody portfolio + custody goes long `qty` (POS_SCALE units) against bob.
pub fn traded(sc: &mut Scenario, mp: MarketParams, dep: u64, qty: u64) -> Fx {
    let fx = opened(sc, mp);
    fx.st.deposit(&mut sc.w, &fx.pos, fx.alice, dep).unwrap_or_else(|e| panic!("deposit: {e}"));
    let h = fx.st.holder_of(&sc.w, &fx.pos, fx.alice);
    fx.st
        .trade(&mut sc.w, &fx.pos, &h, fx.alice, fx.m, fx.bob, SIDE_CUSTODY_LONG, TRADE_OPEN, qty)
        .unwrap_or_else(|e| panic!("custody trade: {e} {:?}", e.logs));
    fx
}

/// free capital + locked margin of a portfolio account
pub fn equity(sc: &Scenario, pfl: &solana_address::Address) -> u64 {
    sc.w.read_u64(pfl, PFL_CAPITAL) + sc.w.read_u64(pfl, PFL_TOTAL_LOCKED_MM)
}
