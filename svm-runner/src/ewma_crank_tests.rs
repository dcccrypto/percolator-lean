//! The EwmaOracle cranks `[1, kind]` for a Custom feed, a Pyth feed and a settling oracle.
use super::*;
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

pub(crate) const EWO_SIZE: usize = 416;
const CUSTOM: u8 = 0;
const PYTH: u8 = 1;
const SWITCHBOARD: u8 = 3;
const SETTLING: u8 = 4;
const CFG_STATE: usize = 4;

fn feed(price: u64, slot: u64) -> Vec<u8> {
    let mut d = vec![0u8; 32];
    d[0..4].copy_from_slice(b"FEED");
    d[8..16].copy_from_slice(&price.to_le_bytes());
    d[16..24].copy_from_slice(&1000u64.to_le_bytes());
    d[24..32].copy_from_slice(&slot.to_le_bytes());
    d
}

fn pyth(price: i64, published: i64, posted: u64) -> Vec<u8> {
    let mut d = vec![0u8; 133];
    d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
    d[40] = 1; // fully verified
    d[41..73].copy_from_slice(&[0x99; 32]);
    d[73..81].copy_from_slice(&price.to_le_bytes());
    d[89..93].copy_from_slice(&(-8i32).to_le_bytes());
    d[93..101].copy_from_slice(&published.to_le_bytes());
    d[125..133].copy_from_slice(&posted.to_le_bytes());
    d
}

/// The data of `InitEwmaOracle`. `numbers`: after-hours band, feed age, feed confidence, horizon, expiry slot, lowest
/// and highest settle price, settle age, settle confidence. An id of zeros pins nothing.
pub(crate) fn init_data(mode: u8, feed: u8, settle: u8, numbers: [u64; 9], id: [u8; 32]) -> Vec<u8> {
    let mut data = vec![0, (mode == 1) as u8, mode, feed, settle];
    data.extend(numbers.iter().flat_map(|n| n.to_le_bytes()));
    data.extend(id);
    data.extend([0; 32]);
    data
}

/// Written directly: an account owned by the feed publisher's program, which only that program
/// can change on chain.
fn publish(w: &mut World, at: Address, owner: Address, price: u64) {
    let slot = w.svm.get_sysvar::<Clock>().slot;
    let data = feed(price, slot);
    w.svm.set_account(at, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
}

#[test]
fn ewma_custom_and_settling_cranks() {
    let mut w = World::new();
    let ewo = Address::new_unique();
    w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    let publisher = Address::new_unique();
    let perc = w.core;

    let custom = create_prog_acc(&mut w.svm, &publisher, 32);
    publish(&mut w, custom, publisher, 100 * U);

    let settle = create_prog_acc(&mut w.svm, &publisher, 32);
    publish(&mut w, settle, publisher, 100 * U);

    // one market and one oracle on it
    let oracle = |w: &mut World, mode: u8, expiry: u64, kind: u8, live: Address, pin: Option<u8>|
        -> (Address, Address, Address) {
        let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
        let cfg = kp.pubkey();
        let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
        let funding_cfg = pack_funding_cfg(100, 500, 50, 1800);
        let terms = Terms { trade_fee_bps: 10, max_move_bps: 80, funding_cfg, ..w.terms() };
        let m = market_without_price(&mut w.svm, &w.payer, perc, w.dex, w.mint, pda, &terms);
        w.markets.push(m);
        let numbers = [300, 60, 500, 72_000, expiry, U, 200 * U, 60, 500];
        let data = init_data(mode, kind, CUSTOM, numbers, [pin.unwrap_or(0); 32]);
        let mut accounts = vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(perc, false),
            AccountMeta::new_readonly(m, false),
            AccountMeta::new_readonly(live, false),
        ];
        if mode == 1 { accounts.push(AccountMeta::new_readonly(settle, false)); }
        w.send(Instruction { program_id: ewo, accounts, data }, &[&kp]).unwrap();
        (cfg, m, pda)
    };
    let crank = |cfg: Address, m: Address, live: Address, pda: Address, data: Vec<u8>| Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new(m, false),
            AccountMeta::new_readonly(live, false),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(perc, false),
        ],
        data,
    };
    let refused = |w: &mut World, ix: Instruction, mkt: Address, why: &str| {
        let before = w.data(mkt);
        w.send(ix, &[]).expect_err(why);
        assert_eq!(w.data(mkt), before, "{why}: nothing changes");
    };

    let (cfg, m, pda) = oracle(&mut w, 0, 0, CUSTOM, custom, None);

    // the first price, and an open position, so that the next steps are limited
    w.wait(1);
    publish(&mut w, custom, publisher, 100 * U);
    w.send(crank(cfg, m, custom, pda, vec![1, CUSTOM]), &[]).unwrap();
    let (ann, bob) = (w.owner(5_000 * U), w.owner(5_000 * U));
    w.trade(m, &ann, &bob, 10 * U).unwrap();

    // a usable quote: one step of at most mark * 80 / 10000
    w.wait(2);
    publish(&mut w, custom, publisher, 200 * U);
    w.send(crank(cfg, m, custom, pda, vec![1, CUSTOM]), &[]).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), 100_800_000, "two slots later: 80 bps");

    refused(&mut w, crank(cfg, m, custom, pda, vec![1, CUSTOM]), m, "second crank in one slot");

    // one slot later the step is halved
    w.wait(1);
    publish(&mut w, custom, publisher, 200 * U);
    refused(&mut w, crank(cfg, m, custom, pda, vec![1, SWITCHBOARD]), m, "the config says Custom");
    refused(&mut w, crank(cfg, m, custom, pda, vec![1, SETTLING]), m, "the oracle is live");
    refused(&mut w, crank(cfg, m, custom, pda, vec![1, 1]), m, "the config says Custom, not Pyth");
    refused(&mut w, crank(cfg, m, custom, pda, vec![1]), m, "no kind");
    let other = create_prog_acc(&mut w.svm, &publisher, 32);
    publish(&mut w, other, publisher, 200 * U);
    refused(&mut w, crank(cfg, m, other, pda, vec![1, CUSTOM]), m, "another feed account");
    w.send(crank(cfg, m, custom, pda, vec![1, CUSTOM]), &[]).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), 101_203_200, "one slot later: 40 bps");

    // a stale quote in an empty market
    w.wait(100);
    refused(&mut w, crank(cfg, m, custom, pda, vec![1, CUSTOM]), m, "stale feed, empty market");

    // settlement: TriggerSettle latches 102, the settling crank goes there and terminates
    let expiry = w.svm.get_sysvar::<Clock>().slot + 10;
    publish(&mut w, custom, publisher, 100 * U);
    let (cfg, m, pda) = oracle(&mut w, 1, expiry, CUSTOM, custom, None);
    let trigger = |data: Vec<u8>| Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(m, false),
            AccountMeta::new_readonly(settle, false),
            AccountMeta::new_readonly(perc, false),
        ],
        data,
    };
    publish(&mut w, settle, publisher, 102 * U);
    refused(&mut w, trigger(vec![2, CUSTOM]), cfg, "before expiry");
    w.wait(20);
    refused(&mut w, trigger(vec![2, CUSTOM]), cfg, "a quote from before expiry, within the age limit");
    publish(&mut w, settle, publisher, 201 * U);
    refused(&mut w, trigger(vec![2, CUSTOM]), cfg, "above the highest settle price");
    publish(&mut w, settle, publisher, 102 * U);
    refused(&mut w, trigger(vec![2, PYTH]), cfg, "the config says Custom");
    w.send(trigger(vec![2, CUSTOM]), &[]).unwrap();
    assert_eq!(read_u8(&w.svm, &cfg, CFG_STATE), 1, "settling");
    refused(&mut w, crank(cfg, m, custom, pda, vec![1, CUSTOM]), m, "a settling oracle reads no feed");
    w.send(crank(cfg, m, custom, pda, vec![1, SETTLING]), &[]).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), 102 * U, "empty market: straight there");
    assert_eq!(read_u8(&w.svm, &cfg, CFG_STATE), 2, "terminated");

    // Pyth: the age is in seconds of unix time, and a pinned feed id must match
    let mut clock = w.svm.get_sysvar::<Clock>();
    clock.unix_timestamp = 1_760_000_000;
    w.svm.set_sysvar(&clock);
    let live = create_prog_acc(&mut w.svm, &publisher, 133);
    let post = |w: &mut World, price: i64, age: i64| {
        let now = w.svm.get_sysvar::<Clock>();
        let data = pyth(price, now.unix_timestamp - age, now.slot);
        w.svm.set_account(live, Account { lamports: 10_000_000, data, owner: publisher,
            executable: false, rent_epoch: 0 }).unwrap();
    };
    post(&mut w, 10_000_000_000, 0);
    let (cfg, m, pda) = oracle(&mut w, 0, 0, PYTH, live, Some(0x99));
    let (pinned, pm, ppda) = oracle(&mut w, 0, 0, PYTH, live, Some(0x11));
    w.wait(2);
    post(&mut w, 10_200_000_000, 61);
    refused(&mut w, crank(cfg, m, live, pda, vec![1, PYTH]), m, "61 seconds old, limit 60");
    post(&mut w, 10_200_000_000, -31);
    refused(&mut w, crank(cfg, m, live, pda, vec![1, PYTH]), m, "dated 31 seconds ahead");
    post(&mut w, 10_200_000_000, 1_760_000_001);
    refused(&mut w, crank(cfg, m, live, pda, vec![1, PYTH]), m, "a negative publish time");
    post(&mut w, 10_200_000_000, 60);
    refused(&mut w, crank(pinned, pm, live, ppda, vec![1, PYTH]), pm, "another feed id");
    w.send(crank(cfg, m, live, pda, vec![1, PYTH]), &[]).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), 102 * U, "1e-8 scaled to 1e-6");
}
