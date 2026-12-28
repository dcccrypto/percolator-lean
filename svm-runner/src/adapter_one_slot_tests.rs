//! An OracleAdapter's average moves once for each newer publication, also for many of them in one slot, after the price
//! that they showed is over. With the control that bounds it: a keeper that records the same publications live takes
//! the mark further. The compiled programs.
use super::*;
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

const PYTH: u8 = 1;
const FEED_ID: [u8; 32] = [0x42; 32];
const T0: i64 = 1_760_000_000;

/// A market on a smoothed Pyth adapter: 10% weight for a new publication, no deviation limit, steps of 0.8%.
/// Alice is short 100 units at $100 and Bob is long.
struct Story {
    w: World,
    program: Address,
    adapter: Address,
    feed: Address,
    market: Address,
    signer: Address,
    /// The highest mark that a crank has given.
    top: u64,
}

impl Story {
    fn new() -> Self {
        let mut w = World::new();
        let program = Address::new_unique();
        w.svm.add_program(program, &elf("oracle_adapter.so")).unwrap();
        let feed = create_prog_acc(&mut w.svm, &Address::new_unique(), 133);
        let kp = create_prog_acc_kp(&mut w.svm, &program, 464);
        let adapter = kp.pubkey();
        let (signer, _) = Address::find_program_address(&[b"orac", adapter.as_ref()], &program);
        let terms = Terms { max_move_bps: 80, ..w.terms() };
        let market = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, signer, &terms);
        w.markets.push(market);
        let mut s = Story { w, program, adapter, feed, market, signer, top: 0 };
        s.publish(100 * U, T0);
        // op 0: a Pyth feed, at most 60 s old and 5% uncertain, alpha 1000, no deviation limit, not after hours
        let mut data = vec![0u8; 101];
        data[2] = PYTH;
        data[4..12].copy_from_slice(&60u64.to_le_bytes());
        data[12..20].copy_from_slice(&500u64.to_le_bytes());
        data[20..52].copy_from_slice(&FEED_ID);
        data[85..93].copy_from_slice(&1_000u64.to_le_bytes());
        let accounts = vec![
            AccountMeta::new(adapter, true),
            AccountMeta::new_readonly(signer, false),
            AccountMeta::new_readonly(s.w.core, false),
            AccountMeta::new_readonly(market, false),
            AccountMeta::new_readonly(feed, false),
        ];
        s.w.send(Instruction { program_id: program, accounts, data }, &[&kp]).unwrap();
        s.clock(T0, 1);
        s.record(100 * U, T0);
        s.crank();
        let (alice, bob) = (s.w.owner(10_000 * U), s.w.owner(10_000 * U));
        s.w.trade(s.market, &bob, &alice, 100 * U).unwrap();
        s
    }

    /// The chain is `slots` further, and its time is `now`.
    fn clock(&mut self, now: i64, slots: u64) {
        self.w.wait(slots);
        let mut clock = self.w.svm.get_sysvar::<Clock>();
        clock.unix_timestamp = now;
        self.w.svm.set_sysvar(&clock);
    }

    /// The feed account holds Pyth's publication of `at`. Written directly: on chain only the Pyth programs write it,
    /// and only with a publication that is newer than the one it holds.
    fn publish(&mut self, price: u64, at: i64) {
        let posted = self.w.svm.get_sysvar::<Clock>().slot;
        let mut d = vec![0u8; 133];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = 1;
        d[41..73].copy_from_slice(&FEED_ID);
        d[73..81].copy_from_slice(&price.to_le_bytes());
        d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        d[93..101].copy_from_slice(&at.to_le_bytes());
        d[125..133].copy_from_slice(&posted.to_le_bytes());
        let account = Account { lamports: 10_000_000, data: d, owner: self.program, executable: false, rent_epoch: 0 };
        self.w.svm.set_account(self.feed, account).unwrap();
    }

    /// Publishes and records (op 2).
    fn record(&mut self, price: u64, at: i64) {
        self.publish(price, at);
        let accounts = vec![AccountMeta::new(self.adapter, false), AccountMeta::new_readonly(self.feed, false)];
        self.w.send(Instruction { program_id: self.program, accounts, data: vec![2, PYTH] }, &[]).unwrap();
    }

    /// Op 1.
    fn crank(&mut self) {
        let accounts = vec![
            AccountMeta::new(self.adapter, false),
            AccountMeta::new(self.market, false),
            AccountMeta::new_readonly(self.signer, false),
            AccountMeta::new_readonly(self.w.core, false),
        ];
        self.w.send(Instruction { program_id: self.program, accounts, data: vec![1] }, &[]).unwrap();
        self.top = self.top.max(self.mark());
    }

    fn mark(&self) -> u64 {
        self.w.of_market(self.market, "markPrice")
    }

    fn average(&self) -> u64 {
        u64::from_le_bytes(self.w.data(self.adapter)[288..296].try_into().unwrap())
    }

    /// A publication of $100 for each second from `from`, recorded and cranked; 2 or 3 slots a second.
    fn calm(&mut self, from: i64, seconds: i64) {
        for k in 0..seconds {
            self.clock(T0 + from + k, 2 + (k as u64 & 1));
            self.record(100 * U, T0 + from + k);
            self.crank();
        }
    }
}

/// Pyth said $120 for the seconds 1 to 20 and $100 again from second 21. Nobody recorded anything in that time.
#[test]
fn nobody_records_the_spike() {
    let mut s = Story::new();
    s.calm(25, 40);
    println!("nobody records the spike: average {}, highest mark {}", s.average(), s.top);
    assert_eq!((s.average(), s.top), (100 * U, 100 * U));
}

/// Second 25: Bob records the 20 old publications in one slot.
#[test]
fn bob_records_the_spike_afterwards_in_one_slot() {
    let mut s = Story::new();
    s.clock(T0 + 25, 62);
    for k in 1..=20 {
        s.record(120 * U, T0 + k);
    }
    let average = s.average();
    s.crank();
    let first = s.mark();
    s.calm(25, 40);
    println!("after the spike, one slot: average {average}, first mark {first}, highest mark {}", s.top);
    assert_eq!((average, first, s.top), (117_568_470, 100_800_000, 107_434_750));
}

/// Control: the same publications, each recorded and cranked in its own second.
#[test]
fn a_keeper_records_the_spike_live() {
    let mut s = Story::new();
    for k in 1..=20 {
        s.clock(T0 + k, 2 + (k as u64 & 1));
        s.record(120 * U, T0 + k);
        s.crank();
    }
    let average = s.average();
    s.calm(21, 44);
    println!("live: average {average}, highest mark {}", s.top);
    assert_eq!((average, s.top), (117_568_470, 117_276_396));
}
