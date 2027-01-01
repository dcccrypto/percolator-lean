//! The first price of a market, from a Pyth record with ten decimals, for 39 prices between $0.0000019 and $49,328.
//! Each is tried for one coin, and for the number of coins that the second number names as a power of ten.
use super::*;
use crate::ewma_crank_tests::{init_data, EWO_SIZE};
use crate::new_market::{market_without_price, Terms};
use crate::unfunded_companion_tests::{oracle_accounts, pyth_feed};
use crate::world::*;

/// Dollars for one coin, times 10^10, and the power of ten.
const PRICES: [(u64, u32); 39] = [
    (19028, 6),
    (2191780, 3),
    (2687430, 3),
    (2773230, 3),
    (3258570, 3),
    (3727920, 3),
    (3956730, 3),
    (10175910, 3),
    (20052820, 3),
    (21856680, 3),
    (22409930, 3),
    (35669230, 3),
    (37164250, 3),
    (58284680, 3),
    (103860070, 3),
    (167396860, 3),
    (201439740, 3),
    (238537650, 3),
    (254337130, 3),
    (294060880, 3),
    (314577440, 3),
    (396399480, 3),
    (603608300, 3),
    (633280410, 3),
    (851870000, 0),
    (964050000, 0),
    (1168630000, 0),
    (1516600000, 0),
    (1691570000, 0),
    (1726320000, 0),
    (1925630000, 0),
    (7472820000, 0),
    (10130250000, 0),
    (12515060000, 0),
    (24046510000, 0),
    (33495130000, 0),
    (704566200000, 0),
    (10190374450000, 0),
    (493281003880000, 0),
];
const PENNY: u64 = 100_000_000;

/// The market's price after the first crank, or the error.
fn first(ewma: bool, price: u64) -> Result<u64, String> {
    let mut w = World::new();
    let (file, tag, size) = if ewma { ("ewma_oracle.so", b"ewma", EWO_SIZE) } else { ("oracle_adapter.so", b"orac", 456) };
    let program = Address::new_unique();
    w.svm.add_program(program, &elf(file)).unwrap();
    let record = Keypair::new();
    let accounts = oracle_accounts(&mut w, program, tag, record.pubkey());
    let [authority, core, market, feed] = [1, 2, 3, 4].map(|i| accounts[i].pubkey);
    let mut account = w.svm.get_account(&feed).unwrap();
    account.data[73..81].copy_from_slice(&price.to_le_bytes());
    account.data[89..93].copy_from_slice(&(-10i32).to_le_bytes());
    w.svm.set_account(feed, account).unwrap();
    create_prog_acc_at(&mut w.svm, record.pubkey(), &program, size);
    let data = if ewma {
        init_data(1, [300, 60, 500, 500_000, 1_000], [0x28; 32])
    } else {
        let mut data = vec![0u8; 100];
        data[2] = 1;
        data[4..12].copy_from_slice(&60u64.to_le_bytes());
        data[12..20].copy_from_slice(&100u64.to_le_bytes());
        data[20..52].copy_from_slice(&[0x28; 32]);
        data
    };
    w.send(Instruction { program_id: program, accounts, data }, &[&record]).unwrap();
    w.wait(2);
    let read = |k| AccountMeta::new_readonly(k, false);
    let (key, mkt) = (AccountMeta::new(record.pubkey(), false), AccountMeta::new(market, false));
    let ixs = if ewma {
        let accounts = vec![key, mkt, read(feed), read(authority), read(core)];
        vec![Instruction { program_id: program, accounts, data: vec![1, 1] }]
    } else {
        vec![
            Instruction { program_id: program, accounts: vec![key.clone(), read(feed)], data: vec![2, 1] },
            Instruction {
                program_id: program,
                accounts: vec![read(record.pubkey()), mkt, read(authority), read(core)],
                data: vec![1],
            },
        ]
    };
    w.send_all(&ixs, &[])?;
    Ok(w.of_market(market, "markPrice"))
}

fn all(ewma: bool) {
    let (mut refused, mut in_units) = (0, 0);
    for (price, power) in PRICES {
        match first(ewma, price) {
            Ok(mark) => assert_eq!((price >= PENNY, mark), (true, price / 10_000), "{price}"),
            Err(e) => {
                assert!(price < PENNY && e.contains("Custom("), "{price}: {e}");
                if refused == 0 {
                    println!("       [first price] {price}e-10: {e}");
                }
                refused += 1;
            }
        }
        in_units += first(ewma, price * 10u64.pow(power)).is_ok() as u32;
    }
    println!("       [first price] ewma {ewma}: one coin refused {refused} of {}, in units taken {in_units}", PRICES.len());
    assert_eq!((refused, in_units as usize), (14, PRICES.len()));
}

#[test]
fn of_the_adapter() {
    all(false);
}

#[test]
fn of_the_ewma_oracle() {
    all(true);
}

/// An adapter for a market with steps of 1% and a limit of 200 slots, set up at this price of the feed (10^-10).
struct Fed {
    w: World,
    market: Address,
    feed: Address,
    cranks: Vec<Instruction>,
}

impl Fed {
    fn new(price: u64) -> Self {
        let mut w = World::new();
        let program = Address::new_unique();
        w.svm.add_program(program, &elf("oracle_adapter.so")).unwrap();
        let record = create_prog_acc_kp(&mut w.svm, &program, 456);
        let key = record.pubkey();
        let authority = Address::find_program_address(&[b"orac", key.as_ref()], &program).0;
        let terms = Terms { im_bps: 2_000, mm_bps: 1_000, max_move_bps: 100, max_staleness: 200, ..w.terms() };
        let market = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, authority, &terms);
        w.markets.push(market);
        let feed = pyth_feed(&mut w);
        let read = |k| AccountMeta::new_readonly(k, false);
        let mut data = vec![0u8; 100];
        data[2] = 1;
        data[4..12].copy_from_slice(&60u64.to_le_bytes());
        data[12..20].copy_from_slice(&100u64.to_le_bytes());
        data[20..52].copy_from_slice(&[0x28; 32]);
        let core = w.core;
        let accounts = vec![AccountMeta::new(key, true), read(authority), read(core), read(market), read(feed)];
        w.send(Instruction { program_id: program, accounts, data }, &[&record]).expect("Init takes the market");
        let cranks = vec![
            Instruction { program_id: program, accounts: vec![AccountMeta::new(key, false), read(feed)], data: vec![2, 1] },
            Instruction {
                program_id: program,
                accounts: vec![read(key), AccountMeta::new(market, false), read(authority), read(core)],
                data: vec![1],
            },
        ];
        let mut fed = Fed { w, market, feed, cranks };
        fed.publish(price);
        fed
    }

    /// A newer publication, one second later.
    fn publish(&mut self, price: u64) {
        let mut clock: Clock = self.w.svm.get_sysvar();
        clock.unix_timestamp += 1;
        self.w.svm.set_sysvar(&clock);
        let mut account = self.w.svm.get_account(&self.feed).unwrap();
        account.data[73..81].copy_from_slice(&price.to_le_bytes());
        account.data[89..93].copy_from_slice(&(-10i32).to_le_bytes());
        account.data[93..101].copy_from_slice(&clock.unix_timestamp.to_le_bytes());
        account.data[125..133].copy_from_slice(&clock.slot.to_le_bytes());
        self.w.svm.set_account(self.feed, account).unwrap();
    }

    fn crank(&mut self, price: u64) -> Result<u64, String> {
        self.w.wait(2);
        self.publish(price);
        self.w.send_all(&self.cranks.clone(), &[])?;
        Ok(self.w.of_market(self.market, "markPrice"))
    }
}

/// Steps of 1%. A market that starts at $0.0104 follows its coin down to $0.0036. A market for the same coin that
/// starts at $0.0036 is set up, and then gets no price: not once in 100 cranks, until anybody ends it.
#[test]
fn a_low_start_and_a_fall() {
    let (high, low) = (104_000_000, 36_000_000);
    let mut fell = Fed::new(high);
    assert_eq!(fell.crank(high), Ok(10_400));
    let (ann, bob) = (fell.w.owner(1_000 * U), fell.w.owner(1_000 * U));
    fell.w.trade(fell.market, &ann, &bob, 10_000 * U).unwrap();
    let mut cranks = 0;
    while fell.crank(low).unwrap() != 3_600 {
        cranks += 1;
        assert!(cranks < 200);
    }
    println!("       [first price] a fall from $0.0104 to $0.0036 is followed, in {} cranks", cranks + 1);

    let mut starts = Fed::new(low);
    for _ in 0..100 {
        let error = starts.crank(low).expect_err("a first price under $0.01");
        assert!(error.contains("Custom(103)"), "{error}");
    }
    assert_eq!(starts.w.of_market(starts.market, "markPrice"), 0);
    starts.w.wait(10);
    starts.w.send(starts.w.market_ix(START_WIND_DOWN, starts.market), &[]).unwrap();
    println!("       [first price] a start at $0.0036: Init works, 100 of 100 cranks refused (103), then wound down");
}
