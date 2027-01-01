//! The first price of a market, from a Pyth record with ten decimals, for 39 prices between $0.0000019 and $49,328.
//! Each is tried for one coin, and for the number of coins that the second number names as a power of ten.
use super::*;
use crate::ewma_crank_tests::{init_data, EWO_SIZE};
use crate::unfunded_companion_tests::oracle_accounts;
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
