//! The rule of `unfunded_record_tests` for the matchers and the oracles: a record without SOL would be gone
//! after the transaction, so nothing is written into it. For Core itself see `core_runtime_tests`,
//! for the reward `core_reward_tests`.
use super::*;
use crate::ewma_crank_tests::{init_data, EWO_SIZE};
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

fn add(w: &mut World, name: &str) -> Address {
    let program = Address::new_unique();
    w.svm.add_program(program, &elf(name)).unwrap();
    program
}

#[test]
fn matchers() {
    let mut w = World::new();
    let btc = w.market();
    let owner = Keypair::new();
    let program = add(&mut w, "propamm.so");
    let context = Keypair::new();
    let id = w.of_market(btc, "marketId");
    let init = ix_init_prop_amm(program, context.pubkey(), owner.pubkey(), 0, 10, 5, U, &[id]);
    w.needs_sol(&context, program, PROP_AMM_SIZE, init, &[&owner]);

    let program = add(&mut w, "limit_book.so");
    let book = Keypair::new();
    let accounts = vec![
        AccountMeta::new(book.pubkey(), true),
        AccountMeta::new_readonly(owner.pubkey(), true),
        AccountMeta::new_readonly(w.core, false),
        AccountMeta::new_readonly(w.dex, false),
    ];
    let init = Instruction { program_id: program, accounts, data: vec![0] };
    w.needs_sol(&book, program, crate::amm::BOOK_SIZE, init, &[&owner]);
}

const ADAPTER_SIZE: usize = 472;
const FEED_ID: [u8; 32] = [0x28; 32];

/// A Pyth price of 100 in this slot.
fn pyth_feed(w: &mut World) -> Address {
    let mut clock: Clock = w.svm.get_sysvar();
    clock.unix_timestamp = 1_760_000_000;
    w.svm.set_sysvar(&clock);
    let mut data = vec![0u8; 133];
    data[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
    data[40] = 1;
    data[41..73].copy_from_slice(&FEED_ID);
    data[73..81].copy_from_slice(&(100 * U).to_le_bytes());
    data[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    data[93..101].copy_from_slice(&clock.unix_timestamp.to_le_bytes());
    data[125..133].copy_from_slice(&clock.slot.to_le_bytes());
    let (feed, owner) = (Address::new_unique(), Address::new_unique());
    w.svm.set_account(feed, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
    feed
}

/// A market whose oracle is the address of `tag` and `record`, and the accounts that a new oracle takes.
fn oracle_accounts(w: &mut World, program: Address, tag: &[u8], record: Address) -> Vec<AccountMeta> {
    let authority = Address::find_program_address(&[tag, record.as_ref()], &program).0;
    let funding_cfg = pack_funding_cfg(0, 500, 50, 1000);
    let terms = Terms { trade_fee_bps: 25, funding_cfg, ..w.terms() };
    let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, authority, &terms);
    let feed = pyth_feed(w);
    let read = |k| AccountMeta::new_readonly(k, false);
    vec![AccountMeta::new(record, true), read(authority), read(w.core), read(mkt), read(feed)]
}

#[test]
fn oracle_adapter() {
    let mut w = World::new();
    let program = add(&mut w, "oracle_adapter.so");
    let adapter = Keypair::new();
    let accounts = oracle_accounts(&mut w, program, b"orac", adapter.pubkey());
    // [0, quote, feed type, quote feed type, age, confidence, funding, feed, quote feed, hybrid, average, deviation]
    let mut data = vec![0u8; 109];
    data[2] = 1; // Pyth
    data[4..12].copy_from_slice(&60u64.to_le_bytes());
    data[12..20].copy_from_slice(&100u64.to_le_bytes());
    data[28..60].copy_from_slice(&FEED_ID);
    let init = Instruction { program_id: program, accounts, data };
    w.needs_sol(&adapter, program, ADAPTER_SIZE, init, &[]);
}

#[test]
fn ewma_oracle() {
    let mut w = World::new();
    let program = add(&mut w, "ewma_oracle.so");
    let config = Keypair::new();
    let accounts = oracle_accounts(&mut w, program, b"ewma", config.pubkey());
    let data = init_data(0, 1, 1, [300, 60, 500, 500_000, 0, 50 * U, 200 * U, 60, 500], FEED_ID);
    let init = Instruction { program_id: program, accounts, data };
    w.needs_sol(&config, program, EWO_SIZE, init, &[]);
}
