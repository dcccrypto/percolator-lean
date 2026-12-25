//! Stories on the real virtual machine: the compiled programs, their accounts and the token program together.
//! What always holds is proved (`Percolator/*/Audit`). These are spot checks, and they show how the calls look.
#![cfg(test)]

mod amm;
mod new_market;
mod prop_amm_price_tests;
mod world;
mod incentives_kit;
mod canonical_address_tests;
mod close_checkpoint_tests;
mod core_create_market_tests;
mod core_flat_record_tests;
mod core_market_tests;
mod core_matcher_tests;
mod core_money_tests;
mod core_reward_tests;
mod core_runtime_tests;
mod core_takeover_more_tests;
mod core_takeover_tests;
mod core_trade_tests;
mod core_units_tests;
mod core_walk_tests;
mod core_withdraw_tests;
mod ewma_band_tests;
mod ewma_crank_tests;
mod governance_and_incentives_tests;
mod insurance_deposit_floor_tests;
mod insurance_tests;
mod sol_bid_tests;
mod unfunded_companion_tests;
mod usdc_like_tests;

use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const TOKEN_PROGRAM_ID: Address =
    Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const SYSTEM_PROGRAM_ID: Address =
    Address::from_str_const("11111111111111111111111111111111");
const SPL_TOKEN_RENT_MIN: u64 = 2_039_280;

fn with_trailing_markets(mut ix: Instruction, mkts: &[Address]) -> Instruction {
    for &m in mkts {
        if !ix.accounts.iter().any(|am| am.pubkey == m) {
            ix.accounts.push(AccountMeta::new_readonly(m, false));
        }
    }
    ix
}

const REW_SIZE: usize = 336;
const EPOCH_SIZE: usize = 96;
const BID_SIZE: usize = 120;
const PROP_AMM_SIZE: usize = 776;
const MAX_LEGS: usize = 8;
const POS_SCALE: u64 = 1_000_000;

fn make_spl_mint(decimals: u8, supply: u64, mint_auth: &Address) -> Vec<u8> {
    let mut data = vec![0u8; 82];
    data[0..4].copy_from_slice(&1u32.to_le_bytes());
    data[4..36].copy_from_slice(mint_auth.as_ref());
    data[36..44].copy_from_slice(&supply.to_le_bytes());
    data[44] = decimals;
    data[45] = 1;
    data
}

fn make_spl_token_account(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut data = vec![0u8; 165];
    data[0..32].copy_from_slice(mint.as_ref());
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1; // Initialized
    data
}

fn token_amount(svm: &LiteSVM, acc: &Address) -> u64 {
    let a = svm.get_account(acc).expect("token acc missing");
    u64::from_le_bytes(a.data[64..72].try_into().unwrap())
}

fn read_u64(svm: &LiteSVM, acc: &Address, off: usize) -> u64 {
    let a = svm.get_account(acc).expect("acc missing");
    u64::from_le_bytes(a.data[off..off + 8].try_into().unwrap())
}

fn read_u32(svm: &LiteSVM, acc: &Address, off: usize) -> u32 {
    let a = svm.get_account(acc).expect("acc missing");
    u32::from_le_bytes(a.data[off..off + 4].try_into().unwrap())
}

fn read_u8(svm: &LiteSVM, acc: &Address, off: usize) -> u8 {
    let a = svm.get_account(acc).expect("acc missing");
    a.data[off]
}

fn set_slot(svm: &mut LiteSVM, slot: u64) {
    let mut clock: Clock = svm.get_sysvar();
    clock.slot = slot;
    svm.set_sysvar(&clock);
    svm.expire_blockhash();
}

fn get_slot(svm: &LiteSVM) -> u64 {
    let clock: Clock = svm.get_sysvar();
    clock.slot
}

fn compact_u16_len(n: usize) -> usize {
    if n < 0x80 { 1 } else if n < 0x4000 { 2 } else { 3 }
}

/// The bytes of a transaction. Solana takes at most 1,232.
fn legacy_tx_wire_bytes(tx: &Transaction) -> usize {
    let sigs = tx.signatures.len();
    let msg = &tx.message;
    let keys = msg.account_keys.len();
    let ixs = &msg.instructions;
    let mut len = compact_u16_len(sigs) + sigs * 64;
    len += 3; // MessageHeader
    len += compact_u16_len(keys) + keys * 32;
    len += 32; // recent_blockhash
    len += compact_u16_len(ixs.len());
    for ix in ixs {
        len += 1; // program_id_index
        len += compact_u16_len(ix.accounts.len()) + ix.accounts.len();
        len += compact_u16_len(ix.data.len()) + ix.data.len();
    }
    len
}

fn send_ixs_ok_measured(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> (u64, usize) {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(ixs, Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    let wire = legacy_tx_wire_bytes(&tx);
    let res = svm.send_transaction(tx).unwrap_or_else(|e| panic!("Expected OK (wire={}B), got {:?}", wire, e));
    (res.compute_units_consumed, wire)
}

fn send_ixs_ok(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> u64 {
    send_ixs_ok_measured(svm, ixs, payer, signers).0
}

fn send_ok(svm: &mut LiteSVM, ix: Instruction, payer: &Keypair, signers: &[&Keypair]) -> u64 {
    send_ixs_ok(svm, &[ix], payer, signers)
}

fn send_ixs_try(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> Result<u64, String> {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(ixs, Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    svm.send_transaction(tx)
        .map(|r| r.compute_units_consumed)
        .map_err(|e| format!("{:?}", e))
}

fn send_err_custom(
    svm: &mut LiteSVM,
    ix: Instruction,
    payer: &Keypair,
    signers: &[&Keypair],
    expected_code: u32,
    label: &str,
) {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(signers, msg, bh);
    let res = svm.send_transaction(tx);
    let err = res.expect_err(&format!(
        "Expected Custom({}) rejection for '{}', but tx SUCCEEDED!",
        expected_code, label
    ));
    let dbg = format!("{:?}", err);
    let needle = format!("Custom({})", expected_code);
    assert!(
        dbg.contains(&needle),
        "Expected {} for '{}', got: {}",
        needle,
        label,
        dbg
    );
}

fn create_prog_acc_kp(svm: &mut LiteSVM, prog_id: &Address, size: usize) -> Keypair {
    let kp = Keypair::new();
    svm.set_account(
        kp.pubkey(),
        Account {
            lamports: 100_000_000,
            data: vec![0u8; size],
            owner: *prog_id,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    kp
}

fn create_prog_acc(svm: &mut LiteSVM, prog_id: &Address, size: usize) -> Address {
    let addr = Keypair::new().pubkey();
    create_prog_acc_at(svm, addr, prog_id, size);
    addr
}

fn create_prog_acc_at(svm: &mut LiteSVM, addr: Address, prog_id: &Address, size: usize) {
    svm.set_account(
        addr,
        Account {
            lamports: 10_000_000,
            data: vec![0u8; size],
            owner: *prog_id,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
}

fn create_tok_acc_prog(svm: &mut LiteSVM, tok_prog: Address, mint: &Address, owner: &Address, amount: u64) -> Address {
    let addr = Keypair::new().pubkey();
    svm.set_account(
        addr,
        Account {
            lamports: 10_000_000,
            data: make_spl_token_account(mint, owner, amount),
            owner: tok_prog,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    addr
}

fn create_tok_acc(svm: &mut LiteSVM, mint: &Address, owner: &Address, amount: u64) -> Address {
    create_tok_acc_prog(svm, TOKEN_PROGRAM_ID, mint, owner, amount)
}

/// The address and bump of the vault of a DEX. `InitDex` creates the account.
fn derive_dex_vault(prog_id: &Address, dex: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"dvlt", dex.as_ref()], prog_id)
}

fn ix_claim_reward(
    prog: Address, dex: Address, mkt: Address, rew_auth: Address,
    dest_tok: Address, mint: Address, vault_pda: Address, tok_prog: Address, req_amt: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 21;
    data[1..9].copy_from_slice(&req_amt.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(rew_auth, true),
            AccountMeta::new(dest_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(tok_prog, false),
        ],
        data,
    }
}

fn ix_set_portfolio_matcher(
    prog: Address, pfl: Address, owner: Address, matcher_ctx: Option<Address>,
) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(pfl, false),
        AccountMeta::new_readonly(owner, true),
    ];
    if let Some(mc) = matcher_ctx {
        accounts.push(AccountMeta::new_readonly(mc, false));
    }
    Instruction { program_id: prog, accounts, data: vec![22] }
}

fn ix_init_prop_amm(
    matcher_prog: Address, ctx: Address, owner: Address,
    paused: u8, half_spread_bps: u64, impact_bps: u64, max_fill_qty: u64,
    allowed_markets: &[u64],
    // the adapter program and one adapter for each market; the longest age of a real price, and what each second or
    // slot of age costs the taker, in hundredths of a basis point
    adapter_prog: Address, adapters: &[Address], max_age: u64, stale_centi_bps: u64,
) -> Instruction {
    assert!(!allowed_markets.is_empty() && allowed_markets.len() <= MAX_LEGS && adapters.len() <= MAX_LEGS);
    let mut data = vec![0u8; 404]; // all eight market and adapter places, unused ones zero
    data[0] = 0;
    data[1] = paused;
    data[2] = allowed_markets.len() as u8;
    data[4..12].copy_from_slice(&half_spread_bps.to_le_bytes());
    data[12..20].copy_from_slice(&impact_bps.to_le_bytes());
    data[20..28].copy_from_slice(&max_fill_qty.to_le_bytes());
    for (i, &mid) in allowed_markets.iter().enumerate() {
        let off = 28 + i * 8;
        data[off..off + 8].copy_from_slice(&mid.to_le_bytes());
    }
    data[92..100].copy_from_slice(&max_age.to_le_bytes());
    data[100..108].copy_from_slice(&100u64.to_le_bytes()); // confidence, at most 1%
    data[108..116].copy_from_slice(&stale_centi_bps.to_le_bytes());
    data[116..148].copy_from_slice(adapter_prog.as_ref());
    for (i, adapter) in adapters.iter().enumerate() {
        data[148 + i * 32..180 + i * 32].copy_from_slice(adapter.as_ref());
    }
    Instruction {
        program_id: matcher_prog,
        accounts: vec![
            AccountMeta::new(ctx, true),
            AccountMeta::new_readonly(owner, true),
        ],
        data,
    }
}

fn ix_update_oracle(prog: Address, mkt: Address, oracle_auth: Address, new_price: u64) -> Instruction {
    let mut data = vec![4];
    data.extend(new_price.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(mkt, false), AccountMeta::new_readonly(oracle_auth, true)],
        data,
    }
}

fn ix_withdraw_collateral(
    prog: Address, dex: Address, pfl: Address, owner: Address,
    dest_tok: Address, mint: Address, vault_pda: Address, tok_prog: Address, amount: u64,
) -> Instruction {
    let mut data = vec![0u8; 9];
    data[0] = 7;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(dest_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(tok_prog, false),
        ],
        data,
    }
}

pub(crate) fn repo_root() -> std::path::PathBuf {
    let manifest_dir = std::env::var_os("CARGO_MANIFEST_DIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")));
    manifest_dir
        .parent()
        .expect("CARGO_MANIFEST_DIR must have a parent repo root")
        .to_path_buf()
}

// Finalized mainnet slot 483181481. LiteSVM 0.18.2 includes 252 of the 258
// active gates known to Agave 4.3.2. Build the environment after installing all six.
fn mainnet_svm() -> LiteSVM {
    use agave_feature_set::*;
    let mut features = LiteSVM::mainnet_feature_set();
    for (gate, slot) in [
        (virtual_address_space_adjustments::ID, 473_472_000),
        (account_data_direct_mapping::ID, 473_904_000),
        (direct_account_pointers_in_program_input::ID, 476_064_000),
        (enable_sha512_syscall::ID, 476_496_000),
        (set_lamports_per_byte_to_2575::ID, 479_520_000),
        (disable_sbpf_v0_v1_v2_deployment::ID, 479_952_000),
    ] {
        features.activate(&gate, slot);
    }
    assert_eq!(features.active().len(), 258);
    LiteSVM::default()
        .with_feature_set(features)
        .with_builtins()
        .with_lamports(1_000_000_000_000_000)
        .with_sysvars()
        .with_feature_accounts()
        .with_default_programs()
        .with_sigverify(true)
        .with_blockhash_check(true)
}

/// Base interest, dead band, most per 8 hours in bps, and slots of the average.
fn pack_funding_cfg(base_int_e6: u16, deadband_e6: u16, max_fund_8h_bps: u16, decay_slots: u16) -> u64 {
    base_int_e6 as u64 | (deadband_e6 as u64) << 16 | (max_fund_8h_bps as u64) << 32 | (decay_slots as u64) << 48
}
