//! A closed DEX on the real virtual machine: Op 0 says which kind of DEX it is, and in a closed one the DEX's own key
//! signs for every new portfolio (Op 5). Byte 6 of the DEX is `flags & 1`, byte 7 says that it is closed.
use super::*;
use crate::world::*;

/// Flags of Op 0.
const OPEN: u8 = 0;
const OPEN_FREEZE: u8 = 1;
const CLOSED: u8 = 2;
const CLOSED_FREEZE: u8 = 3;

fn mint(w: &mut World, can_freeze: bool) -> Address {
    let at = Address::new_unique();
    let mut data = make_spl_mint(6, 100_000_000 * U, &w.admin.pubkey());
    if can_freeze {
        data[46..50].copy_from_slice(&1u32.to_le_bytes());
        data[50..82].copy_from_slice(w.admin.pubkey().as_ref());
    }
    let owner = TOKEN_PROGRAM_ID;
    w.svm.set_account(at, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
    at
}

/// An unused account for a DEX of this mint, and Op 0 for it.
fn init_dex(w: &mut World, flags: u8, mint: Address) -> (Keypair, Instruction) {
    let key = create_prog_acc_kp(&mut w.svm, &w.core, size("Dex"));
    let before = (w.dex, w.vault, w.mint);
    (w.dex, w.vault, w.mint) = (key.pubkey(), derive_dex_vault(&w.core, &key.pubkey()).0, mint);
    let mut ix = w.new_dex_ix();
    (w.dex, w.vault, w.mint) = before;
    ix.data = vec![0, flags];
    (key, ix)
}

/// Op 0 works, and the DEX holds these two bytes.
fn made(w: &mut World, flags: u8, mint: Address, bytes: [u8; 2]) -> (Keypair, Instruction) {
    let (key, ix) = init_dex(w, flags, mint);
    w.send(ix.clone(), &[&key]).unwrap_or_else(|e| panic!("flags {flags}: {e}"));
    let data = w.data(key.pubkey());
    assert_eq!((data.len(), &data[..4], [data[6], data[7]]), (80, &b"PDEX"[..], bytes), "flags {flags}");
    (key, ix)
}

/// Refused by the first instruction with exactly this error, and the account keeps its bytes.
fn no(w: &mut World, ix: Instruction, signers: &[&Keypair], account: Address, error: &str) {
    let before = w.data(account);
    let got = w.send(ix, signers).expect_err(error);
    assert_eq!(got, format!("InstructionError(0, {error})"));
    assert!(w.data(account) == before, "a refused instruction changed the account");
}

fn refused_dex(w: &mut World, flags: u8, mint: Address, error: &str) {
    let (key, ix) = init_dex(w, flags, mint);
    no(w, ix, &[&key], key.pubkey(), error);
}

#[test]
fn closed_dex_flags_0_open() {
    let mut w = World::new();
    let m = w.mint;
    made(&mut w, OPEN, m, [0, 0]);
}

#[test]
fn closed_dex_flags_1_open_with_freeze() {
    let mut w = World::new();
    let m = w.mint;
    made(&mut w, OPEN_FREEZE, m, [1, 0]);
}

#[test]
fn closed_dex_flags_2_closed() {
    let mut w = World::new();
    let m = w.mint;
    made(&mut w, CLOSED, m, [0, 1]);
}

#[test]
fn closed_dex_flags_3_closed_with_freeze() {
    let mut w = World::new();
    let m = w.mint;
    made(&mut w, CLOSED_FREEZE, m, [1, 1]);
}

fn flags_too_high(flags: u8) {
    let mut w = World::new();
    let m = w.mint;
    refused_dex(&mut w, flags, m, "InvalidInstructionData");
    made(&mut w, OPEN_FREEZE, m, [1, 0]); // control
}

#[test]
fn closed_dex_flags_4_refused() {
    flags_too_high(4);
}

#[test]
fn closed_dex_flags_255_refused() {
    flags_too_high(255);
}

/// Without the freeze flag: refused for a mint that can freeze, and the control is a mint that cannot.
fn freeze_mint_refused(flags: u8, bytes: [u8; 2]) {
    let mut w = World::new();
    let (can, cannot) = (mint(&mut w, true), mint(&mut w, false));
    refused_dex(&mut w, flags, can, "InvalidAccountData");
    made(&mut w, flags, cannot, bytes);
}

#[test]
fn closed_dex_freeze_mint_flags_0_refused() {
    freeze_mint_refused(OPEN, [0, 0]);
}

#[test]
fn closed_dex_freeze_mint_flags_2_refused() {
    freeze_mint_refused(CLOSED, [0, 1]);
}

#[test]
fn closed_dex_freeze_mint_flags_1_works() {
    let mut w = World::new();
    let can = mint(&mut w, true);
    made(&mut w, OPEN_FREEZE, can, [1, 0]);
}

#[test]
fn closed_dex_freeze_mint_flags_3_works() {
    let mut w = World::new();
    let can = mint(&mut w, true);
    made(&mut w, CLOSED_FREEZE, can, [1, 1]);
}

struct New {
    pfl: Keypair,
    owner: Keypair,
}

/// An unused portfolio account and a wallet.
fn newcomer(w: &mut World) -> New {
    let pfl = create_prog_acc_kp(&mut w.svm, &w.core, size("Portfolio") + MAX_LEGS * size("Leg"));
    New { pfl, owner: Keypair::new() }
}

/// Op 5 in this DEX, with or without the signature of the DEX's key.
fn open(w: &mut World, dex: &Keypair, n: &New, dex_signs: bool) -> Instruction {
    let before = w.dex;
    w.dex = dex.pubkey();
    let mut ix = w.new_portfolio_ix(n.pfl.pubkey(), n.owner.pubkey());
    w.dex = before;
    ix.accounts[0].is_signer = dex_signs;
    ix
}

fn portfolio_in_open_dex(flags: u8, bytes: [u8; 2]) {
    let mut w = World::new();
    let m = w.mint;
    let (dex, _) = made(&mut w, flags, m, bytes);
    let n = newcomer(&mut w);
    let ix = open(&mut w, &dex, &n, false);
    w.send(ix, &[&n.pfl, &n.owner]).unwrap();
    assert_eq!(&w.data(n.pfl.pubkey())[..4], b"PFLO");
}

#[test]
fn closed_dex_open_dex_flags_0_portfolio_without_its_key() {
    portfolio_in_open_dex(OPEN, [0, 0]);
}

#[test]
fn closed_dex_open_dex_flags_1_portfolio_without_its_key() {
    portfolio_in_open_dex(OPEN_FREEZE, [1, 0]);
}

/// Refused without the key of the DEX. The control is the same portfolio and wallet, with it.
fn portfolio_in_closed_dex(flags: u8, bytes: [u8; 2]) {
    let mut w = World::new();
    let m = w.mint;
    let (dex, _) = made(&mut w, flags, m, bytes);
    let n = newcomer(&mut w);
    let ix = open(&mut w, &dex, &n, false);
    no(&mut w, ix, &[&n.pfl, &n.owner], n.pfl.pubkey(), "MissingRequiredSignature");
    let ix = open(&mut w, &dex, &n, true);
    w.send(ix, &[&n.pfl, &n.owner, &dex]).unwrap();
    let data = w.data(n.pfl.pubkey());
    assert_eq!(&data[..4], b"PFLO");
    assert!(data.windows(32).any(|k| k == dex.pubkey().as_ref()), "the portfolio names its DEX");
}

#[test]
fn closed_dex_flags_2_portfolio_needs_the_dex_key() {
    portfolio_in_closed_dex(CLOSED, [0, 1]);
}

#[test]
fn closed_dex_flags_3_portfolio_needs_the_dex_key() {
    portfolio_in_closed_dex(CLOSED_FREEZE, [1, 1]);
}

#[test]
fn closed_dex_second_init_of_an_open_dex_refused() {
    let mut w = World::new();
    let m = w.mint;
    let (dex, ix) = made(&mut w, OPEN, m, [0, 0]); // control: the first one
    no(&mut w, ix, &[&dex], dex.pubkey(), "AccountAlreadyInitialized");
    made(&mut w, OPEN, m, [0, 0]); // control: another account
}

/// Nobody opens a closed DEX, or closes an open one, with a second Op 0.
#[test]
fn closed_dex_second_init_does_not_change_the_kind() {
    let mut w = World::new();
    let m = w.mint;
    for (first, bytes, second) in [(CLOSED, [0, 1], OPEN), (OPEN, [0, 0], CLOSED)] {
        let (dex, mut ix) = made(&mut w, first, m, bytes);
        ix.data[1] = second;
        no(&mut w, ix, &[&dex], dex.pubkey(), "AccountAlreadyInitialized");
        made(&mut w, second, m, [0, u8::from(second == CLOSED)]); // control
    }
}
