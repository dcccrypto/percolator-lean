//! One-off DEVNET migration, deployed for a few minutes at the vault program id.
//!
//! The new vault program requires 320-byte vault accounts; ours have 304. Bytes 0..304 mean the same in both.
//! The 16 new bytes are `ammExitEpoch` (304) and `armedPendingShares` (312); zero means "no AMM exit was ever armed",
//! which matches old receipts (their stamp, bytes 4..7, is zero).
//!
//! Accounts: 0 authority (signer), 1.. vault accounts (writable). Data: one byte, 0 = grow, 1 = shrink (rollback).
//! It writes no existing byte and moves no lamports: rent is topped up by plain transfers earlier in the same
//! transaction, and the runtime rejects the transaction if an account would end below rent exemption.
#![cfg_attr(target_os = "solana", no_std)]
use pinocchio::{account_info::AccountInfo, program_error::ProgramError, pubkey::Pubkey, ProgramResult};

pub const OLD: usize = 304;
pub const NEW: usize = 320;
/// "PVLT"
pub const MAGIC: [u8; 4] = [0x50, 0x56, 0x4c, 0x54];
/// Devnet upgrade authority D7nJbvUtW5hpWkUHY2qf4Xb69WLG72bUkoNjparfeYMm: nobody else can run this.
pub const AUTHORITY: Pubkey = [180, 8, 243, 233, 166, 187, 245, 127, 2, 234, 147, 106, 63, 107, 125, 39, 141, 105, 251, 11, 203, 84, 220, 188, 210, 147, 10, 87, 125, 136, 191, 152];

pub const E_AUTHORITY: u32 = 1;
pub const E_MAGIC: u32 = 2;
pub const E_LEN: u32 = 3;
pub const E_IN_USE: u32 = 4;

#[cfg(not(feature = "no-entrypoint"))]
mod entry {
    pinocchio::program_entrypoint!(super::process, 16);
    pinocchio::no_allocator!();
    #[cfg(target_os = "solana")]
    pinocchio::nostd_panic_handler!();
}

pub fn process(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let (auth, vaults) = accounts.split_first().ok_or(ProgramError::NotEnoughAccountKeys)?;
    if !auth.is_signer() || auth.key() != &AUTHORITY {
        return Err(ProgramError::Custom(E_AUTHORITY));
    }
    let shrink = match data {
        [0] => false,
        [1] => true,
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    if vaults.is_empty() {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    for v in vaults {
        if !v.is_owned_by(program_id) {
            return Err(ProgramError::IllegalOwner);
        }
        let (from, to) = if shrink { (NEW, OLD) } else { (OLD, NEW) };
        let len = v.data_len();
        {
            let d = v.try_borrow_data()?;
            if len < 4 || d[..4] != MAGIC {
                return Err(ProgramError::Custom(E_MAGIC));
            }
            if shrink && len == NEW && d[OLD..NEW].iter().any(|b| *b != 0) {
                return Err(ProgramError::Custom(E_IN_USE)); // the new program already stored something there
            }
        }
        if len == to {
            continue; // already done: safe to send twice
        }
        if len != from {
            return Err(ProgramError::Custom(E_LEN));
        }
        if !v.is_writable() {
            return Err(ProgramError::InvalidAccountData);
        }
        v.resize(to)?;
        if !shrink {
            v.try_borrow_mut_data()?[OLD..NEW].fill(0);
        }
    }
    Ok(())
}
