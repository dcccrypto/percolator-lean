//! cpi_relay (TEST ONLY): data = [count:u8] then per CPI [progIdx:u8, n:u8, idx[n]:u8, dataLen:u16 LE, data[dataLen]].
//! Each CPI's metas copy the outer account's is_signer / is_writable flags (so a transaction signer's signature is forwarded).
use core::mem::MaybeUninit;
use pinocchio::{account_info::AccountInfo, entrypoint, instruction::{Account, AccountMeta, Instruction}, program::invoke_signed_unchecked,
    program_error::ProgramError, pubkey::Pubkey, ProgramResult};

entrypoint!(process);
const MAXA: usize = 16;

fn process(_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let bad = || ProgramError::InvalidInstructionData;
    let mut p = 1usize;
    let count = *data.first().ok_or_else(bad)?;
    for _ in 0..count {
        let prog = accounts.get(*data.get(p).ok_or_else(bad)? as usize).ok_or_else(bad)?;
        let n = *data.get(p + 1).ok_or_else(bad)? as usize;
        if n > MAXA { return Err(bad()); }
        p += 2;
        let mut metas: [MaybeUninit<AccountMeta>; MAXA] = [const { MaybeUninit::uninit() }; MAXA];
        let mut infos: [MaybeUninit<Account>; MAXA] = [const { MaybeUninit::uninit() }; MAXA];
        for k in 0..n {
            let a = accounts.get(*data.get(p + k).ok_or_else(bad)? as usize).ok_or_else(bad)?;
            metas[k].write(AccountMeta::from(a));
            infos[k].write(Account::from(a));
        }
        p += n;
        let dl = u16::from_le_bytes([*data.get(p).ok_or_else(bad)?, *data.get(p + 1).ok_or_else(bad)?]) as usize;
        p += 2;
        let d = data.get(p..p + dl).ok_or_else(bad)?;
        p += dl;
        let ix = Instruction { program_id: prog.key(), accounts: unsafe { core::slice::from_raw_parts(metas.as_ptr() as *const AccountMeta, n) }, data: d };
        unsafe { invoke_signed_unchecked(&ix, core::slice::from_raw_parts(infos.as_ptr() as *const Account, n), &[]); }
    }
    Ok(())
}
