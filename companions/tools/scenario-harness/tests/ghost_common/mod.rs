//! Shared helpers for the #392 scenarios (`addon_392_*`): a "ghost" is an account that holds 0 lamports during the
//! transaction (System Allocate + Assign in the same transaction, never funded). The runtime deletes it at the end of the
//! transaction, so a program that writes or binds it leaves a dangling record. Every add-on must refuse such an account
//! with `AccountNotRentExempt` BEFORE its first write or bind (custom helper `requireFunded`, lean-svm `Err.accountNotRentExempt`).
#![allow(dead_code)]
use scenario_harness::core::SYSTEM_PROGRAM_ID;
use scenario_harness::scenario::Scenario;
use scenario_harness::world::{Fail, Sent};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

/// System Allocate(size) + Assign(owner) for `key`: after these two instructions `key` is program-owned, `size` bytes, 0 lamports.
/// `key` must sign the transaction.
pub fn ghost_alloc(key: Address, owner: Address, size: usize) -> Vec<Instruction> {
    let mut allocate = 8u32.to_le_bytes().to_vec();
    allocate.extend_from_slice(&(size as u64).to_le_bytes());
    let mut assign = 1u32.to_le_bytes().to_vec();
    assign.extend_from_slice(owner.as_ref());
    [allocate, assign].into_iter().map(|d| Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &d, vec![AccountMeta::new(key, true)])).collect()
}

/// True when the failure is the Solana builtin `AccountNotRentExempt` raised by instruction number `ix_index`
/// (the add-on instruction, after the ghost-allocation instructions): a refusal for another reason does not count.
pub fn refused_unfunded(f: &Fail, ix_index: usize) -> bool {
    f.text.contains("AccountNotRentExempt") && f.ix_index == Some(ix_index)
}

/// Send `ghosts` (allocated unfunded, each signs) followed by `ixs`, and expect the LAST instruction to be refused with
/// AccountNotRentExempt. `extra` are the other signers. Returns the failure for further checks.
pub fn expect_ghost_refused(
    sc: &mut Scenario,
    name: &str,
    ghosts: &[(&Keypair, Address, usize)],
    ixs: Vec<Instruction>,
    extra: &[&Keypair],
) -> Option<Fail> {
    let mut all: Vec<Instruction> = vec![];
    for (kp, owner, size) in ghosts {
        all.extend(ghost_alloc(kp.pubkey(), *owner, *size));
    }
    let all_ghost_ixs = all.len();
    let at = all.len() + ixs.len() - 1;
    all.extend(ixs);
    let mut signers: Vec<&Keypair> = ghosts.iter().map(|g| g.0).collect();
    signers.extend_from_slice(extra);
    let r = sc.w.send_raw(&all, &signers);
    match r {
        Ok(_) => {
            sc.expect(name, false, "an unfunded (0-lamport) record was ACCEPTED: #392 present".to_string());
            None
        }
        Err(f) => {
            // With the Core of percolator-lean#61 the Core instruction in front (InitPortfolio, InitAdapter) refuses the account first.
            let from = all_ghost_ixs;
            let ok = (from..=at).any(|i| refused_unfunded(&f, i));
            sc.expect(name, ok, format!("reverted at ix {:?} (want {from} to {at}) with {}", f.ix_index, f.text));
            Some(f)
        }
    }
}

/// Like `expect_ghost_refused`, but the refusal may also come from an earlier instruction of `ixs` (index into `ixs` in `early`): used where the
/// release Core set's own program (#392 backport, base 84d52e4e4) refuses the same ghost before our add-on sees it.
pub fn expect_ghost_refused_early(
    sc: &mut Scenario,
    name: &str,
    ghosts: &[(&Keypair, Address, usize)],
    ixs: Vec<Instruction>,
    extra: &[&Keypair],
    early: &[usize],
) -> Option<Fail> {
    let mut all: Vec<Instruction> = vec![];
    for (kp, owner, size) in ghosts {
        all.extend(ghost_alloc(kp.pubkey(), *owner, *size));
    }
    let base = all.len();
    let at = base + ixs.len() - 1;
    // ADDON392_STRICT=1 (CI step with the pre-#392 Core in pre392/): the add-on instruction itself must refuse, an earlier refusal does not count
    let early: &[usize] = if std::env::var("ADDON392_STRICT").is_ok() { &[] } else { early };
    all.extend(ixs);
    let mut signers: Vec<&Keypair> = ghosts.iter().map(|g| g.0).collect();
    signers.extend_from_slice(extra);
    match sc.w.send_raw(&all, &signers) {
        Ok(_) => {
            sc.expect(name, false, "an unfunded (0-lamport) record was ACCEPTED: #392 present".to_string());
            None
        }
        Err(f) => {
            let ok = refused_unfunded(&f, at) || early.iter().any(|e| refused_unfunded(&f, base + *e));
            sc.expect(name, ok, format!("reverted at ix {:?} (want {at} or an early one of {early:?} + {base}) with {}", f.ix_index, f.text));
            Some(f)
        }
    }
}

/// Send `ghosts` + `ixs` and expect it to land (the control: the same instruction with FUNDED accounts is not refused).
pub fn send_ghost_ok(sc: &mut Scenario, ghosts: &[(&Keypair, Address, usize)], ixs: Vec<Instruction>, extra: &[&Keypair]) -> Result<Sent, Fail> {
    let mut all: Vec<Instruction> = vec![];
    for (kp, owner, size) in ghosts {
        all.extend(ghost_alloc(kp.pubkey(), *owner, *size));
    }
    all.extend(ixs);
    let mut signers: Vec<&Keypair> = ghosts.iter().map(|g| g.0).collect();
    signers.extend_from_slice(extra);
    sc.w.send_raw(&all, &signers)
}
