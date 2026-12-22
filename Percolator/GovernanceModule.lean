/-
  Percolator.GovernanceModule
  Standalone, reusable, coin-weighted `50% + 1` voting program with a non-custodial vote escrow
  (`governance_module.so`).

  Physical program-ID isolation: this program holds ZERO mint authority and ZERO treasury custody. Its only
  token CPI is SPL `TransferChecked` between a voter and the escrow vault (`LockVoteCoins`/`UnlockVoteCoins`).
  `CreateProposal`, `CastVote` and `FinalizeProposal` are CPI-free. Consumers such as `IncentivesModule` read a
  finalized `GovProposal` account read-only and never call into this program.

  Instructions (first instruction byte):
    0 `InitGovRealm`      birth-freezes `mint` (no freeze authority), the single `escrowVault`,
                          `votingPeriodSlots > 0` and the canonical escrow authority bump
    1 `LockVoteCoins`     voter-signed `TransferChecked` into the escrow vault, credits an owner-bound `VoteEscrow`
    2 `UnlockVoteCoins`   `escrow.owner`-signed exit once `nowSlot >= escrow.unlockSlot` (PDA-signed transfer out of
                          the pinned vault into any distinct initialized token account of the realm mint)
    3 `CreateProposal`    snapshots the live mint supply and opens a bounded voting window
    4 `CastVote`          one vote per `(proposal, voter)` while `nowSlot < votingEndSlot`, extends the coin lock
    5 `FinalizeProposal`  permissionless, through the bounded post-vote finalization window, needs a strict coin
                          majority
    6 `AllocVoteRecord`   permissionless System-program allocation of the canonical `VoteRecord` address
    7 `CloseVoteEscrow`   owner-signed rent reclaim of an empty and unlocked escrow
    8 `CloseVoteRecord`   voter-signed rent reclaim after the proposal voting window closes
    9 `CloseProposal`     permissionless rent reclaim of a non-passing proposal after finalization closes
    10 `VetoProposal`     permissionless instant veto with `50%+1` and `+ ε` over the original proposal

  Record uniqueness: a `VoteRecord` lives at the canonical program address derived from
  `["govr", proposal.key, voter.key]`, so a voter cannot present a second fresh record for the same proposal.
  Every voted coin stays locked until `votingEndSlot`, when `CastVote` is already closed, so coins cannot be
  withdrawn, moved to another wallet and voted again on the same proposal, and a one-slot loan cannot vote.

  Full-reserve escrow: every lock and unlock of a realm moves coins through the one token account pinned in
  `GovRealm.escrowVault`, whose mint has no freeze authority, so the sum of all `VoteEscrow.amount` of a realm is
  backed by a single vault that nobody can freeze.
-/
import LeanSVM.Token2022
import Percolator.Governance.Impl.Handlers

namespace Percolator.GovernanceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry

/-! ### Shared account checks and canonical record addresses -/

/-- A distinct, initialized record owned by `progId` with the exact size and magic. -/
def checkRec (acc : AccountView) (progId : Ptr) (size : UInt64) (magic : UInt32) : SolanaM Unit := do
  AccountView.requireNonDup acc GErr.aliased
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr acc) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen acc) == size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr acc) 0) == magic) GErr.badMagic

/-- A distinct, writable account owned by `progId` with the exact size (any magic). -/
def checkSized (acc : AccountView) (progId : Ptr) (size : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup acc GErr.aliased
  SolanaM.require (← AccountView.isWritable acc) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr acc) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen acc) == size) Err.invalidAccountData

@[inline] def resolveDrainDest (owner dest : AccountView) (ownerIdx : UInt8) (err : UInt64) :
    SolanaM AccountView := do
  let tag ← loadU8 dest 0
  if tag == 0xFF then
    pure dest
  else do
    SolanaM.require (tag == ownerIdx) err
    pure owner

/-- Drain all rent from a closed record into `dest`, then stamp the closed magic. -/
def drainClosedAccount (acc dest : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup dest GErr.aliased
  SolanaM.require (← AccountView.isWritable dest) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr acc) (AccountView.keyPtr dest))) GErr.aliased
  let accLamports ← AccountView.lamports acc
  let destLamports ← AccountView.lamports dest
  AccountView.setLamports dest (← checkedAdd64 destLamports accLamports)
  AccountView.setLamports acc 0
  storeU32 (AccountView.dataPtr acc) 0 DEAD_MAGIC

/-- Derive the canonical program address of seeds `[tag, k1[0..32], k2[0..k2Len]]`.
    Returns a `104`-byte stack buffer: bump at `+4`, a four-entry seed table at `+8` (the bump is the fourth
    seed, ready for `invoke_signed`), and the address at `+72`. -/
@[inline] def derivePda (tag : UInt32) (k1 k2 : Ptr) (k2Len : UInt64) (progId : Ptr) : SolanaM Ptr := do
  let buf ← stackAlloc 104
  storeU32 buf 0 tag
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 k1
  storeU64 buf 32 32
  storeU64 buf 40 k2
  storeU64 buf 48 k2Len
  storeU64 buf 56 (buf + 4)
  storeU64 buf 64 1
  let rc ← tryFindProgramAddress (buf + 8) 3 progId (buf + 72) (buf + 4)
  SolanaM.require (rc == 0) GErr.pdaMismatch
  return buf

/-- `acc` sits at the canonical program address of `[tag, k1, k2]`, so it is the unique record of that key. -/
def checkPdaKey (acc : AccountView) (progId : Ptr) (tag : UInt32) (k1 k2 : Ptr) (k2Len : UInt64) :
    SolanaM Unit := do
  let buf ← derivePda tag k1 k2 k2Len progId
  SolanaM.require (← pubkeyEq (buf + 72) (AccountView.keyPtr acc)) GErr.pdaMismatch

/-- CPI-free part of a record allocation: pins the System program and requires `acc` at the canonical program
    address of `[tag, k1, k2]`. Returns the derivation buffer, whose seed table at `+8` signs for that address. -/
@[inline] def allocPrefix (acc sysProg : AccountView) (progId : Ptr) (tag : UInt32) (k1 k2 : Ptr) (k2Len : UInt64) :
    SolanaM Ptr := do
  checkSystemProg sysProg
  let buf ← derivePda tag k1 k2 k2Len progId
  SolanaM.require (← pubkeyEq (buf + 72) (AccountView.keyPtr acc)) GErr.pdaMismatch
  return buf

/-- CPI part of a record allocation, System-program CPIs only: the payer funds rent, then the program allocates
    `size` zero bytes at the canonical address and assigns the account to itself. -/
def allocTail (payer acc sysProg : AccountView) (progId : Ptr) (size lamports : UInt64) (buf : Ptr) :
    SolanaM Unit := do
  if lamports > 0 then
    systemTransfer sysProg payer acc lamports
  Token2022.systemAllocateWithSeeds sysProg acc size (buf + 8) 4
  Token2022.systemAssignWithSeeds sysProg acc progId (buf + 8) 4

/-- A classic SPL mint: owned by the pinned token program, `82` bytes, initialized, and with
    `freeze_authority == None`, so no token account of this mint can ever be frozen. -/
def checkSplMint (mint tokProg : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup mint GErr.aliased
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg)) GErr.mintMismatch
  SolanaM.require ((← AccountView.dataLen mint) == 82) GErr.mintMismatch
  SolanaM.require ((← loadU8 (AccountView.dataPtr mint) 45) == 1) GErr.mintMismatch
  SolanaM.require ((← loadU32 (AccountView.dataPtr mint) 46) == 0) GErr.mintMismatch

/-- An initialized classic SPL token account of `mintKey`: owned by the pinned token program, `165` bytes,
    `state == Initialized`. Delegate and close authority are not inspected: this is the check for a voter's
    destination token account, which the voter controls and chooses. -/
def checkUserSplAccount (tok tokProg : AccountView) (mintKey : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup tok GErr.aliased
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr tok) (AccountView.keyPtr tokProg)) GErr.vaultMismatch
  SolanaM.require ((← AccountView.dataLen tok) == 165) GErr.vaultMismatch
  let tData := AccountView.dataPtr tok
  SolanaM.require (← pubkeyEq tData mintKey) GErr.vaultMismatch
  SolanaM.require ((← loadU8 tData 108) == 1) GErr.vaultMismatch

/-- The strict check for the escrow vault: `checkUserSplAccount`, and in addition the token owner is `ownerKey`
    and the account has no delegate and no close authority. -/
def checkSplAccount (tok tokProg : AccountView) (mintKey ownerKey : Ptr) : SolanaM Unit := do
  checkUserSplAccount tok tokProg mintKey
  let tData := AccountView.dataPtr tok
  SolanaM.require (← pubkeyEq (tData + 32) ownerKey) GErr.vaultMismatch
  SolanaM.require ((← loadU32 tData 72) == 0) GErr.vaultMismatch
  SolanaM.require ((← loadU32 tData 129) == 0) GErr.vaultMismatch

/-! ### Handlers -/

/-- Op 0 (`InitGovRealm`). Accounts: `realm` (signer, writable, fresh), `mint`, `escrowVault`, `tokProg`.
    Data: `[0, votingPeriodSlots : u64]`. Pins `escrowVault.key` in the realm. -/
def handleInitGovRealm (input : Ptr) : SolanaM Unit := do
  let (n, realm, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= 9) Err.invalidInstructionData
  let mint ← AccountView.nextCursor realm
  let vault ← AccountView.nextCursor mint
  let tokProg ← AccountView.nextCursor vault
  checkRec realm progId GovRealm.size 0
  SolanaM.require (← AccountView.isSigner realm) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable realm) Err.invalidAccountData
  AccountView.requireNonDup tokProg GErr.aliased
  checkTokenProg tokProg
  checkSplMint mint tokProg
  let period ← loadU64 ix.ptr 1
  SolanaM.require (period > 0) GErr.badParams
  let buf ← derivePda TAG_GOV_ESCROW (AccountView.keyPtr realm) (AccountView.keyPtr realm) 0 progId
  checkSplAccount vault tokProg (AccountView.keyPtr mint) (buf + 72)
  let bump ← loadU8 buf 4
  let rData := AccountView.dataPtr realm
  GovRealm.set_magic rData GOV_REALM_MAGIC
  GovRealm.set_version rData 1
  GovRealm.set_escAuthBump rData bump
  GovRealm.copy_mint rData (AccountView.keyPtr mint)
  GovRealm.set_votingPeriodSlots rData period
  GovRealm.set_nextProposalId rData 0
  GovRealm.copy_escrowVault rData (AccountView.keyPtr vault)

/-- CPI-free part of `LockVoteCoins`: every check and the escrow credit. Returns the transfer arguments
    `(tokProg, voterTok, mint, escrowVault, voter, amount, decimals)`. -/
@[inline] def lockPrefix (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8) := do
  let (n, realm, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 9) Err.invalidInstructionData
  let escrow ← AccountView.nextCursor realm
  let voter ← AccountView.nextCursor escrow
  let voterTok ← AccountView.nextCursor voter
  let mint ← AccountView.nextCursor voterTok
  let vault ← AccountView.nextCursor mint
  let tokProg ← AccountView.nextCursor vault
  checkRec realm progId GovRealm.size GOV_REALM_MAGIC
  checkSized escrow progId VoteEscrow.size
  AccountView.requireNonDup voter GErr.aliased
  AccountView.requireNonDup voterTok GErr.aliased
  AccountView.requireNonDup tokProg GErr.aliased
  SolanaM.require (← AccountView.isSigner voter) Err.missingRequiredSignature
  checkTokenProg tokProg
  checkSplMint mint tokProg
  GovRealm.require_mint (AccountView.dataPtr realm) (AccountView.keyPtr mint) GErr.mintMismatch
  GovRealm.require_escrowVault (AccountView.dataPtr realm) (AccountView.keyPtr vault) GErr.vaultMismatch
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) GErr.badParams
  let decimals ← loadU8 (AccountView.dataPtr mint) 44
  let eData := AccountView.dataPtr escrow
  let magic ← VoteEscrow.get_magic eData
  let held ← VoteEscrow.get_amount eData
  let sameRealm ← VoteEscrow.eq_realm eData (AccountView.keyPtr realm)
  let sameOwner ← VoteEscrow.eq_owner eData (AccountView.keyPtr voter)
  SolanaM.require (magic == 0 || magic == GOV_ESCROW_MAGIC) GErr.badMagic
  if magic == 0 then
    SolanaM.require (← AccountView.isSigner escrow) Err.missingRequiredSignature
  SolanaM.require (magic == 0 || sameRealm) GErr.realmMismatch
  SolanaM.require (magic == 0 || sameOwner) GErr.notOwner
  let total ← checkedAdd64 (if magic == 0 then 0 else held) amount
  let buf ← derivePda TAG_GOV_ESCROW (AccountView.keyPtr realm) (AccountView.keyPtr realm) 0 progId
  checkSplAccount vault tokProg (AccountView.keyPtr mint) (buf + 72)
  if magic == 0 then
    VoteEscrow.set_magic eData GOV_ESCROW_MAGIC
    VoteEscrow.copy_realm eData (AccountView.keyPtr realm)
    VoteEscrow.copy_owner eData (AccountView.keyPtr voter)
    VoteEscrow.set_unlockSlot eData 0
  VoteEscrow.set_amount eData total
  return (tokProg, voterTok, mint, vault, voter, amount, decimals)

/-- Op 1 (`LockVoteCoins`). Accounts: `realm`, `escrow` (writable), `voter` (signer), `voterTok`, `mint`,
    `escrowVault`, `tokProg`. Data: `[1, amount : u64]`. The only CPI is the voter-signed `TransferChecked`. -/
def handleLockVoteCoins (input : Ptr) : SolanaM Unit := do
  let (tokProg, voterTok, mint, vault, voter, amount, decimals) ← lockPrefix input
  tokenTransferChecked tokProg voterTok mint vault voter amount decimals

/-- CPI-free part of `UnlockVoteCoins`: owner signature, pinned vault, an initialized destination token account
    of the realm mint that is not the vault (delegate and close authority are not restricted, so any token account
    a voter locked from is a valid destination), time lock and the escrow debit. Returns
    `(tokProg, escrowVault, mint, ownerTok, escAuth, amount, decimals, realmKeyPtr, bump)`. -/
@[inline] def unlockPrefix (input : Ptr) : SolanaM (AccountView × AccountView × AccountView × AccountView ×
    AccountView × UInt64 × UInt8 × Ptr × UInt8) := do
  let (n, realm, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 8 && ix.len >= 9) Err.invalidInstructionData
  let escrow ← AccountView.nextCursor realm
  let owner ← AccountView.nextCursor escrow
  let ownerTok ← AccountView.nextCursor owner
  let mint ← AccountView.nextCursor ownerTok
  let vault ← AccountView.nextCursor mint
  let escAuth ← AccountView.nextCursor vault
  let tokProg ← AccountView.nextCursor escAuth
  checkRec realm progId GovRealm.size GOV_REALM_MAGIC
  checkRec escrow progId VoteEscrow.size GOV_ESCROW_MAGIC
  AccountView.requireNonDup owner GErr.aliased
  AccountView.requireNonDup mint GErr.aliased
  AccountView.requireNonDup vault GErr.aliased
  AccountView.requireNonDup escAuth GErr.aliased
  AccountView.requireNonDup tokProg GErr.aliased
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable escrow) Err.invalidAccountData
  checkTokenProg tokProg
  let rData := AccountView.dataPtr realm
  let eData := AccountView.dataPtr escrow
  VoteEscrow.require_realm eData (AccountView.keyPtr realm) GErr.realmMismatch
  VoteEscrow.require_owner eData (AccountView.keyPtr owner) GErr.notOwner
  GovRealm.require_mint rData (AccountView.keyPtr mint) GErr.mintMismatch
  GovRealm.require_escrowVault rData (AccountView.keyPtr vault) GErr.vaultMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr vault) (AccountView.keyPtr ownerTok))) GErr.vaultMismatch
  checkUserSplAccount ownerTok tokProg (AccountView.keyPtr mint)
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) GErr.badParams
  let unlockSlot ← VoteEscrow.get_unlockSlot eData
  let escrowed ← VoteEscrow.get_amount eData
  let bump ← GovRealm.get_escAuthBump rData
  let decimals ← loadU8 (AccountView.dataPtr mint) 44
  let nowSlot ← getClockSlot
  SolanaM.require (nowSlot >= unlockSlot) GErr.stillLocked
  let rest ← checkedSub64 escrowed amount GErr.insufficient
  VoteEscrow.set_amount eData rest
  return (tokProg, vault, mint, ownerTok, escAuth, amount, decimals, AccountView.keyPtr realm, bump)

/-- Op 2 (`UnlockVoteCoins`). Accounts: `realm`, `escrow` (writable), `owner` (signer), `ownerTok`, `mint`,
    `escrowVault`, `escAuth`, `tokProg`. Data: `[2, amount : u64]`. The only CPI is `TransferChecked`
    signed by the escrow authority `["govv", realm.key, bump]`. -/
def handleUnlockVoteCoins (input : Ptr) : SolanaM Unit := do
  let (tokProg, vault, mint, ownerTok, escAuth, amount, decimals, realmKey, bump) ← unlockPrefix input
  tokenTransferCheckedSigned tokProg vault mint ownerTok escAuth amount decimals TAG_GOV_ESCROW realmKey bump

/-- Op 3 (`CreateProposal`). Accounts: `realm` (writable), `prop` (writable, signer, fresh), `mint`.
    Data: `[3, actionKind, targetKind, newValue : u64, targetKey : 32, receiptProgram : 32]`. -/
def handleCreateProposal (input : Ptr) : SolanaM Unit := do
  let (n, realm, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 75) Err.invalidInstructionData
  let prop ← AccountView.nextCursor realm
  let mint ← AccountView.nextCursor prop
  checkRec realm progId GovRealm.size GOV_REALM_MAGIC
  checkSized prop progId GovProposal.size
  SolanaM.require (← AccountView.isSigner prop) Err.missingRequiredSignature
  AccountView.requireNonDup mint GErr.aliased
  SolanaM.require (← AccountView.isWritable realm) Err.invalidAccountData
  let rData := AccountView.dataPtr realm
  let pData := AccountView.dataPtr prop
  SolanaM.require ((← GovProposal.get_magic pData) == 0) Err.accountAlreadyInitialized
  GovRealm.require_mint rData (AccountView.keyPtr mint) GErr.mintMismatch
  SolanaM.require ((← AccountView.dataLen mint) >= 82) GErr.mintMismatch
  let liveSupply ← loadU64 (AccountView.dataPtr mint) 36
  SolanaM.require (liveSupply > 0) GErr.badParams
  let proposalId ← GovRealm.get_nextProposalId rData
  let period ← GovRealm.get_votingPeriodSlots rData
  let actionKind ← loadU8 ix.ptr 1
  let targetKind ← loadU8 ix.ptr 2
  let newValue ← loadU64 ix.ptr 3
  let nowSlot ← getClockSlot
  let endSlot ← checkedAdd64 nowSlot period
  let nextId ← checkedAdd64 proposalId 1
  GovRealm.set_nextProposalId rData nextId
  GovProposal.set_magic pData GOV_PROP_MAGIC
  GovProposal.set_passed pData 0
  GovProposal.set_actionKind pData actionKind
  GovProposal.set_targetKind pData targetKind
  GovProposal.copy_realm pData (AccountView.keyPtr realm)
  GovProposal.set_proposalId pData proposalId
  GovProposal.copy_targetKey pData (ix.ptr + 11)
  GovProposal.copy_receiptProgram pData (ix.ptr + 43)
  GovProposal.set_newValue pData newValue
  GovProposal.set_votingEndSlot pData endSlot
  GovProposal.set_snapshotSupply pData liveSupply
  GovProposal.set_yesVotes pData 0

/-- Op 4 (`CastVote`). Accounts: `prop` (writable), `escrow` (writable), `voteRec` (writable, canonical address
    of `["govr", prop.key, voter.key]`), `voter` (signer). Data: `[4]`. -/
def handleCastVote (input : Ptr) : SolanaM Unit := do
  let (n, prop, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let escrow ← AccountView.nextCursor prop
  let voteRec ← AccountView.nextCursor escrow
  let voter ← AccountView.nextCursor voteRec
  checkRec prop progId GovProposal.size GOV_PROP_MAGIC
  checkRec escrow progId VoteEscrow.size GOV_ESCROW_MAGIC
  AccountView.requireNonDup voter GErr.aliased
  SolanaM.require (← AccountView.isSigner voter) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable prop) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable escrow) Err.invalidAccountData
  let pData := AccountView.dataPtr prop
  let eData := AccountView.dataPtr escrow
  let vData := AccountView.dataPtr voteRec
  checkSized voteRec progId VoteRecord.size
  SolanaM.require (← pubkeyEq (eData + VoteEscrow.realmOff) (pData + GovProposal.realmOff)) GErr.realmMismatch
  VoteEscrow.require_owner eData (AccountView.keyPtr voter) GErr.notOwner
  let endSlot ← GovProposal.get_votingEndSlot pData
  let proposalId ← GovProposal.get_proposalId pData
  let yes ← GovProposal.get_yesVotes pData
  let amount ← VoteEscrow.get_amount eData
  let unlockSlot ← VoteEscrow.get_unlockSlot eData
  let vMagic ← VoteRecord.get_magic vData
  let vId ← VoteRecord.get_proposalId vData
  let voted ← VoteRecord.get_voted vData
  let sameRealm ← pubkeyEq (vData + VoteRecord.realmOff) (pData + GovProposal.realmOff)
  checkPdaKey voteRec progId TAG_GOV_VOTE (AccountView.keyPtr prop) (AccountView.keyPtr voter) 32
  let nowSlot ← getClockSlot
  SolanaM.require (vMagic == 0 || vMagic == GOV_VOTE_MAGIC) GErr.badMagic
  let sameProp := vMagic == GOV_VOTE_MAGIC && sameRealm && vId == proposalId
  SolanaM.require (!sameProp || voted == 0) GErr.alreadyVoted
  SolanaM.require (nowSlot < endSlot) GErr.votingClosed
  SolanaM.require (amount > 0) GErr.insufficient
  let newYes ← checkedAdd64 yes amount
  VoteRecord.set_magic vData GOV_VOTE_MAGIC
  VoteRecord.set_voted vData 1
  VoteRecord.copy_realm vData (pData + GovProposal.realmOff)
  VoteRecord.set_proposalId vData proposalId
  VoteRecord.copy_voter vData (AccountView.keyPtr voter)
  VoteEscrow.set_unlockSlot eData (maxU64 unlockSlot endSlot)
  GovProposal.set_yesVotes pData newYes

/-- Op 5 (`FinalizeProposal`). Accounts: `prop` (writable), `realm`, `mint`. Data: `[5]`. Permissionless.
    Compiled directly from `#128` DSL `Percolator.Governance.Impl.finalizeProposalHandler`. -/
def handleFinalizeProposal (input : Ptr) : SolanaM Unit :=
  dsl_entry Percolator.Governance.Impl.finalizeProposalHandler getClockSlot GErr.aliased input

/-- Op 7 (`CloseVoteEscrow`). Accounts: `escrow` (writable), `owner` (signer), `dest` (writable).
    Data: `[7]`. -/
def handleCloseVoteEscrow (input : Ptr) : SolanaM Unit := do
  let (n, escrow, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let owner ← AccountView.nextCursor escrow
  let dest ← AccountView.nextCursor owner
  checkRec escrow progId VoteEscrow.size GOV_ESCROW_MAGIC
  AccountView.requireNonDup owner GErr.aliased
  SolanaM.require (← AccountView.isWritable escrow) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let eData := AccountView.dataPtr escrow
  VoteEscrow.require_owner eData (AccountView.keyPtr owner) GErr.notOwner
  let amount ← VoteEscrow.get_amount eData
  let unlockSlot ← VoteEscrow.get_unlockSlot eData
  let nowSlot ← getClockSlot
  SolanaM.require (amount == 0) GErr.insufficient
  SolanaM.require (nowSlot >= unlockSlot) GErr.stillLocked
  VoteEscrow.set_amount eData 0
  VoteEscrow.set_unlockSlot eData 0
  let target ← resolveDrainDest owner dest 1 GErr.aliased
  drainClosedAccount escrow target

/-- Op 8 (`CloseVoteRecord`). Accounts: `voteRec` (writable), `prop`, `voter` (signer), `dest` (writable).
    Data: `[8]`. -/
def handleCloseVoteRecord (input : Ptr) : SolanaM Unit := do
  let (n, voteRec, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let prop ← AccountView.nextCursor voteRec
  let voter ← AccountView.nextCursor prop
  let dest ← AccountView.nextCursor voter
  checkRec voteRec progId VoteRecord.size GOV_VOTE_MAGIC
  checkPdaKey voteRec progId TAG_GOV_VOTE (AccountView.keyPtr prop) (AccountView.keyPtr voter) 32
  AccountView.requireNonDup prop GErr.aliased
  AccountView.requireNonDup voter GErr.aliased
  SolanaM.require (← AccountView.isWritable voteRec) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner voter) Err.missingRequiredSignature
  let vData := AccountView.dataPtr voteRec
  let pData := AccountView.dataPtr prop
  let propOwnerMatches ← pubkeyEq (AccountView.ownerPtr prop) progId
  let propLen ← AccountView.dataLen prop
  let propMagic ← if propLen == GovProposal.size then loadU32 pData 0 else pure 0
  let propLive := propOwnerMatches && propLen == GovProposal.size && propMagic == GOV_PROP_MAGIC
  let propGc := propLen == 0 && (← AccountView.lamports prop) == 0
  let propClosed :=
    (propOwnerMatches && propLen == GovProposal.size && propMagic == DEAD_MAGIC) || propGc
  let voteVoterMatches ← pubkeyEq (vData + VoteRecord.voterOff) (AccountView.keyPtr voter)
  SolanaM.require voteVoterMatches GErr.notOwner
  if propLive then
    let voteRealmMatches ← pubkeyEq (vData + VoteRecord.realmOff) (pData + GovProposal.realmOff)
    let proposalId ← GovProposal.get_proposalId pData
    let voteProposalId ← VoteRecord.get_proposalId vData
    let endSlot ← GovProposal.get_votingEndSlot pData
    let nowSlot ← getClockSlot
    let sameProp := voteRealmMatches && voteProposalId == proposalId
    SolanaM.require (!sameProp || nowSlot >= endSlot) GErr.badParams
  else
    SolanaM.require propClosed GErr.badParams
  VoteRecord.set_voted vData 0
  let target ← resolveDrainDest voter dest 2 GErr.aliased
  drainClosedAccount voteRec target

/-- Op 9 (`CloseProposal`). Accounts: `prop` (writable), `realm`, `dest` (writable). Data: `[9]`. -/
def handleCloseProposal (input : Ptr) : SolanaM Unit := do
  let (n, prop, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let realm ← AccountView.nextCursor prop
  let dest ← AccountView.nextCursor realm
  checkRec prop progId GovProposal.size GOV_PROP_MAGIC
  checkRec realm progId GovRealm.size GOV_REALM_MAGIC
  SolanaM.require (← AccountView.isWritable prop) Err.invalidAccountData
  let pData := AccountView.dataPtr prop
  let rData := AccountView.dataPtr realm
  GovProposal.require_realm pData (AccountView.keyPtr realm) GErr.realmMismatch
  let passed ← GovProposal.get_passed pData
  let actionKind ← GovProposal.get_actionKind pData
  let endSlot ← GovProposal.get_votingEndSlot pData
  let period ← GovRealm.get_votingPeriodSlots rData
  let nowSlot ← getClockSlot
  let finalSlot ← finalizeEndSlot endSlot period
  SolanaM.require (passed == 0 || actionKind == 3) GErr.alreadyPassed
  SolanaM.require (nowSlot >= finalSlot) GErr.badParams
  drainClosedAccount prop dest

/-- CPI-free part of `AllocVoteRecord`. Returns `(payer, voteRec, sysProg, progId, lamports, seedBuf)`. -/
@[inline] def allocVotePrefix (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView × Ptr × UInt64 × Ptr) := do
  let (n, payer, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 73) Err.invalidInstructionData
  let voteRec ← AccountView.nextCursor payer
  let sysProg ← AccountView.nextCursor voteRec
  AccountView.requireNonDup payer GErr.aliased
  AccountView.requireNonDup voteRec GErr.aliased
  AccountView.requireNonDup sysProg GErr.aliased
  let lamports ← loadU64 ix.ptr 1
  let buf ← allocPrefix voteRec sysProg progId TAG_GOV_VOTE (ix.ptr + 9) (ix.ptr + 41) 32
  return (payer, voteRec, sysProg, progId, lamports, buf)

/-- Op 6 (`AllocVoteRecord`). Accounts: `payer` (signer, writable), `voteRec` (writable), `sysProg`.
    Data: `[6, lamports : u64, proposalKey : 32, voterKey : 32]`. System-program CPIs only. -/
def handleAllocVoteRecord (input : Ptr) : SolanaM Unit := do
  let (payer, voteRec, sysProg, progId, lamports, buf) ← allocVotePrefix input
  allocTail payer voteRec sysProg progId VoteRecord.size lamports buf

/-- Op 10 (`VetoProposal`). Accounts: `vetoProp` (writable), `origProp` (writable), `realm`, `mint`.
    Data: `[10]`. Permissionless, CPI-free, compiled directly from `#128` DSL
    `Percolator.Governance.Impl.vetoProposalHandler`. -/
def handleVetoProposal (input : Ptr) : SolanaM Unit :=
  dsl_entry Percolator.Governance.Impl.vetoProposalHandler getClockSlot GErr.aliased input

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitGovRealm input
  else if op == 1 then handleLockVoteCoins input
  else if op == 2 then handleUnlockVoteCoins input
  else if op == 3 then handleCreateProposal input
  else if op == 4 then handleCastVote input
  else if op == 5 then handleFinalizeProposal input
  else if op == 6 then handleAllocVoteRecord input
  else if op == 7 then handleCloseVoteEscrow input
  else if op == 8 then handleCloseVoteRecord input
  else if op == 9 then handleCloseProposal input
  else if op == 10 then handleVetoProposal input
  else SolanaM.fail GErr.badOp

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.GovernanceModule
