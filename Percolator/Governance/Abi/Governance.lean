import Percolator.Governance.Audit.Governance

/-!
# Percolator.Governance.Abi.Governance

Executable ABI fixtures and `#guard` tests over REAL compiled
`Percolator.GovernanceModule.entrypoint` and `Percolator.GovernanceModule.dispatch`.
Reused directly by `Percolator.Governance.Proofs.GovernanceNV` for 1-to-1 `*NV` witnesses.
Zero transitive imports of `Percolator.Core`.
-/
namespace Percolator.Governance.Abi

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Svm.WitnessKit
open LeanSVM.Verify (Pubkey Chain ChainAcct TxAccMeta ACC_MEM_LO serializeTx splTokenProgId systemProgId)
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

/-! ### Canonical Fixture Keys (Including Real Off-Curve SHA-256/Ed25519 PDA `abiEscAuthKey`) -/

abbrev abiGovPid     : Pubkey :=
  ⟨0x474f5650524f4701, 0x0203040506070809, 0x1112131415161718, 0x2122232425262728⟩
abbrev abiRealmKey   : Pubkey := ⟨101, 102, 103, 104⟩
abbrev abiMintKey    : Pubkey := ⟨105, 106, 107, 108⟩
abbrev abiVaultKey   : Pubkey := ⟨109, 110, 111, 112⟩
abbrev abiPropKey    : Pubkey := ⟨113, 114, 115, 116⟩
abbrev abiVetoKey    : Pubkey := ⟨117, 118, 119, 120⟩
abbrev abiEscrowKey  : Pubkey := ⟨121, 122, 123, 124⟩
abbrev abiOwnerKey   : Pubkey := ⟨125, 126, 127, 128⟩
abbrev abiOwnTokKey  : Pubkey := ⟨129, 130, 131, 132⟩
abbrev abiOtherKey   : Pubkey := ⟨133, 134, 135, 136⟩
/-- Canonical off-curve PDA for `["govv", abiRealmKey, 255]` under `abiGovPid`. -/
abbrev abiEscAuthKey : Pubkey :=
  ⟨0x88e783d430a6142c, 0x596b24d38f6c43a7, 0xeb4e6fda783442f0, 0x1831fb834f77bd9e⟩
abbrev abiEscBump    : UInt8 := 255

/-! ### Fast `WitnessKit` Account Builders (`O(|fields|)`) -/

def mkFreshRealmAcct : ChainAcct :=
  ⟨abiRealmKey, abiGovPid, 1_000_000, mkZeroBytes GovRealm.size.toNat, false⟩

def mkRealmAcct (period : UInt64) (bump : UInt8 := abiEscBump) (nextId : UInt64 := 0) :
    ChainAcct :=
  let data := patchFieldList GovRealm.size.toNat
    [ (GovRealm.magicOff.toNat, u32ToLeBytes GOV_REALM_MAGIC)
    , (GovRealm.versionOff.toNat, [1, bump])
    , (GovRealm.mintOff.toNat, pubkeyToBytes abiMintKey)
    , (GovRealm.votingPeriodSlotsOff.toNat, u64ToLeBytes period)
    , (GovRealm.nextProposalIdOff.toNat, u64ToLeBytes nextId)
    , (GovRealm.escrowVaultOff.toNat, pubkeyToBytes abiVaultKey) ]
  ⟨abiRealmKey, abiGovPid, 1_000_000, data, false⟩

def mkProposalAcct (key : Pubkey) (passed actionKind targetKind : UInt8)
    (propId : UInt64) (targetKey : Pubkey) (endSlot snapSupply yesVotes : UInt64) : ChainAcct :=
  let data := patchFieldList GovProposal.size.toNat
    [ (GovProposal.magicOff.toNat, u32ToLeBytes GOV_PROP_MAGIC)
    , (GovProposal.passedOff.toNat, [passed, actionKind, targetKind])
    , (GovProposal.realmOff.toNat, pubkeyToBytes abiRealmKey)
    , (GovProposal.proposalIdOff.toNat, u64ToLeBytes propId)
    , (GovProposal.targetKeyOff.toNat, pubkeyToBytes targetKey)
    , (GovProposal.votingEndSlotOff.toNat, u64ToLeBytes endSlot)
    , (GovProposal.snapshotSupplyOff.toNat, u64ToLeBytes snapSupply)
    , (GovProposal.yesVotesOff.toNat, u64ToLeBytes yesVotes) ]
  ⟨key, abiGovPid, 1_000_000, data, false⟩

def mkEscrowAcct (owner : Pubkey) (amount unlockSlot : UInt64) : ChainAcct :=
  let data := patchFieldList VoteEscrow.size.toNat
    [ (VoteEscrow.magicOff.toNat, u32ToLeBytes GOV_ESCROW_MAGIC)
    , (VoteEscrow.realmOff.toNat, pubkeyToBytes abiRealmKey)
    , (VoteEscrow.ownerOff.toNat, pubkeyToBytes owner)
    , (VoteEscrow.amountOff.toNat, u64ToLeBytes amount)
    , (VoteEscrow.unlockSlotOff.toNat, u64ToLeBytes unlockSlot) ]
  ⟨abiEscrowKey, abiGovPid, 1_000_000, data, false⟩

def mkMintAcct (supply : UInt64) (decimals : UInt8 := 6) : ChainAcct :=
  let data := patchFieldList 82
    [ (36, u64ToLeBytes supply)
    , (44, [decimals, 1]) ]
  ⟨abiMintKey, splTokenProgId, 1_000_000, data, false⟩

def mkSplTokAcct (key owner : Pubkey) (amt : UInt64) : ChainAcct :=
  let data := patchFieldList 165
    [ (0, pubkeyToBytes abiMintKey)
    , (32, pubkeyToBytes owner)
    , (64, u64ToLeBytes amt)
    , (108, [1]) ]
  ⟨key, splTokenProgId, 1_000_000, data, false⟩

def abiOtherAcct : ChainAcct :=
  ⟨abiOtherKey, systemProgId, 500_000, mkZeroBytes 16, false⟩

def abiOwnerAcct : ChainAcct :=
  ⟨abiOwnerKey, systemProgId, 1_000_000, mkZeroBytes 0, false⟩

def abiEscAuthAcct : ChainAcct :=
  ⟨abiEscAuthKey, systemProgId, 0, mkZeroBytes 0, false⟩

def abiSplProgAcct : ChainAcct :=
  ⟨splTokenProgId, systemProgId, 1, mkZeroBytes 0, true⟩

/-! ### Real Entrypoint Runner for `#guard` Tests -/

def runGovEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : UInt64 :=
  (GovernanceModule.entrypoint ACC_MEM_LO (serializeTx c ms sg ix abiGovPid)).1

/-! ### Fixture Chains: Op 5, Op 10, and Op 2 (`UnlockVoteCoins`) -/

def finalizePassChain : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiMintKey, mkMintAcct 1000)
    , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 500)
    , (abiEscrowKey, mkEscrowAcct abiOwnerKey 500 100)
    , (abiOtherKey, abiOtherAcct) ]
    120

def finalizeNoMajChain : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 500)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiMintKey, mkMintAcct 1000) ]
    120

def finalizeLateChain : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiMintKey, mkMintAcct 1000) ]
    150

def finalizeVetoKindChain : Chain :=
  mkChain
    [ (abiPropKey, mkProposalAcct abiPropKey 0 3 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiMintKey, mkMintAcct 1000) ]
    120

def vetoPassChain : Chain :=
  mkChain
    [ (abiVetoKey, mkProposalAcct abiVetoKey 0 3 0 2 abiPropKey 110 1000 700)
    , (abiPropKey, mkProposalAcct abiPropKey 1 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 2)
    , (abiMintKey, mkMintAcct 1000)
    , (abiOtherKey, abiOtherAcct) ]
    130

def vetoLowVotesChain : Chain :=
  mkChain
    [ (abiVetoKey, mkProposalAcct abiVetoKey 0 3 0 2 abiPropKey 110 1000 600)
    , (abiPropKey, mkProposalAcct abiPropKey 1 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 2)
    , (abiMintKey, mkMintAcct 1000) ]
    130

def vetoUnpassedOrigChain : Chain :=
  mkChain
    [ (abiVetoKey, mkProposalAcct abiVetoKey 0 3 0 2 abiPropKey 110 1000 700)
    , (abiPropKey, mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 600)
    , (abiRealmKey, mkRealmAcct 50 abiEscBump 2)
    , (abiMintKey, mkMintAcct 1000) ]
    130

def unlockPassChain : Chain :=
  mkChain
    [ (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiEscrowKey, mkEscrowAcct abiOwnerKey 500 100)
    , (abiOwnerKey, abiOwnerAcct)
    , (abiOwnTokKey, mkSplTokAcct abiOwnTokKey abiOwnerKey 50)
    , (abiMintKey, mkMintAcct 1000)
    , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 500)
    , (abiEscAuthKey, abiEscAuthAcct)
    , (splTokenProgId, abiSplProgAcct) ]
    100

def unlockLockedChain : Chain := { unlockPassChain with slot := 99 }

def initRealmChain : Chain :=
  mkChain
    [ (abiRealmKey, mkFreshRealmAcct)
    , (abiMintKey, mkMintAcct 1000)
    , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 0)
    , (splTokenProgId, abiSplProgAcct) ]
    10

def lockPassChain : Chain :=
  mkChain
    [ (abiRealmKey, mkRealmAcct 50 abiEscBump 1)
    , (abiEscrowKey, mkEscrowAcct abiOwnerKey 500 100)
    , (abiOwnerKey, abiOwnerAcct)
    , (abiOwnTokKey, mkSplTokAcct abiOwnTokKey abiOwnerKey 250)
    , (abiMintKey, mkMintAcct 1000)
    , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 500)
    , (splTokenProgId, abiSplProgAcct) ]
    100

/-! ### Executable Real-Entrypoint `#guard` Suite -/

def initRealmMs : List TxAccMeta :=
  [⟨abiRealmKey, true⟩, ⟨abiMintKey, false⟩, ⟨abiVaultKey, false⟩, ⟨splTokenProgId, false⟩]
def initRealmIx50 : ByteArray :=
  ByteArray.mk ((0 : UInt8) :: u64ToLeBytes 50).toArray
def finMs : List TxAccMeta := finalizeProposalMetas abiPropKey abiRealmKey abiMintKey
def vetoMs : List TxAccMeta := vetoProposalMetas abiVetoKey abiPropKey abiRealmKey abiMintKey
def unlockMs : List TxAccMeta :=
  unlockVoteMetas abiRealmKey abiEscrowKey abiOwnerKey abiOwnTokKey abiMintKey
    abiVaultKey abiEscAuthKey
def unlockWrongOwnerMs : List TxAccMeta :=
  unlockVoteMetas abiRealmKey abiEscrowKey abiOtherKey abiOwnTokKey abiMintKey
    abiVaultKey abiEscAuthKey
def lockMs : List TxAccMeta :=
  lockVoteMetas abiRealmKey abiEscrowKey abiOwnerKey abiOwnTokKey abiMintKey abiVaultKey

-- Op 0 (`InitGovRealm`): Genesis happy path establishes live realm pinned to escrowVault
#guard runGovEntry initRealmChain initRealmMs [abiRealmKey] initRealmIx50 == 0
#guard (GovRealm.readBytes
  ((runGov initRealmChain abiGovPid initRealmMs [abiRealmKey]
    initRealmIx50).acctOrEmpty abiRealmKey).data).magic == GOV_REALM_MAGIC
#guard (GovRealm.readBytes
  ((runGov initRealmChain abiGovPid initRealmMs [abiRealmKey]
    initRealmIx50).acctOrEmpty abiRealmKey).data).escrowVault == abiVaultKey

-- Op 5 (`FinalizeProposal`): happy path + 3 distinct rejection paths
#guard runGovEntry finalizePassChain finMs [] finalizeProposalIx == 0
#guard runGovEntry finalizeNoMajChain finMs [] finalizeProposalIx == GErr.noMajority
#guard runGovEntry finalizeLateChain finMs [] finalizeProposalIx == GErr.votingClosed
#guard runGovEntry finalizeVetoKindChain finMs [] finalizeProposalIx == GErr.badParams

-- Op 10 (`VetoProposal`): happy path + 2 distinct rejection paths
#guard runGovEntry vetoPassChain vetoMs [] vetoProposalIx == 0
#guard runGovEntry vetoLowVotesChain vetoMs [] vetoProposalIx == GErr.noMajority
#guard runGovEntry vetoUnpassedOrigChain vetoMs [] vetoProposalIx == GErr.badParams

-- Op 2 (`UnlockVoteCoins`): real off-curve PDA SPL TransferChecked happy path + 5 rejections
#guard runGovEntry unlockPassChain unlockMs [abiOwnerKey] (unlockVoteIx 200) == 0
#guard runGovEntry unlockPassChain unlockMs [] (unlockVoteIx 200) == Err.missingRequiredSignature
#guard runGovEntry unlockPassChain unlockWrongOwnerMs [abiOtherKey] (unlockVoteIx 200) == GErr.notOwner
#guard runGovEntry unlockLockedChain unlockMs [abiOwnerKey] (unlockVoteIx 200) == GErr.stillLocked
#guard runGovEntry unlockPassChain unlockMs [abiOwnerKey] (unlockVoteIx 0) == GErr.badParams
#guard runGovEntry unlockPassChain unlockMs [abiOwnerKey] (unlockVoteIx 501) == GErr.insufficient

-- Op 1 (`LockVoteCoins`): happy path + exact escrow credit & SPL vault transfer
#guard runGovEntry lockPassChain lockMs [abiOwnerKey] (lockVoteIx 100) == 0
#guard (VoteEscrow.readBytes
  ((runGov lockPassChain abiGovPid lockMs [abiOwnerKey]
    (lockVoteIx 100)).acctOrEmpty abiEscrowKey).data).amount == 600
#guard ((runGov lockPassChain abiGovPid lockMs [abiOwnerKey]
  (lockVoteIx 100)).acctOrEmpty abiOwnTokKey).splAmount == 150
#guard ((runGov lockPassChain abiGovPid lockMs [abiOwnerKey]
  (lockVoteIx 100)).acctOrEmpty abiVaultKey).splAmount == 600

-- Unknown opcode & empty instruction rejection
#guard runGovEntry finalizePassChain finMs [] (ByteArray.mk #[11]) == GErr.badOp
#guard runGovEntry finalizePassChain finMs [] (ByteArray.mk #[]) == Err.invalidInstructionData

-- Check real post-state SPL & Proposal mutations
#guard (GovProposal.readBytes
  ((runGov finalizePassChain abiGovPid finMs [] finalizeProposalIx).acctOrEmpty abiPropKey).data).passed == 1
#guard (GovProposal.readBytes
  ((runGov vetoPassChain abiGovPid vetoMs [] vetoProposalIx).acctOrEmpty abiPropKey).data).passed == 2
#guard ((runGov unlockPassChain abiGovPid unlockMs [abiOwnerKey]
  (unlockVoteIx 200)).acctOrEmpty abiOwnTokKey).splAmount == 250
#guard ((runGov unlockPassChain abiGovPid unlockMs [abiOwnerKey]
  (unlockVoteIx 200)).acctOrEmpty abiVaultKey).splAmount == 300

end Percolator.Governance.Abi
