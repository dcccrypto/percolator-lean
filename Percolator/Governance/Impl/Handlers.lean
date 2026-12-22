import Percolator.Governance.Impl.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Governance.Impl.Handlers

Declarative `#128` DSL (`LeanSVM.Svm.Decl`) handler specifications, `DslLedger` escrow
reserve model, cross-program read-only consumer contract, and canonical instruction/meta
builders for `Percolator.GovernanceModule`.
Zero transitive imports of `Percolator.Core` or `Percolator.Verify`.
-/
namespace Percolator.Governance.Impl

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent
open Percolator.GovernanceModule

/-! ### 1. Reusable `AccountSpec` Declarations -/

/-- Writable program-owned `GovProposal` account (`144` bytes, `GOV_PROP_MAGIC`). -/
@[inline] def propWritableSpec {ι : Type} : AccountSpec ι where
  writable := true
  owner    := .program
  minSize  := GovProposal.size
  tag      := some (GovProposal.magicOff, GOV_PROP_MAGIC)
  errTag   := GErr.badMagic

/-- Read-only program-owned `GovRealm` account (`88` bytes, `GOV_REALM_MAGIC`). -/
@[inline] def realmReadSpec {ι : Type} : AccountSpec ι where
  owner   := .program
  minSize := GovRealm.size
  tag     := some (GovRealm.magicOff, GOV_REALM_MAGIC)
  errTag  := GErr.badMagic

/-- Classic SPL mint account (`>= 82` bytes). -/
@[inline] def mintMinSpec {ι : Type} : AccountSpec ι where
  minSize := 82
  errSize := GErr.mintMismatch

/-! ### 2. Pure Word-0 `passed` Byte Patcher -/

/-- Patch byte 4 (`GovProposal.passedOff`) inside word 0 of `GovProposal` to `status`. -/
@[inline] def patchPassedWord0 (w0 : UInt64) (status : UInt8) : UInt64 :=
  let shift : UInt64 := GovProposal.passedOff * 8
  let mask : UInt64 := ~~~((0xFF : UInt64) <<< shift)
  (w0 &&& mask) ||| (status.toUInt64 <<< shift)

/-! ### 3. Op 5 (`FinalizeProposal`) — `VerifiedHandlerEv` (`DeclEvent.silent`) -/

/-- Decoded inputs for Op 5 (`FinalizeProposal`). -/
structure FinalizeRead where
  w0         : UInt64
  passed     : UInt8
  actionKind : UInt8
  endSlot    : UInt64
  snapshot   : UInt64
  yesVotes   : UInt64
  period     : UInt64
  liveSupply : UInt64

/-- Op 5 (`FinalizeProposal`): permissionless, CPI-free, silent (`DeclEvent.silent`).
    Accounts: `0: prop (W)`, `1: realm`, `2: mint`. Data: `[5]`.
    Enforces bounded post-vote window `slot < endSlot + period`, non-veto `actionKind != 3`,
    `passed == 0`, and `strictMajority yes snapshot liveSupply`, then sets `prop.passed := 1`. -/
@[inline] def finalizeProposalHandler : VerifiedHandlerEv (Fin 3) 1 FinalizeRead UInt64 where
  target   := 0
  specs    := [(0, propWritableSpec), (1, realmReadSpec), (2, mintMinSpec)]
  distinct := [(0, 1), (0, 2), (1, 2)]
  errAlias := GErr.aliased
  read     := do
    Query.check ((← Query.size 0) == GovProposal.size) Err.invalidAccountData
    Query.check ((← Query.size 1) == GovRealm.size) Err.invalidAccountData
    Query.check (← Query.same (.field 0 GovProposal.realmOff) (.account 1)) GErr.realmMismatch
    Query.check (← Query.same (.field 1 GovRealm.mintOff) (.account 2)) GErr.mintMismatch
    let w0 ← Query.word 0 0
    let passed ← Query.byte 0 GovProposal.passedOff
    let actionKind ← Query.byte 0 GovProposal.actionKindOff
    let endSlot ← Query.word 0 GovProposal.votingEndSlotOff
    let snapshot ← Query.word 0 GovProposal.snapshotSupplyOff
    let yesVotes ← Query.word 0 GovProposal.yesVotesOff
    let period ← Query.word 1 GovRealm.votingPeriodSlotsOff
    let liveSupply ← Query.word 2 36
    return ⟨w0, passed, actionKind, endSlot, snapshot, yesVotes, period, liveSupply⟩
  compute  := fun r slot => do
    let finalSlot ← checkedAdd r.endSlot r.period
    requireLt slot finalSlot GErr.votingClosed
    Scalar.require (r.actionKind != 3) GErr.badParams
    Scalar.require (r.passed == 0) GErr.alreadyPassed
    Scalar.require (strictMajority r.yesVotes r.snapshot r.liveSupply) GErr.noMajority
    return patchPassedWord0 r.w0 1
  fields   := fun _ _ w0' => LeanSVM.Writes.nil.put 0 w0'
  event    := fun _ _ _ => DeclEvent.silent

/-! ### 4. Op 10 (`VetoProposal`) — `VerifiedHandlerNEv 2` (`DeclEvent.silent`) -/

/-- Decoded inputs for Op 10 (`VetoProposal`). -/
structure VetoRead where
  vpW0         : UInt64
  opW0         : UInt64
  vpKind       : UInt8
  opKind       : UInt8
  vpPassed     : UInt8
  opPassed     : UInt8
  vetoEndSlot  : UInt64
  period       : UInt64
  vetoSnapshot : UInt64
  vetoYes      : UInt64
  origYes      : UInt64
  liveSupply   : UInt64

/-- Op 10 (`VetoProposal`): permissionless, CPI-free, 2-target atomic write (`VerifiedHandlerNEv 2`,
    `DeclEvent.silent`). Accounts: `0: vetoProp (W)`, `1: origProp (W)`, `2: realm`, `3: mint`.
    Data: `[10]`. Marks `vetoProp.passed := 1` and `origProp.passed := 2` once `strictVetoMajority`
    holds within `slot < vetoEndSlot + period`. -/
@[inline] def vetoProposalHandler : VerifiedHandlerNEv 2 (Fin 4) 1 VetoRead (UInt64 × UInt64) where
  targets  := vec2 (0 : Fin 4) 1
  specs    := [(0, propWritableSpec), (1, propWritableSpec), (2, realmReadSpec), (3, mintMinSpec)]
  distinct := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  errAlias := GErr.aliased
  read     := do
    Query.check ((← Query.size 0) == GovProposal.size) Err.invalidAccountData
    Query.check ((← Query.size 1) == GovProposal.size) Err.invalidAccountData
    Query.check ((← Query.size 2) == GovRealm.size) Err.invalidAccountData
    Query.check (← Query.same (.field 0 GovProposal.realmOff) (.account 2)) GErr.realmMismatch
    Query.check (← Query.same (.field 1 GovProposal.realmOff) (.account 2)) GErr.realmMismatch
    Query.check (← Query.same (.field 2 GovRealm.mintOff) (.account 3)) GErr.mintMismatch
    Query.check (← Query.same (.field 0 GovProposal.targetKeyOff) (.account 1)) GErr.badParams
    let vpW0 ← Query.word 0 0
    let opW0 ← Query.word 1 0
    let vpKind ← Query.byte 0 GovProposal.actionKindOff
    let opKind ← Query.byte 1 GovProposal.actionKindOff
    let vpPassed ← Query.byte 0 GovProposal.passedOff
    let opPassed ← Query.byte 1 GovProposal.passedOff
    let vetoEndSlot ← Query.word 0 GovProposal.votingEndSlotOff
    let period ← Query.word 2 GovRealm.votingPeriodSlotsOff
    let vetoSnapshot ← Query.word 0 GovProposal.snapshotSupplyOff
    let vetoYes ← Query.word 0 GovProposal.yesVotesOff
    let origYes ← Query.word 1 GovProposal.yesVotesOff
    let liveSupply ← Query.word 3 36
    return ⟨vpW0, opW0, vpKind, opKind, vpPassed, opPassed,
            vetoEndSlot, period, vetoSnapshot, vetoYes, origYes, liveSupply⟩
  compute  := fun r slot => do
    Scalar.require (r.vpKind == 3) GErr.badParams
    Scalar.require (r.opKind != 3) GErr.badParams
    Scalar.require (r.vpPassed == 0) GErr.alreadyPassed
    Scalar.require (r.opPassed == 1) GErr.badParams
    let finalSlot ← checkedAdd r.vetoEndSlot r.period
    requireLt slot finalSlot GErr.votingClosed
    Scalar.require (strictVetoMajority r.vetoYes r.vetoSnapshot r.liveSupply r.origYes) GErr.noMajority
    return (patchPassedWord0 r.vpW0 1, patchPassedWord0 r.opW0 2)
  fields   := fun idx _ _ res =>
    match idx.val with
    | 0 => LeanSVM.Writes.nil.put 0 res.1
    | _ => LeanSVM.Writes.nil.put 0 res.2
  event    := fun _ _ _ => DeclEvent.silent

/-! ### 5. `DslLedger` Escrow Liability Model & Cross-Program Consumer Contract -/

/-- Per-account escrow liability contribution for a realm: `VoteEscrow.amount` if the account is
    a live `pid`-owned `VoteEscrow` of `realm`, else `0`. -/
def escrowContrib (pid realm : Pubkey) (_k : Pubkey) (oa : Option ChainAcct) : Nat :=
  match oa with
  | none => 0
  | some a =>
    if a.owner == pid && a.data.size == VoteEscrow.size.toNat then
      let e := VoteEscrow.readBytes a.data
      if e.magic == GOV_ESCROW_MAGIC && e.realm == realm then e.amount.toNat else 0
    else 0

/-- Footprint-framed `DslLedger.LedgerSpec` summing `VoteEscrow.amount` across a finite list
    of distinct account keys `ks` for a given `(pid, realm)`. -/
def escrowLedger (pid realm : Pubkey) (ks : List Pubkey) (hNd : ks.Nodup) : LedgerSpec where
  keys    := ks
  nodup   := hNd
  contrib := escrowContrib pid realm

/-- Clean 1-line cross-program consumer contract (e.g., for read-only `IncentivesModule` reads
    without importing `Percolator.Core` or `IncentivesModule`): a proposal is active-passed iff
    owned by `pid`, exact `GovProposal.size`, `GOV_PROP_MAGIC`, matching `realm`, and `passed = 1`. -/
def ProposalPassedContract (pid realm : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = pid ∧ a.data.size = GovProposal.size.toNat ∧
  let p := GovProposal.readBytes a.data
  p.magic = GOV_PROP_MAGIC ∧ p.realm = realm ∧ p.passed = 1

/-- Clean 1-line vetoed proposal status predicate for downstream consumers. -/
def ProposalVetoedContract (pid realm : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = pid ∧ a.data.size = GovProposal.size.toNat ∧
  let p := GovProposal.readBytes a.data
  p.magic = GOV_PROP_MAGIC ∧ p.realm = realm ∧ p.passed = 2

/-! ### 6. Canonical Account-Meta & Instruction-Data Builders -/

def initRealmMetas (realm mint vault : Pubkey) (tokProg : Pubkey := splTokenProgId) :
    List TxAccMeta :=
  [⟨realm, true⟩, ⟨mint, false⟩, ⟨vault, false⟩, ⟨tokProg, false⟩]

def initRealmIx (period : UInt64) : ByteArray :=
  ByteArray.mk (#[(0 : UInt8)] ++ LeanSVM.Svm.WitnessKit.u64ToLeBytes period)

def lockVoteMetas (realm escrow voter voterTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [⟨realm, false⟩, ⟨escrow, true⟩, ⟨voter, false⟩, ⟨voterTok, true⟩,
   ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩]

def lockVoteIx (amount : UInt64) : ByteArray :=
  ByteArray.mk (#[(1 : UInt8)] ++ LeanSVM.Svm.WitnessKit.u64ToLeBytes amount)

def unlockVoteMetas (realm escrow owner ownerTok mint vault escAuth : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [⟨realm, false⟩, ⟨escrow, true⟩, ⟨owner, false⟩, ⟨ownerTok, true⟩,
   ⟨mint, false⟩, ⟨vault, true⟩, ⟨escAuth, false⟩, ⟨tokProg, false⟩]

def unlockVoteIx (amount : UInt64) : ByteArray :=
  ByteArray.mk (#[(2 : UInt8)] ++ LeanSVM.Svm.WitnessKit.u64ToLeBytes amount)

def createProposalMetas (realm prop mint : Pubkey) : List TxAccMeta :=
  [⟨realm, true⟩, ⟨prop, true⟩, ⟨mint, false⟩]

def createProposalIx (actionKind targetKind : UInt8) (newValue : UInt64)
    (targetKey receiptProg : Pubkey) : ByteArray :=
  ByteArray.mk (#[(3 : UInt8), actionKind, targetKind] ++
    LeanSVM.Svm.WitnessKit.u64ToLeBytes newValue ++
    LeanSVM.Svm.WitnessKit.pubkeyToBytes targetKey ++
    LeanSVM.Svm.WitnessKit.pubkeyToBytes receiptProg)

def castVoteMetas (prop escrow voteRec voter : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨escrow, true⟩, ⟨voteRec, true⟩, ⟨voter, false⟩]

def castVoteIx : ByteArray := ByteArray.mk #[4]

def finalizeProposalMetas (prop realm mint : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨realm, false⟩, ⟨mint, false⟩]

def finalizeProposalIx : ByteArray := ByteArray.mk #[5]

def closeVoteEscrowMetas (escrow owner dest : Pubkey) : List TxAccMeta :=
  [⟨escrow, true⟩, ⟨owner, false⟩, ⟨dest, true⟩]

def closeVoteEscrowIx : ByteArray := ByteArray.mk #[7]

def closeProposalMetas (prop realm dest : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨realm, false⟩, ⟨dest, true⟩]

def closeProposalIx : ByteArray := ByteArray.mk #[9]

def vetoProposalMetas (vetoProp origProp realm mint : Pubkey) : List TxAccMeta :=
  [⟨vetoProp, true⟩, ⟨origProp, true⟩, ⟨realm, false⟩, ⟨mint, false⟩]

def vetoProposalIx : ByteArray := ByteArray.mk #[10]

end Percolator.Governance.Impl
