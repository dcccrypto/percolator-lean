import Percolator.IncentivesModule
import Percolator.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Incentives.Audit.Incentives

User-facing audit promises stated directly over REAL compiled `Percolator.IncentivesModule.dispatch`,
paired 1-to-1 with concrete outer-existential (`∃`) non-vacuity witnesses (`*NV`) covering EVERY live
opcode (`0..8`) and unknown opcodes (`≥ 9` / empty ix).
-/
namespace Percolator.Incentives.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule

abbrev runInc (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.IncentivesModule.dispatch ms sg ix
abbrev incOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))
abbrev incRejects (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Prop :=
  incOk c pid ms sg ix = false ∧ (runInc c pid ms sg ix).accts = c.accts
abbrev incDispatchWith (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (cpiH : VerifyCpiHandler) : SvmStep Unit :=
  Percolator.IncentivesModule.dispatch ACC_MEM_LO { serializeTx c ms sg ix pid with cpiHandler := cpiH }
abbrev IncLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0
abbrev cfgOf (c : Chain) (k : Pubkey) : IncentiveConfig := IncentiveConfig.readBytes (c.acctOrEmpty k).data
abbrev tgtOf (c : Chain) (k : Pubkey) : IncentiveTarget := IncentiveTarget.readBytes (c.acctOrEmpty k).data
abbrev poolOf (c : Chain) (k : Pubkey) : EpochPool := EpochPool.readBytes (c.acctOrEmpty k).data
abbrev chkOf (c : Chain) (k : Pubkey) : ReceiptCheckpoint := ReceiptCheckpoint.readBytes (c.acctOrEmpty k).data
abbrev appOf (c : Chain) (k : Pubkey) : AppliedProposal := AppliedProposal.readBytes (c.acctOrEmpty k).data
abbrev propOf (c : Chain) (k : Pubkey) : GovProposal := GovProposal.readBytes (c.acctOrEmpty k).data
def incBaseMint (init ramp terminal e : Nat) : Nat := min terminal (init + e * ramp)
def incClaimOpenSlot (genesis epochLen epoch : Nat) : Nat := genesis + epoch * epochLen + epochLen + epochLen / 2
def incApplyDeadline (votingEnd delay epochLen : Nat) : Nat := votingEnd + (delay + 2) * epochLen
def tgtBound (t : IncentiveTarget) : Nat :=
  (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat
def incFrozenEq (c c' : IncentiveConfig) : Prop :=
  c'.magic = c.magic ∧ c'.version = c.version ∧ c'.pdaBump = c.pdaBump ∧ c'.mint = c.mint ∧
  c'.govProgram = c.govProgram ∧ c'.govRealm = c.govRealm ∧ c'.initEpochMint = c.initEpochMint ∧
  c'.rampStep = c.rampStep ∧ c'.terminalEpochMint = c.terminalEpochMint ∧
  c'.epochLenSlots = c.epochLenSlots ∧ c'.genesisSlot = c.genesisSlot ∧
  c'.activationDelayEpochs = c.activationDelayEpochs ∧ c'.maxTargets = c.maxTargets
def splMintSupply (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data 36
def splMintAuthOpt (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0
def splMintAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data 4
def splMintInit (a : ChainAcct) : UInt8 := byteArrayRead a.data 45
def splMintFreezeOpt (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 46
def isCanonicalIncPda (tag : UInt32) (k1 : Pubkey) (k2 : List UInt8) (pid addr : Pubkey) : Prop :=
  ∃ bump, tryFindPda (u32ToLeBytes tag ++ pubkeyToBytes k1 ++ k2) (pubkeyToBytes pid) =
    some (pubkeyToBytes addr, bump)

/-! ### Half 1 Universal Promises (Ops 0, 1, 4, 6, 7, 8 & Unknown) -/

/-- Op 0 (`InitIncentives`): birth bounds, classic SPL mint/freeze checks, non-target frame, and reject. -/
def Op0InitIncentives : Prop :=
  (∀ c pid cfg mint tokProg rest sg ix,
    let ms := cfg :: mint :: tokProg :: rest
    LocalTxSetup c ms sg ix pid → IncLive c ms → ix.size = 113 → byteArrayRead ix 0 = 0 →
    incOk c pid ms sg ix = true →
    let m0 := c.acctOrEmpty mint.key
    let cfg' := cfgOf (runInc c pid ms sg ix) cfg.key
    cfg.key ∈ sg ∧ tokProg.key = splTokenProgId ∧ m0.owner = splTokenProgId ∧ m0.data.size = 82 ∧
    splMintInit m0 = 1 ∧ splMintAuthOpt m0 = 1 ∧
    isCanonicalIncPda TAG_INC_MINT cfg.key [] pid (splMintAuth m0) ∧ splMintFreezeOpt m0 = 0 ∧
    cfg'.magic = INC_CFG_MAGIC ∧ cfg'.mint = mint.key ∧ cfg'.targetCount = 0 ∧
    1 ≤ cfg'.maxTargets.toNat ∧ cfg'.maxTargets.toNat ≤ MAX_TARGETS.toNat ∧
    1 ≤ cfg'.activationDelayEpochs.toNat ∧ 2 ≤ cfg'.epochLenSlots.toNat ∧
    cfg'.activeMintBps = BPS_DEN ∧ cfg'.pendingMintBps = 0 ∧ cfg'.pendingMintActivateEpoch = 0 ∧
    cfg'.weightReserve = 0 ∧ (∀ k, k ≠ cfg.key → (runInc c pid ms sg ix).accts k = c.accts k)) ∧
  (∀ c pid cfg mint tokProg rest sg ix,
    let ms := cfg :: mint :: tokProg :: rest
    LocalTxSetup c ms sg ix pid → 113 ≤ ix.size → byteArrayRead ix 0 = 0 →
    (cfg.key ∉ sg ∨ byteArrayReadU32 (c.acctOrEmpty cfg.key).data 0 ≠ 0 ∨
      byteArrayReadU64 ix 1 = 0 ∨ byteArrayReadU64 ix 1 > byteArrayReadU64 ix 17 ∨
      byteArrayReadU64 ix 25 < 2 ∨ byteArrayReadU64 ix 33 = 0 ∨
      byteArrayReadU64 ix 41 = 0 ∨ byteArrayReadU64 ix 41 > MAX_TARGETS) → incRejects c pid ms sg ix)

/-- Op 1 (`InitEpochPool`): current-epoch cap bounded by birth schedule, zero minted, frame, and reject. -/
def Op1InitEpochPool : Prop :=
  (∀ c pid cfg target pool rest sg ix,
    let ms := cfg :: target :: pool :: rest
    LocalTxSetup c ms sg ix pid → IncLive c ms → 9 ≤ ix.size → byteArrayRead ix 0 = 1 →
    incOk c pid ms sg ix = true →
    let epoch := byteArrayReadU64 ix 1
    let c0 := cfgOf c cfg.key
    let t0 := tgtOf c target.key
    let bps := effValue c0.activeMintBps c0.pendingMintBps c0.pendingMintActivateEpoch epoch
    let w := effValue t0.activeWeight t0.pendingWeight t0.pendingActivateEpoch epoch
    let base := incBaseMint c0.initEpochMint.toNat c0.rampStep.toNat c0.terminalEpochMint.toNat epoch.toNat
    let p' := poolOf (runInc c pid ms sg ix) pool.key
    bps.toNat ≤ BPS_DEN.toNat ∧ base ≤ c0.terminalEpochMint.toNat ∧ 0 < c0.epochLenSlots.toNat ∧
    c0.genesisSlot.toNat ≤ c.slot.toNat ∧ w.toNat ≤ tgtBound t0 ∧ t0.cfg = cfg.key ∧
    isCanonicalIncPda TAG_INC_POOL target.key (u64ToLeBytes epoch) pid pool.key ∧
    epoch.toNat = (c.slot.toNat - c0.genesisSlot.toNat) / c0.epochLenSlots.toNat ∧
    p'.magic = INC_POOL_MAGIC ∧ p'.cfg = cfg.key ∧ p'.epoch = epoch ∧
    p'.totalMinted = 0 ∧ p'.target = target.key ∧
    p'.epochMintCap.toNat = base * bps.toNat / 10_000 * w.toNat / 10_000 ∧
    p'.epochMintCap.toNat ≤ base * tgtBound t0 / 10_000 ∧ p'.epochMintCap.toNat ≤ base ∧
    (∀ k, k ≠ pool.key → (runInc c pid ms sg ix).accts k = c.accts k)) ∧
  (∀ c pid cfg target pool rest sg ix,
    let ms := cfg :: target :: pool :: rest
    LocalTxSetup c ms sg ix pid → 9 ≤ ix.size → byteArrayRead ix 0 = 1 →
    let c0 := cfgOf c cfg.key
    (byteArrayReadU32 (c.acctOrEmpty pool.key).data 0 ≠ 0 ∨ (0 < c0.epochLenSlots.toNat ∧
      c0.genesisSlot.toNat ≤ c.slot.toNat ∧
      (byteArrayReadU64 ix 1).toNat ≠ (c.slot.toNat - c0.genesisSlot.toNat) / c0.epochLenSlots.toNat)) →
    incRejects c pid ms sg ix)

/-- Op 4 (`ApplyGovProposal`): CPI-free timelocked update (exact activation epoch, pending value, and
    `weightReserve` conservation), frozen birth schedule, replay marker, frame, and reject. -/
def Op4ApplyGovProposal : Prop :=
  (∀ c pid cfg prop applied target rest sg ix,
    let ms := cfg :: prop :: applied :: target :: rest
    LocalTxSetup c ms sg ix pid → IncLive c ms → 1 ≤ ix.size → byteArrayRead ix 0 = 4 →
    incOk c pid ms sg ix = true →
    let c0 := cfgOf c cfg.key
    let p0 := propOf c prop.key
    let t0 := tgtOf c target.key
    let c' := cfgOf (runInc c pid ms sg ix) cfg.key
    let t' := tgtOf (runInc c pid ms sg ix) target.key
    let a' := appOf (runInc c pid ms sg ix) applied.key
    let cur := (c.slot.toNat - c0.genesisSlot.toNat) / c0.epochLenSlots.toNat
    let act := cur + c0.activationDelayEpochs.toNat
    (c.acctOrEmpty cfg.key).owner = pid ∧ (c.acctOrEmpty prop.key).owner = c0.govProgram ∧
    p0.magic = GOV_PROP_MAGIC ∧ p0.realm = c0.govRealm ∧
    p0.passed = 1 ∧ (appOf c applied.key).applied = 0 ∧ 1 ≤ c0.activationDelayEpochs.toNat ∧
    0 < c0.epochLenSlots.toNat ∧ c0.genesisSlot.toNat ≤ c.slot.toNat ∧ p0.newValue.toNat ≤ BPS_DEN.toNat ∧
    c.slot.toNat < incApplyDeadline p0.votingEndSlot.toNat c0.activationDelayEpochs.toNat c0.epochLenSlots.toNat ∧
    isCanonicalIncPda TAG_INC_APPLIED cfg.key (pubkeyToBytes prop.key) pid applied.key ∧
    a'.applied = 1 ∧ a'.proposalId = p0.proposalId ∧ incFrozenEq c0 c' ∧
    (c0.targetCount.toNat ≤ c0.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
    (p0.actionKind = 0 ∨ p0.actionKind = 1 ∨ p0.actionKind = 2) ∧
    (p0.actionKind = 0 →
      (c.acctOrEmpty target.key).owner = pid ∧
      isCanonicalIncPda TAG_INC_TARGET cfg.key (pubkeyToBytes p0.targetKey) pid target.key ∧
      t'.cfg = cfg.key ∧ t'.targetKey = p0.targetKey ∧ t'.receiptProgram = p0.receiptProgram ∧
      t'.activeWeight = 0 ∧ t'.pendingWeight = p0.newValue ∧ t'.pendingActivateEpoch.toNat = act ∧
      t'.pendingPropId = p0.proposalId ∧ c'.targetCount = c0.targetCount + 1 ∧
      tgtBound t' = p0.newValue.toNat ∧ c'.weightReserve.toNat = c0.weightReserve.toNat + tgtBound t' ∧
      c'.weightReserve.toNat ≤ BPS_DEN.toNat) ∧
    (p0.actionKind = 1 →
      (c.acctOrEmpty target.key).owner = pid ∧ t0.cfg = cfg.key ∧ target.key = p0.targetKey ∧
      t'.activeWeight = effValue t0.activeWeight t0.pendingWeight t0.pendingActivateEpoch (UInt64.ofNat cur) ∧
      t'.pendingWeight = p0.newValue ∧ t'.pendingActivateEpoch.toNat = act ∧
      t'.pendingPropId = p0.proposalId ∧ tgtBound t0 ≤ c0.weightReserve.toNat ∧
      c'.weightReserve.toNat + tgtBound t0 = c0.weightReserve.toNat + tgtBound t' ∧
      c'.weightReserve.toNat ≤ BPS_DEN.toNat) ∧
    (p0.actionKind = 2 →
      c'.activeMintBps = effValue c0.activeMintBps c0.pendingMintBps c0.pendingMintActivateEpoch (UInt64.ofNat cur) ∧
      c'.pendingMintBps = p0.newValue ∧ c'.pendingMintActivateEpoch.toNat = act ∧
      c'.pendingMintPropId = p0.proposalId ∧ c'.weightReserve = c0.weightReserve ∧
      (runInc c pid ms sg ix).accts target.key = c.accts target.key ∧ tgtBound t' = tgtBound t0) ∧
    (∀ k, k ≠ cfg.key → k ≠ applied.key → k ≠ target.key → (runInc c pid ms sg ix).accts k = c.accts k)) ∧
  (∀ c pid cfg prop applied target rest sg ix,
    let ms := cfg :: prop :: applied :: target :: rest
    LocalTxSetup c ms sg ix pid → 1 ≤ ix.size → byteArrayRead ix 0 = 4 →
    let c0 := cfgOf c cfg.key
    let p0 := propOf c prop.key
    (p0.passed ≠ 1 ∨ (appOf c applied.key).applied ≠ 0 ∨
      incApplyDeadline p0.votingEndSlot.toNat c0.activationDelayEpochs.toNat c0.epochLenSlots.toNat ≤ c.slot.toNat) →
    incRejects c pid ms sg ix)

/-- Op 6 (`CloseReceiptCheckpoint`): owner-signed rent drain + frame + reject + `AgaveTxBounds` alias reject. -/
def Op6CloseReceiptCheckpoint : Prop :=
  (∀ c pid cfg chk owner dest rest sg ix,
    let ms := cfg :: chk :: owner :: dest :: rest
    LocalTxSetup c ms sg ix pid → IncLive c ms → 1 ≤ ix.size → byteArrayRead ix 0 = 6 →
    incOk c pid ms sg ix = true →
    let c0 := cfgOf c cfg.key
    let k0 := chkOf c chk.key
    let c' := runInc c pid ms sg ix
    owner.key ∈ sg ∧ k0.cfg = cfg.key ∧ k0.owner = owner.key ∧
    incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat k0.lastEpoch.toNat ≤ c.slot.toNat ∧
    (k0.hasClaimed = 1 ∨ k0.epochScore = 0 ∨ (if 2 ≤ ix.size then byteArrayRead ix 1 else 0) = 1) ∧
    c'.accts chk.key = none ∧
    (c'.acctOrEmpty dest.key).lamports.toNat =
      (c.acctOrEmpty dest.key).lamports.toNat + (c.acctOrEmpty chk.key).lamports.toNat ∧
    (∀ k, k ≠ chk.key → k ≠ dest.key → c'.accts k = c.accts k)) ∧
  (∀ c pid cfg chk owner dest rest sg ix,
    let ms := cfg :: chk :: owner :: dest :: rest
    LocalTxSetup c ms sg ix pid → 1 ≤ ix.size → byteArrayRead ix 0 = 6 →
    let c0 := cfgOf c cfg.key
    let k0 := chkOf c chk.key
    (owner.key ∉ sg ∨ k0.owner ≠ owner.key ∨
      c.slot.toNat < incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat k0.lastEpoch.toNat) →
    incRejects c pid ms sg ix) ∧
  (∀ c pid cfg chk owner dest rest sg ix,
    let ms := cfg :: chk :: owner :: dest :: rest
    AgaveTxBounds c ms sg ix → 1 ≤ ix.size → byteArrayRead ix 0 = 6 → chk.key = dest.key →
    incRejects c pid ms sg ix)

/-- Op 7 (`CloseAppliedProposal`): post-deadline rent drain + frame + reject + `AgaveTxBounds` alias reject. -/
def Op7CloseAppliedProposal : Prop :=
  (∀ c pid cfg prop applied dest rest sg ix,
    let ms := cfg :: prop :: applied :: dest :: rest
    LocalTxSetup c ms sg ix pid → IncLive c ms → 1 ≤ ix.size → byteArrayRead ix 0 = 7 →
    incOk c pid ms sg ix = true →
    let c0 := cfgOf c cfg.key
    let p0 := propOf c prop.key
    let a0 := appOf c applied.key
    let c' := runInc c pid ms sg ix
    (c.acctOrEmpty prop.key).owner = c0.govProgram ∧ p0.magic = GOV_PROP_MAGIC ∧ p0.realm = c0.govRealm ∧
    a0.cfg = cfg.key ∧ a0.proposalId = p0.proposalId ∧
    incApplyDeadline p0.votingEndSlot.toNat c0.activationDelayEpochs.toNat c0.epochLenSlots.toNat ≤ c.slot.toNat ∧
    c'.accts applied.key = none ∧
    (c'.acctOrEmpty dest.key).lamports.toNat =
      (c.acctOrEmpty dest.key).lamports.toNat + (c.acctOrEmpty applied.key).lamports.toNat ∧
    (∀ k, k ≠ applied.key → k ≠ dest.key → c'.accts k = c.accts k)) ∧
  (∀ c pid cfg prop applied dest rest sg ix,
    let ms := cfg :: prop :: applied :: dest :: rest
    LocalTxSetup c ms sg ix pid → 1 ≤ ix.size → byteArrayRead ix 0 = 7 →
    let c0 := cfgOf c cfg.key
    let p0 := propOf c prop.key
    ((appOf c applied.key).proposalId ≠ p0.proposalId ∨
      c.slot.toNat < incApplyDeadline p0.votingEndSlot.toNat c0.activationDelayEpochs.toNat c0.epochLenSlots.toNat) →
    incRejects c pid ms sg ix) ∧
  (∀ c pid cfg prop applied dest rest sg ix,
    let ms := cfg :: prop :: applied :: dest :: rest
    AgaveTxBounds c ms sg ix → 1 ≤ ix.size → byteArrayRead ix 0 = 7 → applied.key = dest.key →
    incRejects c pid ms sg ix)

/-- Op 8 (`VetoPendingActivation`): instant cancellation of strictly-pending vetoed proposal, frame, reject. -/
def Op8VetoPendingActivation : Prop :=
  (∀ c pid cfg origProp target rest sg ix,
    let ms := cfg :: origProp :: target :: rest
    LocalTxSetup c ms sg ix pid → IncLive c ms → 1 ≤ ix.size → byteArrayRead ix 0 = 8 →
    incOk c pid ms sg ix = true →
    let c0 := cfgOf c cfg.key
    let p0 := propOf c origProp.key
    let t0 := tgtOf c target.key
    let c' := cfgOf (runInc c pid ms sg ix) cfg.key
    let t' := tgtOf (runInc c pid ms sg ix) target.key
    let cur := (c.slot.toNat - c0.genesisSlot.toNat) / c0.epochLenSlots.toNat
    (c.acctOrEmpty cfg.key).owner = pid ∧ (c.acctOrEmpty origProp.key).owner = c0.govProgram ∧
    p0.magic = GOV_PROP_MAGIC ∧ p0.realm = c0.govRealm ∧
    p0.passed = 2 ∧ 0 < c0.epochLenSlots.toNat ∧ c0.genesisSlot.toNat ≤ c.slot.toNat ∧ incFrozenEq c0 c' ∧
    (p0.actionKind = 2 ∨ p0.actionKind = 0 ∨ p0.actionKind = 1) ∧
    (p0.actionKind = 2 → cur < c0.pendingMintActivateEpoch.toNat ∧ c0.pendingMintPropId = p0.proposalId ∧
      c'.pendingMintBps = 0 ∧ c'.pendingMintActivateEpoch = 0 ∧ c'.pendingMintPropId = 0 ∧
      c'.weightReserve = c0.weightReserve ∧
      (runInc c pid ms sg ix).accts target.key = c.accts target.key ∧ tgtBound t' = tgtBound t0) ∧
    (p0.actionKind = 0 →
      (c.acctOrEmpty target.key).owner = pid ∧ t0.cfg = cfg.key ∧
      isCanonicalIncPda TAG_INC_TARGET cfg.key (pubkeyToBytes p0.targetKey) pid target.key ∧
      cur < t0.pendingActivateEpoch.toNat ∧ t0.pendingPropId = p0.proposalId ∧
      t0.activeWeight = 0 ∧ 0 < c0.targetCount.toNat ∧ c'.targetCount = c0.targetCount - 1 ∧
      t'.magic = 0 ∧ t'.pendingWeight = 0 ∧ t'.pendingActivateEpoch = 0 ∧ t'.pendingPropId = 0 ∧
      tgtBound t0 ≤ c0.weightReserve.toNat ∧ tgtBound t' = 0 ∧
      c'.weightReserve.toNat + tgtBound t0 = c0.weightReserve.toNat + tgtBound t') ∧
    (p0.actionKind = 1 →
      (c.acctOrEmpty target.key).owner = pid ∧ t0.cfg = cfg.key ∧ target.key = p0.targetKey ∧
      cur < t0.pendingActivateEpoch.toNat ∧ t0.pendingPropId = p0.proposalId ∧
      t'.pendingWeight = 0 ∧ t'.pendingActivateEpoch = 0 ∧ t'.pendingPropId = 0 ∧
      tgtBound t0 ≤ c0.weightReserve.toNat ∧ tgtBound t' = t0.activeWeight.toNat ∧
      c'.weightReserve.toNat + tgtBound t0 = c0.weightReserve.toNat + tgtBound t') ∧
    (∀ k, k ≠ cfg.key → k ≠ target.key → (runInc c pid ms sg ix).accts k = c.accts k)) ∧
  (∀ c pid cfg origProp target rest sg ix,
    let ms := cfg :: origProp :: target :: rest
    LocalTxSetup c ms sg ix pid → 1 ≤ ix.size → byteArrayRead ix 0 = 8 →
    let c0 := cfgOf c cfg.key
    let p0 := propOf c origProp.key
    (p0.passed ≠ 2 ∨ (p0.actionKind = 2 ∧ 0 < c0.epochLenSlots.toNat ∧ c0.genesisSlot.toNat ≤ c.slot.toNat ∧
      c0.pendingMintActivateEpoch.toNat ≤ (c.slot.toNat - c0.genesisSlot.toNat) / c0.epochLenSlots.toNat)) →
    incRejects c pid ms sg ix)

/-- Global epoch issuance cap over live chain accounts of one `(cfgKey, epoch)`:
    whenever `cfg` and distinct target/pool pairs `pools` live on `c` owned by `pid` at their
    canonical `["inct"]`/`["incp"]` PDAs with `t.cfg = cfgKey`, `p.cfg = cfgKey`, `p.epoch = epoch`,
    `p.target = tp.1`, lifecycle cap bound `p.epochMintCap ≤ base * tgtBound t / 10_000` (established
    by Op 1 and preserved across subsequent Op 4 `bps` governance changes), `p.totalMinted ≤ p.epochMintCap`
    (maintained by Op 3), and `Σ tgtBound ≤ cfg.weightReserve ≤ BPS_DEN` (established by Op 0 and
    conserved by Ops 4 & 8), then unconditionally `Σ p.epochMintCap ≤ base ≤ cfg.terminalEpochMint`
    and `Σ p.totalMinted ≤ base ≤ cfg.terminalEpochMint`. Moreover, whenever `bps ≤ BPS_DEN` and every
    pool's stored cap satisfies the current-schedule opening snapshot `p.epochMintCap ≤ budget * effW / 10_000`,
    both sums are tightly bounded by `budget := base * bps / 10_000 ≤ base`. -/
def GlobalIssuanceCap : Prop :=
  ∀ (c : Chain) (pid cfgKey : Pubkey) (epoch : UInt64) (pools : List (Pubkey × Pubkey)),
    let cfg := cfgOf c cfgKey
    let base := incBaseMint cfg.initEpochMint.toNat cfg.rampStep.toNat
      cfg.terminalEpochMint.toNat epoch.toNat
    let bps := effValue cfg.activeMintBps cfg.pendingMintBps cfg.pendingMintActivateEpoch epoch
    let budget := base * bps.toNat / 10_000
    (c.accts cfgKey).isSome → (c.acctOrEmpty cfgKey).owner = pid →
    (pools.map Prod.fst).Nodup →
    (pools.map fun tp => tgtBound (tgtOf c tp.1)).sum ≤ cfg.weightReserve.toNat →
    cfg.weightReserve.toNat ≤ BPS_DEN.toNat →
    (∀ tp ∈ pools,
      let t := tgtOf c tp.1
      let p := poolOf c tp.2
      (c.accts tp.1).isSome ∧ (c.acctOrEmpty tp.1).owner = pid ∧
      (c.accts tp.2).isSome ∧ (c.acctOrEmpty tp.2).owner = pid ∧
      t.cfg = cfgKey ∧ p.cfg = cfgKey ∧ p.epoch = epoch ∧ p.target = tp.1 ∧
      isCanonicalIncPda TAG_INC_TARGET cfgKey (pubkeyToBytes t.targetKey) pid tp.1 ∧
      isCanonicalIncPda TAG_INC_POOL tp.1 (u64ToLeBytes epoch) pid tp.2 ∧
      p.epochMintCap.toNat ≤ base * tgtBound t / 10_000 ∧
      p.totalMinted.toNat ≤ p.epochMintCap.toNat) →
    (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum ≤ base ∧
    base ≤ cfg.terminalEpochMint.toNat ∧
    (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤ base ∧
    (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤ cfg.terminalEpochMint.toNat ∧
    (bps.toNat ≤ BPS_DEN.toNat →
      (∀ tp ∈ pools,
        let t := tgtOf c tp.1
        (poolOf c tp.2).epochMintCap.toNat ≤
          budget * (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat / 10_000) →
      (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum ≤ budget ∧
      budget ≤ base ∧
      (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤ budget)

/-- Dispatch-invariant live-chain state for one `(pid, cfgKey, epoch)`:
    tracks every live `IncentiveTarget` (`targets`) and every live `EpochPool` of `(cfgKey, epoch)`
    (`pools`) owned by `pid ≠ systemProgId`, proving `Σ_{tp ∈ pools} p.epochMintCap ≤ base` (and
    `Σ_{tp ∈ pools} p.totalMinted ≤ base ≤ cfg.terminalEpochMint`) across ALL opcodes `0..8`, even
    after folded weight cuts in subsequent epochs (`cur > epoch`). -/
def EpochCapState (c : Chain) (pid cfgKey : Pubkey) (epoch : UInt64)
    (targets : List Pubkey) (pools : List (Pubkey × Pubkey)) : Prop :=
  let cfg := cfgOf c cfgKey
  let base := incBaseMint cfg.initEpochMint.toNat cfg.rampStep.toNat
    cfg.terminalEpochMint.toNat epoch.toNat
  pid ≠ systemProgId ∧
  (c.accts cfgKey).isSome ∧ (c.acctOrEmpty cfgKey).owner = pid ∧
  (c.acctOrEmpty cfgKey).data.size = IncentiveConfig.size.toNat ∧
  cfg.magic = INC_CFG_MAGIC ∧ 0 < cfg.epochLenSlots.toNat ∧
  cfg.initEpochMint.toNat ≤ cfg.terminalEpochMint.toNat ∧
  cfg.weightReserve.toNat ≤ BPS_DEN.toNat ∧
  targets.Nodup ∧
  (∀ tk ∈ targets,
    (c.accts tk).isSome ∧ (c.acctOrEmpty tk).owner = pid ∧
    (c.acctOrEmpty tk).data.size = IncentiveTarget.size.toNat ∧
    (tgtOf c tk).magic = INC_TARGET_MAGIC ∧ (tgtOf c tk).cfg = cfgKey) ∧
  (∀ tk, (c.acctOrEmpty tk).owner = pid → (c.acctOrEmpty tk).data.size = IncentiveTarget.size.toNat →
    (tgtOf c tk).magic = INC_TARGET_MAGIC → (tgtOf c tk).cfg = cfgKey → tk ∈ targets) ∧
  (targets.map fun tk => tgtBound (tgtOf c tk)).sum ≤ cfg.weightReserve.toNat ∧
  (pools.map Prod.fst).Nodup ∧ (pools.map Prod.snd).Nodup ∧
  (∀ tp ∈ pools,
    (c.accts tp.2).isSome ∧ (c.acctOrEmpty tp.2).owner = pid ∧
    (c.acctOrEmpty tp.2).data.size = EpochPool.size.toNat ∧
    (poolOf c tp.2).magic = INC_POOL_MAGIC ∧
    (poolOf c tp.2).cfg = cfgKey ∧ (poolOf c tp.2).epoch = epoch ∧
    (poolOf c tp.2).target = tp.1 ∧
    isCanonicalIncPda TAG_INC_POOL tp.1 (u64ToLeBytes epoch) pid tp.2 ∧
    (poolOf c tp.2).totalMinted.toNat ≤ (poolOf c tp.2).epochMintCap.toNat) ∧
  (∀ pk, (c.acctOrEmpty pk).owner = pid → (c.acctOrEmpty pk).data.size = EpochPool.size.toNat →
    (poolOf c pk).magic = INC_POOL_MAGIC → (poolOf c pk).cfg = cfgKey →
    (poolOf c pk).epoch = epoch → ((poolOf c pk).target, pk) ∈ pools) ∧
  (c.slot.toNat < cfg.genesisSlot.toNat ∨
    (c.slot.toNat - cfg.genesisSlot.toNat) / cfg.epochLenSlots.toNat < epoch.toNat →
    pools = []) ∧
  (cfg.genesisSlot.toNat ≤ c.slot.toNat →
    (c.slot.toNat - cfg.genesisSlot.toNat) / cfg.epochLenSlots.toNat = epoch.toNat →
    ∀ tp ∈ pools,
      let t := tgtOf c tp.1
      (0 < (poolOf c tp.2).epochMintCap.toNat → tp.1 ∈ targets) ∧
      (poolOf c tp.2).epochMintCap.toNat ≤
        base * (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat / 10_000) ∧
  (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum ≤ base

/-- Dispatch-invariant global epoch issuance cap (`EpochCapSumInv`):
    1. Genesis (`Op 0`, both `ix.size = 113` and multi-target `ix.size > 113`) establishes `EpochCapState`
       with `pools = []` for every `epoch` whenever `pid ≠ systemProgId` and `cfg` has no pre-existing
       targets or pools.
    2. Monotonic slot advance preserves `EpochCapState`.
    3. Every `Percolator.IncentivesModule.dispatch` transaction (ALL opcodes `0..8` and unknown/empty)
       preserves `EpochCapState` (monotonically extending `pools`).
    4. Soundness: every `EpochCapState` implies `Σ p.epochMintCap ≤ base ≤ cfg.terminalEpochMint`
       and `Σ p.totalMinted ≤ base ≤ cfg.terminalEpochMint`. -/
def EpochCapSumInv : Prop :=
  (∀ c pid cfg mint tokProg rest sg ix epoch,
    let ms := cfg :: mint :: tokProg :: rest
    pid ≠ systemProgId → LocalTxSetup c ms sg ix pid → IncLive c ms →
    113 ≤ ix.size → byteArrayRead ix 0 = 0 → incOk c pid ms sg ix = true →
    (∀ tk, (c.acctOrEmpty tk).owner = pid → (c.acctOrEmpty tk).data.size = IncentiveTarget.size.toNat →
      (tgtOf c tk).magic = INC_TARGET_MAGIC → (tgtOf c tk).cfg ≠ cfg.key) →
    (∀ pk, (c.acctOrEmpty pk).owner = pid → (c.acctOrEmpty pk).data.size = EpochPool.size.toNat →
      (poolOf c pk).magic = INC_POOL_MAGIC → (poolOf c pk).cfg ≠ cfg.key) →
    ∃ targets, EpochCapState (runInc c pid ms sg ix) pid cfg.key epoch targets []) ∧
  (∀ c pid cfgKey epoch targets pools slot',
    EpochCapState c pid cfgKey epoch targets pools → c.slot.toNat ≤ slot'.toNat →
    EpochCapState { c with slot := slot' } pid cfgKey epoch targets pools) ∧
  (∀ c pid cfgKey epoch targets pools ms sg ix,
    EpochCapState c pid cfgKey epoch targets pools →
    LocalTxSetup c ms sg ix pid → IncLive c ms →
    ∃ targets' pools',
      EpochCapState (runInc c pid ms sg ix) pid cfgKey epoch targets' pools' ∧
      (∀ tp ∈ pools, tp ∈ pools')) ∧
  (∀ c pid cfgKey epoch targets pools,
    EpochCapState c pid cfgKey epoch targets pools →
    let cfg := cfgOf c cfgKey
    let base := incBaseMint cfg.initEpochMint.toNat cfg.rampStep.toNat
      cfg.terminalEpochMint.toNat epoch.toNat
    (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum ≤ base ∧
    base ≤ cfg.terminalEpochMint.toNat ∧
    (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤ base ∧
    (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤ cfg.terminalEpochMint.toNat)

/-- Per-pool score/mint ledger for `(pid, cfgKey, targetKey, epoch, poolKey)`: tracks all live unclaimed
    checkpoints `chks`, preserving `totalMinted * totalScore + (∑ score) * cap ≤ totalScore * cap`. -/
def PoolScoreState (c : Chain) (pid cfgKey targetKey : Pubkey) (epoch : UInt64)
    (poolKey : Pubkey) (chks : List Pubkey) : Prop :=
  let c0 := cfgOf c cfgKey
  let p0 := poolOf c poolKey
  pid ≠ systemProgId ∧ (c.accts cfgKey).isSome ∧ (c.acctOrEmpty cfgKey).owner = pid ∧
  (c.acctOrEmpty cfgKey).data.size = IncentiveConfig.size.toNat ∧ c0.magic = INC_CFG_MAGIC ∧
  (c.accts poolKey).isSome ∧ (c.acctOrEmpty poolKey).owner = pid ∧
  (c.acctOrEmpty poolKey).data.size = EpochPool.size.toNat ∧ p0.magic = INC_POOL_MAGIC ∧
  p0.cfg = cfgKey ∧ p0.target = targetKey ∧ p0.epoch = epoch ∧
  isCanonicalIncPda TAG_INC_POOL targetKey (u64ToLeBytes epoch) pid poolKey ∧
  (∀ pk, (c.acctOrEmpty pk).owner = pid → (c.acctOrEmpty pk).data.size = EpochPool.size.toNat →
    (poolOf c pk).magic = INC_POOL_MAGIC → (poolOf c pk).cfg = cfgKey →
    (poolOf c pk).target = targetKey → (poolOf c pk).epoch = epoch → pk = poolKey) ∧
  chks.Nodup ∧
  (∀ k ∈ chks, (c.accts k).isSome ∧ (c.acctOrEmpty k).owner = pid ∧
    (c.acctOrEmpty k).data.size = ReceiptCheckpoint.size.toNat ∧ (chkOf c k).magic = INC_CHK_MAGIC ∧
    (chkOf c k).cfg = cfgKey ∧ (chkOf c k).target = targetKey ∧
    (chkOf c k).lastEpoch = epoch ∧ (chkOf c k).hasClaimed = 0) ∧
  (∀ k, (c.acctOrEmpty k).owner = pid → (c.acctOrEmpty k).data.size = ReceiptCheckpoint.size.toNat →
    (chkOf c k).magic = INC_CHK_MAGIC → (chkOf c k).cfg = cfgKey → (chkOf c k).target = targetKey →
    (chkOf c k).lastEpoch = epoch → (chkOf c k).hasClaimed = 0 → k ∈ chks) ∧
  (c.slot.toNat < incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat epoch.toNat →
    p0.totalMinted = 0) ∧
  (chks.map fun k => (chkOf c k).epochScore.toNat).sum ≤ p0.totalScore.toNat ∧
  p0.totalMinted.toNat * p0.totalScore.toNat +
    (chks.map fun k => (chkOf c k).epochScore.toNat).sum * p0.epochMintCap.toNat ≤
    p0.totalScore.toNat * p0.epochMintCap.toNat

/-- Inductive `PoolScoreLedger`: Op 1 init (`chks = []`), monotonic slot, ALL dispatch ops `0..8` +
    unknown/empty, and soundness discharging `totalMinted + payout ≤ epochMintCap` for any unclaimed chk. -/
def PoolScoreLedger : Prop :=
  (∀ c pid cfg target pool rest sg ix,
    let ms := cfg :: target :: pool :: rest
    pid ≠ systemProgId → LocalTxSetup c ms sg ix pid → IncLive c ms →
    9 ≤ ix.size → byteArrayRead ix 0 = 1 → incOk c pid ms sg ix = true →
    let ep := byteArrayReadU64 ix 1
    (∀ pk, (c.acctOrEmpty pk).owner = pid → (c.acctOrEmpty pk).data.size = EpochPool.size.toNat →
      (poolOf c pk).magic = INC_POOL_MAGIC → (poolOf c pk).cfg = cfg.key →
      (poolOf c pk).target = target.key → (poolOf c pk).epoch ≠ ep) →
    (∀ k, (c.acctOrEmpty k).owner = pid → (c.acctOrEmpty k).data.size = ReceiptCheckpoint.size.toNat →
      (chkOf c k).magic = INC_CHK_MAGIC → (chkOf c k).cfg = cfg.key →
      (chkOf c k).target = target.key → (chkOf c k).lastEpoch = ep → (chkOf c k).hasClaimed ≠ 0) →
    PoolScoreState (runInc c pid ms sg ix) pid cfg.key target.key ep pool.key []) ∧
  (∀ c pid cfgKey targetKey epoch poolKey chks slot',
    PoolScoreState c pid cfgKey targetKey epoch poolKey chks → c.slot.toNat ≤ slot'.toNat →
    PoolScoreState { c with slot := slot' } pid cfgKey targetKey epoch poolKey chks) ∧
  (∀ c pid cfgKey targetKey epoch poolKey chks ms sg ix,
    PoolScoreState c pid cfgKey targetKey epoch poolKey chks → LocalTxSetup c ms sg ix pid → IncLive c ms →
    ∃ chks', PoolScoreState (runInc c pid ms sg ix) pid cfgKey targetKey epoch poolKey chks') ∧
  (∀ c pid cfgKey targetKey epoch poolKey chks chkKey,
    PoolScoreState c pid cfgKey targetKey epoch poolKey chks → (c.acctOrEmpty chkKey).owner = pid →
    (c.acctOrEmpty chkKey).data.size = ReceiptCheckpoint.size.toNat → (chkOf c chkKey).magic = INC_CHK_MAGIC →
    (chkOf c chkKey).cfg = cfgKey → (chkOf c chkKey).target = targetKey → (chkOf c chkKey).lastEpoch = epoch →
    (chkOf c chkKey).hasClaimed = 0 → 0 < (poolOf c poolKey).totalScore.toNat →
    (poolOf c poolKey).totalMinted.toNat +
      (chkOf c chkKey).epochScore.toNat * (poolOf c poolKey).epochMintCap.toNat /
        (poolOf c poolKey).totalScore.toNat ≤ (poolOf c poolKey).epochMintCap.toNat)

/-- Unknown opcodes (`ix.size = 0 ∨ 9 ≤ op`) unconditionally reject under `AgaveTxBounds`. -/
def UnknownOpcodeRejects : Prop :=
  ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → (ix.size = 0 ∨ 9 ≤ (byteArrayRead ix 0).toNat) →
    incRejects c pid ms sg ix

/-! ### Half 2a Universal Promises (Ops 2, 3, 5 — Receipt Accrual, SPL MintTo CPI, System CPI) -/

/-- Op 2 (`SubmitReceipt`): owner-signed read-only receipt accrual with exact credited delta,
    checkpoint score, strict watermark advancement (anti-double-count), frame, and reject. -/
def Op2SubmitReceipt : Prop :=
  (∀ c pid cfg target pool chk receipt owner rest sg ix,
    let ms := cfg :: target :: pool :: chk :: receipt :: owner :: rest
    LocalTxSetup c ms sg ix pid → IncLive c ms → 2 ≤ ix.size → byteArrayRead ix 0 = 2 →
    incOk c pid ms sg ix = true →
    let c0 := cfgOf c cfg.key
    let t0 := tgtOf c target.key
    let p0 := poolOf c pool.key
    let k0 := chkOf c chk.key
    let rA := c.acctOrEmpty receipt.key
    let p' := poolOf (runInc c pid ms sg ix) pool.key
    let k' := chkOf (runInc c pid ms sg ix) chk.key
    let isVault := t0.targetKind == 0
    let shares := byteArrayReadU64 rA.data (if isVault then 72 else 8)
    let pendingShares := byteArrayReadU64 rA.data 88
    let startSlot := byteArrayReadU64 rA.data 104
    let reqSlot := byteArrayReadU64 rA.data 112
    let isNew := k0.magic == 0
    let rolls := isNew || k0.lastEpoch < p0.epoch
    let prevCounted := if isNew then 0 else k0.lastCountedSlot
    let epochStart := c0.genesisSlot + p0.epoch * c0.epochLenSlots
    let epochEnd := epochStart + c0.epochLenSlots
    let dt := uncountedSlots startSlot epochStart prevCounted c.slot epochEnd reqSlot
    let delta := (activeShares shares pendingShares).toNat * dt.toNat / c0.epochLenSlots.toNat
    owner.key ∈ sg ∧ t0.cfg = cfg.key ∧ p0.cfg = cfg.key ∧ p0.target = target.key ∧
    rA.owner = t0.receiptProgram ∧ t0.targetKind ≤ 2 ∧
    rA.data.size = (if t0.targetKind = 0 then 152 else 136) ∧
    byteArrayReadPubkey rA.data (if t0.targetKind = 0 then 8 else 16) = t0.targetKey ∧
    owner.key = byteArrayReadPubkey rA.data (if t0.targetKind = 0 then 40 else 48) ∧
    isCanonicalIncPda TAG_INC_TARGET cfg.key (pubkeyToBytes t0.targetKey) pid target.key ∧
    isCanonicalIncPda TAG_INC_CHK cfg.key (pubkeyToBytes receipt.key) pid chk.key ∧
    c.slot.toNat < incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat p0.epoch.toNat ∧
    0 < p0.epochMintCap.toNat ∧ k'.magic = INC_CHK_MAGIC ∧ k'.hasClaimed = 0 ∧
    k'.cfg = cfg.key ∧ k'.receiptKey = receipt.key ∧ k'.owner = owner.key ∧
    k'.lastEpoch = p0.epoch ∧ k'.target = target.key ∧
    (k0.magic = 0 ∨ k0.lastEpoch.toNat ≤ p0.epoch.toNat) ∧
    p'.totalScore.toNat = p0.totalScore.toNat + delta ∧
    k'.epochScore.toNat = (if rolls then 0 else k0.epochScore.toNat) + delta ∧
    k'.lastCountedSlot =
      (if 0 < delta then maxU64 (minU64 c.slot epochEnd) prevCounted else prevCounted) ∧
    prevCounted.toNat ≤ k'.lastCountedSlot.toNat ∧
    (0 < delta → prevCounted.toNat < k'.lastCountedSlot.toNat ∧
      ∀ start later req, uncountedSlots start later k'.lastCountedSlot c.slot epochEnd req = 0) ∧
    (∀ k, k ≠ pool.key → k ≠ chk.key → (runInc c pid ms sg ix).accts k = c.accts k)) ∧
  (∀ c pid cfg target pool chk receipt owner rest sg ix,
    let ms := cfg :: target :: pool :: chk :: receipt :: owner :: rest
    LocalTxSetup c ms sg ix pid → 2 ≤ ix.size → byteArrayRead ix 0 = 2 →
    let c0 := cfgOf c cfg.key
    let p0 := poolOf c pool.key
    (owner.key ∉ sg ∨ incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat p0.epoch.toNat ≤ c.slot.toNat) →
    incRejects c pid ms sg ix)

/-- Op 3 (`ClaimEpoch`, SPL `MintTo` CPI): owner-signed pro-rata payout within cap, SPL mint supply
    and dest custody under `defaultCpiHandler`, unconditional non-target frame, and pre-CPI reject. -/
def Op3ClaimEpoch : Prop :=
  (∀ c pid cfg pool chk owner mint destTok incAuth tokProg rest sg ix,
    let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
    LocalTxSetup c ms sg ix pid → IncLive c ms → 1 ≤ ix.size → byteArrayRead ix 0 = 3 →
    incOk c pid ms sg ix = true →
    let c0 := cfgOf c cfg.key
    let p0 := poolOf c pool.key
    let k0 := chkOf c chk.key
    let c' := runInc c pid ms sg ix
    let payout := k0.epochScore.toNat * p0.epochMintCap.toNat / p0.totalScore.toNat
    owner.key ∈ sg ∧ (c.acctOrEmpty cfg.key).owner = pid ∧ (c.acctOrEmpty pool.key).owner = pid ∧
    (c.acctOrEmpty chk.key).owner = pid ∧
    k0.owner = owner.key ∧ k0.cfg = cfg.key ∧ p0.cfg = cfg.key ∧ p0.target = k0.target ∧
    k0.lastEpoch = p0.epoch ∧ k0.hasClaimed = 0 ∧ mint.key = c0.mint ∧ tokProg.key = splTokenProgId ∧
    splMintAuthOpt (c.acctOrEmpty mint.key) = 1 ∧ splMintAuth (c.acctOrEmpty mint.key) = incAuth.key ∧
    (incAuth.key ∉ sg →
      pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.key c0.pdaBump) (pubkeyToBytes pid) =
        pubkeyToBytes incAuth.key ∧
      Ed25519.isOffCurveBytes (pubkeyToBytes incAuth.key) = true) ∧
    incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat p0.epoch.toNat ≤ c.slot.toNat ∧
    0 < k0.epochScore.toNat ∧ 0 < p0.totalScore.toNat ∧
    p0.totalMinted.toNat + payout ≤ p0.epochMintCap.toNat ∧ p0.epochMintCap.toNat ≤ c0.terminalEpochMint.toNat ∧
    (chkOf c' chk.key).hasClaimed = 1 ∧ (poolOf c' pool.key).totalMinted.toNat = p0.totalMinted.toNat + payout ∧
    (splMintSupply (c'.acctOrEmpty mint.key)).toNat = (splMintSupply (c.acctOrEmpty mint.key)).toNat + payout ∧
    (c'.acctOrEmpty destTok.key).splAmount.toNat = (c.acctOrEmpty destTok.key).splAmount.toNat + payout ∧
    (∀ k, k ≠ pool.key → k ≠ chk.key → k ≠ mint.key → k ≠ destTok.key → c'.accts k = c.accts k)) ∧
  (∀ c pid cfg pool chk owner mint destTok incAuth tokProg rest sg ix cpiH,
    let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
    LocalTxSetup c ms sg ix pid → 1 ≤ ix.size → byteArrayRead ix 0 = 3 →
    let c0 := cfgOf c cfg.key
    let p0 := poolOf c pool.key
    let k0 := chkOf c chk.key
    (owner.key ∉ sg ∨ k0.owner ≠ owner.key ∨ k0.hasClaimed ≠ 0 ∨ k0.epochScore = 0 ∨
      c.slot.toNat < incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat p0.epoch.toNat) →
    ¬ Contract.succeeded (incDispatchWith c pid ms sg ix cpiH))

/-- Shared postcondition for forward Op 3 claim proofs (`Op3ClaimEpochForward` / `FromLedger`). -/
abbrev Op3ClaimPost (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pool chk mint destTok : Pubkey) : Prop :=
  let p0 := poolOf c pool
  let k0 := chkOf c chk
  let payout := k0.epochScore.toNat * p0.epochMintCap.toNat / p0.totalScore.toNat
  let c' := runInc c pid ms sg ix
  incOk c pid ms sg ix = true ∧ (chkOf c' chk).hasClaimed = 1 ∧
  (poolOf c' pool).totalMinted.toNat = p0.totalMinted.toNat + payout ∧
  (splMintSupply (c'.acctOrEmpty mint)).toNat = (splMintSupply (c.acctOrEmpty mint)).toNat + payout ∧
  (c'.acctOrEmpty destTok).splAmount.toNat = (c.acctOrEmpty destTok).splAmount.toNat + payout ∧
  (∀ k, k ≠ pool → k ≠ chk → k ≠ mint → k ≠ destTok → c'.accts k = c.accts k)

/-- Op 3 Forward Liveness (`Op3ClaimEpochForward`): for a settled epoch and valid unclaimed
    checkpoint + classic SPL mint/dest + PDA mint authority, `Op 3` unconditionally SUCCEEDS under
    real `Percolator.IncentivesModule.dispatch` + `defaultCpiHandler`. -/
def Op3ClaimEpochForward : Prop :=
  ∀ c pid cfg pool chk owner mint destTok incAuth tokProg rest sg ix,
    let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
    let c0 := cfgOf c cfg.key
    let p0 := poolOf c pool.key
    let k0 := chkOf c chk.key
    let m0 := c.acctOrEmpty mint.key
    let d0 := c.acctOrEmpty destTok.key
    let payout := k0.epochScore.toNat * p0.epochMintCap.toNat / p0.totalScore.toNat
    LocalTxSetup c ms sg ix pid → IncLive c ms → 1 ≤ ix.size → byteArrayRead ix 0 = 3 →
    (c.acctOrEmpty cfg.key).owner = pid → (c.acctOrEmpty cfg.key).data.size = 208 → c0.magic = INC_CFG_MAGIC →
    (c.acctOrEmpty pool.key).owner = pid → (c.acctOrEmpty pool.key).data.size = 104 →
    p0.magic = INC_POOL_MAGIC → metaIsWritable ms pool.key = true →
    (c.acctOrEmpty chk.key).owner = pid → (c.acctOrEmpty chk.key).data.size = 160 →
    k0.magic = INC_CHK_MAGIC → metaIsWritable ms chk.key = true → owner.key ∈ sg → tokProg.key = splTokenProgId →
    p0.cfg = cfg.key → p0.target = k0.target → k0.cfg = cfg.key → k0.owner = owner.key → c0.mint = mint.key →
    p0.epoch.toNat * c0.epochLenSlots.toNat < 2 ^ 64 →
    c0.genesisSlot.toNat + p0.epoch.toNat * c0.epochLenSlots.toNat +
      c0.epochLenSlots.toNat + c0.epochLenSlots.toNat / 2 < 2 ^ 64 →
    incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat p0.epoch.toNat ≤ c.slot.toNat →
    k0.lastEpoch = p0.epoch → k0.hasClaimed = 0 → 0 < k0.epochScore.toNat → 0 < p0.totalScore.toNat →
    0 < p0.epochMintCap.toNat → p0.epochMintCap.toNat ≤ c0.terminalEpochMint.toNat →
    payout < 2 ^ 64 → p0.totalMinted.toNat + payout ≤ p0.epochMintCap.toNat →
    metaIsWritable ms mint.key = true → metaIsWritable ms destTok.key = true →
    m0.owner = splTokenProgId → m0.data.size = 82 → m0.executable = false →
    d0.owner = splTokenProgId → d0.data.size = 165 → d0.executable = false →
    splMintInit m0 = 1 → splMintAuthOpt m0 = 1 → splMintAuth m0 = incAuth.key →
    byteArrayRead d0.data 108 = 1 → byteArrayReadPubkey d0.data 0 = mint.key →
    pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.key c0.pdaBump) (pubkeyToBytes pid) =
      pubkeyToBytes incAuth.key → Ed25519.isOffCurveBytes (pubkeyToBytes incAuth.key) = true →
    (splMintSupply m0).toNat + payout < 2 ^ 64 → d0.splAmount.toNat + payout < 2 ^ 64 →
    Op3ClaimPost c pid ms sg ix pool.key chk.key mint.key destTok.key

/-- Zero-capacity-premise Op 3 forward claim corollary: discharges `totalMinted + payout ≤ epochMintCap`
    (and `payout < 2^64`) directly from `PoolScoreState`. -/
def Op3ClaimEpochForwardFromLedger : Prop :=
  ∀ c pid cfg pool chk owner mint destTok incAuth tokProg rest sg ix chks,
    let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
    let c0 := cfgOf c cfg.key
    let p0 := poolOf c pool.key
    let k0 := chkOf c chk.key
    let m0 := c.acctOrEmpty mint.key
    let d0 := c.acctOrEmpty destTok.key
    let payout := k0.epochScore.toNat * p0.epochMintCap.toNat / p0.totalScore.toNat
    PoolScoreState c pid cfg.key k0.target p0.epoch pool.key chks →
    LocalTxSetup c ms sg ix pid → IncLive c ms → 1 ≤ ix.size → byteArrayRead ix 0 = 3 →
    metaIsWritable ms pool.key = true → metaIsWritable ms chk.key = true →
    (c.acctOrEmpty chk.key).owner = pid → (c.acctOrEmpty chk.key).data.size = 160 →
    k0.magic = INC_CHK_MAGIC → owner.key ∈ sg → tokProg.key = splTokenProgId →
    k0.cfg = cfg.key → k0.owner = owner.key → c0.mint = mint.key →
    p0.epoch.toNat * c0.epochLenSlots.toNat < 2 ^ 64 →
    c0.genesisSlot.toNat + p0.epoch.toNat * c0.epochLenSlots.toNat +
      c0.epochLenSlots.toNat + c0.epochLenSlots.toNat / 2 < 2 ^ 64 →
    incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat p0.epoch.toNat ≤ c.slot.toNat →
    k0.lastEpoch = p0.epoch → k0.hasClaimed = 0 → 0 < k0.epochScore.toNat →
    0 < p0.totalScore.toNat → 0 < p0.epochMintCap.toNat →
    p0.epochMintCap.toNat ≤ c0.terminalEpochMint.toNat →
    metaIsWritable ms mint.key = true → metaIsWritable ms destTok.key = true →
    m0.owner = splTokenProgId → m0.data.size = 82 → m0.executable = false →
    d0.owner = splTokenProgId → d0.data.size = 165 → d0.executable = false →
    splMintInit m0 = 1 → splMintAuthOpt m0 = 1 → splMintAuth m0 = incAuth.key →
    byteArrayRead d0.data 108 = 1 → byteArrayReadPubkey d0.data 0 = mint.key →
    pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.key c0.pdaBump) (pubkeyToBytes pid) =
      pubkeyToBytes incAuth.key → Ed25519.isOffCurveBytes (pubkeyToBytes incAuth.key) = true →
    (splMintSupply m0).toNat + payout < 2 ^ 64 → d0.splAmount.toNat + payout < 2 ^ 64 →
    Op3ClaimPost c pid ms sg ix pool.key chk.key mint.key destTok.key

/-- Op 5 (`AllocRecord`, System CPI): System-only CPI targets (`∀ cpiH`), pre-CPI reject (`∀ cpiH`),
    plus under `defaultCpiHandler`: funded-payer signer authorization, exact lamport conservation,
    record allocation & ownership assignment, non-target frame, and unsigned funded-payer reject. -/
def Op5AllocRecord : Prop :=
  (∀ c pid payer record sysProg rest sg ix cpiH post,
    let ms := payer :: record :: sysProg :: rest
    LocalTxSetup c ms sg ix pid → 74 ≤ ix.size → byteArrayRead ix 0 = 5 →
    incDispatchWith c pid ms sg ix cpiH = .ok () post →
    (byteArrayRead ix 1).toNat ≤ 3 ∧ sysProg.key = systemProgId ∧
    (∀ inv ∈ post.cpiTrace, readPubkey (serializeTx c ms sg ix pid) inv.progKeyPtr = systemProgId)) ∧
  (∀ c pid payer record sysProg rest sg ix cpiH,
    let ms := payer :: record :: sysProg :: rest
    LocalTxSetup c ms sg ix pid → 74 ≤ ix.size → byteArrayRead ix 0 = 5 →
    (3 < (byteArrayRead ix 1).toNat ∨ sysProg.key ≠ systemProgId) →
    ¬ Contract.succeeded (incDispatchWith c pid ms sg ix cpiH)) ∧
  (∀ c pid payer record sysProg rest sg ix,
    let ms := payer :: record :: sysProg :: rest
    LocalTxSetup c ms sg ix pid → IncLive c ms → 74 ≤ ix.size → byteArrayRead ix 0 = 5 →
    incOk c pid ms sg ix = true →
    let kind := byteArrayRead ix 1
    let lamports := byteArrayReadU64 ix 2
    let recSize := if kind = 0 then EpochPool.size else if kind = 1 then ReceiptCheckpoint.size
      else if kind = 2 then AppliedProposal.size else IncentiveTarget.size
    let c' := runInc c pid ms sg ix
    kind.toNat ≤ 3 ∧ sysProg.key = systemProgId ∧
    (0 < lamports.toNat → payer.key ∈ sg) ∧
    (c'.acctOrEmpty payer.key).lamports.toNat + lamports.toNat =
      (c.acctOrEmpty payer.key).lamports.toNat ∧
    (c'.acctOrEmpty record.key).lamports.toNat =
      (c.acctOrEmpty record.key).lamports.toNat + lamports.toNat ∧
    (0 < (c.acctOrEmpty record.key).lamports.toNat + lamports.toNat →
      (c'.acctOrEmpty record.key).owner = pid ∧
      (c'.acctOrEmpty record.key).data.size = recSize.toNat) ∧
    (∀ k, k ≠ payer.key → k ≠ record.key → c'.accts k = c.accts k)) ∧
  (∀ c pid payer record sysProg rest sg ix,
    let ms := payer :: record :: sysProg :: rest
    LocalTxSetup c ms sg ix pid → 74 ≤ ix.size → byteArrayRead ix 0 = 5 →
    0 < (byteArrayReadU64 ix 2).toNat → payer.key ∉ sg → incRejects c pid ms sg ix)

/-! ### 1-to-1 Paired Concrete Non-Vacuity Witnesses (`*NV`, Positive + Same-Fixture Reject) -/
def Op0InitIncentivesNV : Prop :=
  ∃ c pid cfg mint ix cfg',
    let ms := [⟨cfg, true⟩, ⟨mint, false⟩, ⟨splTokenProgId, false⟩]
    LocalTxSetup c ms [cfg] ix pid ∧ LocalTxSetup c ms [] ix pid ∧ IncLive c ms ∧
    ix.size = 113 ∧ byteArrayRead ix 0 = 0 ∧ incOk c pid ms [cfg] ix = true ∧
    (runInc c pid ms [cfg] ix).accts cfg = some cfg' ∧
    (IncentiveConfig.readBytes cfg'.data).magic = INC_CFG_MAGIC ∧
    (IncentiveConfig.readBytes cfg'.data).mint = mint ∧ incRejects c pid ms [] ix
def Op1InitEpochPoolNV : Prop :=
  ∃ cGood cBad pid cfg target pool ix p',
    let ms := [⟨cfg, false⟩, ⟨target, false⟩, ⟨pool, true⟩]
    LocalTxSetup cGood ms [] ix pid ∧ LocalTxSetup cBad ms [] ix pid ∧ IncLive cGood ms ∧
    9 ≤ ix.size ∧ byteArrayRead ix 0 = 1 ∧
    incOk cGood pid ms [] ix = true ∧ (runInc cGood pid ms [] ix).accts pool = some p' ∧
    (EpochPool.readBytes p'.data).magic = INC_POOL_MAGIC ∧
    0 < (EpochPool.readBytes p'.data).epochMintCap.toNat ∧
    0 < (cfgOf cBad cfg).epochLenSlots.toNat ∧ (cfgOf cBad cfg).genesisSlot.toNat ≤ cBad.slot.toNat ∧
    (byteArrayReadU64 ix 1).toNat ≠
      (cBad.slot.toNat - (cfgOf cBad cfg).genesisSlot.toNat) / (cfgOf cBad cfg).epochLenSlots.toNat ∧
    incRejects cBad pid ms [] ix
def Op4ApplyGovProposalNV : Prop :=
  ∃ cGood cBad pid cfg prop applied target a' c',
    let ms := [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩]
    let ix : ByteArray := ⟨#[4]⟩
    LocalTxSetup cGood ms [] ix pid ∧ LocalTxSetup cBad ms [] ix pid ∧ IncLive cGood ms ∧
    incOk cGood pid ms [] ix = true ∧ (runInc cGood pid ms [] ix).accts applied = some a' ∧
    (runInc cGood pid ms [] ix).accts cfg = some c' ∧ (AppliedProposal.readBytes a'.data).applied = 1 ∧
    0 < (IncentiveConfig.readBytes c'.data).pendingMintActivateEpoch.toNat ∧
    (propOf cBad prop).passed = 2 ∧ incRejects cBad pid ms [] ix
def Op4ApplyGovProposalKind0NV : Prop :=
  ∃ c pid cfg prop applied target a' t',
    let ms := [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩]
    let ix : ByteArray := ⟨#[4]⟩
    LocalTxSetup c ms [] ix pid ∧ IncLive c ms ∧ (propOf c prop).actionKind = 0 ∧
    incOk c pid ms [] ix = true ∧ (runInc c pid ms [] ix).accts applied = some a' ∧
    (runInc c pid ms [] ix).accts target = some t' ∧ (AppliedProposal.readBytes a'.data).applied = 1 ∧
    isCanonicalIncPda TAG_INC_APPLIED cfg (pubkeyToBytes prop) pid applied ∧
    isCanonicalIncPda TAG_INC_TARGET cfg (pubkeyToBytes (propOf c prop).targetKey) pid target ∧
    (IncentiveTarget.readBytes t'.data).cfg = cfg ∧
    (IncentiveTarget.readBytes t'.data).targetKey = (propOf c prop).targetKey ∧
    (IncentiveTarget.readBytes t'.data).receiptProgram = (propOf c prop).receiptProgram ∧
    (IncentiveTarget.readBytes t'.data).pendingWeight = (propOf c prop).newValue ∧
    0 < (IncentiveTarget.readBytes t'.data).pendingActivateEpoch.toNat
def Op4ApplyGovProposalKind1NV : Prop :=
  ∃ c pid cfg prop applied target a' t',
    let ms := [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩]
    let ix : ByteArray := ⟨#[4]⟩
    LocalTxSetup c ms [] ix pid ∧ IncLive c ms ∧ (propOf c prop).actionKind = 1 ∧
    (c.acctOrEmpty cfg).owner = pid ∧ (c.acctOrEmpty target).owner = pid ∧
    (tgtOf c target).cfg = cfg ∧ target = (propOf c prop).targetKey ∧ incOk c pid ms [] ix = true ∧
    (runInc c pid ms [] ix).accts applied = some a' ∧ (runInc c pid ms [] ix).accts target = some t' ∧
    (AppliedProposal.readBytes a'.data).applied = 1 ∧
    isCanonicalIncPda TAG_INC_APPLIED cfg (pubkeyToBytes prop) pid applied ∧
    (IncentiveTarget.readBytes t'.data).pendingWeight = (propOf c prop).newValue ∧
    0 < (IncentiveTarget.readBytes t'.data).pendingActivateEpoch.toNat
def Op6CloseReceiptCheckpointNV : Prop :=
  ∃ c pid cfg chk owner dest k0 d0 d',
    let ms := [⟨cfg, false⟩, ⟨chk, true⟩, ⟨owner, false⟩, ⟨dest, true⟩]
    let msAlias := [⟨cfg, false⟩, ⟨chk, true⟩, ⟨owner, false⟩, ⟨chk, true⟩]
    let ix : ByteArray := ⟨#[6, 0]⟩
    LocalTxSetup c ms [owner] ix pid ∧ LocalTxSetup c ms [] ix pid ∧
    AgaveTxBounds c msAlias [owner] ix ∧ IncLive c ms ∧ c.accts chk = some k0 ∧
    c.accts dest = some d0 ∧ 0 < k0.lamports.toNat ∧ incOk c pid ms [owner] ix = true ∧
    (runInc c pid ms [owner] ix).accts chk = none ∧ (runInc c pid ms [owner] ix).accts dest = some d' ∧
    d'.lamports.toNat = d0.lamports.toNat + k0.lamports.toNat ∧
    incRejects c pid ms [] ix ∧ incRejects c pid msAlias [owner] ix
def Op7CloseAppliedProposalNV : Prop :=
  ∃ cGood cBad pid cfg prop applied dest a0 d0 d',
    let ms := [⟨cfg, false⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨dest, true⟩]
    let msAlias := [⟨cfg, false⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨applied, true⟩]
    let ix : ByteArray := ⟨#[7]⟩
    LocalTxSetup cGood ms [] ix pid ∧ LocalTxSetup cBad ms [] ix pid ∧
    AgaveTxBounds cGood msAlias [] ix ∧ IncLive cGood ms ∧ cGood.accts applied = some a0 ∧
    cGood.accts dest = some d0 ∧ 0 < a0.lamports.toNat ∧ incOk cGood pid ms [] ix = true ∧
    (runInc cGood pid ms [] ix).accts applied = none ∧ (runInc cGood pid ms [] ix).accts dest = some d' ∧
    d'.lamports.toNat = d0.lamports.toNat + a0.lamports.toNat ∧
    cBad.slot.toNat < incApplyDeadline (propOf cBad prop).votingEndSlot.toNat
      (cfgOf cBad cfg).activationDelayEpochs.toNat (cfgOf cBad cfg).epochLenSlots.toNat ∧
    incRejects cBad pid ms [] ix ∧ incRejects cGood pid msAlias [] ix
def Op8VetoPendingActivationNV : Prop :=
  ∃ cGood cBad pid cfg origProp target c',
    let ms := [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩]
    let ix : ByteArray := ⟨#[8]⟩
    LocalTxSetup cGood ms [] ix pid ∧ LocalTxSetup cBad ms [] ix pid ∧ IncLive cGood ms ∧
    0 < (cfgOf cGood cfg).pendingMintActivateEpoch.toNat ∧ incOk cGood pid ms [] ix = true ∧
    (runInc cGood pid ms [] ix).accts cfg = some c' ∧
    (IncentiveConfig.readBytes c'.data).pendingMintActivateEpoch = 0 ∧
    (IncentiveConfig.readBytes c'.data).pendingMintBps = 0 ∧
    (propOf cBad origProp).passed ≠ 2 ∧ incRejects cBad pid ms [] ix
def Op8VetoPendingKind0NV : Prop :=
  ∃ c pid cfg origProp target c' t',
    let ms := [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩]
    let ix : ByteArray := ⟨#[8]⟩
    LocalTxSetup c ms [] ix pid ∧ IncLive c ms ∧ (propOf c origProp).actionKind = 0 ∧
    (c.acctOrEmpty cfg).owner = pid ∧ (c.acctOrEmpty target).owner = pid ∧ (tgtOf c target).cfg = cfg ∧
    isCanonicalIncPda TAG_INC_TARGET cfg (pubkeyToBytes (propOf c origProp).targetKey) pid target ∧
    0 < (tgtOf c target).pendingActivateEpoch.toNat ∧ incOk c pid ms [] ix = true ∧
    (runInc c pid ms [] ix).accts cfg = some c' ∧ (runInc c pid ms [] ix).accts target = some t' ∧
    (IncentiveConfig.readBytes c'.data).targetCount = (cfgOf c cfg).targetCount - 1 ∧
    (IncentiveTarget.readBytes t'.data).magic = 0 ∧ (IncentiveTarget.readBytes t'.data).pendingActivateEpoch = 0
def Op8VetoPendingKind1NV : Prop :=
  ∃ c pid cfg origProp target c' t',
    let ms := [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩]
    let ix : ByteArray := ⟨#[8]⟩
    LocalTxSetup c ms [] ix pid ∧ IncLive c ms ∧ (propOf c origProp).actionKind = 1 ∧
    (c.acctOrEmpty cfg).owner = pid ∧ (c.acctOrEmpty target).owner = pid ∧
    (tgtOf c target).cfg = cfg ∧ target = (propOf c origProp).targetKey ∧
    0 < (tgtOf c target).pendingActivateEpoch.toNat ∧ incOk c pid ms [] ix = true ∧
    (runInc c pid ms [] ix).accts cfg = some c' ∧ (runInc c pid ms [] ix).accts target = some t' ∧
    (IncentiveTarget.readBytes t'.data).pendingWeight = 0 ∧
    (IncentiveTarget.readBytes t'.data).pendingActivateEpoch = 0 ∧
    (IncentiveConfig.readBytes c'.data).weightReserve.toNat + tgtBound (tgtOf c target) =
      (cfgOf c cfg).weightReserve.toNat + (tgtOf c target).activeWeight.toNat
def GlobalIssuanceCapNV : Prop :=
  ∃ (c : Chain) (pid cfgKey : Pubkey) (epoch : UInt64) (pools : List (Pubkey × Pubkey)),
    let cfg := cfgOf c cfgKey
    let base := incBaseMint cfg.initEpochMint.toNat cfg.rampStep.toNat cfg.terminalEpochMint.toNat epoch.toNat
    let bps := effValue cfg.activeMintBps cfg.pendingMintBps cfg.pendingMintActivateEpoch epoch
    let budget := base * bps.toNat / 10_000
    2 ≤ pools.length ∧ (pools.map Prod.fst).Nodup ∧ (pools.map Prod.snd).Nodup ∧
    (c.accts cfgKey).isSome ∧ (c.acctOrEmpty cfgKey).owner = pid ∧
    (pools.map fun tp => tgtBound (tgtOf c tp.1)).sum ≤ cfg.weightReserve.toNat ∧
    cfg.weightReserve.toNat ≤ BPS_DEN.toNat ∧ bps.toNat ≤ BPS_DEN.toNat ∧
    (∀ tp ∈ pools,
      let t := tgtOf c tp.1
      let p := poolOf c tp.2
      (c.accts tp.1).isSome ∧ (c.acctOrEmpty tp.1).owner = pid ∧
      (c.accts tp.2).isSome ∧ (c.acctOrEmpty tp.2).owner = pid ∧
      t.cfg = cfgKey ∧ p.cfg = cfgKey ∧ p.epoch = epoch ∧ p.target = tp.1 ∧
      isCanonicalIncPda TAG_INC_TARGET cfgKey (pubkeyToBytes t.targetKey) pid tp.1 ∧
      isCanonicalIncPda TAG_INC_POOL tp.1 (u64ToLeBytes epoch) pid tp.2 ∧
      p.epochMintCap.toNat ≤ base * tgtBound t / 10_000 ∧
      p.epochMintCap.toNat =
        budget * (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat / 10_000 ∧
      p.totalMinted.toNat ≤ p.epochMintCap.toNat) ∧
    0 < (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ∧
    (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤ budget ∧ budget ≤ cfg.terminalEpochMint.toNat
def UnknownOpcodeRejectsNV : Prop :=
  ∃ c pid ms, AgaveTxBounds c ms [] ⟨#[9]⟩ ∧ AgaveTxBounds c ms [] ⟨#[]⟩ ∧
    incRejects c pid ms [] ⟨#[9]⟩ ∧ incRejects c pid ms [] ⟨#[]⟩
def Op2SubmitReceiptNV : Prop :=
  ∃ c pid cfg target pool chk receipt owner p' k',
    let ms := [⟨cfg, false⟩, ⟨target, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨receipt, false⟩, ⟨owner, false⟩]
    let ix : ByteArray := ⟨#[2, 0]⟩
    LocalTxSetup c ms [owner] ix pid ∧ LocalTxSetup c ms [] ix pid ∧ IncLive c ms ∧
    incOk c pid ms [owner] ix = true ∧ (runInc c pid ms [owner] ix).accts pool = some p' ∧
    (runInc c pid ms [owner] ix).accts chk = some k' ∧
    0 < (EpochPool.readBytes p'.data).totalScore.toNat ∧
    0 < (ReceiptCheckpoint.readBytes k'.data).epochScore.toNat ∧ incRejects c pid ms [] ix
def Op3ClaimEpochNV : Prop :=
  ∃ c pid cfg pool chk owner mint destTok incAuth p0 m0 d0 p' k' m' d',
    let ms := [⟨cfg, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨owner, false⟩,
      ⟨mint, true⟩, ⟨destTok, true⟩, ⟨incAuth, false⟩, ⟨splTokenProgId, false⟩]
    let ix : ByteArray := ⟨#[3]⟩
    LocalTxSetup c ms [owner] ix pid ∧ LocalTxSetup c ms [] ix pid ∧ IncLive c ms ∧
    c.accts pool = some p0 ∧ c.accts mint = some m0 ∧ c.accts destTok = some d0 ∧
    incOk c pid ms [owner] ix = true ∧ (runInc c pid ms [owner] ix).accts pool = some p' ∧
    (runInc c pid ms [owner] ix).accts chk = some k' ∧ (runInc c pid ms [owner] ix).accts mint = some m' ∧
    (runInc c pid ms [owner] ix).accts destTok = some d' ∧ (ReceiptCheckpoint.readBytes k'.data).hasClaimed = 1 ∧
    (EpochPool.readBytes p0.data).totalMinted.toNat < (EpochPool.readBytes p'.data).totalMinted.toNat ∧
    (splMintSupply m0).toNat < (splMintSupply m').toNat ∧
    d0.splAmount.toNat < d'.splAmount.toNat ∧ incRejects c pid ms [] ix
def Op3ClaimEpochForwardNV : Prop :=
  ∃ c pid cfg pool chk owner mint destTok incAuth p0 m0 d0,
    let ms := [⟨cfg, false⟩, ⟨pool, true⟩, ⟨chk, true⟩, ⟨owner, false⟩,
      ⟨mint, true⟩, ⟨destTok, true⟩, ⟨incAuth, false⟩, ⟨splTokenProgId, false⟩]
    let ix : ByteArray := ⟨#[3]⟩
    let c0 := cfgOf c cfg
    let p := poolOf c pool
    let k := chkOf c chk
    let payout := k.epochScore.toNat * p.epochMintCap.toNat / p.totalScore.toNat
    LocalTxSetup c ms [owner] ix pid ∧ IncLive c ms ∧ c.accts pool = some p0 ∧ c.accts mint = some m0 ∧
    c.accts destTok = some d0 ∧ (c.acctOrEmpty cfg).owner = pid ∧ (c.acctOrEmpty cfg).data.size = 208 ∧
    c0.magic = INC_CFG_MAGIC ∧ (c.acctOrEmpty pool).owner = pid ∧ (c.acctOrEmpty pool).data.size = 104 ∧
    p.magic = INC_POOL_MAGIC ∧ (c.acctOrEmpty chk).owner = pid ∧ (c.acctOrEmpty chk).data.size = 160 ∧
    k.magic = INC_CHK_MAGIC ∧ p.cfg = cfg ∧ p.target = k.target ∧ k.cfg = cfg ∧ k.owner = owner ∧
    c0.mint = mint ∧ incClaimOpenSlot c0.genesisSlot.toNat c0.epochLenSlots.toNat p.epoch.toNat ≤ c.slot.toNat ∧
    k.lastEpoch = p.epoch ∧ k.hasClaimed = 0 ∧ 0 < payout ∧
    p.totalMinted.toNat + payout ≤ p.epochMintCap.toNat ∧ p.epochMintCap.toNat ≤ c0.terminalEpochMint.toNat ∧
    pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg c0.pdaBump) (pubkeyToBytes pid) = pubkeyToBytes incAuth ∧
    Ed25519.isOffCurveBytes (pubkeyToBytes incAuth) = true ∧ incOk c pid ms [owner] ix = true ∧
    (chkOf (runInc c pid ms [owner] ix) chk).hasClaimed = 1 ∧
    (poolOf (runInc c pid ms [owner] ix) pool).totalMinted.toNat = p.totalMinted.toNat + payout ∧
    (splMintSupply ((runInc c pid ms [owner] ix).acctOrEmpty mint)).toNat = (splMintSupply m0).toNat + payout ∧
    ((runInc c pid ms [owner] ix).acctOrEmpty destTok).splAmount.toNat = d0.splAmount.toNat + payout
def Op5AllocRecordNV : Prop :=
  ∃ c pid payer record ixGood ixBad post p0 p' r',
    let ms := [⟨payer, true⟩, ⟨record, true⟩, ⟨systemProgId, false⟩]
    let lamports := byteArrayReadU64 ixGood 2
    LocalTxSetup c ms [payer] ixGood pid ∧ LocalTxSetup c ms [] ixGood pid ∧
    LocalTxSetup c ms [payer] ixBad pid ∧ IncLive c ms ∧
    ixGood.size = 74 ∧ byteArrayRead ixGood 0 = 5 ∧ 0 < lamports.toNat ∧
    ixBad.size = 74 ∧ byteArrayRead ixBad 0 = 5 ∧ 3 < (byteArrayRead ixBad 1).toNat ∧ c.accts payer = some p0 ∧
    incDispatchWith c pid ms [payer] ixGood defaultCpiHandler = .ok () post ∧
    (∀ inv ∈ post.cpiTrace, readPubkey (serializeTx c ms [payer] ixGood pid) inv.progKeyPtr = systemProgId) ∧
    0 < post.cpiTrace.length ∧ incOk c pid ms [payer] ixGood = true ∧
    (runInc c pid ms [payer] ixGood).accts payer = some p' ∧
    (runInc c pid ms [payer] ixGood).accts record = some r' ∧
    p'.lamports.toNat + lamports.toNat = p0.lamports.toNat ∧
    r'.lamports.toNat = (c.acctOrEmpty record).lamports.toNat + lamports.toNat ∧
    r'.owner = pid ∧ r'.data.size = AppliedProposal.size.toNat ∧
    incRejects c pid ms [] ixGood ∧ incRejects c pid ms [payer] ixBad
@[irreducible] def IncentivesAdminPromises : Prop :=
  Op0InitIncentives ∧ Op0InitIncentivesNV ∧ Op1InitEpochPool ∧ Op1InitEpochPoolNV ∧
  Op4ApplyGovProposal ∧ Op4ApplyGovProposalNV ∧ Op4ApplyGovProposalKind0NV ∧ Op4ApplyGovProposalKind1NV ∧
  Op6CloseReceiptCheckpoint ∧ Op6CloseReceiptCheckpointNV ∧
  Op7CloseAppliedProposal ∧ Op7CloseAppliedProposalNV ∧
  Op8VetoPendingActivation ∧ Op8VetoPendingActivationNV ∧ Op8VetoPendingKind0NV ∧ Op8VetoPendingKind1NV ∧
  GlobalIssuanceCap ∧ GlobalIssuanceCapNV ∧ UnknownOpcodeRejects ∧ UnknownOpcodeRejectsNV
@[irreducible] def IncentivesClaimPromises : Prop :=
  Op2SubmitReceipt ∧ Op2SubmitReceiptNV ∧ Op3ClaimEpoch ∧ Op3ClaimEpochNV ∧
  Op3ClaimEpochForward ∧ Op3ClaimEpochForwardNV ∧ Op5AllocRecord ∧ Op5AllocRecordNV
@[irreducible] def IncentivesAllPromises : Prop :=
  IncentivesAdminPromises ∧ IncentivesClaimPromises ∧ EpochCapSumInv ∧
  PoolScoreLedger ∧ Op3ClaimEpochForwardFromLedger

end Percolator.Incentives.Audit
