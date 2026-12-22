/-
  Percolator.IncentivesModule
  Non-custodial tail-emission distributor with an immutable per-epoch emission cap, timelocked governance
  activation and read-only receipt checkpointing (`incentives_module.so`).

  Zero discretionary treasury: the only token CPI is SPL `MintTo` in `ClaimEpoch`, signed by the program
  address `["incm", cfg.key]`, and strictly bounded per epoch by the birth-frozen schedule
  `baseEpochMint(e) = min(terminalEpochMint, initEpochMint + e * rampStep)`.
  Zero cross-module CPI: `ApplyGovProposal` reads a finalized `GovProposal` account owned by `cfg.govProgram`
  read-only and marks the unique `AppliedProposal` record of `(cfg, proposal)`, so a proposal applies once.
  Strict risk isolation: `SubmitReceipt` reads the live external receipt (vault or insurance layout) read-only,
  so positions never have to be closed or moved to earn.

  Instructions (first instruction byte):
    0 `InitIncentives`    freezes the schedule, delay, governance binding and `maxTargets`
    1 `InitEpochPool`     permissionless, sets `epochMintCap := effectiveEpochMint(e) * targetWeight / 10_000`
                          for the current epoch only
    2 `SubmitReceipt`     owner-signed time-weighted score accrual, open until `claimOpenSlot` of the epoch
    3 `ClaimEpoch`        owner-signed pro-rata mint from `claimOpenSlot` of the epoch onwards
    4 `ApplyGovProposal`  permissionless, CPI-free application of a passed proposal after the delay, never
                          promoting a value into the previous epoch while its submission window is open, and only
                          before the bounded apply deadline
    5 `AllocRecord`       permissionless System-program allocation of a canonical record address
    6 `CloseReceiptCheckpoint`
                          owner-signed rent reclaim after claims open, once nothing remains to claim
    7 `CloseAppliedProposal`
                          permissionless rent reclaim after the bounded governance-apply deadline
    8 `VetoPendingActivation`
                          permissionless instant cancellation of a vetoed pending rate or target change

  Record uniqueness: `EpochPool` lives at the canonical address of `["incp", target.key, epoch]`,
  `IncentiveTarget` at `["inct", cfg.key, targetKey]`, `ReceiptCheckpoint` at `["incc", cfg.key, receipt.key]`
  and `AppliedProposal` at `["inca", cfg.key, proposal.key]`, so no second pool, target, checkpoint or applied
  marker can exist for the same key. A receipt therefore has one checkpoint per distributor, whatever target
  account is presented, and a vault or pool key has one target.

  Freeze before claim: with `submitGraceSlots = epochLenSlots / 2` (`epochLenSlots >= 2`, so the grace window is
  at least one slot and shorter than an epoch) and `claimOpenSlot(e) = epochEnd(e) + submitGraceSlots`,
  `SubmitReceipt(e)` needs `nowSlot < claimOpenSlot(e)` and `ClaimEpoch(e)` needs `nowSlot >= claimOpenSlot(e)`.
  `pool.totalScore` is therefore final before the first claim, and every claimant shares one denominator.
  Counted slots stay clipped to `[epochStart(e), epochEnd(e))`.

  Scoring: `deltaScore = floor(activeShares * dt / epochLenSlots)` within each target, with
  the target weight allocated once in its pool cap and `activeShares = shares - pendingWithdrawShares`
  (zero when the queue covers the receipt),
  so a score never exceeds the receipt's share count and queued shares earn nothing. Once a withdrawal is
  requested, counted slots also stop at `withdrawRequestSlot`. Every submission needs the receipt owner's
  signature. The watermark advances only when the credited delta is positive, preserving uncounted slots
  on zero-delta calls. A submission with `forfeitPrev != 0` discards the unclaimed score of an older epoch.
  Receipt layouts: target kinds `0` (vault receipt) and
  `1`/`2` (insurance and buffer pool receipts) are supported. Kinds `3` and `4` can be registered as targets,
  and `SubmitReceipt` rejects them until a receipt layout exists for them.
-/
import Percolator.GovernanceModule

namespace Percolator.IncentivesModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open Percolator.GovernanceModule (GovProposal GOV_PROP_MAGIC checkRec checkSized checkPdaKey derivePda
  checkSplMint allocPrefix allocTail)

/-! ### Constants, errors and typed layouts -/

abbrev INC_CFG_MAGIC     : UInt32 := 0x47434E49 -- "INCG"
abbrev INC_TARGET_MAGIC  : UInt32 := 0x54434E49 -- "INCT"
abbrev INC_POOL_MAGIC    : UInt32 := 0x50434E49 -- "INCP"
abbrev INC_CHK_MAGIC     : UInt32 := 0x4B434E49 -- "INCK"
abbrev INC_APPLIED_MAGIC : UInt32 := 0x41434E49 -- "INCA"
abbrev DEAD_MAGIC        : UInt32 := 0x44414544 -- "DEAD"
abbrev TAG_INC_MINT      : UInt32 := 0x6D636E69 -- "incm" (mint authority seed)
abbrev TAG_INC_POOL      : UInt32 := 0x70636E69 -- "incp"
abbrev TAG_INC_CHK       : UInt32 := 0x63636E69 -- "incc"
abbrev TAG_INC_APPLIED   : UInt32 := 0x61636E69 -- "inca"
abbrev TAG_INC_TARGET    : UInt32 := 0x74636E69 -- "inct"
abbrev BPS_DEN           : UInt64 := 10_000
abbrev MAX_TARGETS       : UInt64 := 1024
abbrev VAULT_RECEIPT_MAGIC : UInt32 := 0x524C5650 -- "PVLR" (`PercolatorVault` `PvReceipt`)
abbrev INS_RECEIPT_MAGIC   : UInt32 := 0x52534E49 -- "INSR" (`InsuranceModule` `InsReceipt`)

namespace IErr
  def badParams      : UInt64 := 800
  def authMismatch   : UInt64 := 801
  def cfgMismatch    : UInt64 := 802
  def epochNotOpen   : UInt64 := 803
  def receiptBad     : UInt64 := 804
  def unsupported    : UInt64 := 805
  def staleEpoch     : UInt64 := 806
  def unclaimedPrev  : UInt64 := 807
  def alreadyClaimed : UInt64 := 808
  def claimNotOpen   : UInt64 := 809
  def nothingToClaim : UInt64 := 810
  def capExceeded    : UInt64 := 811
  def notGovernance  : UInt64 := 812
  def notPassed      : UInt64 := 813
  def alreadyApplied : UInt64 := 814
  def targetsFull    : UInt64 := 815
  def notOwner       : UInt64 := 816
  def badOp          : UInt64 := 817
  def submitClosed   : UInt64 := 818
  def graceOpen      : UInt64 := 819
  def proposalExpired : UInt64 := 820
end IErr

/-- Distributor root (`208` bytes). Fields up to `maxTargets` are frozen at `InitIncentives`. The mutable fields
    change only through a passed, timelocked `GovProposal` (or `VetoPendingActivation`). -/
svm_struct IncentiveConfig where
  magic                    : u32    @ 0
  version                  : u8     @ 4
  pdaBump                  : u8     @ 5
  mint                     : pubkey @ 8
  govProgram               : pubkey @ 40
  govRealm                 : pubkey @ 72
  initEpochMint            : u64    @ 104
  rampStep                 : u64    @ 112
  terminalEpochMint        : u64    @ 120
  epochLenSlots            : u64    @ 128
  genesisSlot              : u64    @ 136
  activationDelayEpochs    : u64    @ 144
  maxTargets               : u64    @ 152
  activeMintBps            : u64    @ 160
  pendingMintBps           : u64    @ 168
  pendingMintActivateEpoch : u64    @ 176
  targetCount              : u64    @ 184
  pendingMintPropId        : u64    @ 192
  weightReserve            : u64    @ 200

/-- Reward target (`144` bytes). `targetKind`: `0 = Vault, 1 = Insurance, 2 = Buffer, 3 = Amm, 4 = Market`. -/
svm_struct IncentiveTarget where
  magic                : u32    @ 0
  targetKind           : u8     @ 4
  cfg                  : pubkey @ 8
  targetKey            : pubkey @ 40
  receiptProgram       : pubkey @ 72
  activeWeight         : u64    @ 104
  pendingWeight        : u64    @ 112
  pendingActivateEpoch : u64    @ 120
  targetIndex          : u64    @ 128
  pendingPropId        : u64    @ 136

/-- Per-target, per-epoch emission pool (`104` bytes). -/
svm_struct EpochPool where
  magic        : u32    @ 0
  cfg          : pubkey @ 8
  epoch        : u64    @ 40
  epochMintCap : u64    @ 48
  totalScore   : u64    @ 56
  totalMinted  : u64    @ 64
  target       : pubkey @ 72

/-- Per-receipt accrual checkpoint (`160` bytes). -/
svm_struct ReceiptCheckpoint where
  magic           : u32    @ 0
  hasClaimed      : u8     @ 4
  cfg             : pubkey @ 8
  target          : pubkey @ 40
  receiptKey      : pubkey @ 72
  owner           : pubkey @ 104
  lastEpoch       : u64    @ 136
  lastCountedSlot : u64    @ 144
  epochScore      : u64    @ 152

/-- Replay marker of an applied proposal (`80` bytes). -/
svm_struct AppliedProposal where
  magic       : u32    @ 0
  applied     : u8     @ 4
  cfg         : pubkey @ 8
  proposalKey : pubkey @ 40
  proposalId  : u64    @ 72

/-! ### Pure deterministic schedule -/

/-- `min(terminal, init + e * ramp)`, overflow-free whenever `init <= terminal`. -/
@[inline] def baseEpochMint (init ramp terminal e : UInt64) : UInt64 :=
  if ramp == 0 then init
  else if e > (terminal - init) / ramp then terminal
  else init + e * ramp

/-- The value in force at epoch `e`: `pending` once its activation epoch is reached, else `active`.
    Used for both the mint rate and target weights. -/
@[inline] def effValue (active pending activateEpoch e : UInt64) : UInt64 :=
  if activateEpoch != 0 && e >= activateEpoch then pending else active

/-- Maximum weight selectable at any epoch while this slot pair is stored. -/
@[inline] def targetWeightBound (active pending activateEpoch : UInt64) : UInt64 :=
  if activateEpoch != 0 && pending > active then pending else active

/-- Shares of a receipt that are not queued for withdrawal. -/
@[inline] def activeShares (shares pending : UInt64) : UInt64 := if shares > pending then shares - pending else 0

/-- Slots of `[max(start, epochStart, counted), min(now, epochEnd))` still uncounted for a receipt, with the end
    clipped at `reqSlot` when a withdrawal was requested (`reqSlot != 0`) before the epoch ended. -/
@[inline] def uncountedSlots (startSlot epochStart counted nowSlot epochEnd reqSlot : UInt64) : UInt64 :=
  let effStart := maxU64 (maxU64 startSlot epochStart) counted
  let liveEnd := minU64 nowSlot epochEnd
  let effEnd := if reqSlot != 0 && reqSlot < epochEnd then minU64 liveEnd reqSlot else liveEnd
  if effEnd > effStart then effEnd - effStart else 0

/-- Length of the submission grace window after an epoch ends: half an epoch. -/
@[inline] def submitGraceSlots (epochLen : UInt64) : UInt64 := epochLen >>> 1

/-- `(epochStart, epochEnd, claimOpenSlot)` of `epoch`, with `claimOpenSlot = epochEnd + submitGraceSlots`.
    `SubmitReceipt` is open strictly before `claimOpenSlot` and `ClaimEpoch` from it onwards. -/
@[inline] def claimOpenSlot (genesis epochLen epoch : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let epochStart ← checkedAdd64 genesis (← checkedMul64 epoch epochLen)
  let epochEnd ← checkedAdd64 epochStart epochLen
  return (epochStart, epochEnd, ← checkedAdd64 epochEnd (submitGraceSlots epochLen))

/-- Apply deadline of a passed governance proposal. -/
@[inline] def applyDeadlineSlot (votingEndSlot delay epochLen : UInt64) : SolanaM UInt64 := do
  let horizon ← checkedMul64 (← checkedAdd64 delay 2) epochLen
  checkedAdd64 votingEndSlot horizon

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
  AccountView.requireNonDup dest IErr.badParams
  SolanaM.require (← AccountView.isWritable dest) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr acc) (AccountView.keyPtr dest))) IErr.badParams
  let accLamports ← AccountView.lamports acc
  let destLamports ← AccountView.lamports dest
  AccountView.setLamports dest (← checkedAdd64 destLamports accLamports)
  AccountView.setLamports acc 0
  storeU32 (AccountView.dataPtr acc) 0 DEAD_MAGIC

/-! ### Handlers -/

/-- Op 0 (`InitIncentives`). Accounts: `cfg` (signer, writable, fresh), `mint`, `tokProg`.
    Data: `[0, initEpochMint, rampStep, terminalEpochMint, epochLenSlots, activationDelayEpochs, maxTargets,
    govProgram : 32, govRealm : 32]` (six `u64` then two keys). The mint must already have
    `mint_authority == Some(["incm", cfg.key])` and `freeze_authority == None` (checked by `checkSplMint`). -/
def handleInitIncentives (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 113) Err.invalidInstructionData
  let mint ← AccountView.nextCursor cfg
  let tokProg ← AccountView.nextCursor mint
  checkRec cfg progId IncentiveConfig.size 0
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  AccountView.requireNonDup tokProg IErr.badParams
  checkTokenProg tokProg
  checkSplMint mint tokProg
  let initMint ← loadU64 ix.ptr 1
  let ramp ← loadU64 ix.ptr 9
  let terminal ← loadU64 ix.ptr 17
  let epochLen ← loadU64 ix.ptr 25
  let delay ← loadU64 ix.ptr 33
  let maxTargets ← loadU64 ix.ptr 41
  SolanaM.require (initMint > 0 && initMint <= terminal) IErr.badParams
  SolanaM.require (epochLen >= 2 && delay >= 1) IErr.badParams
  SolanaM.require (maxTargets >= 1 && maxTargets <= MAX_TARGETS) IErr.badParams
  let mData := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 mData 0) == 1) IErr.authMismatch
  let buf ← derivePda TAG_INC_MINT (AccountView.keyPtr cfg) (AccountView.keyPtr cfg) 0 progId
  SolanaM.require (← pubkeyEq (mData + 4) (buf + 72)) IErr.authMismatch
  let bump ← loadU8 buf 4
  let nowSlot ← getClockSlot
  let cData := AccountView.dataPtr cfg
  IncentiveConfig.set_magic cData INC_CFG_MAGIC
  IncentiveConfig.set_version cData 1
  IncentiveConfig.set_pdaBump cData bump
  IncentiveConfig.copy_govProgram cData (ix.ptr + 49)
  IncentiveConfig.copy_govRealm cData (ix.ptr + 81)
  IncentiveConfig.set_initEpochMint cData initMint
  IncentiveConfig.set_rampStep cData ramp
  IncentiveConfig.set_terminalEpochMint cData terminal
  IncentiveConfig.set_epochLenSlots cData epochLen
  IncentiveConfig.set_genesisSlot cData nowSlot
  IncentiveConfig.set_activationDelayEpochs cData delay
  IncentiveConfig.set_maxTargets cData maxTargets
  IncentiveConfig.set_activeMintBps cData BPS_DEN
  IncentiveConfig.set_pendingMintBps cData 0
  IncentiveConfig.set_pendingMintActivateEpoch cData 0
  IncentiveConfig.set_targetCount cData 0
  IncentiveConfig.set_pendingMintPropId cData 0
  IncentiveConfig.set_weightReserve cData 0
  IncentiveConfig.copy_mint cData (AccountView.keyPtr mint)

/-- Initialize one genesis target at birth: `activeWeight := weight` (immediately
    in force), `pendingWeight := 0`, `pendingActivateEpoch := 0`. -/
def initGenesisTarget (cfg target : AccountView) (progId ixEntry : Ptr)
    (idx maxTargets weightSum : UInt64) : SolanaM UInt64 := do
  let initMint ← IncentiveConfig.get_initEpochMint (AccountView.dataPtr cfg)
  let tData := AccountView.dataPtr target
  checkSized target progId IncentiveTarget.size
  SolanaM.require ((← IncentiveTarget.get_magic tData) == 0)
    Err.accountAlreadyInitialized
  let kind ← loadU8 ixEntry 0
  let weight ← loadU64 ixEntry 65
  SolanaM.require (kind <= 4) IErr.badParams
  SolanaM.require (weight > 0 && weight <= BPS_DEN) IErr.badParams
  let newSum ← checkedAdd64 weightSum weight
  SolanaM.require (newSum <= BPS_DEN) IErr.badParams
  checkPdaKey target progId TAG_INC_TARGET
    (AccountView.keyPtr cfg) (ixEntry + 1) 32
  SolanaM.require (idx < maxTargets && maxTargets <= MAX_TARGETS)
    IErr.targetsFull
  let slice0 ← mulDiv64 initMint weight BPS_DEN
  SolanaM.require (slice0 > 0) IErr.badParams
  IncentiveTarget.set_magic tData INC_TARGET_MAGIC
  IncentiveTarget.set_targetKind tData kind
  IncentiveTarget.copy_cfg tData (AccountView.keyPtr cfg)
  IncentiveTarget.copy_targetKey tData (ixEntry + 1)
  IncentiveTarget.copy_receiptProgram tData (ixEntry + 33)
  IncentiveTarget.set_activeWeight tData weight
  IncentiveTarget.set_pendingWeight tData 0
  IncentiveTarget.set_pendingActivateEpoch tData 0
  IncentiveTarget.set_targetIndex tData idx
  IncentiveTarget.set_pendingPropId tData 0
  return newSum

/-- Protocol-level cap on genesis targets initialized in a single `InitIncentives` instruction
    (conservative upper bound for top-level Solana transactions: `114 + 15 * 73 = 1209` raw
    instruction bytes before tx headers/keys/signatures, applying to both top-level and CPI calls). -/
abbrev MAX_GENESIS_TARGETS : UInt64 := 15

/-- Publish genesis target count and total reserved weight once all genesis targets are initialized. -/
@[inline] def initGenesisDone (cfg : AccountView) (idx weightSum : UInt64) : SolanaM Unit := do
  IncentiveConfig.set_targetCount (AccountView.dataPtr cfg) idx
  IncentiveConfig.set_weightReserve (AccountView.dataPtr cfg) weightSum

/-- One statically-unrolled genesis target step. Keeps every account cursor at a static account index
    (`accCursor 3 .. accCursor 17`) so `lean-svm`'s `TraceSpillSafe` verifies stack/account disjointness
    without widening across a dynamic cursor loop. -/
@[inline] def initGenesisStep (n : UInt64) (cfg : AccountView) (progId ixBase : Ptr)
    (cur : AccountView) (idx count maxTargets weightSum : UInt64)
    (nextStep : AccountView → UInt64 → UInt64 → SolanaM Unit) : SolanaM Unit := do
  if idx < count then
    SolanaM.require (n >= idx + 4) Err.notEnoughAccountKeys
    let entry := ixBase + idx * 73
    let newSum ← initGenesisTarget cfg cur progId entry idx maxTargets weightSum
    if idx + 1 < count then
      let next ← AccountView.nextCursor cur
      nextStep next (idx + 1) newSum
    else
      initGenesisDone cfg (idx + 1) newSum
  else
    initGenesisDone cfg idx weightSum

/-- Bounded straight-line unrolling of up to `MAX_GENESIS_TARGETS` (15) genesis targets. -/
@[inline] def initGenesisBound15 (n : UInt64) (cfg : AccountView) (progId ixBase : Ptr)
    (cur : AccountView) (count maxTargets : UInt64) : SolanaM Unit :=
  initGenesisStep n cfg progId ixBase cur 0 count maxTargets 0 fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun cur idx sum =>
  initGenesisStep n cfg progId ixBase cur idx count maxTargets sum fun _ idx sum =>
  initGenesisDone cfg idx sum

/-- Op 0 with genesis targets. Backward-compatible extension of
    `handleInitIncentives`: when `ix.len > 113`, reads `initCount` at byte
    113 (`1 ≤ initCount ≤ 15`) and `initCount` target entries of `[kind:u8,
    targetKey:32, receiptProgram:32, weight:u64]` (73 bytes each) starting at
    byte 114. Each target must be a fresh writable account at the canonical PDA
    `["inct", cfg.key, targetKey]`, passed after `tokProg`.
    Genesis targets are immediately active (`activeWeight := weight`), and
    the total weight of all genesis targets must not exceed `BPS_DEN`.
    When `ix.len == 113`, this is exactly `handleInitIncentives`. -/
def handleInitWithGenesisTargets (input : Ptr) : SolanaM Unit := do
  handleInitIncentives input
  let (n, cfg, ix, progId) ← parseIxOnly input
  if ix.len > 113 then
    SolanaM.require (ix.len >= 114) IErr.badParams
    let initCount ← loadU8 ix.ptr 113
    let initCount64 : UInt64 := initCount.toUInt64
    SolanaM.require (initCount64 > 0 && initCount64 <= MAX_GENESIS_TARGETS) IErr.badParams
    let entryBytes ← checkedMul64 initCount64 73
    let needed ← checkedAdd64 114 entryBytes
    SolanaM.require (ix.len >= needed) IErr.badParams
    let maxTargets ← loadU64 ix.ptr 41
    SolanaM.require (initCount64 <= maxTargets) IErr.targetsFull
    SolanaM.require (n >= 3 + initCount64) Err.notEnoughAccountKeys
    let mint ← AccountView.nextCursor cfg
    let tokProg ← AccountView.nextCursor mint
    let firstTarget ← AccountView.nextCursor tokProg
    initGenesisBound15 n cfg progId (ix.ptr + 114) firstTarget initCount64 maxTargets

/-- Op 1 (`InitEpochPool`). Accounts: `cfg`, `target`, `pool`
    (writable, canonical address of `["incp", target.key, epoch]`).
    Data: `[1, epoch : u64]`. Permissionless, and only while `epoch` is the current epoch: the cap is the emission
    at the rate in force during that epoch, which no governance write can change while the epoch runs. -/
def handleInitEpochPool (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 9) Err.invalidInstructionData
  let target ← AccountView.nextCursor cfg
  let pool ← AccountView.nextCursor target
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  checkRec target progId IncentiveTarget.size INC_TARGET_MAGIC
  checkSized pool progId EpochPool.size
  let tData := AccountView.dataPtr target
  IncentiveTarget.require_cfg tData (AccountView.keyPtr cfg) IErr.cfgMismatch
  let cData := AccountView.dataPtr cfg
  let pData := AccountView.dataPtr pool
  let magic ← EpochPool.get_magic pData
  let initMint ← IncentiveConfig.get_initEpochMint cData
  let ramp ← IncentiveConfig.get_rampStep cData
  let terminal ← IncentiveConfig.get_terminalEpochMint cData
  let epochLen ← IncentiveConfig.get_epochLenSlots cData
  let genesis ← IncentiveConfig.get_genesisSlot cData
  let active ← IncentiveConfig.get_activeMintBps cData
  let pending ← IncentiveConfig.get_pendingMintBps cData
  let activate ← IncentiveConfig.get_pendingMintActivateEpoch cData
  let epoch ← loadU64 ix.ptr 1
  let tActive ← IncentiveTarget.get_activeWeight tData
  let tPending ← IncentiveTarget.get_pendingWeight tData
  let tActivate ← IncentiveTarget.get_pendingActivateEpoch tData
  let tWeight := effValue tActive tPending tActivate epoch
  checkPdaKey pool progId TAG_INC_POOL (AccountView.keyPtr target) (ix.ptr + 1) 8
  let nowSlot ← getClockSlot
  SolanaM.require (magic == 0) Err.accountAlreadyInitialized
  SolanaM.require (epochLen > 0 && nowSlot >= genesis) IErr.epochNotOpen
  SolanaM.require (epoch == (nowSlot - genesis) / epochLen) IErr.epochNotOpen
  let bps := effValue active pending activate epoch
  SolanaM.require (initMint <= terminal && bps <= BPS_DEN) IErr.badParams
  SolanaM.require (tWeight <= BPS_DEN) IErr.badParams
  let epochBudget ← mulDiv64 (baseEpochMint initMint ramp terminal epoch) bps BPS_DEN
  let targetCap ← mulDiv64 epochBudget tWeight BPS_DEN
  EpochPool.set_magic pData INC_POOL_MAGIC
  EpochPool.copy_cfg pData (AccountView.keyPtr cfg)
  EpochPool.set_epoch pData epoch
  EpochPool.set_epochMintCap pData targetCap
  EpochPool.set_totalScore pData 0
  EpochPool.set_totalMinted pData 0
  EpochPool.copy_target pData (AccountView.keyPtr target)

/-- `forfeitPrev != 0` discards an unclaimed score, so it needs a sixth account: the signing receipt owner
    (whose key is at `ownerKey` in the receipt). `forfeitPrev == 0` needs nothing. -/
def checkForfeit (n : UInt64) (receipt : AccountView) (ownerKey : Ptr) (forfeitPrev : UInt8) : SolanaM Unit := do
  if forfeitPrev != 0 then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    let owner ← AccountView.nextCursor receipt
    AccountView.requireNonDup owner IErr.notOwner
    SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
    SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) ownerKey) IErr.notOwner

/-- Op 2 (`SubmitReceipt`). Accounts: `cfg`, `target` (canonical address of `["inct", cfg.key, targetKey]`),
    `pool` (writable), `chk` (writable, canonical address of `["incc", cfg.key, receipt.key]`), `receipt`
    (external, read-only), and `owner` (signer, the receipt owner) on every call.
    Data: `[2, forfeitPrev : u8]`. Open while `nowSlot < claimOpenSlot(pool.epoch)`.
    Rolling into a newer epoch needs the previous score claimed, zero, or forfeited by the receipt owner.
    The last-counted watermark advances only when the credited delta is positive. -/
def handleSubmitReceipt (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= 2) Err.invalidInstructionData
  let target ← AccountView.nextCursor cfg
  let pool ← AccountView.nextCursor target
  let chk ← AccountView.nextCursor pool
  let receipt ← AccountView.nextCursor chk
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  checkRec target progId IncentiveTarget.size INC_TARGET_MAGIC
  checkRec pool progId EpochPool.size INC_POOL_MAGIC
  checkSized chk progId ReceiptCheckpoint.size
  AccountView.requireNonDup receipt IErr.receiptBad
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  let cData := AccountView.dataPtr cfg
  let tData := AccountView.dataPtr target
  let pData := AccountView.dataPtr pool
  let kData := AccountView.dataPtr chk
  let rData := AccountView.dataPtr receipt
  IncentiveTarget.require_cfg tData (AccountView.keyPtr cfg) IErr.cfgMismatch
  EpochPool.require_cfg pData (AccountView.keyPtr cfg) IErr.cfgMismatch
  EpochPool.require_target pData (AccountView.keyPtr target) IErr.cfgMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) (tData + IncentiveTarget.receiptProgramOff))
    IErr.receiptBad
  let kind ← IncentiveTarget.get_targetKind tData
  SolanaM.require (kind <= 2) IErr.unsupported
  let isVault := kind == 0
  SolanaM.require ((← AccountView.dataLen receipt) == (if isVault then 152 else 136)) IErr.receiptBad
  SolanaM.require ((← loadU32 rData 0) == (if isVault then VAULT_RECEIPT_MAGIC else INS_RECEIPT_MAGIC))
    IErr.receiptBad
  SolanaM.require (← pubkeyEq (rData + (if isVault then 8 else 16)) (tData + IncentiveTarget.targetKeyOff))
    IErr.receiptBad
  let shares ← loadU64 rData (if isVault then 72 else 8)
  let pendingShares ← loadU64 rData 88
  let startSlot ← loadU64 rData 104
  let reqSlot ← loadU64 rData 112
  let epochLen ← IncentiveConfig.get_epochLenSlots cData
  let genesis ← IncentiveConfig.get_genesisSlot cData
  let epoch ← EpochPool.get_epoch pData
  let totalScore ← EpochPool.get_totalScore pData
  let cap ← EpochPool.get_epochMintCap pData
  let chkMagic ← ReceiptCheckpoint.get_magic kData
  let lastEpoch ← ReceiptCheckpoint.get_lastEpoch kData
  let counted ← ReceiptCheckpoint.get_lastCountedSlot kData
  let score ← ReceiptCheckpoint.get_epochScore kData
  let claimed ← ReceiptCheckpoint.get_hasClaimed kData
  let forfeitPrev ← loadU8 ix.ptr 1
  let sameCfg ← pubkeyEq (kData + ReceiptCheckpoint.cfgOff) (AccountView.keyPtr cfg)
  let sameReceipt ← pubkeyEq (kData + ReceiptCheckpoint.receiptKeyOff) (AccountView.keyPtr receipt)
  let sameTarget ← pubkeyEq (kData + ReceiptCheckpoint.targetOff) (AccountView.keyPtr target)
  SolanaM.require (chkMagic == 0 || (sameCfg && sameReceipt && sameTarget)) IErr.cfgMismatch
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let owner ← AccountView.nextCursor receipt
  AccountView.requireNonDup owner IErr.notOwner
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.keyPtr owner) (rData + (if isVault then 40 else 48))) IErr.notOwner
  checkPdaKey target progId TAG_INC_TARGET (AccountView.keyPtr cfg) (tData + IncentiveTarget.targetKeyOff) 32
  checkPdaKey chk progId TAG_INC_CHK (AccountView.keyPtr cfg) (AccountView.keyPtr receipt) 32
  let nowSlot ← getClockSlot
  let (epochStart, epochEnd, claimOpen) ← claimOpenSlot genesis epochLen epoch
  SolanaM.require (epochLen > 0) IErr.badParams
  SolanaM.require (nowSlot < claimOpen) IErr.submitClosed
  let isNew := chkMagic == 0
  let rolls := isNew || lastEpoch < epoch
  SolanaM.require (isNew || (chkMagic == INC_CHK_MAGIC && lastEpoch <= epoch)) IErr.staleEpoch
  SolanaM.require (isNew || lastEpoch == epoch || claimed == 1 || score == 0 || forfeitPrev == 1)
    IErr.unclaimedPrev
  SolanaM.require (rolls || claimed == 0) IErr.alreadyClaimed
  SolanaM.require (cap > 0) IErr.badParams
  let prevCounted := if isNew then 0 else counted
  let dt := uncountedSlots startSlot epochStart prevCounted nowSlot epochEnd reqSlot
  let delta ← mulDiv64 (activeShares shares pendingShares) dt epochLen
  let newScore ← checkedAdd64 (if rolls then 0 else score) delta
  let newTotal ← checkedAdd64 totalScore delta
  ReceiptCheckpoint.set_magic kData INC_CHK_MAGIC
  ReceiptCheckpoint.set_hasClaimed kData 0
  ReceiptCheckpoint.copy_cfg kData (AccountView.keyPtr cfg)
  ReceiptCheckpoint.copy_target kData (AccountView.keyPtr target)
  ReceiptCheckpoint.copy_receiptKey kData (AccountView.keyPtr receipt)
  ReceiptCheckpoint.copy_owner kData (rData + (if isVault then 40 else 48))
  ReceiptCheckpoint.set_lastEpoch kData epoch
  let nextCounted := if delta > 0 then maxU64 (minU64 nowSlot epochEnd) prevCounted else prevCounted
  ReceiptCheckpoint.set_lastCountedSlot kData nextCounted
  ReceiptCheckpoint.set_epochScore kData newScore
  EpochPool.set_totalScore pData newTotal

/-- CPI-free part of `ClaimEpoch`: every check, the payout and both ledger updates. Returns the mint
    arguments `(tokProg, mint, destTok, incAuth, payout, cfgKeyPtr, bump)`. -/
@[inline] def claimPrefix (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × UInt64 × Ptr × UInt8) := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 8) Err.notEnoughAccountKeys
  let pool ← AccountView.nextCursor cfg
  let chk ← AccountView.nextCursor pool
  let owner ← AccountView.nextCursor chk
  let mint ← AccountView.nextCursor owner
  let destTok ← AccountView.nextCursor mint
  let incAuth ← AccountView.nextCursor destTok
  let tokProg ← AccountView.nextCursor incAuth
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  checkRec pool progId EpochPool.size INC_POOL_MAGIC
  checkRec chk progId ReceiptCheckpoint.size INC_CHK_MAGIC
  AccountView.requireNonDup owner IErr.badParams
  AccountView.requireNonDup mint IErr.badParams
  AccountView.requireNonDup destTok IErr.badParams
  AccountView.requireNonDup incAuth IErr.badParams
  AccountView.requireNonDup tokProg IErr.badParams
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable chk) Err.invalidAccountData
  checkTokenProg tokProg
  let cData := AccountView.dataPtr cfg
  let pData := AccountView.dataPtr pool
  let kData := AccountView.dataPtr chk
  EpochPool.require_cfg pData (AccountView.keyPtr cfg) IErr.cfgMismatch
  EpochPool.require_target pData (kData + ReceiptCheckpoint.targetOff) IErr.cfgMismatch
  ReceiptCheckpoint.require_cfg kData (AccountView.keyPtr cfg) IErr.cfgMismatch
  ReceiptCheckpoint.require_owner kData (AccountView.keyPtr owner) IErr.notOwner
  IncentiveConfig.require_mint cData (AccountView.keyPtr mint) IErr.authMismatch
  let epoch ← EpochPool.get_epoch pData
  let cap ← EpochPool.get_epochMintCap pData
  let totalScore ← EpochPool.get_totalScore pData
  let minted ← EpochPool.get_totalMinted pData
  let lastEpoch ← ReceiptCheckpoint.get_lastEpoch kData
  let claimed ← ReceiptCheckpoint.get_hasClaimed kData
  let score ← ReceiptCheckpoint.get_epochScore kData
  let epochLen ← IncentiveConfig.get_epochLenSlots cData
  let genesis ← IncentiveConfig.get_genesisSlot cData
  let terminal ← IncentiveConfig.get_terminalEpochMint cData
  let bump ← IncentiveConfig.get_pdaBump cData
  let nowSlot ← getClockSlot
  let (_, _, claimOpen) ← claimOpenSlot genesis epochLen epoch
  SolanaM.require (nowSlot >= claimOpen) IErr.claimNotOpen
  SolanaM.require (lastEpoch == epoch && claimed == 0) IErr.alreadyClaimed
  SolanaM.require (score > 0 && totalScore > 0 && cap > 0) IErr.nothingToClaim
  SolanaM.require (cap <= terminal) IErr.capExceeded
  let payout ← mulDiv64 score cap totalScore
  let newMinted ← checkedAdd64 minted payout
  SolanaM.require (newMinted <= cap) IErr.capExceeded
  ReceiptCheckpoint.set_hasClaimed kData 1
  EpochPool.set_totalMinted pData newMinted
  return (tokProg, mint, destTok, incAuth, payout, AccountView.keyPtr cfg, bump)

/-- Op 3 (`ClaimEpoch`). Accounts: `cfg`, `pool` (writable), `chk` (writable), `owner` (signer), `mint`,
    `destTok`, `incAuth`, `tokProg`. Data: `[3]`. Open once `nowSlot >= claimOpenSlot(pool.epoch)`.
    The only CPI is `MintTo` signed by `["incm", cfg.key, bump]`. -/
def handleClaimEpoch (input : Ptr) : SolanaM Unit := do
  let (tokProg, mint, destTok, incAuth, payout, cfgKey, bump) ← claimPrefix input
  tokenMintToSigned tokProg mint destTok incAuth payout TAG_INC_MINT cfgKey bump

/-- `AddTarget`: initialize a fresh target whose weight activates at `activateEpoch`. `ApplyGovProposal` has
    already checked that `target` sits at the canonical address of `["inct", cfg.key, targetKey]`. -/
def applyAddTarget (cfg target : AccountView) (progId pData : Ptr)
    (count maxTargets newValue activateEpoch proposalId : UInt64) (targetKind : UInt8) : SolanaM Unit := do
  let tData := AccountView.dataPtr target
  checkSized target progId IncentiveTarget.size
  SolanaM.require ((← IncentiveTarget.get_magic tData) == 0) Err.accountAlreadyInitialized
  SolanaM.require (targetKind <= 4) IErr.badParams
  SolanaM.require (count < maxTargets && maxTargets <= MAX_TARGETS) IErr.targetsFull
  let cData := AccountView.dataPtr cfg
  let reserve ← IncentiveConfig.get_weightReserve cData
  let newReserve ← checkedAdd64 reserve newValue
  SolanaM.require (newReserve <= BPS_DEN) IErr.badParams
  IncentiveTarget.set_magic tData INC_TARGET_MAGIC
  IncentiveTarget.set_targetKind tData targetKind
  IncentiveTarget.copy_cfg tData (AccountView.keyPtr cfg)
  IncentiveTarget.copy_targetKey tData (pData + GovProposal.targetKeyOff)
  IncentiveTarget.copy_receiptProgram tData (pData + GovProposal.receiptProgramOff)
  IncentiveTarget.set_activeWeight tData 0
  IncentiveTarget.set_pendingWeight tData newValue
  IncentiveTarget.set_pendingActivateEpoch tData activateEpoch
  IncentiveTarget.set_targetIndex tData count
  IncentiveTarget.set_pendingPropId tData proposalId
  IncentiveConfig.set_targetCount (AccountView.dataPtr cfg) (count + 1)
  IncentiveConfig.set_weightReserve cData newReserve

/-- A pending value may be promoted into `active` at `currentEpoch` unless it activated exactly at
    `currentEpoch` while the previous epoch still accepts receipts (`graceOver == false`): that promotion would
    change what the previous epoch reads. -/
@[inline] def promotable (activate currentEpoch : UInt64) (graceOver : Bool) : Bool :=
  activate == 0 || activate != currentEpoch || graceOver

/-- `SetTargetWeight`: promote an activated pending weight, then schedule `newValue` at `activateEpoch`. -/
def applySetWeight (cfg target : AccountView) (progId pData : Ptr)
    (newValue currentEpoch activateEpoch proposalId : UInt64) (graceOver : Bool) : SolanaM Unit := do
  let tData := AccountView.dataPtr target
  checkRec target progId IncentiveTarget.size INC_TARGET_MAGIC
  SolanaM.require (← AccountView.isWritable target) Err.invalidAccountData
  IncentiveTarget.require_cfg tData (AccountView.keyPtr cfg) IErr.cfgMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr target) (pData + GovProposal.targetKeyOff)) IErr.cfgMismatch
  let active ← IncentiveTarget.get_activeWeight tData
  let pending ← IncentiveTarget.get_pendingWeight tData
  let activate ← IncentiveTarget.get_pendingActivateEpoch tData
  SolanaM.require (promotable activate currentEpoch graceOver) IErr.graceOpen
  let cData := AccountView.dataPtr cfg
  let reserve ← IncentiveConfig.get_weightReserve cData
  let oldBound := targetWeightBound active pending activate
  let effActive := effValue active pending activate currentEpoch
  let newBound := if newValue > effActive then newValue else effActive
  let remaining ← checkedSub64 reserve oldBound IErr.badParams
  let newReserve ← checkedAdd64 remaining newBound
  SolanaM.require (newReserve <= BPS_DEN) IErr.badParams
  IncentiveTarget.set_activeWeight tData effActive
  IncentiveTarget.set_pendingWeight tData newValue
  IncentiveTarget.set_pendingActivateEpoch tData activateEpoch
  IncentiveTarget.set_pendingPropId tData proposalId
  IncentiveConfig.set_weightReserve cData newReserve

/-- Op 4 (`ApplyGovProposal`). Accounts: `cfg` (writable), `prop` (read-only, owned by `cfg.govProgram`),
    `applied` (writable, canonical address of `["inca", cfg.key, prop.key]`), `target` (writable for target
    actions, and for `AddTarget` the canonical address of `["inct", cfg.key, prop.targetKey]`). Data: `[4]`.
    Permissionless and CPI-free. A weight or rate action fails with `graceOpen` while the pending value it would
    promote activated at the current epoch and the previous epoch is still inside its submission grace window
    (`(nowSlot - genesisSlot) % epochLenSlots < submitGraceSlots`). It succeeds from `claimOpenSlot` of the
    previous epoch onwards. -/
def handleApplyGovProposal (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let prop ← AccountView.nextCursor cfg
  let applied ← AccountView.nextCursor prop
  let target ← AccountView.nextCursor applied
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  AccountView.requireNonDup prop IErr.notGovernance
  checkSized applied progId AppliedProposal.size
  let cData := AccountView.dataPtr cfg
  let pData := AccountView.dataPtr prop
  let aData := AccountView.dataPtr applied
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr prop) (cData + IncentiveConfig.govProgramOff))
    IErr.notGovernance
  SolanaM.require ((← AccountView.dataLen prop) == GovProposal.size) IErr.notGovernance
  SolanaM.require ((← GovProposal.get_magic pData) == GOV_PROP_MAGIC) IErr.notGovernance
  SolanaM.require (← pubkeyEq (pData + GovProposal.realmOff) (cData + IncentiveConfig.govRealmOff))
    IErr.notGovernance
  SolanaM.require ((← GovProposal.get_passed pData) == 1) IErr.notPassed
  let actionKind ← GovProposal.get_actionKind pData
  let targetKind ← GovProposal.get_targetKind pData
  let newValue ← GovProposal.get_newValue pData
  let proposalId ← GovProposal.get_proposalId pData
  let votingEndSlot ← GovProposal.get_votingEndSlot pData
  let epochLen ← IncentiveConfig.get_epochLenSlots cData
  let genesis ← IncentiveConfig.get_genesisSlot cData
  let delay ← IncentiveConfig.get_activationDelayEpochs cData
  let maxTargets ← IncentiveConfig.get_maxTargets cData
  let count ← IncentiveConfig.get_targetCount cData
  let active ← IncentiveConfig.get_activeMintBps cData
  let pending ← IncentiveConfig.get_pendingMintBps cData
  let activate ← IncentiveConfig.get_pendingMintActivateEpoch cData
  let appliedFlag ← AppliedProposal.get_applied aData
  checkPdaKey applied progId TAG_INC_APPLIED (AccountView.keyPtr cfg) (AccountView.keyPtr prop) 32
  if actionKind == 0 then
    checkPdaKey target progId TAG_INC_TARGET (AccountView.keyPtr cfg) (pData + GovProposal.targetKeyOff) 32
  let nowSlot ← getClockSlot
  let deadline ← applyDeadlineSlot votingEndSlot delay epochLen
  SolanaM.require (appliedFlag == 0) IErr.alreadyApplied
  SolanaM.require (epochLen > 0 && nowSlot >= genesis) IErr.epochNotOpen
  SolanaM.require (delay >= 1 && newValue <= BPS_DEN) IErr.badParams
  SolanaM.require (nowSlot < deadline) IErr.proposalExpired
  let currentEpoch := (nowSlot - genesis) / epochLen
  let graceOver := (nowSlot - genesis) % epochLen >= submitGraceSlots epochLen
  let activateEpoch ← checkedAdd64 currentEpoch delay
  AppliedProposal.set_magic aData INC_APPLIED_MAGIC
  AppliedProposal.set_applied aData 1
  AppliedProposal.copy_cfg aData (AccountView.keyPtr cfg)
  AppliedProposal.copy_proposalKey aData (AccountView.keyPtr prop)
  AppliedProposal.set_proposalId aData proposalId
  if actionKind == 0 then
    applyAddTarget cfg target progId pData count maxTargets newValue activateEpoch proposalId targetKind
  else if actionKind == 1 then
    applySetWeight cfg target progId pData newValue currentEpoch activateEpoch proposalId graceOver
  else if actionKind == 2 then
    SolanaM.require (promotable activate currentEpoch graceOver) IErr.graceOpen
    IncentiveConfig.set_activeMintBps cData (effValue active pending activate currentEpoch)
    IncentiveConfig.set_pendingMintBps cData newValue
    IncentiveConfig.set_pendingMintActivateEpoch cData activateEpoch
    IncentiveConfig.set_pendingMintPropId cData proposalId
  else
    SolanaM.fail IErr.badParams

/-- CPI-free part of `AllocRecord`. Returns `(payer, record, sysProg, progId, size, lamports, seedBuf)`. -/
@[inline] def allocRecPrefix (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView × Ptr × UInt64 × UInt64 × Ptr) := do
  let (n, payer, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 74) Err.invalidInstructionData
  let record ← AccountView.nextCursor payer
  let sysProg ← AccountView.nextCursor record
  AccountView.requireNonDup payer IErr.badParams
  AccountView.requireNonDup record IErr.badParams
  AccountView.requireNonDup sysProg IErr.badParams
  let kind ← loadU8 ix.ptr 1
  let lamports ← loadU64 ix.ptr 2
  SolanaM.require (kind <= 3) IErr.badParams
  let tag := if kind == 0 then TAG_INC_POOL else if kind == 1 then TAG_INC_CHK
    else if kind == 2 then TAG_INC_APPLIED else TAG_INC_TARGET
  let size := if kind == 0 then EpochPool.size else if kind == 1 then ReceiptCheckpoint.size
    else if kind == 2 then AppliedProposal.size else IncentiveTarget.size
  let buf ← allocPrefix record sysProg progId tag (ix.ptr + 10) (ix.ptr + 42) (if kind == 0 then 8 else 32)
  return (payer, record, sysProg, progId, size, lamports, buf)

/-- Op 5 (`AllocRecord`). Accounts: `payer` (signer, writable), `record` (writable), `sysProg`.
    Data: `[5, kind, lamports : u64, k1 : 32, k2 : 32]` with `kind`: `0` epoch pool `(target.key, epoch)`,
    `1` checkpoint `(cfg.key, receipt.key)`, `2` applied marker `(cfg.key, proposal.key)`,
    `3` target `(cfg.key, targetKey)`. System-program CPIs only. -/
def handleAllocRecord (input : Ptr) : SolanaM Unit := do
  let (payer, record, sysProg, progId, size, lamports, buf) ← allocRecPrefix input
  allocTail payer record sysProg progId size lamports buf

/-- Op 6 (`CloseReceiptCheckpoint`). Accounts: `cfg`, `chk` (writable), `owner` (signer), `dest` (writable).
    Data: `[6]` or `[6, forfeitPrev]`. -/
def handleCloseReceiptCheckpoint (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let chk ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor chk
  let dest ← AccountView.nextCursor owner
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  checkRec chk progId ReceiptCheckpoint.size INC_CHK_MAGIC
  AccountView.requireNonDup owner IErr.badParams
  SolanaM.require (← AccountView.isWritable chk) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  let kData := AccountView.dataPtr chk
  ReceiptCheckpoint.require_cfg kData (AccountView.keyPtr cfg) IErr.cfgMismatch
  ReceiptCheckpoint.require_owner kData (AccountView.keyPtr owner) IErr.notOwner
  let genesis ← IncentiveConfig.get_genesisSlot cData
  let epochLen ← IncentiveConfig.get_epochLenSlots cData
  let lastEpoch ← ReceiptCheckpoint.get_lastEpoch kData
  let claimed ← ReceiptCheckpoint.get_hasClaimed kData
  let score ← ReceiptCheckpoint.get_epochScore kData
  let forfeit ← if ix.len >= 2 then loadU8 ix.ptr 1 else pure 0
  let nowSlot ← getClockSlot
  let (_, _, claimOpen) ← claimOpenSlot genesis epochLen lastEpoch
  SolanaM.require (nowSlot >= claimOpen) IErr.claimNotOpen
  SolanaM.require (claimed == 1 || score == 0 || forfeit == 1) IErr.nothingToClaim
  ReceiptCheckpoint.set_epochScore kData 0
  ReceiptCheckpoint.set_hasClaimed kData 0
  let target ← resolveDrainDest owner dest 2 IErr.badParams
  drainClosedAccount chk target

/-- Op 7 (`CloseAppliedProposal`). Accounts: `cfg`, `prop`, `applied` (writable), `dest` (writable).
    Data: `[7]`. -/
def handleCloseAppliedProposal (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let prop ← AccountView.nextCursor cfg
  let applied ← AccountView.nextCursor prop
  let dest ← AccountView.nextCursor applied
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  AccountView.requireNonDup prop IErr.notGovernance
  checkRec applied progId AppliedProposal.size INC_APPLIED_MAGIC
  SolanaM.require (← AccountView.isWritable applied) Err.invalidAccountData
  let cData := AccountView.dataPtr cfg
  let pData := AccountView.dataPtr prop
  let aData := AccountView.dataPtr applied
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr prop) (cData + IncentiveConfig.govProgramOff))
    IErr.notGovernance
  SolanaM.require ((← AccountView.dataLen prop) == GovProposal.size) IErr.notGovernance
  SolanaM.require ((← GovProposal.get_magic pData) == GOV_PROP_MAGIC) IErr.notGovernance
  SolanaM.require (← pubkeyEq (pData + GovProposal.realmOff) (cData + IncentiveConfig.govRealmOff))
    IErr.notGovernance
  SolanaM.require (← pubkeyEq (aData + AppliedProposal.cfgOff) (AccountView.keyPtr cfg)) IErr.cfgMismatch
  checkPdaKey applied progId TAG_INC_APPLIED (AccountView.keyPtr cfg) (AccountView.keyPtr prop) 32
  let proposalId ← GovProposal.get_proposalId pData
  let appliedId ← AppliedProposal.get_proposalId aData
  let votingEndSlot ← GovProposal.get_votingEndSlot pData
  let epochLen ← IncentiveConfig.get_epochLenSlots cData
  let delay ← IncentiveConfig.get_activationDelayEpochs cData
  let nowSlot ← getClockSlot
  let deadline ← applyDeadlineSlot votingEndSlot delay epochLen
  SolanaM.require (appliedId == proposalId) IErr.badParams
  SolanaM.require (nowSlot >= deadline) IErr.badParams
  AppliedProposal.set_applied aData 0
  drainClosedAccount applied dest

/-- Op 8 (`VetoPendingActivation`). Accounts: `cfg` (writable), `origProp` (read-only, owned by
    `cfg.govProgram`), `target` (writable for `actionKind ∈ {0, 1}`, read-only/ignored for
    `actionKind == 2`). Data: `[8]`. Permissionless, CPI-free, instant (zero activation delay).
    Only cancels the exact pending proposal (`pendingPropId == origProp.proposalId`) while it is
    still strictly pending activation (`pendingActivateEpoch > currentEpoch`). For `AddTarget`
    (`actionKind == 0`), also requires `activeWeight == 0` and resets `target.magic := 0` and
    decrements `cfg.targetCount` so the target slot can be cleanly re-proposed. -/
def handleVetoPendingActivation (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let origProp ← AccountView.nextCursor cfg
  let target ← AccountView.nextCursor origProp
  checkRec cfg progId IncentiveConfig.size INC_CFG_MAGIC
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  AccountView.requireNonDup origProp IErr.notGovernance
  let cData := AccountView.dataPtr cfg
  let pData := AccountView.dataPtr origProp
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr origProp)
    (cData + IncentiveConfig.govProgramOff)) IErr.notGovernance
  SolanaM.require ((← AccountView.dataLen origProp) == GovProposal.size) IErr.notGovernance
  SolanaM.require ((← GovProposal.get_magic pData) == GOV_PROP_MAGIC) IErr.notGovernance
  SolanaM.require (← pubkeyEq (pData + GovProposal.realmOff)
    (cData + IncentiveConfig.govRealmOff)) IErr.notGovernance
  SolanaM.require ((← GovProposal.get_passed pData) == 2) IErr.notPassed
  let actionKind ← GovProposal.get_actionKind pData
  let proposalId ← GovProposal.get_proposalId pData
  let epochLen ← IncentiveConfig.get_epochLenSlots cData
  let genesis ← IncentiveConfig.get_genesisSlot cData
  let nowSlot ← getClockSlot
  SolanaM.require (epochLen > 0 && nowSlot >= genesis) IErr.epochNotOpen
  let currentEpoch := (nowSlot - genesis) / epochLen
  if actionKind == 2 then
    let activate ← IncentiveConfig.get_pendingMintActivateEpoch cData
    let propId ← IncentiveConfig.get_pendingMintPropId cData
    SolanaM.require (activate > currentEpoch) IErr.badParams
    SolanaM.require (propId == proposalId) IErr.badParams
    IncentiveConfig.set_pendingMintBps cData 0
    IncentiveConfig.set_pendingMintActivateEpoch cData 0
    IncentiveConfig.set_pendingMintPropId cData 0
  else if actionKind == 0 || actionKind == 1 then
    let tData := AccountView.dataPtr target
    checkRec target progId IncentiveTarget.size INC_TARGET_MAGIC
    SolanaM.require (← AccountView.isWritable target) Err.invalidAccountData
    IncentiveTarget.require_cfg tData (AccountView.keyPtr cfg) IErr.cfgMismatch
    if actionKind == 0 then
      checkPdaKey target progId TAG_INC_TARGET (AccountView.keyPtr cfg)
        (pData + GovProposal.targetKeyOff) 32
    else
      SolanaM.require (← pubkeyEq (AccountView.keyPtr target)
        (pData + GovProposal.targetKeyOff)) IErr.cfgMismatch
    let activate ← IncentiveTarget.get_pendingActivateEpoch tData
    let propId ← IncentiveTarget.get_pendingPropId tData
    SolanaM.require (activate > currentEpoch) IErr.badParams
    SolanaM.require (propId == proposalId) IErr.badParams
    let active ← IncentiveTarget.get_activeWeight tData
    let pending ← IncentiveTarget.get_pendingWeight tData
    let reserve ← IncentiveConfig.get_weightReserve cData
    let oldBound := targetWeightBound active pending activate
    if actionKind == 0 then
      let activeW ← IncentiveTarget.get_activeWeight tData
      let count ← IncentiveConfig.get_targetCount cData
      SolanaM.require (activeW == 0) IErr.badParams
      let newCount ← checkedSub64 count 1 IErr.badParams
      IncentiveTarget.set_magic tData 0
      IncentiveTarget.set_pendingWeight tData 0
      IncentiveTarget.set_pendingActivateEpoch tData 0
      IncentiveTarget.set_pendingPropId tData 0
      IncentiveConfig.set_targetCount cData newCount
    else
      IncentiveTarget.set_pendingWeight tData 0
      IncentiveTarget.set_pendingActivateEpoch tData 0
      IncentiveTarget.set_pendingPropId tData 0
    let rem ← checkedSub64 reserve oldBound IErr.badParams
    let newReserve ← checkedAdd64 rem active
    IncentiveConfig.set_weightReserve cData newReserve
  else
    SolanaM.fail IErr.badParams

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitWithGenesisTargets input
  else if op == 1 then handleInitEpochPool input
  else if op == 2 then handleSubmitReceipt input
  else if op == 3 then handleClaimEpoch input
  else if op == 4 then handleApplyGovProposal input
  else if op == 5 then handleAllocRecord input
  else if op == 6 then handleCloseReceiptCheckpoint input
  else if op == 7 then handleCloseAppliedProposal input
  else if op == 8 then handleVetoPendingActivation input
  else SolanaM.fail IErr.badOp

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.IncentivesModule
