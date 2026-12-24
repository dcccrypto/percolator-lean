import LeanSVM.Verify.PromiseHistory
import Percolator.Governance.Audit.History
import Percolator.Incentives.Impl.Dispatch
import Percolator.Incentives.Audit.Vocabulary
import Percolator.Incentives.Audit.AddTarget
import Percolator.Incentives.Audit.Claim
import Percolator.Incentives.Audit.ApplyRate
import Percolator.Incentives.Audit.ApplyWeight
import Percolator.Incentives.Audit.Submit

/-!
# Percolator.Incentives.Audit.History

Sentences over whole histories of the program.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- Every target, checkpoint, pool and marker is at the one address of its own fields. -/
def RecordsAtTheirAddress : Prop := ∀ (dep : Deployment) (c : Chain), Reached entry dep c → ∀ k : Pubkey,
  let a := c.acctOrEmpty k
  (IsRecord a dep.progId IncentiveTarget.size TARGET →
    let r := IncentiveTarget.readBytes a.data
    AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.targetKey) dep.progId k) ∧
  (IsRecord a dep.progId ReceiptCheckpoint.size CHECKPOINT →
    let r := ReceiptCheckpoint.readBytes a.data
    AtCanonical (u32ToLeBytes seedCheckpoint ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.receiptKey) dep.progId k) ∧
  (IsRecord a dep.progId EpochPool.size POOL →
    let r := EpochPool.readBytes a.data
    AtCanonical (u32ToLeBytes seedPool ++ pubkeyToBytes r.target ++ u64ToLeBytes r.epoch) dep.progId k) ∧
  (IsRecord a dep.progId AppliedProposal.size MARKER →
    let r := AppliedProposal.readBytes a.data
    AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.proposalKey) dep.progId k)

def poolAt (c : Chain) (k : Pubkey) : EpochPool := EpochPool.readBytes (c.acctOrEmpty k).data
def PoolIn (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid EpochPool.size POOL

/-- `k` is still the same pool in `c'`: what it names and may mint is as it was, and what it has minted only grew. -/
def SamePool (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  let a := poolAt c k
  let b := poolAt c' k
  PoolIn c' pid k ∧ b.cfg = a.cfg ∧ b.target = a.target ∧ b.epoch = a.epoch ∧ b.epochMintCap = a.epochMintCap ∧
  a.totalMinted.toNat ≤ b.totalMinted.toNat

/-- No instruction closes a pool or changes what names it or what it may mint. With
`OpenPool.OnlyIf`, a pool opens only in its own epoch, so no vote changes what an opened pool may mint. -/
def PoolsKept : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' → PoolIn c dep.progId k → SamePool dep.progId c c' k

def configAt (c : Chain) (k : Pubkey) : IncentiveConfig := IncentiveConfig.readBytes (c.acctOrEmpty k).data

/-- The weights held back for the targets of a distributor together stay within the config's reserve, and the reserve
within the whole. A target holds back the weight that its record has as in force, or the waiting weight if that is
larger. After a cut has taken force the record still has the old weight until the next weight is applied to the
target, so that much stays held back. -/
def WeightsWithinWhole : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey) (targets : List Pubkey),
  Reached entry dep c → targets.Nodup → IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  (∀ k ∈ targets, IsRecord (c.acctOrEmpty k) dep.progId IncentiveTarget.size TARGET ∧
    (IncentiveTarget.readBytes (c.acctOrEmpty k).data).cfg = cfg) →
  (targets.map fun k =>
      let t := IncentiveTarget.readBytes (c.acctOrEmpty k).data
      reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch).sum ≤ (configAt c cfg).weightReserve.toNat ∧
    (configAt c cfg).weightReserve.toNat ≤ FULL

/-- A distributor's mint rate, the one in force and the one that waits, is never above the whole. -/
def RatesWithinWhole : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Reached entry dep c →
  IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  (configAt c cfg).activeMintBps.toNat ≤ FULL ∧ (configAt c cfg).pendingMintBps.toNat ≤ FULL

/-- A distributor has at most as many targets as it was started for, and never more than 1,024. -/
def TargetsWithinMax : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Reached entry dep c →
  IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  (configAt c cfg).targetCount.toNat ≤ (configAt c cfg).maxTargets.toNat ∧ (configAt c cfg).maxTargets.toNat ≤ 1024

/-- The reserve is exactly what the targets hold: nothing is set aside for a target that is not there. Some targets of
the distributor add up to it, and by `WeightsWithinWhole` none add up to more. -/
def ReserveHeld : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Reached entry dep c →
  IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  ∃ targets : List Pubkey, targets.Nodup ∧
    (∀ k ∈ targets, IsRecord (c.acctOrEmpty k) dep.progId IncentiveTarget.size TARGET ∧
      (IncentiveTarget.readBytes (c.acctOrEmpty k).data).cfg = cfg) ∧
    (targets.map fun k =>
      let t := IncentiveTarget.readBytes (c.acctOrEmpty k).data
      reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch).sum = (configAt c cfg).weightReserve.toNat

/-- The pools of one epoch, over all targets of a distributor, may together mint, and have together minted, at most
what the schedule gives that epoch. A voted rate lowers each pool's cap (`OpenPool.cap`); for the pools of the running
epoch together see `RunningEpochAtItsRate`. With `PoolsKept` no minted amount leaves the sum. -/
def EpochWithinSchedule : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey) (epoch : UInt64)
  (pools : List Pubkey), Reached entry dep c → pools.Nodup →
  (∀ k ∈ pools, PoolIn c dep.progId k ∧ (poolAt c k).cfg = cfg ∧ (poolAt c k).epoch = epoch) →
  (pools.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ scheduled (configAt c cfg) epoch.toNat ∧
  (pools.map fun k => (poolAt c k).totalMinted.toNat).sum ≤ scheduled (configAt c cfg) epoch.toNat

/-- All claims of one epoch, over all targets of a distributor, together mint at most what the schedule gives that
epoch. -/
def ClaimsWithinSchedule : Prop := ∀ (dep : Deployment) (c₀ c' : Chain) (ds : List Claim) (cfg : Pubkey)
  (epoch : UInt64), dep.entrypoint = entry → dep.progId ≠ systemProgId →
  (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) → InRow dep c₀ ds c' →
  (∀ d ∈ ds, d.ok ∧ d.cfg.key = cfg ∧ d.pool.before.epoch = epoch) →
  (ds.map Claim.payout).sum ≤ scheduled (configAt c' cfg) epoch.toNat

/-- All claims of one pool together mint at most what its total says. With `PoolsKept` and `EpochWithinSchedule`: all
payouts of an epoch together stay within its schedule. -/
def ClaimsWithinPool : Prop := ∀ (dep : Deployment) (c₀ c' : Chain) (ds : List Claim) (pool : Pubkey),
  dep.entrypoint = entry → dep.progId ≠ systemProgId → (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) →
  InRow dep c₀ ds c' → (∀ d ∈ ds, d.ok ∧ d.pool.key = pool) →
  (ds.map Claim.payout).sum ≤ (poolAt c' pool).totalMinted.toNat

/-- The pools of the running epoch may together mint, and have minted, at most what the schedule gives it at the rate
in force in it. No vote changes that rate any more, so this holds until the epoch ends. -/
def RunningEpochAtItsRate : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey) (epoch : UInt64)
  (pools : List Pubkey), Reached entry dep c → pools.Nodup →
  (∀ k ∈ pools, PoolIn c dep.progId k ∧ (poolAt c k).cfg = cfg ∧ (poolAt c k).epoch = epoch) →
  epoch.toNat = epochAt (configAt c cfg) c.slot →
  let a := configAt c cfg
  let most := scheduled a epoch.toNat *
    (inForce a.activeMintBps a.pendingMintBps a.pendingMintActivateEpoch epoch.toNat).toNat / FULL
  (pools.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ most ∧
  (pools.map fun k => (poolAt c k).totalMinted.toNat).sum ≤ most

/-- From a reached state in epoch `e` of an active distributor, in every later state the pools of epoch `e` together
may mint, and have minted, at most what the schedule gives `e` at the rate in force in that earlier state. -/
def PastEpochAtItsRate : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg : Pubkey)
  (epoch : UInt64) (pools : List Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' →
  IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  epoch.toNat = epochAt (configAt c cfg) c.slot →
  pools.Nodup →
  (∀ k ∈ pools, PoolIn c' dep.progId k ∧ (poolAt c' k).cfg = cfg ∧ (poolAt c' k).epoch = epoch) →
  let a := configAt c cfg
  let most := scheduled a epoch.toNat *
    (inForce a.activeMintBps a.pendingMintBps a.pendingMintActivateEpoch epoch.toNat).toNat / FULL
  (pools.map fun k => (poolAt c' k).epochMintCap.toNat).sum ≤ most ∧
  (pools.map fun k => (poolAt c' k).totalMinted.toNat).sum ≤ most

/-- What an active distributor was started with never changes: only the rate fields, the number of targets and the
weight held back for them do. So
`scheduled (configAt c k)` is one function for all time. -/
def ScheduleFixed : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' →
  IsRecord (c.acctOrEmpty k) dep.progId IncentiveConfig.size CONFIG →
  let a := configAt c k
  let b := configAt c' k
  IsRecord (c'.acctOrEmpty k) dep.progId IncentiveConfig.size CONFIG ∧
  b = { a with activeMintBps := b.activeMintBps, pendingMintBps := b.pendingMintBps,
               pendingMintActivateEpoch := b.pendingMintActivateEpoch, pendingMintPropId := b.pendingMintPropId,
               targetCount := b.targetCount, weightReserve := b.weightReserve }

def TargetIn (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid IncentiveTarget.size TARGET

/-- `e` is a `VetoAdd` with `k` as its target account. -/
def VetoesTarget (k : Pubkey) (e : TxEntry) : Prop :=
  ∃ ms sg ix calls, e = .ours ms sg ix calls ∧ byteArrayRead ix 0 = 11 ∧ ms[2]?.map TxAccMeta.key = some k

/-- Only `VetoAdd` closes a target. -/
def TargetClosedOnlyByVeto : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' → TargetIn c dep.progId k →
  (∀ e ∈ history, ¬VetoesTarget k e) → TargetIn c' dep.progId k

/-! ### A proposal is used once

A proposal is an account of the governance program that the config names. This program cannot make another program keep
a rule about its accounts, so this is said for Percolator's Governance. With another governance program nothing is
promised here (`Proofs/TargetOnce.lean` says what such a program would have to keep). -/

/-- What `dep` sees of an instruction that is not its own: instructions of strangers, one after another. More than one
is needed because a single stranger takes no lamports from a System account and makes no account, unless it is the
System program. Of a stranger nothing is assumed beyond what Solana enforces for every program. -/
inductive Strangers (dep : Deployment) : Chain → Chain → Prop where
  | nil (c) : Strangers dep c c
  | step {c c' c'' p} (run : EntryStep dep c (.other p) c') (rest : Strangers dep c' c'') : Strangers dep c c''

/-- One instruction in a history in which this program, `inc`, and Percolator's Governance, `gov`, both run, with any
other programs. Neither of the two calls the other. -/
inductive JoinedStep (inc gov : Deployment) : Chain → TxEntry → Chain → Prop where
  | incentives {c c' ms sg data calls} (run : EntryStep inc c (.ours ms sg data calls) c')
      (forGov : Strangers gov c c') : JoinedStep inc gov c (.ours ms sg data calls) c'
  | governance {c c' ms sg data calls} (run : EntryStep gov c (.ours ms sg data calls) c')
      (forInc : Strangers inc c c') : JoinedStep inc gov c (.other gov.progId) c'
  | third {c c' p} (forInc : Strangers inc c c') (forGov : Strangers gov c c') : JoinedStep inc gov c (.other p) c'

/-- `d` is an instruction of this program that succeeded, as a step of such a history. -/
def JoinedRun {op : UInt8} {n : Nat} (inc gov : Deployment) (d : Attempt entry op n) : Prop :=
  d.pid = inc.progId ∧ JoinedStep inc gov d.c (.ours d.metas d.sg d.ix d.calls) d.committed

/-- From `c` to `c'`, an instruction puts the proposal with number `number` into force for the distributor `cfg`: a new
rate, a new weight or a new target. -/
inductive Uses (inc gov : Deployment) (cfg : Pubkey) (number : UInt64) : Chain → Chain → Prop where
  | rate (d : ApplyRate) (run : JoinedRun inc gov d) (of : d.cfg.key = cfg)
      (names : d.cfg.before.govProgram = gov.progId) (is : d.prop.before.proposalId = number) :
      Uses inc gov cfg number d.c d.committed
  | weight (d : ApplyWeight) (run : JoinedRun inc gov d) (of : d.cfg.key = cfg)
      (names : d.cfg.before.govProgram = gov.progId) (is : d.prop.before.proposalId = number) :
      Uses inc gov cfg number d.c d.committed
  | target (d : AddTarget) (run : JoinedRun inc gov d) (of : d.cfg.key = cfg)
      (names : d.cfg.before.govProgram = gov.progId) (is : d.prop.before.proposalId = number) :
      Uses inc gov cfg number d.c d.committed

/-- A distributor puts a proposal into force at most once, ever: not twice by one op or by two, also after the mark or
the target is closed, over any history of both programs and any others.

The number is enough to name a proposal: the config names one realm, and Governance gives a number only once in a realm
(`OneProposalPerNumber` in Percolator/Governance/Audit/History.lean).

A target that was added is taken back like this. While its weight has not started, the realm vetoes the proposal that
added it (Governance's `VetoProposal` marks that same proposal as vetoed). Then anyone sends `VetoAdd` with that
proposal: the target account closes and its rent goes back to who paid. A new proposal can add the same key again. -/
def ProposalUsedOnce : Prop := ∀ (inc gov : Deployment) (cfg : Pubkey) (number : UInt64) (c₁ c₁' c₂ c₂' : Chain)
  (between : List TxEntry), Reached entry inc c₁ → Percolator.Governance.Audit.OnChain gov c₁ →
  Uses inc gov cfg number c₁ c₁' → Uses inc gov cfg number c₂ c₂' →
  HistoryPath (JoinedStep inc gov) c₁' between c₂ → False

/-- No slot of a receipt is rewarded twice by a distributor, also after the checkpoint is closed and opened again:
the slots that a later submission counts begin where an earlier one ended, or later. -/
def NoSlotTwice : Prop := ∀ (dep : Deployment) (d₁ d₂ : Submit), Later dep d₁ d₂ →
  d₁.cfg.key = d₂.cfg.key → d₁.receipt.key = d₂.receipt.key → 0 < d₁.added → d₁.to ≤ d₂.from

/-- A distributor lets no checkpoint claim an epoch twice, also after it is closed and opened again. -/
def NoClaimTwice : Prop := ∀ (dep : Deployment) (d₁ d₂ : Claim), Later dep d₁ d₂ →
  d₁.cfg.key = d₂.cfg.key → d₁.chk.key = d₂.chk.key → d₁.chk.before.lastEpoch = d₂.chk.before.lastEpoch → False

/-- No pool has minted more than its cap. -/
def PoolWithinCap : Prop := ∀ (dep : Deployment) (c : Chain) (k : Pubkey), Reached entry dep c →
  PoolIn c dep.progId k → (poolAt c k).totalMinted.toNat ≤ (poolAt c k).epochMintCap.toNat

def checkpointAt (c : Chain) (k : Pubkey) : ReceiptCheckpoint := ReceiptCheckpoint.readBytes (c.acctOrEmpty k).data

/-- Whoever scored and has not claimed is never short: at any time, what is left of a pool's cap covers the payout of
every unclaimed checkpoint of that pool, and if it has a score then the pool's total is not 0. So of what
`Claim.Allowed` asks, the pool's side is met; see `Claim.Works` for the rest. -/
def ClaimNeverShort : Prop := ∀ (dep : Deployment) (c : Chain) (pool chk : Pubkey), Reached entry dep c →
  PoolIn c dep.progId pool → IsRecord (c.acctOrEmpty chk) dep.progId ReceiptCheckpoint.size CHECKPOINT →
  let p := poolAt c pool
  let k := checkpointAt c chk
  k.cfg = p.cfg → k.target = p.target → k.lastEpoch = p.epoch → k.hasClaimed = 0 →
  p.totalMinted.toNat + k.epochScore.toNat * p.epochMintCap.toNat / p.totalScore.toNat ≤ p.epochMintCap.toNat ∧
  (0 < k.epochScore.toNat → 0 < p.totalScore.toNat ∧ 0 < p.epochMintCap.toNat ∧
    p.epochMintCap.toNat ≤ (configAt c p.cfg).terminalEpochMint.toNat)

/-- All unclaimed scores of one pool fit together: in its total, and their shares of its cap in what is left. -/
def UnclaimedScoresFit : Prop := ∀ (dep : Deployment) (c : Chain) (pool : Pubkey) (chks : List Pubkey),
  Reached entry dep c → PoolIn c dep.progId pool → chks.Nodup →
  let p := poolAt c pool
  (∀ k ∈ chks, IsRecord (c.acctOrEmpty k) dep.progId ReceiptCheckpoint.size CHECKPOINT ∧
    (checkpointAt c k).cfg = p.cfg ∧ (checkpointAt c k).target = p.target ∧
    (checkpointAt c k).lastEpoch = p.epoch ∧ (checkpointAt c k).hasClaimed = 0) →
  let scores := (chks.map fun k => (checkpointAt c k).epochScore.toNat).sum
  scores ≤ p.totalScore.toNat ∧
  p.totalMinted.toNat * p.totalScore.toNat + scores * p.epochMintCap.toNat ≤
    p.totalScore.toNat * p.epochMintCap.toNat

/-- A pool exists only once the schedule has started, is never of an epoch that has not started, and has minted
nothing before its claims open. -/
def PoolNotEarly : Prop := ∀ (dep : Deployment) (c : Chain) (pool : Pubkey), Reached entry dep c →
  PoolIn c dep.progId pool →
  let p := poolAt c pool
  let a := configAt c p.cfg
  a.genesisSlot.toNat ≤ c.slot.toNat ∧ p.epoch.toNat ≤ epochAt a c.slot ∧
    (c.slot.toNat < claimOpen a p.epoch.toNat → p.totalMinted.toNat = 0)

/-- Empty data and every first byte from 14 up are refused, whatever the accounts. -/
def UnknownRefused : Prop := ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
  (st post : SvmState), AgaveTxBounds c ms sg ix → st.mem = (serializeTx c ms sg ix pid).mem →
  ix.size = 0 ∨ 14 ≤ (byteArrayRead ix 0).toNat → entry ACC_MEM_LO st ≠ .ok () post

/-- Waiting never costs a claim: whoever has points in a pool whose epoch is over gets the payout, if the token
program accepts the mint and the destination. The premises name the accounts and the records of the request; of the
amounts, only that the owner has points. -/
def IncWaitClaimLiveness : Prop := ∀ (dep : Deployment) (d : Claim), Reached entry dep d.c → d.pid = dep.progId →
  let c := d.cfg.before
  let p := d.pool.before
  let k := d.chk.before
  d.Distinct → d.metas.length = 8 → d.ix.size = 1 → d.owner.signed → d.pool.writable → d.chk.writable →
  d.mint.writable → d.dest.writable → d.token.key = splTokenProgId → d.mint.key = c.mint →
  AtCanonical (u32ToLeBytes seedMint ++ pubkeyToBytes d.cfg.key) d.pid d.auth.key →
  IsRecord d.cfg.old d.pid IncentiveConfig.size CONFIG → IsRecord d.pool.old d.pid EpochPool.size POOL →
  IsRecord d.chk.old d.pid ReceiptCheckpoint.size CHECKPOINT →
  p.cfg = d.cfg.key → k.cfg = d.cfg.key → p.target = k.target → k.owner = d.owner.key → k.lastEpoch = p.epoch →
  k.hasClaimed = 0 → 0 < k.epochScore.toNat → claimOpen c p.epoch.toNat ≤ d.c.slot.toNat →
  d.mint.old.executable = false → d.dest.old.executable = false → d.TokensReady → d.ok

end Percolator.Incentives
