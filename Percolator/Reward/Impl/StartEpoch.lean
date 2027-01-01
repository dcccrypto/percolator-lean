import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DispatchRows
import Percolator.Reward.Impl.Market

/-!
# Percolator.Reward.Impl.StartEpoch

Op 1 `StartEpoch`, as one declared handler. The pot is what the quote vault holds beyond what is owed to bidders, so
only money that has arrived is sold, and all fees must have: while the market still owes this reward something no epoch
opens, so nobody picks which fees are in the pot on which the rate moves. No other program is called.
-/

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator Percolator.Reward
open LeanSVM.Verify (Query Pubkey splTokenProgId)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite

accounts Start := config, epoch, market, authority, quoteVault, token

structure StartRead where
  /-- What the quote vault holds. -/
  held : UInt64
  /-- What bidders are still owed of it. -/
  pending : UInt64
  /-- `MarketRead.over`. -/
  over : Bool
  minBatch : UInt64
  rate : UInt64
  slots : UInt64
  previous : UInt64
  configKey : Pubkey
  epochKey : Pubkey

structure StartPlan where
  pot : UInt64
  virtBids : UInt64
  epochId : UInt64
  endSlot : UInt64

open Start LeanSVM.Verify.Query in
@[inline] def startRead : Query (Fin 6) 1 StartRead := do
  check ((← word config Rec.Reward.activeQuoteOff) == 0) RErr.epochActive
  check (← same (.account market) (.field config Rec.Reward.marketOff)) RErr.mktMismatch
  check (← same (.account quoteVault) (.field config Rec.Reward.quoteVaultOff)) RErr.vaultMismatch
  check (LeanSVM.Verify.DslArith.pubkeyEq4 (← readKey token) splTokenProgId) PErr.invalidTokenProg
  let m ← marketRead config market authority
  check (m.accrued == 0) RErr.notCollected
  return { over := m.over
           held := ← word quoteVault 64
           pending := ← word config Rec.Reward.pendingClaimsOff
           minBatch := ← word config Rec.Reward.minBatchOff
           rate := ← word config Rec.Reward.rateOff
           slots := ← word config Rec.Reward.epochSlotsOff
           previous := ← word config Rec.Reward.activeEpochIdOff
           configKey := ← readKey config
           epochKey := ← readKey epoch }

open LeanSVM.Verify.Query in
/-- The pot is all the money that nobody is owed, unless the reserve bid for it would pass `MAX_VIRT_BIDS`: the excess
    waits for a later epoch. A market that is over gives its last small pot to the first bid. -/
@[inline] def startPlan (a : StartRead) (slot : UInt64) : Scalar StartPlan := do
  let total ← Scalar.sub a.held a.pending
  Scalar.require (total > 0 && (total >= a.minBatch || a.over)) RErr.belowMinBatch
  let dust := a.over && (total < a.minBatch || total == 1)
  let cap ← Scalar.ite (dust || a.rate < 250000) (Scalar.pure total) (Scalar.mulDiv MAX_VIRT_BIDS 1000000 a.rate)
  let pot ← Scalar.min total cap
  Scalar.require (pot > 0) PErr.invalidParams
  let floor ← Scalar.mulDiv pot a.rate 1000000
  let virtBids := if dust then 0 else if floor * 1000000 == pot * a.rate then floor else floor + 1
  let endSlot ← Scalar.add slot a.slots
  let epochId ← Scalar.add a.previous 1
  return { pot, virtBids, epochId, endSlot }

@[inline] def startConfigWrites (a : StartRead) (b : StartPlan) : Writes :=
  .putPubkey Rec.Reward.activeEpochAccOff a.epochKey <| .put Rec.Reward.activeEpochIdOff b.epochId <|
  .put Rec.Reward.activeQuoteOff b.pot .nil

/-- The epoch record, written whole: every word of its 96 bytes. -/
@[inline] def startEpochWrites (a : StartRead) (slot : UInt64) (b : StartPlan) : Writes :=
  .put 0 MAGIC_EPOCH.toUInt64 <| .putPubkey Rec.Epoch.cfgOff a.configKey <|
  .put Rec.Epoch.epochIdOff b.epochId <| .put Rec.Epoch.potOff b.pot <| .put Rec.Epoch.virtBidsOff b.virtBids <|
  .put Rec.Epoch.totalBidsOff 0 <| .put Rec.Epoch.quotePaidOff 0 <| .put Rec.Epoch.startSlotOff slot <|
  .put Rec.Epoch.endSlotOff b.endSlot .nil

/-- The claim address `["rewc", config]`, canonical: a market is this reward's only if it pays it. -/
def startAuthority : PdaCheck (Fin 6) :=
  { tag := TAG_REW_CLAIM, seed1 := .account Start.config, account := Start.authority, err := RErr.recipientBad }

open Start in
/-- Op 1 (`StartEpoch`), open to anyone. Ix data: `[1]`. -/
@[inline] def startEpoch (_signer : PdaSigner (Fin 6)) (_now : UInt64) :
    LeanSVM.Verify.Handler 2 (Fin 6) 1 StartRead StartPlan where
  targets := fun i => if i = 0 then config else epoch
  specs := [
    (config, { writable := true, owner := .program, minSize := Rec.Reward.size, exactSize := some Rec.Reward.size,
               tag := some (0, MAGIC_REWARD), errTag := PErr.invalidMagic }),
    (epoch, { signer := true, writable := true, owner := .program, minSize := Rec.Epoch.size,
              exactSize := some Rec.Epoch.size, tag := some (0, 0), errTag := Err.accountAlreadyInitialized }),
    (quoteVault, { owner := .account token, minSize := 165 })]
  distinct := [(config, epoch)]
  errAlias := PErr.aliasedAccounts
  read := startRead
  compute := startPlan
  fields := fun i a slot b => if i = 0 then startConfigWrites a b else startEpochWrites a slot b
  event := fun _ _ b => ⟨EVT_EPOCH_START, b.epochId, b.pot, b.virtBids, b.endSlot⟩

def handleStartEpoch (input : Ptr) : SolanaM Unit := do
  unroll_entry (LeanSVM.Verify.Handler.entryPda startAuthority startEpoch PErr.aliasedAccounts (input := input))

/-- Op 1 takes exactly its six accounts. -/
def startEpochEntry : Ptr → SolanaM Unit := LeanSVM.Verify.CheckedDispatch.exactly Start.count handleStartEpoch

end Percolator.Reward.Handlers
