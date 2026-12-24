import Percolator.Core.Proofs.TradeOp23Example
import Percolator.Core.Proofs.TradeWithMatcherPage

/-!
# Op 23: the example meets everything that sentence 18 asks for

The matcher of `TradeOp23Chain` accepts the call and leaves a good answer that both can trade, and the vault covers what
the DEX owes. The sentences of `PromisesNV` are put together here.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp23.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs.TradeExamples (key)
open Percolator.Core.Proofs.KernelRecords

theorem allowed : trade.Allowed := Percolator.Core.Proofs.TradeWithMatcherPage.onlyIf trade happened

theorem setup : LocalTxSetup trade.c trade.metas trade.sg trade.ix trade.pid :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### The vault -/

theorem owed_none {k : Pubkey} (no : k ∉ ours) : owedBy chain (key 1) (key 10) k = 0 := by
  unfold owedBy
  dsimp only
  rw [ite_eq_right fun is => no (of_owner is.1), ite_eq_right fun is => no (of_owner is.1)]

theorem owed_ours (ks : List Pubkey) : owedByAll chain (key 1) (key 10) ks =
    owedByAll chain (key 1) (key 10) (ks.filter (· ∈ ours)) := by
  unfold owedByAll
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases mine : k ∈ ours
    · simp only [List.filter_cons, mine, decide_true, ite_true, List.map_cons, List.sum_cons]
    · simp only [List.filter_cons, mine, decide_false, Bool.false_eq_true, ite_false, owed_none mine, Nat.zero_add]

theorem funded : owedByAll chain (key 1) (key 10) ours ≤ tokens chain (key 60) := by
  change (ours.map fun k => owedBy chain (key 1) (key 10) k).sum ≤ tokens chain (key 60)
  kernel_facts [owedBy, tokens, ChainAcct.splAmount]

theorem covers : VaultCovers chain (key 1) (key 10) (key 60) := fun ks once_ => by
  rw [owed_ours]
  refine Nat.le_trans (fewer (once_.filter _) fun k mem => ?_) funded
  exact of_decide_eq_true (List.mem_filter.mp mem).2

/-! ### The answer -/

theorem fits : ∀ f ∈ fills, f.Fits chain := by
  kernel_facts [Fill.Fits, Young, Fill.m, position, legsIn, Fill.mark, Fill.far, Fill.bothClose,
    Fill.bothOpen, Fill.handedOver]

theorem ready : ∀ p ∈ [key 50, key 51], Ready chain p fills := by
  kernel_facts [Ready, Fresh, Fill.debt, Fill.loss, Fill.result, Fill.m, unpaid, legsIn, index, mm, im,
    marginNeeded]

theorem priced : ∀ p ∈ [key 50, key 51], Priced chain p := by
  kernel_facts [Priced, Young]

/-! What each of the two pays and needs. One fact for each trader and sum: the kernel reads every account anew. -/

def others (p : Pubkey) : List Rec.Leg := (positions chain p).filter (·.market ∉ fills.map (·.market))
def here (p : Pubkey) : List Rec.Leg := (positions chain p).filter (·.market ∈ fills.map (·.market))
def lost (p : Pubkey) : Int := (fills.map (·.loss chain p)).sum + (fills.map (·.cost chain p)).sum
def margins (p : Pubkey) (bps : Rec.Market → UInt64) : Int :=
  (fills.map fun f => marginOf (f.m chain) (f.sizeAfter chain p) (bps (f.m chain))).sum
def otherCredit (p : Pubkey) : Nat := ((others p).map fun l =>
  share (marketAt chain l.market) l.posPnl.toNat (marketAt chain l.market).totalPosPnl.toNat).sum
def tradedCredit (p : Pubkey) : Nat := (fills.map fun f => share (f.m chain) (f.gain chain p)
  ((f.m chain).totalPosPnl.toNat - unpaid chain (key 50) f.market - unpaid chain (key 51) f.market +
    f.gain chain (key 50) + f.gain chain (key 51)).toNat).sum

theorem locks : ∀ p ∈ [key 50, key 51], ∀ l ∈ others p, l.lockedMm = l.cachedMm := by
  kernel_facts [lost, others, here, margins, otherCredit, tradedCredit, cash, share, unpaid, position, legsIn,
    marginOf, cushion, im, Fill.m, Fill.loss, Fill.gain, Fill.result, Fill.cost, Fill.fee, Fill.adds, Fill.priceDiff,
    Fill.bothClose, Fill.handedOver, Fill.bothOpen, Fill.mark, Fill.far, Fill.sizeAfter]

theorem initial_taker : lost (key 50) + ((others (key 50)).map fun l => im l (marketAt chain l.market)).sum +
    margins (key 50) (·.imBps) ≤ cash chain (key 50) + otherCredit (key 50) + tradedCredit (key 50) := by
  kernel_facts [lost, others, here, margins, otherCredit, tradedCredit, cash, share, unpaid, position, legsIn,
    marginOf, cushion, im, Fill.m, Fill.loss, Fill.gain, Fill.result, Fill.cost, Fill.fee, Fill.adds, Fill.priceDiff,
    Fill.bothClose, Fill.handedOver, Fill.bothOpen, Fill.mark, Fill.far, Fill.sizeAfter]

theorem initial_maker : lost (key 51) + ((others (key 51)).map fun l => im l (marketAt chain l.market)).sum +
    margins (key 51) (·.imBps) ≤ cash chain (key 51) + otherCredit (key 51) + tradedCredit (key 51) := by
  kernel_facts [lost, others, here, margins, otherCredit, tradedCredit, cash, share, unpaid, position, legsIn,
    marginOf, cushion, im, Fill.m, Fill.loss, Fill.gain, Fill.result, Fill.cost, Fill.fee, Fill.adds, Fill.priceDiff,
    Fill.bothClose, Fill.handedOver, Fill.bothOpen, Fill.mark, Fill.far, Fill.sizeAfter]

theorem maintenance_taker : lost (key 50) + margins (key 50) (·.mmBps) ≤
    (portfolioAt chain (key 50)).capital.toNat + ((here (key 50)).map (·.lockedMm.toNat)).sum := by
  kernel_facts [lost, others, here, margins, otherCredit, tradedCredit, cash, share, unpaid, position, legsIn,
    marginOf, cushion, im, Fill.m, Fill.loss, Fill.gain, Fill.result, Fill.cost, Fill.fee, Fill.adds, Fill.priceDiff,
    Fill.bothClose, Fill.handedOver, Fill.bothOpen, Fill.mark, Fill.far, Fill.sizeAfter]

theorem maintenance_maker : lost (key 51) + margins (key 51) (·.mmBps) ≤
    (portfolioAt chain (key 51)).capital.toNat + ((here (key 51)).map (·.lockedMm.toNat)).sum := by
  kernel_facts [lost, others, here, margins, otherCredit, tradedCredit, cash, share, unpaid, position, legsIn,
    marginOf, cushion, im, Fill.m, Fill.loss, Fill.gain, Fill.result, Fill.cost, Fill.fee, Fill.adds, Fill.priceDiff,
    Fill.bothClose, Fill.handedOver, Fill.bothOpen, Fill.mark, Fill.far, Fill.sizeAfter]

theorem affords : ∀ p ∈ [key 50, key 51], Affords chain (key 50) (key 51) p fills := by
  intro p mem _
  refine ⟨priced p mem, locks p mem, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨fun _ => initial_taker, maintenance_taker⟩
  · exact ⟨fun _ => initial_maker, maintenance_maker⟩

theorem canTrade : CanTrade chain (key 50) (key 51) fills :=
  ⟨fits, by
    kernel_facts [cash, Fill.m, Fill.priceDiff, Fill.fee, Fill.adds, Fill.bothClose, Fill.handedOver, Fill.bothOpen,
      position, legsIn, Fill.mark, Fill.far], by kernel_facts [Fill.m], fun p mem => ⟨ready p mem, affords p mem, by
    revert p
    kernel_facts⟩⟩

theorem answers : MatcherAnswers trade.cpi trade.c trade.matcher.key trade.ctx.key trade.taker.key trade.maker.key
    trade.instructions.key trade.orders := by
  refine ⟨ctx_writable.2, accepts _, fun c₂ after => ?_⟩
  obtain ⟨lamports, -, holds⟩ := left after
  have good := Percolator.Core.Proofs.TradeWithMatcherPage.onlyGoodAnswers trade happened
  rw [ctx_after] at good
  change (c₂.acctOrEmpty (key 41)).lamports ≠ 0 ∧ Answered _ _ _ _ (c₂.acctOrEmpty (key 41)).data ∧
    WithinLimits _ (c₂.acctOrEmpty (key 41)).data ∧ CanTrade _ _ _ (fillsAt _ _ _ (c₂.acctOrEmpty (key 41)).data)
  rw [lamports, holds]
  exact ⟨by decide, good.1, good.2, canTrade⟩

theorem promisesNV : PromisesNV :=
  ⟨⟨trade, happened, fills_are.symm ▸ closes⟩, ⟨trade, happened, onlyReduces⟩,
    ⟨trade, happened, fills_are.symm ▸ opens, exact_⟩, trade, key 60, allowed, sane,
      by decide +kernel, covers, setup, answers⟩

end Percolator.Core.Audit.TradeOp23.Example

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Audit.TradeOp23.Example."
