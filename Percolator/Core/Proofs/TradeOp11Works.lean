import Percolator.Core.Proofs.TradeOp11Example
import Percolator.Core.Proofs.TradeSignedWorks

/-!
# Op 11: sentences 16 and 17 are about something

Both say that a call succeeds if a list of things holds. All that 17 asks holds of the call of `TradeOp11Chain`, and all
that 16 asks holds of `atMark`, on the same chain.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp11.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs.TradeExamples

theorem fit : ∀ f ∈ trade.fills, f.Fits trade.c := by
  unfold Fill.Fits Young
  decide +kernel

theorem ready : ∀ p ∈ [key 20, key 21], Ready trade.c p trade.fills := by
  unfold Ready Fresh
  decide +kernel

theorem afford : ∀ p ∈ [key 20, key 21], Affords trade.c (key 20) (key 21) p trade.fills := by
  unfold Affords NeedsInitial Fill.Outside Priced Young
  decide +kernel

theorem places : ∀ p ∈ [key 20, key 21], EightPlaces trade.c p (trade.fills.map (·.market)) := by
  unfold EightPlaces
  decide +kernel

theorem setup : ConstructiveChainAuto.LocalTxSetup trade.c trade.metas trade.sg trade.ix trade.pid :=
  ⟨by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

/-- Everything that `TradingWorks` assumes holds of this call. -/
theorem assumed : trade.Allowed ∧ Sane trade.c trade.pid trade.dex.key ∧
    VaultCovers trade.c trade.pid trade.dex.key (key 14) ∧
    ConstructiveChainAuto.LocalTxSetup trade.c trade.metas trade.sg trade.ix trade.pid ∧
    CanTrade trade.c trade.buyer.key trade.seller.key trade.fills :=
  ⟨Proofs.TradeSignedDone.onlyIf trade happened, sane, covered, setup, fit, by decide +kernel,
    by decide +kernel, fun p m => ⟨ready p m, afford p m, places p m⟩⟩

/-- The buyer, who is short 1 in market A, buys 1 at the mark from the seller, who is long 1. The buyer has 8 of cash,
and the maintenance margins are 10. -/
def atMark : Call where
  c := chain
  pid := key 1
  sg := signers
  ix := ⟨⟨[IxOp.trade] ++ order 0 1000000 0 ++ order 0 0 0 ++ order 0 0 0⟩⟩
  metas := metas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem atMark_fills : atMark.fills = [⟨key 11, key 20, key 21, 1000000, 0, false, false⟩] := by rfl

theorem below : cash atMark.c atMark.buyer.key < (portfolioAt atMark.c atMark.buyer.key).totalMm.toNat := by
  decide +kernel

theorem only_reduces : ∀ f ∈ atMark.fills, f.price = 0 ∧ (f.qty : Int) ≤ -position atMark.c f.buyer f.market ∧
    (f.qty : Int) ≤ position atMark.c f.seller f.market := by
  rw [atMark_fills]
  decide +kernel

theorem atMark_setup :
    ConstructiveChainAuto.LocalTxSetup atMark.c atMark.metas atMark.sg atMark.ix atMark.pid :=
  ⟨by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

theorem keys_are (t : Call) : t.keys = (t.metas.drop 5).map (·.key) := List.map_map

/-- A call with the accounts of another call, and data that is long enough, meets `Accounts` as that one does. -/
theorem same_accounts {u : Call} (is : u.Accounts) (t : Call) (chain_ : t.c = u.c) (program : t.pid = u.pid)
    (signs : t.sg = u.sg) (passed : t.metas = u.metas) (size : 1 + 18 * t.markets.length ≤ t.ix.size) :
    t.Accounts := by
  obtain ⟨a, b, c, d, e, f, -, real, first, second, s1, o1, s2, o2, listed⟩ := is
  rw [keys_are] at c listed
  change (portfolioAt u.c u.buyer.key).owner = _ at o1
  change (portfolioAt u.c u.seller.key).owner = _ at o2
  have writes : ∀ m ∈ u.metas.drop 5, metaIsWritable u.metas m.key = true := fun m mem =>
    f _ (List.mem_map_of_mem mem)
  cases t
  cases u
  dsimp only at chain_ program signs passed
  subst chain_ program signs passed
  refine ⟨a, b, (keys_are _).symm ▸ c, d, e, fun m mem => ?_, size, real, first, second, s1, ?_, s2, ?_,
    (keys_are _).symm ▸ listed⟩
  rotate_left
  · change (portfolioAt _ _).owner = _
    exact o1
  · change (portfolioAt _ _).owner = _
    exact o2
  obtain ⟨x, held, rfl⟩ := List.mem_map.mp mem
  exact writes x held

theorem atMark_ready : ∀ p ∈ [key 20, key 21], Ready chain p [⟨key 11, key 20, key 21, 1000000, 0, false, false⟩] := by
  unfold Ready Fresh
  decide +kernel

theorem atMark_places : ∀ p ∈ [key 20, key 21], EightPlaces chain p [key 11] := by
  unfold EightPlaces
  decide +kernel

theorem atMark_priced : ∀ p ∈ [key 20, key 21], Priced chain p := by
  unfold Priced Young
  decide +kernel

theorem atMark_allowed : atMark.Allowed := by
  have good := (Proofs.TradeSignedDone.onlyIf trade happened).1
  refine ⟨same_accounts good atMark rfl rfl rfl rfl (by decide +kernel), ?_⟩
  rw [atMark_fills]
  refine ⟨by decide, ?_, ?_⟩
  · unfold Fill.Fits Young
    decide +kernel
  · exact fun p mem => ⟨atMark_ready p mem, atMark_places p mem, fun _ => atMark_priced p mem⟩

theorem atMark_happened : atMark.Happened :=
  ⟨Proofs.TradeSignedWorks.reducingAtTheMarkWorks atMark (key 14) atMark_allowed sane covered atMark_setup only_reduces,
    sane, happened.2.2⟩

theorem _root_.Percolator.Core.Audit.TradeOp11.promisesNV : PromisesNV :=
  ⟨fun part hp => ⟨trade, happened, parts part hp⟩, ⟨trade, happened, onlyReduces⟩,
    ⟨trade, happened, twoMarkets⟩, ⟨trade, happened, opens, exact_⟩, atMark, key 14, atMark_happened, covered,
    atMark_setup, by rw [atMark_fills]; exact List.cons_ne_nil _ _, below, only_reduces⟩

end Percolator.Core.Audit.TradeOp11.Example
