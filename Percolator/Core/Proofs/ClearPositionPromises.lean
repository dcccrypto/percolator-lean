import Percolator.Core.Proofs.ClearPositionFacts

/-! # Proofs of the promises in `Audit/ClearPosition.lean` -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition

theorem mem_positions {c : Chain} {p : Pubkey} {x : Rec.Leg} :
    x ∈ positions c p ↔ ∃ j < 8, positionIn (c.acctOrEmpty p).data j = x ∧ x.active ≠ 0 := by
  unfold positions
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j, hj, e⟩, a⟩
    exact ⟨j, hj, e, a⟩
  · rintro ⟨j, hj, e, a⟩
    exact ⟨⟨j, hj, e⟩, a⟩

/-- Two places in use with the same market number are the same place. -/
theorem one_place {c : Chain} {p : Pubkey} (once : ((positions c p).map (·.marketId)).Nodup) {i j : Nat}
    (hi : i < 8) (hj : j < 8) (ai : (positionIn (c.acctOrEmpty p).data i).active ≠ 0)
    (aj : (positionIn (c.acctOrEmpty p).data j).active ≠ 0)
    (e : (positionIn (c.acctOrEmpty p).data i).marketId = (positionIn (c.acctOrEmpty p).data j).marketId) : i = j := by
  unfold positions at once
  rw [List.Nodup, List.pairwise_map, List.pairwise_filter, List.pairwise_map, List.pairwise_iff_getElem] at once
  simp only [List.length_range, List.getElem_range, decide_eq_true_eq] at once
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd e (once i j hi hj h ai aj)
  · exact h
  · exact absurd e.symm (once j i hj hi h aj ai)

variable {r : Call} {i : Nat} {l : Rec.Leg} {n' : Numbers}

theorem Facts.member (f : Facts r i l n') : l ∈ positions r.c r.pfl.key :=
  mem_positions.mpr ⟨i, f.small, f.here, f.used⟩

theorem Facts.isMarket (f : Facts r i l n') : MarketOf r.c r.pid r.dex r.mkt.key := by
  have := ((f.sane.2.1 r.pfl.key f.ours).2.2.2 l f.member).1
  rwa [f.market] at this

/-- Sentence 1. -/
theorem only_dead (f : Facts r i l n') : MayBeClosed r l := by
  refine ⟨f.data, f.isMarket, f.member, f.market, f.open_, f.settled, ?_⟩
  · rcases f.status with s | s
    · refine .inr ⟨s, f.reason.resolve_left fun w => ?_⟩
      rw [s] at w
      exact absurd w (by decide)
    · exact .inl s

theorem header_eq (f : Facts r i l n') : r.h' = { r.h with
    capital := n'.free, totalLockedMm := n'.locked, totalMm := n'.mm, totalIm := n'.im } := f.newHeader

/-- Sentence 2. -/
theorem money_free (f : Facts r i l n') : MyMoneyIsFree r l := by
  have h := header_eq f
  have small := f.small
  obtain ⟨others, stays, gone⟩ := f.places
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [h]
    exact f.closed.free
  · unfold OnlySums
    rw [h]
  · have once := (f.sane.2.1 r.pfl.key f.ours).2.2.1
    have at_i (h : l.posPnl ≠ 0) : (flatOf l).active ≠ 0 := f.used
    constructor
    · intro member
      obtain ⟨j, hj, e, a⟩ := mem_positions.mp member
      by_cases ne : j = i
      · subst ne
        by_cases gain : l.posPnl = 0
        · exact absurd (e.symm.trans (gone gain) ▸ rfl) a
        · exact .inr ⟨e.symm.trans (stays gain), UInt64.pos_iff_ne_zero.mpr gain⟩
      · rw [others j hj ne] at e
        refine .inl ⟨mem_positions.mpr ⟨j, hj, e, a⟩, fun same => ne ?_⟩
        refine one_place once hj small (e ▸ a) (f.here ▸ f.used) ?_
        rw [e, f.here, same]
    · rintro (⟨member, other⟩ | ⟨rfl, gain⟩)
      · obtain ⟨j, hj, e, a⟩ := mem_positions.mp member
        have ne : j ≠ i := fun same => other (by rw [← e, same, f.here])
        exact mem_positions.mpr ⟨j, hj, (others j hj ne).trans e, a⟩
      · exact mem_positions.mpr ⟨i, small, stays (UInt64.pos_iff_ne_zero.mp gain), f.used⟩

theorem market_eq (f : Facts r i l n') : r.m' = if l.side = SIDE_LONG
    then { r.m with oiLong := n'.contracts, oiShort := n'.others, rawBasisLong := n'.units,
                    activeLegs := n'.openPositions }
    else { r.m with oiShort := n'.contracts, oiLong := n'.others, rawBasisShort := n'.units,
                    activeLegs := n'.openPositions } := f.newMarket

/-- Sentence 3. -/
theorem others_keep (f : Facts r i l n') : OthersKeepTheirs r l := by
  have c := f.closed
  have m := market_eq f
  have gone : held (mineOf l r.m (byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (136 + i * 96)))
      (numbersOf l r.m r.h) = contracts l r.m := rfl
  have h1 := c.contracts
  have h4 := c.others
  rw [gone] at h1 h4
  have h2 := c.units
  have h3 := c.openPositions
  unfold OthersKeepTheirs
  by_cases s : l.side = SIDE_LONG
  · simp only [numbersOf, mineOf, sideContracts, sideUnits, s, beq_iff_eq, ↓reduceIte] at h1 h2 h3 h4 m ⊢
    rw [m]
    exact ⟨rfl, h3, h1, h2, h4, rfl⟩
  · simp only [numbersOf, mineOf, sideContracts, sideUnits, s, beq_iff_eq, ↓reduceIte] at h1 h2 h3 h4 m ⊢
    rw [m]
    exact ⟨rfl, h3, h1, h2, h4, rfl⟩

end Percolator.Core.Proofs.ClearPosition
