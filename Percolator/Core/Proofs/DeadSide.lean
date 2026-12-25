import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.Share

/-! # A side without contracts

When the closing of a broke position takes all contracts, the holders on the OTHER side keep units that are worth
nothing. It stays such a side, and the market active, also when one of them is broke and closed. `clearDeadLeg`
closes them, for anybody (`ClearPosition.MayBeClosed`, `ItWorks`: proved in `ClearPositionWorks`). While one
unit is left, a fill cannot add on that side (`dead_side_takes_nothing`), so the market takes no new position: every
new contract has two sides. The last clearing leaves
none (`nobody_left`), and then adding works again (`empty_side_opens`). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadSide
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.ClearPosition
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Positions
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeSides (move)

theorem dead_side_takes_nothing (s s' : Side) (had held removes adds taken added : UInt64)
    (none : s.contracts = 0) (dead : s.units ≠ 0) (some : adds ≠ 0) :
    (move s had held removes adds).eval ≠ .ok (s', taken, added) := by
  intro h
  simp only [move, Scalar.eval_ok_bind] at h
  obtain ⟨d, plus, -⟩ := h
  rw [Scalar.eval_ite] at plus
  have no : ¬ (adds = 0 ∨ s.units = s.contracts) := fun c => c.elim some fun e => dead (e.trans none)
  simp only [no, decide_false, Bool.false_eq_true, ↓reduceIte] at plus
  have pos := (mulDivFloor_exact plus).1
  rw [none] at pos
  exact Nat.lt_irrefl 0 pos

theorem empty_side_opens (s : Side) (adds : UInt64) (none : s.contracts = 0) (empty : s.units = 0)
    (fits : adds ≤ MAX_RAW) :
    (move s 0 0 0 adds).eval = .ok ({ s with contracts := adds, units := adds }, 0, adds) := by
  have zero : (checkedAdd 0 adds).eval = .ok adds :=
    (checkedAdd_eval_ok_iff _ _ _ _).mpr ⟨by simpa using adds.toNat_lt, (UInt64.zero_add _).symm, by simp⟩
  simp only [move, none, empty, or_true, decide_true, Scalar.eval_ite, ↓reduceIte, Scalar.eval_ok_bind,
    Scalar.eval_ok_pure, Scalar.eval_ok_require, UInt64.sub_self]
  exact ⟨adds, rfl, 0, rfl, adds, zero, adds, zero, (), decide_eq_true fits, rfl⟩

/-- **Each clearing takes its units off the dead side, and the last one empties it.** -/
theorem clearing_the_dead_side (r : Call) (l : Rec.Leg) (kept : OthersKeepTheirs r l) :
    let long := l.side = SIDE_LONG
    let units (m : Rec.Market) := if long then m.rawBasisLong else m.rawBasisShort
    let contracts (m : Rec.Market) := if long then m.oiLong else m.oiShort
    contracts r.m = 0 →
      contracts r.m' = 0 ∧ (units r.m').toNat + l.rawBasis.toNat = (units r.m).toNat ∧
        (l.rawBasis = units r.m → units r.m' = 0) := by
  intro long units contracts none
  obtain ⟨-, -, sides⟩ := kept
  have last (a b : UInt64) (h : a.toNat + l.rawBasis.toNat = b.toNat) : l.rawBasis = b → a = 0 := fun e => by
    rw [e] at h
    exact UInt64.toNat_inj.mp (by simp; omega)
  have still {a b : UInt64} {n : Nat} (h : a.toNat + n = b.toNat) (z : b = 0) : a = 0 := by
    rw [z] at h
    exact UInt64.toNat_inj.mp (by simp at h ⊢; omega)
  by_cases s : l.side = SIDE_LONG
  · simp only [units, contracts, long, s, ↓reduceIte] at sides none ⊢
    exact ⟨still sides.1 none, sides.2.1, last _ _ sides.2.1⟩
  · simp only [units, contracts, long, s, ↓reduceIte] at sides none ⊢
    exact ⟨still sides.1 none, sides.2.1, last _ _ sides.2.1⟩

private theorem sum_zero : ∀ {l : List Nat}, (∀ n ∈ l, n = 0) → l.sum = 0
  | [], _ => rfl
  | a :: l, all => by
    rw [List.sum_cons, all a (List.mem_cons_self ..), sum_zero fun n m => all n (List.mem_cons_of_mem _ m)]

/-- **The last clearing leaves none**: a side that nobody holds a position on has no units. -/
theorem nobody_left {dep : Deployment} {c : Chain} (reached : Reached Percolator.Core.program dep c) {dex k : Pubkey}
    (is : MarketOf c dep.progId dex k) (side : UInt8)
    (none : ∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ positions c p, l.market = k → l.side ≠ side) :
    (side = SIDE_LONG → (marketAt c k).rawBasisLong = 0) ∧
      (side = SIDE_SHORT → (marketAt c k).rawBasisShort = 0) := by
  obtain ⟨⟨ps, -, are, -, counted⟩, -⟩ := Proofs.Exact.reached_exact_of Proofs.Never.opsStep reached dex
  obtain ⟨long, short, -⟩ := counted k is
  have zero : heldIn c ps k (units side) = 0 := by
    unfold heldIn
    refine sum_zero fun n m => ?_
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp m
    refine sum_zero fun n m => ?_
    obtain ⟨l, has, rfl⟩ := List.mem_map.mp m
    obtain ⟨l_, here⟩ := List.mem_filter.mp has
    exact ite_eq_right (none p (are p mem) l l_ (by simpa using here))
  constructor
  · rintro rfl
    exact UInt64.toNat_inj.mp (long.symm.trans zero)
  · rintro rfl
    exact UInt64.toNat_inj.mp (short.symm.trans zero)

end Percolator.Core.Proofs.DeadSide
