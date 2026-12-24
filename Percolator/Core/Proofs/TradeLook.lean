import Percolator.Core.Proofs.TradeViews
import Percolator.Core.Proofs.CreditSafe

/-!
# What the first pass of a trade checks of one market

`fresh_ok`: a position that passes `upToDate` is up to date in the words of the promises (`FreshIn`, one position of
`Fresh`). `credit_ok`: the credit of a market that is not traded is the `share` of its gain. `stale_is`: the flag is
"active and no young price".
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeLook

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (share)
open Percolator.Core.Impl
open Percolator.Core.Impl.TradeRecords (MarketAsk marketAsk upToDate sideOf creditOf staleOf)
open Percolator.Core.Proofs.TradeDone (positionOf)
open Percolator.Core.Proofs.CreditSafe (fundsNat shareNat)

/-- What the first pass loads of a market. -/
theorem ask_eval (d : ByteArray) : let m := Rec.Market.readBytes d
    marketAsk.eval d = ⟨m.marketId, ⟨m.kLong, m.oiLong, m.rawBasisLong⟩, ⟨m.kShort, m.oiShort, m.rawBasisShort⟩,
      m.realizedPool, m.insurance, m.totalPosPnl, m.insFronted, m.markPrice, m.imBps, m.mmBps, m.minMm,
      byteArrayReadU64 d 0, m.lastOracleSlot, m.maxStaleness⟩ := rfl

/-! ### Up to date -/

/-- The position `l` is up to date in its market `m`, for a trader with this free money. -/
def FreshIn (m : Rec.Market) (l : Rec.Leg) (capital : UInt64) : Prop :=
  (l.side ≠ SIDE_FLAT → l.entryK = index m l.side ∧ l.cachedMm.toNat = mm l m ∧ l.cachedIm.toNat = im l m) ∧
    l.lockedMm ≤ l.cachedMm ∧ (capital = 0 ∨ l.lockedMm = l.cachedMm)

/-- The side and the units of a record belong together, and the units are among those of the side. -/
structure Kind (m : Rec.Market) (l : Rec.Leg) : Prop where
  side : l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT
  flat : l.side = SIDE_FLAT ↔ l.rawBasis = 0
  inside : l.side ≠ SIDE_FLAT → l.rawBasis.toNat ≤ (sideUnits l m).toNat

theorem units_of {m : Rec.Market} {l : Rec.Leg} (kind : Kind m l) :
    (positionOf l).long + (positionOf l).short = l.rawBasis := by
  have z := kind.flat
  unfold positionOf
  dsimp only
  rcases kind.side with h | h | h
  · rw [z.mp h, h]
    decide
  · rw [h, ite_eq_left rfl, ite_eq_right (by decide), UInt64.add_zero]
  · rw [h, ite_eq_left rfl, ite_eq_right (by decide), UInt64.zero_add]

/-- The side that the program picks for a position with units. -/
theorem side_of (d : ByteArray) {l : Rec.Leg} (kind : Kind (Rec.Market.readBytes d) l) (some : l.side ≠ SIDE_FLAT) :
    let m := Rec.Market.readBytes d
    sideOf (marketAsk.eval d) (positionOf l) = ⟨index m l.side, sideContracts l m, sideUnits l m⟩ := by
  have units : l.rawBasis ≠ 0 := fun h => some (kind.flat.mpr h)
  dsimp only
  rw [ask_eval]
  unfold sideOf positionOf sideContracts sideUnits index
  simp only [Proofs.TradeFill.pick_eq]
  rcases (kind.side.resolve_left some) with h | h
  · simp only [h, ite_true, units, ite_false, BEq.rfl]
  · have no : ¬ SIDE_SHORT = SIDE_LONG := by decide
    have no' : (SIDE_SHORT == SIDE_LONG) = false := rfl
    simp only [h, no, no', ite_true, units, ite_false, Bool.false_eq_true]

theorem fresh_ok {d : ByteArray} {l : Rec.Leg} {capital : UInt64} (kind : Kind (Rec.Market.readBytes d) l)
    (ok : (upToDate (marketAsk.eval d) (positionOf l) capital).eval = .ok ()) :
    FreshIn (Rec.Market.readBytes d) l capital := by
  simp only [upToDate, Scalar.eval_ok_bind, Scalar.eval_ok_require] at ok
  obtain ⟨units, h1, contracts, h2, mm_, h3, im_, h4, _, h5, _, h6, _, h7, _, h8, h9⟩ := ok
  have u : units = l.rawBasis := (checkedAdd_exact h1).2.1.trans (units_of kind)
  subst u
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h5
  rw [beq_iff_eq] at h6 h7
  rw [decide_eq_true_eq] at h8
  refine ⟨fun some => ?_, h8, ?_⟩
  · have units : l.rawBasis ≠ 0 := fun h => some (kind.flat.mpr h)
    have side := side_of d kind some
    dsimp only at side
    rw [side] at h2 h3 h4 h5
    have held : l.rawBasis.toNat = 0 ∨ (sideUnits l (Rec.Market.readBytes d)).toNat ≠ 0 := by
      have := kind.inside some
      have : l.rawBasis.toNat ≠ 0 := fun h => units (UInt64.toNat_inj.mp h)
      omega
    have same (bps : UInt64) := PortfolioLegs.margin_same (slot := 0) (bps := bps) held
    have pos : (PortfolioLegs.positionOf l (Rec.Market.readBytes d) 0).side =
        ⟨index (Rec.Market.readBytes d) l.side, sideContracts l (Rec.Market.readBytes d),
          sideUnits l (Rec.Market.readBytes d)⟩ := by
      unfold PortfolioLegs.positionOf
      rw [ite_eq_right some]
    rw [pos] at same
    have n := Proofs.Settle.contractsOf_ok h2
    refine ⟨h5.resolve_left units, ?_, ?_⟩
    · have := Proofs.Settle.marginFor_ok n h3
      rw [← h6] at this
      exact this.trans (same (Rec.Market.readBytes d).mmBps)
    · have := Proofs.Settle.marginFor_ok n h4
      rw [← h7] at this
      exact this.trans (same (Rec.Market.readBytes d).imBps)
  · by_cases none : capital = 0
    · exact .inl none
    · rw [ite_eq_left (bne_iff_ne.mpr none), Scalar.eval_ok_require, beq_iff_eq] at h9
      exact .inr h9

/-! ### The credit -/

theorem funds_eq {t : Settle.Terms} {p : Settle.Pool} {money : UInt64}
    (h : (Settle.poolFunds t p).eval = .ok money) : money.toNat = fundsNat t p := by
  simp only [Settle.poolFunds, Scalar.eval_ok_bind] at h
  obtain ⟨limit, h1, h2⟩ := h
  obtain ⟨-, -, e⟩ := (bpsFloor_eval_ok_iff ..).mp h1
  have sum := (checkedAdd_exact h2).2.2
  rw [sum, Proofs.Settle.least_toNat, Proofs.Settle.excess_toNat, e]
  change _ + min _ ((Proofs.TradeBook.backing p).toNat * _ / _ - _) = _
  rw [Proofs.TradeBook.backing_toNat]
  rfl

theorem credit_ok {d : ByteArray} {u c : UInt64} (ok : (creditOf (marketAsk.eval d) u).eval = .ok c) :
    c.toNat = share (Rec.Market.readBytes d) u.toNat (Rec.Market.readBytes d).totalPosPnl.toNat := by
  rw [← Except.ok.inj (show (Except.ok 0 : Except _ UInt64) = .ok c from ok)]
  rfl

/-! ### The age of the price -/

/-- An active market has no young price. -/
def Stale (c : Chain) (m : Rec.Market) : Prop := m.status = STATUS_ACTIVE ∧ ¬ Young c m

theorem stale_is (c : Chain) (d : ByteArray) [Decidable (Stale c (Rec.Market.readBytes d))] :
    staleOf (marketAsk.eval d) c.slot = if Stale c (Rec.Market.readBytes d) then 1 else 0 := by
  have active := TradeViews.active_is d
  have young := PortfolioLegs.young_iff (c := c) (m := Rec.Market.readBytes d)
  unfold staleOf
  rw [ask_eval]
  dsimp only
  rw [active]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, ← Bool.not_eq_true]
  exact and_congr_right fun _ => not_congr young

end Percolator.Core.Proofs.TradeLook
