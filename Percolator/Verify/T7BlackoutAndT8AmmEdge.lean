/-
  Percolator.Verify.T7BlackoutAndT8AmmEdge
  **T7 (`kslot_blackout_no_bad_debt` & `multi_window_collusion_bound`)** AND
  **T8 (`amm_nonreducing_full_edge`, `amm_informed_edge_bounded`, `amm_zero_edge_when_spread_covers_drift`)**
  plus direct compiled `SolanaM` refinement of `OracleAmmMatcher.oracleAmmQuoteBody` (T8G/T8H/T8I).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import LeanSVM.Verify
import Percolator.Layout
import Percolator.OracleAmmMatcher

namespace Percolator.Verify.T7T8

open LeanSVM
open LeanSVM.Verify
open Percolator
open Percolator.OracleAmmMatcher

/-! ===========================================================================
    SECTION 1: T7 — K-SLOT MINORITY-LEADER BLACKOUT & COMPOUNDING BOUNDS
    =========================================================================== -/

/-- Exact integer ceiling division `⌈a / b⌉` (`0` if `a = 0` or `b = 0`). -/
abbrev ceilDiv := MathSpecs.ceilDiv

theorem mul_le_ceilDiv_mul {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b :=
  MathSpecs.ceilDiv_mul_ge a b hb

theorem ceilDiv_mul_le {a b : Nat} (hb : 0 < b) : ceilDiv a b * b ≤ a + b - 1 := by
  have : ceilDiv a b * b < a + b := (MathSpecs.ceilDiv_exact_sandwich a b hb).2; omega

/-- **T7A (`oracle_clamp_step_compound`)**: upward compounding bound across `n` clamped steps. -/
theorem oracle_clamp_step_compound (P : Nat → Nat) (maxMoveBps : Nat) :
    (∀ i, P (i + 1) * BPS_DEN.toNat ≤ P i * (BPS_DEN.toNat + maxMoveBps)) →
    ∀ n : Nat, P n * BPS_DEN.toNat ^ n ≤ P 0 * (BPS_DEN.toNat + maxMoveBps) ^ n := by
  intro hStep n; induction n with
  | zero => simp
  | succ k ih =>
    calc P (k + 1) * BPS_DEN.toNat ^ (k + 1)
        = P (k + 1) * BPS_DEN.toNat * BPS_DEN.toNat ^ k := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
      _ ≤ P k * (BPS_DEN.toNat + maxMoveBps) * BPS_DEN.toNat ^ k := Nat.mul_le_mul_right _ (hStep k)
      _ = P k * BPS_DEN.toNat ^ k * (BPS_DEN.toNat + maxMoveBps) := Nat.mul_right_comm _ _ _
      _ ≤ P 0 * (BPS_DEN.toNat + maxMoveBps) ^ k * (BPS_DEN.toNat + maxMoveBps) := Nat.mul_le_mul_right _ ih
      _ = P 0 * (BPS_DEN.toNat + maxMoveBps) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- Symmetric downward compounding bound across `n` clamped drops. -/
theorem oracle_clamp_down_compound (P : Nat → Nat) (maxMoveBps : Nat) :
    (∀ i, P i * (BPS_DEN.toNat - maxMoveBps) ≤ P (i + 1) * BPS_DEN.toNat) →
    ∀ n : Nat, P 0 * (BPS_DEN.toNat - maxMoveBps) ^ n ≤ P n * BPS_DEN.toNat ^ n := by
  intro hStep n; induction n with
  | zero => simp
  | succ k ih =>
    calc P 0 * (BPS_DEN.toNat - maxMoveBps) ^ (k + 1)
        = P 0 * (BPS_DEN.toNat - maxMoveBps) ^ k * (BPS_DEN.toNat - maxMoveBps) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ P k * BPS_DEN.toNat ^ k * (BPS_DEN.toNat - maxMoveBps) := Nat.mul_le_mul_right _ ih
      _ = P k * (BPS_DEN.toNat - maxMoveBps) * BPS_DEN.toNat ^ k := Nat.mul_right_comm _ _ _
      _ ≤ P (k + 1) * BPS_DEN.toNat * BPS_DEN.toNat ^ k := Nat.mul_le_mul_right _ (hStep k)
      _ = P (k + 1) * BPS_DEN.toNat ^ (k + 1) := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]

/-- **T7B (`kslot_blackout_no_bad_debt` — K=4 Minority-Leader Blackout Solvency)** -/
theorem kslot_blackout_no_bad_debt
    (qty P₀ ΔP imBps moveBps liqFeeEffBps eq₀ liqFee : Nat)
    (hMove : ΔP * BPS_DEN.toNat ≤ P₀ * moveBps) (hBuf : moveBps + liqFeeEffBps ≤ imBps)
    (hIm : (ceilDiv (qty * P₀) POS_SCALE.toNat * imBps) / BPS_DEN.toNat ≤ eq₀)
    (hFee : liqFee ≤ (ceilDiv (qty * P₀) POS_SCALE.toNat * liqFeeEffBps) / BPS_DEN.toNat) :
    let loss := (qty * ΔP) / POS_SCALE.toNat
    loss ≤ eq₀ ∧ loss + liqFee ≤ eq₀ := by
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hScalePos : 0 < POS_SCALE.toNat := by decide
  let not₀ := ceilDiv (qty * P₀) POS_SCALE.toNat
  have hLossLe : (qty * ΔP) / POS_SCALE.toNat ≤ (not₀ * moveBps) / BPS_DEN.toNat := by
    apply (Nat.le_div_iff_mul_le hBpsPos).mpr; refine Nat.le_of_mul_le_mul_right ?_ hScalePos
    calc (qty * ΔP) / POS_SCALE.toNat * BPS_DEN.toNat * POS_SCALE.toNat
        = (qty * ΔP) / POS_SCALE.toNat * POS_SCALE.toNat * BPS_DEN.toNat := Nat.mul_right_comm _ _ _
      _ ≤ (qty * ΔP) * BPS_DEN.toNat := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = qty * (ΔP * BPS_DEN.toNat) := Nat.mul_assoc _ _ _
      _ ≤ qty * (P₀ * moveBps) := Nat.mul_le_mul_left qty hMove
      _ = (qty * P₀) * moveBps := (Nat.mul_assoc _ _ _).symm
      _ ≤ (not₀ * POS_SCALE.toNat) * moveBps := Nat.mul_le_mul_right _ (mul_le_ceilDiv_mul hScalePos)
      _ = not₀ * moveBps * POS_SCALE.toNat := Nat.mul_right_comm _ _ _
  have hSumDiv : (not₀ * moveBps) / BPS_DEN.toNat + (not₀ * liqFeeEffBps) / BPS_DEN.toNat ≤
      (not₀ * imBps) / BPS_DEN.toNat := by
    apply (Nat.le_div_iff_mul_le hBpsPos).mpr; rw [Nat.add_mul]
    have hA := Nat.div_mul_le_self (not₀ * moveBps) BPS_DEN.toNat
    have hB := Nat.div_mul_le_self (not₀ * liqFeeEffBps) BPS_DEN.toNat
    have hD : not₀ * moveBps + not₀ * liqFeeEffBps ≤ not₀ * imBps := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hBuf
    omega
  dsimp only [not₀] at hLossLe hSumDiv; exact ⟨by omega, by omega⟩

theorem multi_window_collusion_bound (P : Nat → Nat) (maxMoveBps m K : Nat)
    (hStep : ∀ i, P (i + 1) * BPS_DEN.toNat ≤ P i * (BPS_DEN.toNat + maxMoveBps)) :
    P (m * (K + 1)) * BPS_DEN.toNat ^ (m * (K + 1)) ≤ P 0 * (BPS_DEN.toNat + maxMoveBps) ^ (m * (K + 1)) :=
  oracle_clamp_step_compound P maxMoveBps hStep (m * (K + 1))

theorem concrete_k4_five_slot_compound_under_381bps :
    (10_000 + 75) ^ 5 ≤ 10_381 * 10_000 ^ 4 := by decide

/-! ===========================================================================
    SECTION 2 & 3: T8 & S3 — `OracleAmmMatcher` COUNTEREXAMPLES, FULL-EDGE & STALENESS
    =========================================================================== -/

def ammUnfixedBuyQuote (markP feedP confPad edgeBps markHi : Nat) : Option Nat :=
  let refP := max markP feedP + confPad; let dlt := (refP * edgeBps) / BPS_DEN.toNat
  if refP ≤ markHi then some (min (refP + dlt) markHi) else none

def ammUnfixedSellQuote (markP feedP confPad edgeBps markLo : Nat) : Option Nat :=
  let lo := min markP feedP; let refP := if lo > confPad then lo - confPad else 1
  let dlt := (refP * edgeBps) / BPS_DEN.toNat; let bid := if refP > dlt then refP - dlt else 1
  if refP ≥ markLo then some (max bid markLo) else none

def ammPartialSellFixQuote (markP feedP confPad edgeBps markLo : Nat) : Option Nat :=
  let lo := min markP feedP; let refP := if lo > confPad then lo - confPad else 1
  let dlt := (refP * edgeBps) / BPS_DEN.toNat; let bid := if refP > dlt then refP - dlt else 1
  if bid ≥ markLo then some bid else none

theorem amm_unfixed_buy_clamping_counterexample :
    ∃ execP, ammUnfixedBuyQuote 100000000 100700000 0 45 100750000 = some execP ∧ execP = 100750000 ∧
      execP < 100700000 + (100700000 * 45) / BPS_DEN.toNat ∧ execP < 100700000 + (100700000 * 25) / BPS_DEN.toNat :=
  ⟨100750000, by decide, rfl, by decide, by decide⟩

theorem amm_unfixed_sell_clamping_counterexample :
    ∃ execP, ammUnfixedSellQuote 100000000 99300000 0 45 99250000 = some execP ∧ execP = 99250000 ∧
      99300000 - (99300000 * 45) / BPS_DEN.toNat < execP ∧ 99300000 - (99300000 * 25) / BPS_DEN.toNat < execP :=
  ⟨99250000, by decide, rfl, by decide, by decide⟩

theorem amm_partial_sell_fix_floor1_counterexample :
    ammPartialSellFixQuote 100 100 0 10000 1 = some 1 := by decide

def ammNonReducingBuyQuote (markP feedP confPad edgeBps markHi : Nat) : Option Nat :=
  let refP := max markP feedP + confPad; let dlt := (refP * edgeBps) / BPS_DEN.toNat
  let ask := refP + dlt; if ask ≤ markHi then some ask else none

def ammNonReducingSellQuote (markP feedP confPad edgeBps markLo : Nat) : Option Nat :=
  let lo := min markP feedP
  if lo > confPad then
    let refP := lo - confPad; let dlt := (refP * edgeBps) / BPS_DEN.toNat
    if refP > dlt then
      let bid := refP - dlt; if bid ≥ markLo then some bid else none
    else none
  else none

theorem amm_nonreducing_buy_full_edge (markP feedP confPad edgeBps markHi ask : Nat)
    (hOk : ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = some ask) :
    let refP := max markP feedP + confPad; let dlt := (refP * edgeBps) / BPS_DEN.toNat
    ask = refP + dlt ∧ ask ≤ markHi ∧ feedP + confPad + dlt ≤ ask ∧ markP + confPad + dlt ≤ ask := by
  unfold ammNonReducingBuyQuote at hOk; dsimp only at hOk; split at hOk
  · rename_i hLe; injection hOk with hEq; subst hEq; exact ⟨rfl, hLe, by omega, by omega⟩
  · cases hOk

theorem amm_nonreducing_buy_rejects_truncated_spread (markP feedP confPad edgeBps markHi : Nat)
    (hTrunc : markHi < (max markP feedP + confPad) + ((max markP feedP + confPad) * edgeBps) / BPS_DEN.toNat) :
    ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = none := by
  unfold ammNonReducingBuyQuote; dsimp only
  simp [show ¬ ((max markP feedP + confPad) + ((max markP feedP + confPad) * edgeBps) / BPS_DEN.toNat ≤ markHi) by omega]

theorem amm_nonreducing_sell_full_edge (markP feedP confPad edgeBps markLo bid : Nat)
    (hOk : ammNonReducingSellQuote markP feedP confPad edgeBps markLo = some bid) :
    let lo := min markP feedP; let refP := lo - confPad; let dlt := (refP * edgeBps) / BPS_DEN.toNat
    confPad < lo ∧ dlt < refP ∧ bid = refP - dlt ∧ 0 < bid ∧ markLo ≤ bid ∧
    bid + confPad + dlt ≤ feedP ∧ bid + confPad + dlt ≤ markP := by
  unfold ammNonReducingSellQuote at hOk; dsimp only at hOk; split at hOk
  · rename_i h1; split at hOk
    · rename_i h2; split at hOk
      · rename_i h3; injection hOk with hEq; subst hEq
        have := Nat.min_le_right markP feedP; have := Nat.min_le_left markP feedP
        exact ⟨h1, h2, rfl, by omega, h3, by omega, by omega⟩
      · cases hOk
    · cases hOk
  · cases hOk

theorem amm_nonreducing_sell_rejects_truncated_spread (markP feedP confPad edgeBps markLo : Nat)
    (hTrunc : (min markP feedP - confPad) - ((min markP feedP - confPad) * edgeBps) / BPS_DEN.toNat < markLo) :
    ammNonReducingSellQuote markP feedP confPad edgeBps markLo = none := by
  unfold ammNonReducingSellQuote; dsimp only; split
  · split
    · simp [show ¬ ((min markP feedP - confPad) - (min markP feedP - confPad) * edgeBps / BPS_DEN.toNat ≥ markLo) by omega]
    · rfl
  · rfl

theorem amm_nonreducing_sell_rejects_floor1_underflow :
    ammNonReducingSellQuote 100 100 0 10000 1 = none := by decide

private theorem unit_and_fill_edge_bound {unitEdge Δ pad fillQty maxInv : Nat}
    (hUnit : unitEdge ≤ Δ - pad) (hQty : fillQty ≤ maxInv) :
    unitEdge ≤ Δ - pad ∧ (unitEdge * fillQty) / POS_SCALE.toNat ≤ ((Δ - pad) * maxInv) / POS_SCALE.toNat :=
  ⟨hUnit, Nat.div_le_div_right (Nat.mul_le_mul hUnit hQty)⟩

theorem amm_informed_buy_edge_bounded
    (markP feedP confPad edgeBps markHi ask P_true Δ_max fillQty maxInv : Nat)
    (hOk : ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = some ask)
    (hDrift : P_true ≤ feedP + Δ_max) (hQty : fillQty ≤ maxInv) :
    let refP := max markP feedP + confPad; let dlt := (refP * edgeBps) / BPS_DEN.toNat
    P_true - ask ≤ Δ_max - (confPad + dlt) ∧
    ((P_true - ask) * fillQty) / POS_SCALE.toNat ≤ ((Δ_max - (confPad + dlt)) * maxInv) / POS_SCALE.toNat := by
  have ⟨_, _, hFeedGe, _⟩ := amm_nonreducing_buy_full_edge markP feedP confPad edgeBps markHi ask hOk
  exact unit_and_fill_edge_bound (by omega) hQty

theorem amm_informed_sell_edge_bounded
    (markP feedP confPad edgeBps markLo bid P_true Δ_max fillQty maxInv : Nat)
    (hOk : ammNonReducingSellQuote markP feedP confPad edgeBps markLo = some bid)
    (hDrift : feedP ≤ P_true + Δ_max) (hQty : fillQty ≤ maxInv) :
    let refP := min markP feedP - confPad; let dlt := (refP * edgeBps) / BPS_DEN.toNat
    bid - P_true ≤ Δ_max - (confPad + dlt) ∧
    ((bid - P_true) * fillQty) / POS_SCALE.toNat ≤ ((Δ_max - (confPad + dlt)) * maxInv) / POS_SCALE.toNat := by
  have ⟨_, _, _, _, _, hFeedLe, _⟩ := amm_nonreducing_sell_full_edge markP feedP confPad edgeBps markLo bid hOk
  exact unit_and_fill_edge_bound (by omega) hQty

theorem amm_zero_edge_when_spread_covers_drift_buy
    (markP feedP confPad edgeBps markHi ask P_true Δ_max : Nat)
    (hOk : ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = some ask)
    (hDrift : P_true ≤ feedP + Δ_max)
    (hCovers : Δ_max ≤ confPad + ((max markP feedP + confPad) * edgeBps) / BPS_DEN.toNat) :
    P_true ≤ ask ∧ P_true - ask = 0 := by
  have ⟨_, _, hFeedGe, _⟩ := amm_nonreducing_buy_full_edge markP feedP confPad edgeBps markHi ask hOk
  exact ⟨by omega, by omega⟩

theorem amm_zero_edge_when_spread_covers_drift_sell
    (markP feedP confPad edgeBps markLo bid P_true Δ_max : Nat)
    (hOk : ammNonReducingSellQuote markP feedP confPad edgeBps markLo = some bid)
    (hDrift : feedP ≤ P_true + Δ_max)
    (hCovers : Δ_max ≤ confPad + ((min markP feedP - confPad) * edgeBps) / BPS_DEN.toNat) :
    bid ≤ P_true ∧ bid - P_true = 0 := by
  have ⟨_, _, _, _, _, hFeedLe, _⟩ := amm_nonreducing_sell_full_edge markP feedP confPad edgeBps markLo bid hOk
  exact ⟨by omega, by omega⟩

theorem amm_any_taker_pyth_staleness_buy_edge_bounded
    (markP feedP confPad edgeBps markHi ask P_true Δ_age takerFee fillQty maxInv : Nat)
    (hOk : ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = some ask)
    (hDrift : P_true ≤ feedP + Δ_age) (hQty : fillQty ≤ maxInv) :
    let refP := max markP feedP + confPad; let dlt := (refP * edgeBps) / BPS_DEN.toNat
    P_true - (ask + takerFee) ≤ Δ_age - (confPad + dlt + takerFee) ∧
    ((P_true - (ask + takerFee)) * fillQty) / POS_SCALE.toNat ≤
      ((Δ_age - (confPad + dlt + takerFee)) * maxInv) / POS_SCALE.toNat ∧
    (Δ_age ≤ confPad + dlt + takerFee → P_true ≤ ask + takerFee ∧ P_true - (ask + takerFee) = 0) := by
  have ⟨_, _, hFeedGe, _⟩ := amm_nonreducing_buy_full_edge markP feedP confPad edgeBps markHi ask hOk
  have ⟨h1, h2⟩ := unit_and_fill_edge_bound (unitEdge := P_true - (ask + takerFee))
    (Δ := Δ_age) (pad := confPad + (max markP feedP + confPad) * edgeBps / BPS_DEN.toNat + takerFee) (by omega) hQty
  exact ⟨h1, h2, fun _ => ⟨by omega, by omega⟩⟩

theorem amm_any_taker_pyth_staleness_sell_edge_bounded
    (markP feedP confPad edgeBps markLo bid P_true Δ_age takerFee fillQty maxInv : Nat)
    (hOk : ammNonReducingSellQuote markP feedP confPad edgeBps markLo = some bid)
    (hDrift : feedP ≤ P_true + Δ_age) (hQty : fillQty ≤ maxInv) :
    let refP := min markP feedP - confPad; let dlt := (refP * edgeBps) / BPS_DEN.toNat
    (bid - takerFee) - P_true ≤ Δ_age - (confPad + dlt + takerFee) ∧
    (((bid - takerFee) - P_true) * fillQty) / POS_SCALE.toNat ≤
      ((Δ_age - (confPad + dlt + takerFee)) * maxInv) / POS_SCALE.toNat ∧
    (Δ_age ≤ confPad + dlt + takerFee → bid ≤ P_true + takerFee ∧ (bid - takerFee) - P_true = 0) := by
  have ⟨_, _, _, _, _, hFeedLe, _⟩ := amm_nonreducing_sell_full_edge markP feedP confPad edgeBps markLo bid hOk
  have ⟨h1, h2⟩ := unit_and_fill_edge_bound (unitEdge := (bid - takerFee) - P_true)
    (Δ := Δ_age) (pad := confPad + (min markP feedP - confPad) * edgeBps / BPS_DEN.toNat + takerFee) (by omega) hQty
  exact ⟨h1, h2, fun _ => ⟨by omega, by omega⟩⟩

/-! ===========================================================================
    SECTION 4: DEPLOYED-HANDLER REFINEMENT OF `OracleAmmMatcher.oracleAmmQuoteBody`
    =========================================================================== -/

/-- Any succeeding `OracleAmmMatcher.dispatch` call MUST be `Op 0` (`InitOracleAmm`) or
    `Op 2` (`OracleAmmQuote`); Ops `1` & `3` were removed (zero-owner immutable AMM). -/
theorem compiled_amm_dispatch_only_ops_0_2 (input : Ptr) (s s' : SvmState)
    (hOk : OracleAmmMatcher.dispatch input s = .ok () s') :
    ∃ n a0 ix progId,
      Input.parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      1 ≤ ix.len.toNat ∧
      (s.readU8 (ix.ptr + 0) = 0 ∨ s.readU8 (ix.ptr + 0) = 2) := by
  unfold OracleAmmMatcher.dispatch at hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨n, a0, ix, progId⟩, s1, hParse, hOk⟩
  have hs1 := PureM.parseIxOnly input _ _ _ hParse; subst s1
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, s2, hReq, hOk⟩
  rcases (require_ok_iff _ _ _ _ _).mp hReq with ⟨hLen, rfl⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨op, s3, hLoad, hOk⟩
  rcases (loadU8_ok_iff _ _ _ _ _).mp hLoad with ⟨rfl, rfl⟩
  have hLenNat : 1 ≤ ix.len.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLen)
  refine ⟨n, a0, ix, progId, hParse, hLenNat, ?_⟩
  split at hOk
  · rename_i h0; exact Or.inl (beq_iff_eq.mp h0)
  · split at hOk
    · rename_i h2; exact Or.inr (beq_iff_eq.mp h2)
    · cases hOk

theorem compiled_amm_op1_update_fails (input : Ptr) (s : SvmState)
    {n : UInt64} {a0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseIxOnly input s = .ok (n, a0, ix, progId) s)
    (hLen : ix.len >= 1) (hOp : s.readU8 (ix.ptr + 0) = 1) :
    OracleAmmMatcher.dispatch input s = .err PErr.invalidInstruction s := by
  unfold OracleAmmMatcher.dispatch
  simp only [Bind.bind, SolanaM.bind, hParse, SolanaM.require, hLen, decide_true, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, hOp]
  rfl

theorem compiled_amm_op3_burn_fails (input : Ptr) (s : SvmState)
    {n : UInt64} {a0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseIxOnly input s = .ok (n, a0, ix, progId) s)
    (hLen : ix.len >= 1) (hOp : s.readU8 (ix.ptr + 0) = 3) :
    OracleAmmMatcher.dispatch input s = .err PErr.invalidInstruction s := by
  unfold OracleAmmMatcher.dispatch
  simp only [Bind.bind, SolanaM.bind, hParse, SolanaM.require, hLen, decide_true, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, hOp]
  rfl

/-! ### 4.1 Memory-Above-Stack, `StackInv`, `Reaches`, & Peeling Combinators -/

private abbrev MemAboveEq (sA sB : SvmState) : Prop :=
  ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → sA.mem a = sB.mem a

private theorem u64_add_nw {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

private theorem u64_min_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  split <;> rename_i h
  · have : a.toNat < b.toNat := h; omega
  · have : ¬ (a.toNat < b.toNat) := h; omega

private theorem u64_max_toNat (a b : UInt64) : (if a > b then a else b).toNat = max a.toNat b.toNat := by
  split <;> rename_i h
  · have : b.toNat < a.toNat := h; omega
  · have : ¬ (b.toNat < a.toNat) := h; omega

private theorem readU16_eq_of_memAbove {sA sB : SvmState} (hMem : MemAboveEq sA sB)
    {a : UInt64} (haLo : ACC_MEM_LO.toNat ≤ a.toNat) (haHi : a.toNat + 2 ≤ 2 ^ 64) : sA.readU16 a = sB.readU16 a :=
  readU16_eq_of_memEqRange haHi fun x hx => hMem x (by unfold inSpan at hx; omega)

private theorem readU32_eq_of_memAbove {sA sB : SvmState} (hMem : MemAboveEq sA sB)
    {a : UInt64} (haLo : ACC_MEM_LO.toNat ≤ a.toNat) (haHi : a.toNat + 4 ≤ 2 ^ 64) : sA.readU32 a = sB.readU32 a :=
  readU32_eq_of_memEqRange haHi fun x hx => hMem x (by unfold inSpan at hx; omega)

private theorem readU64_eq_of_memAbove {sA sB : SvmState} (hMem : MemAboveEq sA sB)
    {a : UInt64} (haLo : ACC_MEM_LO.toNat ≤ a.toNat) (haHi : a.toNat + 8 ≤ 2 ^ 64) : sA.readU64 a = sB.readU64 a :=
  readU64_eq_of_memEqRange haHi fun x hx => hMem x (by unfold inSpan at hx; omega)

private theorem pubkeyEq_of_memAbove {sA sB : SvmState} (hMem : MemAboveEq sA sB)
    {p q : Ptr} (hpLo : ACC_MEM_LO.toNat ≤ p.toNat) (hpHi : p.toNat + 32 ≤ 2 ^ 64)
    (hqLo : ACC_MEM_LO.toNat ≤ q.toNat) (hqHi : q.toNat + 32 ≤ 2 ^ 64)
    {b : Bool} (h : pubkeyEq p q sA = .ok b sA) : pubkeyEq p q sB = .ok b sB := by
  rw [pubkeyEq_ok_iff] at h ⊢
  have hp := readPubkey_eq_of_memEqRange hpHi fun x hx => hMem x (by unfold inSpan at hx; omega)
  have hq := readPubkey_eq_of_memEqRange hqHi fun x hx => hMem x (by unfold inSpan at hx; omega)
  exact ⟨by rw [h.1, hp, hq], rfl⟩

private structure StackInv (s0 s : SvmState) (rem : Nat) : Prop where
  spLo : rem ≤ s.stackSp.toNat
  spHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  mem  : MemAboveEq s s0

private theorem StackInv.r8 {s0 s1 : SvmState} {rem : Nat} (h : StackInv s0 s1 rem) {b off : UInt64}
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hHi : b.toNat + off.toNat < 2 ^ 64) : s1.readU8 (b + off) = s0.readU8 (b + off) := by
  have := u64_add_nw hHi; exact h.mem (b + off) (by omega)
private theorem StackInv.r16 {s0 s1 : SvmState} {rem : Nat} (h : StackInv s0 s1 rem) {b off : UInt64}
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hHi : b.toNat + off.toNat + 2 ≤ 2 ^ 64) : s1.readU16 (b + off) = s0.readU16 (b + off) := by
  have := u64_add_nw (a := b) (b := off) (by omega); exact readU16_eq_of_memAbove h.mem (by omega) (by omega)
private theorem StackInv.r64 {s0 s1 : SvmState} {rem : Nat} (h : StackInv s0 s1 rem) {b off : UInt64}
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hHi : b.toNat + off.toNat + 8 ≤ 2 ^ 64) : s1.readU64 (b + off) = s0.readU64 (b + off) := by
  have := u64_add_nw (a := b) (b := off) (by omega); exact readU64_eq_of_memAbove h.mem (by omega) (by omega)

private def StackDropP {α : Type} (k : Nat) (P : α → Prop) (m : SolanaM α) : Prop :=
  ∀ s r s', k ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat → m s = .ok r s' →
    P r ∧ s.stackSp.toNat - k ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MemAboveEq s' s
private abbrev StackDropLe {α : Type} (k : Nat) (m : SolanaM α) : Prop := StackDropP k (fun _ => True) m
private theorem sd_pureM {α : Type} {m : SolanaM α} (hP : PureM m) : StackDropLe 0 m := fun s r s' _ _ h => by
  rw [hP s r s' h]; exact ⟨trivial, by omega, Nat.le_refl _, fun _ _ => rfl⟩

private theorem sd_md64 (a b d : UInt64) : StackDropLe 8 (Math.mulDiv64 a b d) := fun s r s' hSp hHi h =>
  let ⟨_, _, _, _, hSt, _, hAbv, _⟩ := MathSpecs.mulDiv64_full_spec a b d r s s' ⟨hSp, hHi⟩ h
  ⟨trivial, hSt.1, hSt.2, fun x hx => hAbv x (UInt64.le_iff_toNat_le.mpr hx)⟩
private theorem sd_md64c (a b d : UInt64) : StackDropLe 8 (Math.mulDiv64Ceil a b d) := fun s r s' hSp hHi h =>
  let ⟨_, _, _, _, _, hSt, _, hAbv, _⟩ := MathSpecs.mulDiv64Ceil_full_spec a b d r s s' ⟨hSp, hHi⟩ h
  ⟨trivial, hSt.1, hSt.2, fun x hx => hAbv x (UInt64.le_iff_toNat_le.mpr hx)⟩

private def Reaches {α β : Type} (k : Nat) (P : α → Prop) (K : α → SolanaM β) (s0 : SvmState) (r : β) (s' : SvmState) : Prop :=
  ∃ x s1, P x ∧ s0.stackSp.toNat - k ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s0.stackSp.toNat ∧
    MemAboveEq s1 s0 ∧ K x s1 = .ok r s'

private theorem r_done {α β : Type} {k : Nat} {P : α → Prop} {K : α → SolanaM β}
    {s0 s' : SvmState} {r : β} {x : α} (hp : P x) (h : K x s0 = .ok r s') : Reaches k P K s0 r s' :=
  ⟨x, s0, hp, by omega, Nat.le_refl _, fun _ _ => rfl, h⟩
private theorem r_pure {α β : Type} {k : Nat} {P : α → Prop} {v : α} {K : α → SolanaM β}
    {s0 s' : SvmState} {r : β} (hp : P v) (h : (pure v >>= K) s0 = .ok r s') : Reaches k P K s0 r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h2⟩; rcases (pure_ok_iff _ _ _ _).mp h1 with ⟨rfl, rfl⟩; exact r_done hp h2
private theorem r_last {α β : Type} {k : Nat} {P : α → Prop} {m : SolanaM α} {K : α → SolanaM β}
    {s0 s' : SvmState} {r : β} (hm : StackDropP k P m) (hSp : k ≤ s0.stackSp.toNat)
    (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : (m >>= K) s0 = .ok r s') : Reaches k P K s0 r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨x, s1, h1, h2⟩
  have ⟨hp, hlo, hhi, hmem⟩ := hm s0 x s1 hSp hHi h1; exact ⟨x, s1, hp, hlo, hhi, hmem, h2⟩
private theorem r_bind {α γ β : Type} {k1 k2 : Nat} {Q : γ → Prop} {P : α → Prop}
    {m : SolanaM γ} {f : γ → SolanaM β} {K : α → SolanaM β} {s0 s' : SvmState} {r : β}
    (hm : StackDropP k1 Q m) (hSp : k1 + k2 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hf : ∀ x s1, Q x → k2 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
          f x s1 = .ok r s' → Reaches k2 P K s1 r s') (h : (m >>= f) s0 = .ok r s') : Reaches (k1 + k2) P K s0 r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨x, s1, h1, h2⟩
  have ⟨hq, h1lo, h1hi, h1m⟩ := hm s0 x s1 (by omega) hHi h1
  rcases hf x s1 hq (by omega) (by omega) h2 with ⟨y, s2, hp, h2lo, h2hi, h2m, hK⟩
  exact ⟨y, s2, hp, by omega, by omega, fun u hu => (h2m u hu).trans (h1m u hu), hK⟩
private theorem r_ite {α β : Type} {c : Prop} [Decidable c] {k : Nat} {P : α → Prop}
    {a b : SolanaM β} {K : α → SolanaM β} {s0 s' : SvmState} {r : β}
    (ha : c → a s0 = .ok r s' → Reaches k P K s0 r s') (hb : ¬ c → b s0 = .ok r s' → Reaches k P K s0 r s')
    (h : (if c then a else b) s0 = .ok r s') : Reaches k P K s0 r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact ha hc h
  · exact hb hc h
private theorem r_jp {α γ β : Type} {k1 k2 : Nat} {Q : γ → Prop} {P : α → Prop}
    {jp : γ → SolanaM β} {K : α → SolanaM β} {s0 s' : SvmState} {r : β}
    (h1 : Reaches k1 Q jp s0 r s') (hSp : k1 + k2 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h2 : ∀ x s1, Q x → k2 ≤ s1.stackSp.toNat → s1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
          jp x s1 = .ok r s' → Reaches k2 P K s1 r s') : Reaches (k1 + k2) P K s0 r s' := by
  rcases h1 with ⟨x, s1, hq, h1lo, h1hi, h1m, hjp⟩
  rcases h2 x s1 hq (by omega) (by omega) hjp with ⟨y, s2, hp, h2lo, h2hi, h2m, hK⟩
  exact ⟨y, s2, hp, by omega, by omega, fun u hu => (h2m u hu).trans (h1m u hu), hK⟩
private theorem r_inv {α β : Type} {sInit s0 s' : SvmState} {rem k : Nat} {P : α → Prop} {K : α → SolanaM β} {r : β}
    (hInv : StackInv sInit s0 (rem + k)) (hR : Reaches k P K s0 r s') :
    ∃ x s1, P x ∧ StackInv sInit s1 rem ∧ K x s1 = .ok r s' := by
  rcases hR with ⟨x, s1, hp, hlo, hhi, hm, hK⟩
  exact ⟨x, s1, hp, ⟨by have := hInv.spLo; omega, Nat.le_trans hhi hInv.spHi, fun u hu => (hm u hu).trans (hInv.mem u hu)⟩, hK⟩
private theorem r_doneT {α β : Type} {k : Nat} {K : α → SolanaM β} {s0 s' : SvmState} {r : β} {x : α}
    (h : K x s0 = .ok r s') : Reaches k (fun _ => True) K s0 r s' := r_done trivial h
private theorem r_pureT {α β : Type} {k : Nat} {v : α} {K : α → SolanaM β} {s0 s' : SvmState} {r : β}
    (h : (pure v >>= K) s0 = .ok r s') : Reaches k (fun _ => True) K s0 r s' := r_pure trivial h
private theorem r_invT {α β : Type} {sInit s0 s' : SvmState} {rem k : Nat} {K : α → SolanaM β} {r : β}
    (hInv : StackInv sInit s0 (rem + k)) (hR : Reaches k (fun _ => True) K s0 r s') :
    ∃ x s1, StackInv sInit s1 rem ∧ K x s1 = .ok r s' :=
  let ⟨x, s1, _, hi, hk⟩ := r_inv hInv hR; ⟨x, s1, hi, hk⟩
private theorem r_md_pure {α β : Type} {a b d : UInt64} {v : UInt64 → α} {K : α → SolanaM β}
    {s0 s' : SvmState} {r : β} (hSp : 8 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (Math.mulDiv64 a b d >>= fun x => pure (v x) >>= K) s0 = .ok r s') : Reaches 8 (fun _ => True) K s0 r s' :=
  r_bind (k2 := 0) (sd_md64 a b d) hSp hHi (fun _ _ _ _ _ => r_pureT) h
private theorem r_mdc_pure {α β : Type} {a b d : UInt64} {v : UInt64 → α} {K : α → SolanaM β}
    {s0 s' : SvmState} {r : β} (hSp : 8 ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (Math.mulDiv64Ceil a b d >>= fun x => pure (v x) >>= K) s0 = .ok r s') : Reaches 8 (fun _ => True) K s0 r s' :=
  r_bind (k2 := 0) (sd_md64c a b d) hSp hHi (fun _ _ _ _ _ => r_pureT) h

private theorem bind_loadU8_ok {α : Type} (p o : UInt64) (K : UInt8 → SolanaM α) (s s' : SvmState) (r : α) :
    (loadU8 p o >>= K) s = .ok r s' ↔ K (s.readU8 (p + o)) s = .ok r s' := by
  simp only [bind_ok_iff, loadU8_ok_iff]
  exact ⟨fun ⟨_, _, ⟨h1, h2⟩, h3⟩ => h1 ▸ h2 ▸ h3, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
private theorem bind_loadU16_ok {α : Type} (p o : UInt64) (K : UInt16 → SolanaM α) (s s' : SvmState) (r : α) :
    (loadU16 p o >>= K) s = .ok r s' ↔ K (s.readU16 (p + o)) s = .ok r s' := by
  simp only [bind_ok_iff, loadU16_ok_iff]
  exact ⟨fun ⟨_, _, ⟨h1, h2⟩, h3⟩ => h1 ▸ h2 ▸ h3, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
private theorem bind_loadU32_ok {α : Type} (p o : UInt64) (K : UInt32 → SolanaM α) (s s' : SvmState) (r : α) :
    (loadU32 p o >>= K) s = .ok r s' ↔ K (s.readU32 (p + o)) s = .ok r s' := by
  simp only [bind_ok_iff, loadU32_ok_iff]
  exact ⟨fun ⟨_, _, ⟨h1, h2⟩, h3⟩ => h1 ▸ h2 ▸ h3, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
private theorem bind_loadU64_ok {α : Type} (p o : UInt64) (K : UInt64 → SolanaM α) (s s' : SvmState) (r : α) :
    (loadU64 p o >>= K) s = .ok r s' ↔ K (s.readU64 (p + o)) s = .ok r s' := by
  simp only [bind_ok_iff, loadU64_ok_iff]
  exact ⟨fun ⟨_, _, ⟨h1, h2⟩, h3⟩ => h1 ▸ h2 ▸ h3, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
private theorem peel_req {α : Type} {c : Bool} {e : UInt64} {K : Unit → SolanaM α} {s s' : SvmState} {r : α}
    (h : (SolanaM.require c e >>= K) s = .ok r s') : c = true ∧ K () s = .ok r s' :=
  (DoStep.do_require_bind_ok c e K r s s').mp h
private theorem peel_add {α : Type} {a b : UInt64} {K : UInt64 → SolanaM α} {s s' : SvmState} {r : α}
    (h : (checkedAdd64 a b >>= K) s = .ok r s') : ∃ v, v.toNat = a.toNat + b.toNat ∧ K v s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨v, _, h1, h2⟩
  rcases MathSpecs.checkedAdd64_exact_spec a b v _ _ h1 with ⟨_, _, hn, rfl⟩; exact ⟨v, hn, h2⟩
private theorem peel_ite_pure {α β : Type} {c : Prop} [Decidable c] {A B : SolanaM α} {vA vB : α}
    (K : α → SolanaM β) {s0 s' : SvmState} {r : β}
    (hA : ∀ x s1, A s0 = .ok x s1 → x = vA ∧ s1 = s0) (hB : ∀ x s1, B s0 = .ok x s1 → x = vB ∧ s1 = s0)
    (h : (if c then (A >>= K) else (B >>= K)) s0 = .ok r s') : K (if c then vA else vB) s0 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
  · rcases h with ⟨x, s1, ha, hK⟩; rcases hA x s1 ha with ⟨rfl, rfl⟩; exact hK
  · rcases h with ⟨x, s1, hb, hK⟩; rcases hB x s1 hb with ⟨rfl, rfl⟩; exact hK

/-! ### 4.2 Clock, Oracle Feed & Portfolio Loop Specs -/

private theorem getClockSlotAndTs_spec {s s' : SvmState} {r : UInt64 × UInt64}
    (hSp : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : OracleAdapter.getClockSlotAndTs s = .ok r s') :
    r = (s.slot, s.unixTimestamp) ∧
    s.stackSp.toNat - 40 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MemAboveEq s' s := by
  unfold OracleAdapter.getClockSlotAndTs stackAlloc rawStackAlloc sysGetClock at h
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, pure_ok_iff] at h
  rcases h with ⟨buf, _, hA, rc, _, hC, _, _, ⟨hRc0, rfl⟩, sl, _, ⟨hSl, rfl⟩, ts, _, ⟨hTs, rfl⟩, hR, rfl⟩
  cases hA
  have h40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  have hHiAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat + 40 < 2 ^ 64 := by decide
  let b := s.stackSp - ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8)
  have hbNat : b.toNat = s.stackSp.toNat - 40 := by
    change (s.stackSp - ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8)).toNat = _
    rw [h40, u64_sub_toNat_noWrap (by change 40 ≤ s.stackSp.toNat; omega)]; rfl
  split at hC
  · cases hC; simp at hRc0
  · cases hC
    have hb8  : (b + 8).toNat  = b.toNat + 8  := u64_add_nw (by change b.toNat + 8  < 2 ^ 64; omega)
    have hb16 : (b + 16).toNat = b.toNat + 16 := u64_add_nw (by change b.toNat + 16 < 2 ^ 64; omega)
    have hb24 : (b + 24).toNat = b.toNat + 24 := u64_add_nw (by change b.toNat + 24 < 2 ^ 64; omega)
    have hb32 : (b + 32).toNat = b.toNat + 32 := u64_add_nw (by change b.toNat + 32 < 2 ^ 64; omega)
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hSlEq : sl = s.slot := by
      rw [hSl, u64_add_0]
      change (((((({ s with stackSp := b }.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64 (b + 16) s.epoch).writeU64 (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp).readU64 b) = s.slot
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)), SvmState.readU64_writeU64_same]
    have hTsEq : ts = s.unixTimestamp := by rw [hTs]; exact SvmState.readU64_writeU64_same _ _ _
    refine ⟨by rw [hR, hSlEq, hTsEq], by change s.stackSp.toNat - 40 ≤ b.toNat; omega,
            by change b.toNat ≤ s.stackSp.toNat; omega, fun a ha => ?_⟩
    change (((((({ s with stackSp := b }.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64 (b + 16) s.epoch).writeU64 (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp).mem a) = s.mem a
    rw [mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
        mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
        mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
        mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega),
        mem_writeU64_outside_span _ _ a _ (by omega) (by unfold inSpan; omega)]

private def MemTr (sA sB : SvmState) {α : Type} (m : SolanaM α) : Prop :=
  ∀ r s', m sA = .ok r s' → s' = sA ∧ m sB = .ok r sB
private def StateIndep {α : Type} (m : SolanaM α) : Prop := ∀ sA sB, MemTr sA sB m
private theorem mt_pure {sA sB : SvmState} {α : Type} (v : α) : MemTr sA sB (pure v) := fun _ _ h => by
  rcases (pure_ok_iff _ _ _ _).mp h with ⟨rfl, rfl⟩; exact ⟨rfl, (pure_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩⟩
private theorem mt_fail {sA sB : SvmState} {α : Type} (e : UInt64) : MemTr sA sB (SolanaM.fail e : SolanaM α) := fun _ _ h => by cases h
private theorem mt_req {sA sB : SvmState} (c : Bool) (e : UInt64) : MemTr sA sB (SolanaM.require c e) := fun _ _ h => by
  rcases (require_ok_iff _ _ _ _ _).mp h with ⟨hc, rfl⟩; exact ⟨rfl, (require_ok_iff _ _ _ _ _).mpr ⟨hc, rfl⟩⟩
private theorem mt_bind {sA sB : SvmState} {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    (hm : MemTr sA sB m) (hk : ∀ x, m sA = .ok x sA → MemTr sA sB (k x)) : MemTr sA sB (m >>= k) := fun r s' h => by
  rw [bind_ok_iff] at h; rcases h with ⟨x, s1, h1, h2⟩
  rcases hm x s1 h1 with ⟨rfl, h1'⟩; rcases hk x h1 r s' h2 with ⟨rfl, h2'⟩
  exact ⟨rfl, (bind_ok_iff _ _ _ _ _).mpr ⟨x, sB, h1', h2'⟩⟩
private theorem mt_ite {sA sB : SvmState} {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    (ha : c → MemTr sA sB a) (hb : ¬ c → MemTr sA sB b) : MemTr sA sB (if c then a else b) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ha hc
  · exact hb hc
private theorem mt_ite_jp2 {sA sB : SvmState} {α γ : Type} {c : Prop} [Decidable c]
    {m1 : SolanaM γ} {m2 : γ → SolanaM Unit} {jp : Unit → SolanaM α}
    (h1 : c → MemTr sA sB m1) (h2 : c → ∀ x, MemTr sA sB (m2 x)) (hjp : MemTr sA sB (jp ())) :
    MemTr sA sB (if c then (m1 >>= fun x => m2 x >>= jp) else jp ()) :=
  mt_ite (fun hc => mt_bind (h1 hc) fun x _ => mt_bind (h2 hc x) fun _ _ => hjp) (fun _ => hjp)
private theorem mt_stale_jp {sA sB : SvmState} {α : Type} {c1 c2 : Prop} [Decidable c1] [Decidable c2]
    {v : α} {e : UInt64} {jp : Unit → SolanaM α} (hjp : MemTr sA sB (jp ())) :
    MemTr sA sB (if c1 then (if c2 then pure v else (SolanaM.fail e >>= jp)) else jp ()) :=
  mt_ite (fun _ => mt_ite (fun _ => mt_pure _) (fun _ => mt_bind (mt_fail _) fun _ _ => hjp)) (fun _ => hjp)
private theorem mt_load8 {sA sB : SvmState} {p o : UInt64} (heq : sA.readU8 (p + o) = sB.readU8 (p + o)) :
    MemTr sA sB (loadU8 p o) := fun _ _ h => by
  rcases (loadU8_ok_iff _ _ _ _ _).mp h with ⟨rfl, rfl⟩; exact ⟨rfl, (loadU8_ok_iff _ _ _ _ _).mpr ⟨heq, rfl⟩⟩
private theorem mt_load32 {sA sB : SvmState} {p o : UInt64} (heq : sA.readU32 (p + o) = sB.readU32 (p + o)) :
    MemTr sA sB (loadU32 p o) := fun _ _ h => by
  rcases (loadU32_ok_iff _ _ _ _ _).mp h with ⟨rfl, rfl⟩; exact ⟨rfl, (loadU32_ok_iff _ _ _ _ _).mpr ⟨heq, rfl⟩⟩
private theorem mt_load64 {sA sB : SvmState} {p o : UInt64} (heq : sA.readU64 (p + o) = sB.readU64 (p + o)) :
    MemTr sA sB (loadU64 p o) := fun _ _ h => by
  rcases (loadU64_ok_iff _ _ _ _ _).mp h with ⟨rfl, rfl⟩; exact ⟨rfl, (loadU64_ok_iff _ _ _ _ _).mpr ⟨heq, rfl⟩⟩
private theorem mt_raw64 {sA sB : SvmState} {a : UInt64} (heq : sA.readU64 a = sB.readU64 a) :
    MemTr sA sB (rawLoadU64 a) := fun _ _ h => by
  rcases (rawLoadU64_ok_iff _ _ _ _).mp h with ⟨rfl, rfl⟩; exact ⟨rfl, (rawLoadU64_ok_iff _ _ _ _).mpr ⟨heq, rfl⟩⟩
private theorem mt_pk {sA sB : SvmState} (hMem : MemAboveEq sA sB) {p q : Ptr}
    (hpLo : ACC_MEM_LO.toNat ≤ p.toNat) (hpHi : p.toNat + 32 ≤ 2 ^ 64)
    (hqLo : ACC_MEM_LO.toNat ≤ q.toNat) (hqHi : q.toNat + 32 ≤ 2 ^ 64) :
    MemTr sA sB (pubkeyEq p q) := fun b s' h => by
  have hs := ((pubkeyEq_ok_iff _ _ _ _ _).mp h).2; subst hs; exact ⟨rfl, pubkeyEq_of_memAbove hMem hpLo hpHi hqLo hqHi h⟩
private theorem indep_divU128By64 (hi lo denom : UInt64) : StateIndep (OracleAdapter.divU128By64 hi lo denom) := fun sA sB => by
  unfold OracleAdapter.divU128By64; exact mt_bind (mt_req _ _) fun _ _ => mt_ite (fun _ => mt_pure _) (fun _ => mt_bind (mt_req _ _) fun _ _ => mt_pure _)
private theorem indep_scaleU64ToE6 (val negExp : UInt64) : StateIndep (OracleAdapter.scaleU64ToE6 val negExp) := fun sA sB => by
  unfold OracleAdapter.scaleU64ToE6; exact mt_bind (mt_req _ _) fun _ _ =>
    mt_ite (fun _ => mt_pure _) (fun _ => mt_ite (fun _ => mt_pure _) (fun _ => mt_bind (mt_req _ _) fun _ _ => mt_pure _))
private theorem indep_scaleU128ToE6 (hi lo dec : UInt64) : StateIndep (OracleAdapter.scaleU128ToE6 hi lo dec) := fun sA sB => by
  unfold OracleAdapter.scaleU128ToE6; exact mt_bind (mt_req _ _) fun _ _ =>
    mt_ite (fun _ => mt_ite (fun _ => mt_bind (mt_req _ _) fun _ _ => mt_pure _) (fun _ => indep_divU128By64 _ _ _ sA sB))
           (fun _ => mt_bind (mt_req _ _) fun _ _ => indep_scaleU64ToE6 _ _ sA sB)

private theorem parseOracleFeed_memAbove
    {sA sB : SvmState} (hMem : MemAboveEq sA sB) (feed : AccountView) (expKeyPtr expOwnerPtr expFidPtr : Ptr)
    (feedType : UInt8) (pinFid allowStale : Bool) (maxAge curSlot curTs : UInt64)
    (hFeedLo : ACC_MEM_LO.toNat ≤ feed.toNat)
    (hFeedHi : feed.toNat + 88 + (sB.readU64 (feed + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hKeyLo : ACC_MEM_LO.toNat ≤ expKeyPtr.toNat) (hKeyHi : expKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hOwnLo : ACC_MEM_LO.toNat ≤ expOwnerPtr.toNat) (hOwnHi : expOwnerPtr.toNat + 32 ≤ 2 ^ 64)
    (hFidLo : ACC_MEM_LO.toNat ≤ expFidPtr.toNat) (hFidHi : expFidPtr.toNat + 32 ≤ 2 ^ 64) :
    MemTr sA sB (OracleAdapter.parseOracleFeed feed expKeyPtr expOwnerPtr expFidPtr
      feedType pinFid allowStale maxAge curSlot curTs) := by
  have hKP : (AccountView.keyPtr feed).toNat = feed.toNat + 8 := u64_add_nw (by change feed.toNat + 8 < 2 ^ 64; omega)
  have hOP : (AccountView.ownerPtr feed).toNat = feed.toNat + 40 := u64_add_nw (by change feed.toNat + 40 < 2 ^ 64; omega)
  have hLP : (feed + ABI.accDataLenOffset).toNat = feed.toNat + 80 := u64_add_nw (by change feed.toNat + 80 < 2 ^ 64; omega)
  have hDP : (AccountView.dataPtr feed).toNat = feed.toNat + 88 := u64_add_nw (by change feed.toNat + 88 < 2 ^ 64; omega)
  have hdLenEq : sA.readU64 (feed + ABI.accDataLenOffset) = sB.readU64 (feed + ABI.accDataLenOffset) :=
    readU64_eq_of_memAbove hMem (by omega) (by omega)
  have r8 : ∀ off : UInt64, off.toNat + 1 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat →
      MemTr sA sB (loadU8 (AccountView.dataPtr feed) off) := fun off ho =>
    mt_load8 (by have := u64_add_nw (a := AccountView.dataPtr feed) (b := off) (by omega); exact hMem _ (by omega))
  have r32 : ∀ off : UInt64, off.toNat + 4 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat →
      MemTr sA sB (loadU32 (AccountView.dataPtr feed) off) := fun off ho =>
    mt_load32 (by have := u64_add_nw (a := AccountView.dataPtr feed) (b := off) (by omega); exact readU32_eq_of_memAbove hMem (by omega) (by omega))
  have r64 : ∀ off : UInt64, off.toNat + 8 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat →
      MemTr sA sB (loadU64 (AccountView.dataPtr feed) off) := fun off ho =>
    mt_load64 (by have := u64_add_nw (a := AccountView.dataPtr feed) (b := off) (by omega); exact readU64_eq_of_memAbove hMem (by omega) (by omega))
  unfold OracleAdapter.parseOracleFeed AccountView.dataLen
  refine mt_bind (mt_pk hMem (by omega) (by omega) hKeyLo hKeyHi) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
    mt_bind (mt_pk hMem (by omega) (by omega) hOwnLo hOwnHi) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
    mt_bind (mt_raw64 hdLenEq) fun dLen hDL => ?_
  have hdLenB : dLen = sB.readU64 (feed + ABI.accDataLenOffset) := by rw [← hdLenEq]; exact ((rawLoadU64_ok_iff _ _ _ _).mp hDL).1
  have hSzOf : ∀ {k e : UInt64}, SolanaM.require (dLen >= k) e sA = .ok () sA →
      k.toNat ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := fun h1 => by
    rw [← hdLenB]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((require_ok_iff _ _ _ _ _).mp h1).1)
  refine mt_ite (fun _ => mt_bind (mt_req _ _) fun _ h1 => ?_) (fun _ =>
    mt_ite (fun _ => mt_bind (mt_req _ _) fun _ h1 => ?_) (fun _ =>
    mt_ite (fun _ => mt_bind (mt_req _ _) fun _ h1 => ?_) (fun _ =>
    mt_ite (fun _ => mt_bind (mt_req _ _) fun _ h1 => ?_) (fun _ => mt_fail _))))
  · have hSz : 32 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := hSzOf h1
    exact mt_bind (r32 _ (by change 0 + 4 ≤ _; omega)) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
      mt_bind (r64 _ (by change 8 + 8 ≤ _; omega)) fun _ _ => mt_bind (r64 _ (by change 16 + 8 ≤ _; omega)) fun _ _ =>
      mt_bind (r64 _ (by change 24 + 8 ≤ _; omega)) fun _ _ => mt_stale_jp (mt_bind (mt_req _ _) fun _ _ => mt_pure _)
  · have hSz : 133 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := hSzOf h1
    have hFOff : (AccountView.dataPtr feed + OracleAdapter.PythOff.feedId).toNat = (AccountView.dataPtr feed).toNat + 41 :=
      u64_add_nw (by have : OracleAdapter.PythOff.feedId.toNat = 41 := rfl; omega)
    exact mt_bind (r64 _ (by change 0 + 8 ≤ _; omega)) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
      mt_bind (r8 _ (by change 40 + 1 ≤ _; omega)) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
      mt_ite_jp2 (fun _ => mt_pk hMem (by omega) (by omega) hFidLo hFidHi) (fun _ _ => mt_req _ _)
        (mt_bind (r64 _ (by change 73 + 8 ≤ _; omega)) fun _ _ => mt_bind (r64 _ (by change 81 + 8 ≤ _; omega)) fun _ _ =>
         mt_bind (r32 _ (by change 89 + 4 ≤ _; omega)) fun _ _ => mt_bind (r64 _ (by change 93 + 8 ≤ _; omega)) fun _ _ =>
         mt_bind (r64 _ (by change 125 + 8 ≤ _; omega)) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
         mt_stale_jp (mt_ite
           (fun _ => mt_bind (indep_scaleU64ToE6 _ _ sA sB) fun _ _ => mt_bind (indep_scaleU64ToE6 _ _ sA sB) fun _ _ =>
                     mt_bind (mt_req _ _) fun _ _ => mt_pure _)
           (fun _ => mt_bind (mt_req _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ => mt_pure _)))
  · have hSz : 248 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := hSzOf h1
    refine mt_bind (r64 _ (by change 0 + 8 ≤ _; omega)) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
      mt_bind (r8 _ (by change 8 + 1 ≤ _; omega)) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
      mt_bind (r8 _ (by change 138 + 1 ≤ _; omega)) fun _ _ => mt_bind (r32 _ (by change 143 + 4 ≤ _; omega)) fun _ _ =>
      mt_bind (r32 _ (by change 148 + 4 ≤ _; omega)) fun ll _ => mt_bind (r32 _ (by change 152 + 4 ≤ _; omega)) fun lc _ =>
      mt_bind (mt_req _ _) fun _ h10 => mt_bind (mt_req _ _) fun _ h11 => ?_
    let eOff := OracleAdapter.ChainlinkOff.headerTotal +
      ((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64) * OracleAdapter.ChainlinkOff.entrySize
    have hEOffNW : eOff.toNat + 48 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := by
      have hc10 := ((require_ok_iff _ _ _ _ _).mp h10).1
      have hEntLe : (eOff + OracleAdapter.ChainlinkOff.entrySize).toNat ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := hSzOf h11
      have hpos : 0 < ll.toUInt64.toNat := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc10; exact UInt64.lt_iff_toNat_lt.mp hc10.2
      have hModLt : ((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64).toNat < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ hpos) ll.toNat_lt
      have hMul : (((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64) * OracleAdapter.ChainlinkOff.entrySize).toNat =
          ((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64).toNat * 48 := by
        rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by change _ * 48 < 2 ^ 64; omega)
      have hEVal : eOff.toNat = 200 + ((lc.toUInt64 + ll.toUInt64 - 1) % ll.toUInt64).toNat * 48 := by
        dsimp only [eOff]; rw [UInt64.toNat_add, hMul]; exact Nat.mod_eq_of_lt (by change 200 + _ < 2 ^ 64; omega)
      have hSum := u64_add_nw (a := eOff) (b := OracleAdapter.ChainlinkOff.entrySize) (by change eOff.toNat + 48 < 2 ^ 64; omega)
      have : OracleAdapter.ChainlinkOff.entrySize.toNat = 48 := rfl; omega
    have hSlot := u64_add_nw (a := eOff) (b := OracleAdapter.ChainlinkOff.entrySlot) (by change eOff.toNat + 0 < 2 ^ 64; omega)
    have hLo   := u64_add_nw (a := eOff) (b := OracleAdapter.ChainlinkOff.entryAnswerLo) (by change eOff.toNat + 16 < 2 ^ 64; omega)
    have hHi   := u64_add_nw (a := eOff) (b := OracleAdapter.ChainlinkOff.entryAnswerHi) (by change eOff.toNat + 24 < 2 ^ 64; omega)
    exact mt_bind (r64 _ (by rw [hSlot]; change eOff.toNat + 0 + 8 ≤ _; omega)) fun _ _ =>
      mt_bind (r64 _ (by rw [hLo]; change eOff.toNat + 16 + 8 ≤ _; omega)) fun _ _ =>
      mt_bind (r64 _ (by rw [hHi]; change eOff.toNat + 24 + 8 ≤ _; omega)) fun _ _ =>
      mt_bind (mt_req _ _) fun _ _ => mt_stale_jp (mt_bind (indep_scaleU128ToE6 _ _ _ sA sB) fun _ _ => mt_bind (mt_req _ _) fun _ _ => mt_pure _)
  · have hSz : 2392 ≤ (sB.readU64 (feed + ABI.accDataLenOffset)).toNat := hSzOf h1
    exact mt_bind (r64 _ (by change 0 + 8 ≤ _; omega)) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
      mt_bind (r64 _ (by change 2264 + 8 ≤ _; omega)) fun _ _ => mt_bind (r64 _ (by change 2272 + 8 ≤ _; omega)) fun _ _ =>
      mt_bind (r64 _ (by change 2280 + 8 ≤ _; omega)) fun _ _ => mt_bind (r64 _ (by change 2288 + 8 ≤ _; omega)) fun _ _ =>
      mt_bind (r8  _ (by change 2360 + 1 ≤ _; omega)) fun _ _ => mt_bind (r64 _ (by change 2368 + 8 ≤ _; omega)) fun _ _ =>
      mt_bind (mt_req _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
      mt_stale_jp (mt_bind (indep_divU128By64 _ _ _ sA sB) fun _ _ => mt_bind (indep_divU128By64 _ _ _ sA sB) fun _ _ =>
                   mt_bind (mt_req _ _) fun _ _ => mt_pure _)

private theorem pureM_findPflLegSlotLoop (fData mid i : UInt64) :
    PureM (OracleAmmMatcher.findPflLegSlotLoop fData mid i) := by
  intro s r s' h; unfold OracleAmmMatcher.findPflLegSlotLoop at h; split at h
  · simp only [bind_loadU8_ok, bind_loadU64_ok] at h; split at h
    · exact ((pure_ok_iff _ _ _ _).mp h).2
    · exact pureM_findPflLegSlotLoop fData mid (i + 1) _ r s' h
  · exact ((pure_ok_iff _ _ _ _).mp h).2
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by
  have hMax : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have hLt : i.toNat < 8 := by rw [← hMax]; exact UInt64.lt_iff_toNat_lt.mp ‹i < MAX_LEGS›
  have := u64_add_nw (a := i) (b := 1) (by omega); omega

private theorem pureM_sumCorrGroupMmSideLoop (d fData skipSlot nAllowed : UInt64) (grp side : UInt8) (i acc : UInt64) :
    PureM (OracleAmmMatcher.sumCorrGroupMmSideLoop d fData skipSlot nAllowed grp side i acc) := by
  intro s r s' h; unfold OracleAmmMatcher.sumCorrGroupMmSideLoop at h; split at h
  · have hRec : ∀ nextAcc s0, OracleAmmMatcher.sumCorrGroupMmSideLoop d fData skipSlot nAllowed grp side (i + 1) nextAcc s0 = .ok r s' → s' = s0 :=
      fun nextAcc s0 hr => pureM_sumCorrGroupMmSideLoop d fData skipSlot nAllowed grp side (i + 1) nextAcc s0 r s' hr
    split at h
    · simp only [bind_loadU8_ok] at h; split at h
      · simp only [bind_loadU64_ok] at h; rw [bind_ok_iff] at h; rcases h with ⟨_, _, h3, h⟩
        have hs3 := pureM_findPflLegSlotLoop fData _ 0 _ _ _ h3; subst hs3; split at h
        · simp only [bind_loadU8_ok] at h; split at h
          · simp only [bind_loadU64_ok] at h; rcases peel_add h with ⟨_, _, h⟩; exact hRec _ _ h
          · exact hRec _ _ h
        · exact hRec _ _ h
      · exact hRec _ _ h
    · exact hRec _ _ h
  · exact ((pure_ok_iff _ _ _ _).mp h).2
termination_by nAllowed.toNat - i.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hLt : i.toNat < nAllowed.toNat := UInt64.lt_iff_toNat_lt.mp ‹i < nAllowed›
  have := u64_add_nw (a := i) (b := 1) (by have := nAllowed.toNat_lt; omega); omega

private theorem readU64_writeU32_disjoint (s : SvmState) (a b : UInt64) (v : UInt32)
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) (hDisj : a.toNat + 4 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU32 a v).readU64 b = s.readU64 b :=
  readU64_eq_of_memEqRange hb (memEqRange_of_memEqOutside_span (fun x hx => mem_writeU32_outside s a x v ha hx) hDisj)

private theorem amm_trailing_stores_readback (d execPrice fillQty reqSeq : UInt64) (s0 s' : SvmState)
    (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (hTail : (do storeU64 d AmmOff.quotesBase execPrice; storeU64 d (AmmOff.quotesBase + 8) fillQty
                 storeU32 d AmmOff.magic MAGIC_MRET; storeU32 d AmmOff.status 0; storeU64 d AmmOff.seq reqSeq) s0 = .ok () s') :
    s'.readU64 (d + AmmOff.quotesBase) = execPrice ∧ s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty := by
  simp only [bind_ok_iff, storeU64_ok_iff, storeU32_ok_iff] at hTail
  rcases hTail with ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl⟩
  have h0  : (d + AmmOff.magic).toNat = d.toNat := by change (d + 0).toNat = d.toNat; rw [u64_add_0]
  have h4  : (d + AmmOff.status).toNat = d.toNat + 4 := u64_add_nw (by change d.toNat + 4 < 2 ^ 64; omega)
  have h8  : (d + AmmOff.seq).toNat = d.toNat + 8 := u64_add_nw (by change d.toNat + 8 < 2 ^ 64; omega)
  have h16 : (d + AmmOff.quotesBase).toNat = d.toNat + 16 := u64_add_nw (by change d.toNat + 16 < 2 ^ 64; omega)
  have h24 : (d + (AmmOff.quotesBase + 8)).toNat = d.toNat + 24 := u64_add_nw (by change d.toNat + 24 < 2 ^ 64; omega)
  have h8n : (8 : UInt64).toNat = 8 := rfl
  constructor
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readU64_writeU32_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        SvmState.readU64_writeU64_same]

private theorem amm_jp_readback {c : Prop} [Decidable c] {A B C D E F : SolanaM Unit}
    (d execPrice fillQty reqSeq : UInt64) (s0 s' : SvmState) (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (h : (let tail : SolanaM Unit := do
            storeU64 d AmmOff.quotesBase execPrice; storeU64 d (AmmOff.quotesBase + 8) fillQty
            storeU32 d AmmOff.magic MAGIC_MRET; storeU32 d AmmOff.status 0; storeU64 d AmmOff.seq reqSeq
          SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams >>= fun _ =>
          if c then (A >>= fun _ => B >>= fun _ => C >>= fun _ => D >>= fun _ => E >>= fun _ => F >>= fun _ => tail) else tail) s0 = .ok () s') :
    s'.readU64 (d + AmmOff.quotesBase) = execPrice ∧ s'.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
    0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat := by
  rcases peel_req h with ⟨hPB, h⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at hPB
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩; rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩; rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩; rcases (bind_ok_iff ..).mp h with ⟨_, _, _, hT⟩
    have ⟨h1, h2⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq _ s' hdNW hT; exact ⟨h1, h2, hPB.1, hPB.2⟩
  · have ⟨h1, h2⟩ := amm_trailing_stores_readback d execPrice fillQty reqSeq _ s' hdNW h; exact ⟨h1, h2, hPB.1, hPB.2⟩

/-! ### 4.3 Direct Compiled `oracleAmmQuoteBody` Refinement (T8G/T8H/T8I) -/

private theorem peel_ite_active_leg {β : Type} {c : Prop} [Decidable c] {p1 o1 p2 o2 : UInt64}
    {cond : UInt64 → UInt8 → Bool} {e : UInt64} {K : Unit → SolanaM β} {s s' : SvmState} {r : β}
    (h : (if c then (loadU64 p1 o1 >>= fun x => loadU8 p2 o2 >>= fun y => SolanaM.require (cond x y) e >>= K)
          else K ()) s = .ok r s') : K () s = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · rw [bind_loadU64_ok, bind_loadU8_ok] at h; exact (peel_req h).2
  · exact h

private theorem adjBase_sub_ge (baseSp crossMax rawC : UInt64) :
    baseSp.toNat - crossMax.toNat ≤
      (if baseSp > (if rawC < crossMax then rawC else crossMax) then
        baseSp - (if rawC < crossMax then rawC else crossMax) else 0).toNat := by
  have hcLe : (if rawC < crossMax then rawC else crossMax).toNat ≤ crossMax.toNat := by
    rw [u64_min_toNat]; exact Nat.min_le_right _ _
  by_cases hgt : baseSp > (if rawC < crossMax then rawC else crossMax)
  · simp only [hgt, ↓reduceIte]; rw [u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hgt))]; omega
  · simp only [hgt, ↓reduceIte]
    have : baseSp.toNat ≤ (if rawC < crossMax then rawC else crossMax).toNat :=
      Nat.le_of_not_lt fun hlt => hgt (UInt64.lt_iff_toNat_lt.mpr hlt)
    omega

local macro "peel_loads" h:ident : tactic =>
  `(tactic| repeat (first | rw [bind_loadU8_ok] at $h:ident | rw [bind_loadU16_ok] at $h:ident
                          | rw [bind_loadU32_ok] at $h:ident | rw [bind_loadU64_ok] at $h:ident))

/-- **T8G (`compiled_oracleAmmQuoteBody_nonReducing_refines_quote` — Un-Vacuated Direct Compiled Refinement)** -/
theorem compiled_oracleAmmQuoteBody_nonReducing_refines_quote
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8)
    (s s' : SvmState)
    (hdLo : ACC_MEM_LO.toNat ≤ d.toNat) (hdHi : d.toNat + AmmOff.size.toNat ≤ 2 ^ 64)
    (hsLo : ACC_MEM_LO.toNat ≤ sPtr.toNat) (hsHi : sPtr.toNat + AmmOff.slotStride.toNat ≤ 2 ^ 64)
    (hfLo : ACC_MEM_LO.toNat ≤ feedAcc.toNat)
    (hfHi : feedAcc.toNat + 88 + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk  : OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
              reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s') :
    ∃ ammSlot : UInt64,
      OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok ammSlot s ∧
      let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
      let ammSide : UInt8 :=
        if ammSlot < MAX_LEGS then
          s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
        else SIDE_FLAT
      let ammInv : UInt64 :=
        if ammSlot < MAX_LEGS then
          s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis)
        else 0
      let isReducing : Bool :=
        (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
        (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
      let maxFill   := s.readU64 (sPtr + AmmSlotOff.maxFillQty)
      let maxInv    := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let confMult  := s.readU64 (d + AmmOff.confMultBps)
      let baseSp    := s.readU64 (d + AmmOff.baseSpreadBps)
      let crossMax  := (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64
      let mktFeeBps := (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64
      let maxMoveDelta := (markP.toNat * maxMove.toNat) / BPS_DEN.toNat
      let markHi := markP.toNat + maxMoveDelta
      let markLo := if markP.toNat > maxMoveDelta then markP.toNat - maxMoveDelta else 1
      let execPrice := (s'.readU64 (d + AmmOff.quotesBase)).toNat
      let fillQty   := (s'.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      isReducing = true ∨
      (∃ feedP feedC edgeBps : UInt64,
        OracleAdapter.parseOracleFeed feedAcc
          (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner) (sPtr + AmmSlotOff.feedId)
          (s.readU8 (sPtr + AmmSlotOff.feedType))
          ((s.readU8 (sPtr + AmmSlotOff.flags) &&& 1) != 0)
          false
          (s.readU64 (sPtr + AmmSlotOff.maxFeedAge))
          s.slot s.unixTimestamp s = .ok (feedP, feedC) s ∧
        let confPad :=
          if feedC.toNat > 0 ∧ confMult.toNat > 0 then
            (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
          else 0
        fillQty = min maxQty.toNat maxFill.toNat ∧
        ammInv.toNat + fillQty ≤ maxInv.toNat ∧
        0 < execPrice ∧ execPrice ≤ MAX_PRICE.toNat ∧
        (baseSp.toNat - crossMax.toNat) + mktFeeBps.toNat ≤ edgeBps.toNat ∧
        (isBuying = true →
          ammNonReducingBuyQuote markP.toNat feedP.toNat confPad edgeBps.toNat markHi =
            some execPrice) ∧
        (isBuying = false →
          ammNonReducingSellQuote markP.toNat feedP.toNat confPad edgeBps.toNat markLo =
            some execPrice)) := by
  have hdSize : AmmOff.size.toNat = 1712 := rfl; have hsSize : AmmOff.slotStride.toNat = 176 := rfl
  have hdNW : d.toNat + 32 ≤ 2 ^ 64 := by omega
  unfold OracleAmmMatcher.oracleAmmQuoteBody at hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨ammSlot, s1, hS1, hOk⟩
  have hs1Eq : s1 = s := pureM_findPflLegSlotLoop fData mid 0 s ammSlot s1 hS1; subst s1
  refine ⟨ammSlot, hS1, ?_⟩; dsimp only
  have hOk := peel_ite_pure _ (fun _ _ h => (loadU8_ok_iff _ _ _ _ _).mp h) (fun _ _ h => (pure_ok_iff _ _ _ _).mp h) hOk
  have hOk := peel_ite_pure _ (fun _ _ h => (loadU64_ok_iff _ _ _ _ _).mp h) (fun _ _ h => (pure_ok_iff _ _ _ _).mp h) hOk
  let ammSide := if ammSlot < MAX_LEGS then s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side) else SIDE_FLAT
  let ammInv := if ammSlot < MAX_LEGS then s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0
  let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  by_cases hRed : ((isBuying && ammSide == SIDE_LONG && ammInv > 0) || (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = true
  · exact Or.inl hRed
  · right
    have hRedFalse : ((isBuying && ammSide == SIDE_LONG && ammInv > 0) || (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = false :=
      Bool.eq_false_iff.mpr hRed
    -- 1. lpEquity & Clock (256 → 216)
    peel_loads hOk; rcases peel_add hOk with ⟨_, _, hOk⟩
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨curSlot, curTs⟩, sCur, hClk, hOk⟩
    have ⟨hClkEq, hspLo, hspHi, hMem⟩ := getClockSlotAndTs_spec (by omega) hSpHi hClk
    rcases Prod.mk.inj hClkEq with ⟨rfl, rfl⟩
    have hInv : StackInv s sCur 216 := ⟨by omega, Nat.le_trans hspHi hSpHi, hMem⟩; clear hClk hspLo hspHi hMem
    -- 2. Oracle feed fields & parseOracleFeed
    peel_loads hOk
    rw [hInv.r8 hsLo (by change sPtr.toNat + 0 < 2 ^ 64; omega),
        hInv.r8 hsLo (by change sPtr.toNat + 1 < 2 ^ 64; omega),
        hInv.r64 hsLo (by change sPtr.toNat + 24 + 8 ≤ 2 ^ 64; omega)] at hOk
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨feedP, feedC⟩, s10, hPF, hOk⟩
    have hPF_s : s10 = sCur ∧ OracleAdapter.parseOracleFeed feedAcc
        (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner) (sPtr + AmmSlotOff.feedId)
        (s.readU8 (sPtr + AmmSlotOff.feedType)) ((s.readU8 (sPtr + AmmSlotOff.flags) &&& 1) != 0)
        false (s.readU64 (sPtr + AmmSlotOff.maxFeedAge)) s.slot s.unixTimestamp s = .ok (feedP, feedC) s := by
      have := u64_add_nw (a := sPtr) (b := AmmSlotOff.feedAccount) (by change sPtr.toNat + 40 < 2 ^ 64; omega)
      have := u64_add_nw (a := sPtr) (b := AmmSlotOff.feedOwner) (by change sPtr.toNat + 72 < 2 ^ 64; omega)
      have := u64_add_nw (a := sPtr) (b := AmmSlotOff.feedId) (by change sPtr.toNat + 104 < 2 ^ 64; omega)
      have : AmmSlotOff.feedAccount.toNat = 40 := rfl; have : AmmSlotOff.feedOwner.toNat = 72 := rfl
      have : AmmSlotOff.feedId.toNat = 104 := rfl
      exact parseOracleFeed_memAbove hInv.mem feedAcc _ _ _ _ _ _ _ _ _
        hfLo hfHi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (feedP, feedC) s10 hPF
    rcases hPF_s with ⟨rfl, hPF_s⟩; clear hPF
    -- 3. maxC (216 → 208), slot/AMM reads, confPad (208 → 200), maxMoveDelta (200 → 192)
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 208) hInv (r_last (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi hOk)
    have hOk := (peel_req hOk).2; peel_loads hOk
    rw [hInv.r64 hsLo (by change sPtr.toNat + 16 + 8 ≤ 2 ^ 64; omega),
        hInv.r64 hsLo (by change sPtr.toNat + 8 + 8 ≤ 2 ^ 64; omega),
        hInv.r64 hdLo (by change d.toNat + 248 + 8 ≤ 2 ^ 64; omega)] at hOk
    let confMult := s.readU64 (d + AmmOff.confMultBps)
    obtain ⟨confPad, sCur, hConfPadNat, hInv, hOk⟩ := r_inv (rem := 200) hInv
      (r_ite (P := fun cp : UInt64 => cp.toNat =
        if feedC.toNat > 0 ∧ confMult.toNat > 0 then (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat else 0)
        (fun hCnd h => r_last (k := 8) (fun st cp s1 hSp hHi hCP => by
          have ⟨_, hCPNat, _, _, _, hSt, _, hAbv, _⟩ := MathSpecs.mulDiv64Ceil_full_spec feedC confMult BPS_DEN cp st s1 ⟨hSp, hHi⟩ hCP
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCnd
          have hPos : feedC.toNat > 0 ∧ confMult.toNat > 0 := ⟨UInt64.lt_iff_toNat_lt.mp hCnd.1, UInt64.lt_iff_toNat_lt.mp hCnd.2⟩
          exact ⟨by simp [hPos, hCPNat, MathSpecs.ceilMulDiv, MathSpecs.ceilDiv],
                 hSt.1, hSt.2, fun x hx => hAbv x (UInt64.le_iff_toNat_le.mpr hx)⟩) (by have := hInv.spLo; omega) hInv.spHi h)
        (fun hCnd => r_pure (by
          have hNP : ¬ (feedC.toNat > 0 ∧ confMult.toNat > 0) := fun ⟨h1, h2⟩ => hCnd (by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨UInt64.lt_iff_toNat_lt.mpr h1, UInt64.lt_iff_toNat_lt.mpr h2⟩)
          simp [hNP])) hOk)
    obtain ⟨maxMoveDelta, sCur, hMMDNat, hInv, hOk⟩ := r_inv (rem := 192) hInv
      (r_last (k := 8) (P := fun v : UInt64 => v.toNat = (markP.toNat * maxMove.toNat) / BPS_DEN.toNat)
        (fun st v s1 hSp hHi hM =>
          let ⟨_, hN, _, _, hSt, _, hAbv, _⟩ := MathSpecs.mulDiv64_full_spec markP maxMove BPS_DEN v st s1 ⟨hSp, hHi⟩ hM
          ⟨hN, hSt.1, hSt.2, fun x hx => hAbv x (UInt64.le_iff_toNat_le.mpr hx)⟩) (by have := hInv.spLo; omega) hInv.spHi hOk)
    rcases peel_add hOk with ⟨markHi, hMarkHiNat, hOk⟩; peel_loads hOk
    -- 4. Active-leg check (192 → 192), prev EWMA reads, curVol (192 → 176), curFlow (176 → 160)
    have hOk := peel_ite_active_leg hOk; peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 176) (k := 16) hInv
      (r_ite
        (fun _ h => r_jp (k1 := 8) (k2 := 8) (Q := fun _ => True)
          (r_ite (fun _ => r_pureT) (fun _ h => r_last (sd_md64c _ _ _) (by have := hInv.spLo; omega) hInv.spHi h) h)
          (by have := hInv.spLo; omega) hInv.spHi fun _ _ _ hSp hHi h =>
            r_jp (k1 := 8) (k2 := 0) (Q := fun _ => True)
              (r_ite (fun _ => r_md_pure hSp hHi) (fun _ => r_pureT) h) hSp hHi fun _ _ _ _ _ => r_pureT)
        (fun _ => r_pureT) hOk)
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 160) (k := 16) hInv
      (r_ite
        (fun _ h => r_jp (k1 := 8) (k2 := 8) (Q := fun _ => True)
          (r_ite (fun _ => r_pureT)
            (fun _ h => r_ite (fun _ => r_mdc_pure (by have := hInv.spLo; omega) hInv.spHi)
                              (fun _ => r_mdc_pure (by have := hInv.spLo; omega) hInv.spHi) h) h)
          (by have := hInv.spLo; omega) hInv.spHi fun _ _ _ hSp hHi h =>
            r_ite (fun _ h => r_bind (k2 := 0) (sd_md64 _ _ _) hSp hHi (fun _ _ _ _ _ => r_ite (fun _ => r_pureT) (fun _ => r_pureT)) h)
                  (fun _ => r_pureT) h)
        (fun _ => r_pureT) hOk)
    -- 5. Non-reducing branch (`isReducing = false`)
    dsimp only [ammSide, ammInv, isBuying] at hRedFalse
    simp -zeta only [hRedFalse, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hOk
    peel_loads hOk; have hOk := (peel_req hOk).2
    rcases peel_add hOk with ⟨postInv, hPostNat, hOk⟩
    rcases peel_req hOk with ⟨hPostLeMax, hOk⟩; peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 144) (k := 16) hInv
      (r_ite (fun _ h => r_bind (k2 := 8) (sd_md64c _ _ _) (by have := hInv.spLo; omega) hInv.spHi
                (fun _ _ _ hSp hHi h => r_bind (k2 := 0) (sd_md64 _ _ _) hSp hHi (fun _ _ _ _ _ h => r_doneT (x := ()) (peel_req h).2) h) h)
             (fun _ => r_doneT (x := ())) hOk)
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 136) hInv (r_last (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi hOk)
    peel_loads hOk; rw [hInv.r64 (off := AmmOff.baseSpreadBps) hdLo (by change d.toNat + 144 + 8 ≤ 2 ^ 64; omega)] at hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 128) hInv (r_last (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi hOk)
    peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 104) (k := 24) hInv
      (r_ite (fun _ h => r_bind (k2 := 16) (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi (fun _ _ _ hSp hHi h =>
                r_bind (k2 := 8) (sd_md64 _ _ _) hSp hHi (fun _ _ _ hSp hHi h => r_last (sd_md64 _ _ _) hSp hHi h) h) h)
             (fun _ => r_pureT) hOk)
    peel_loads hOk; rw [hInv.r16 hdLo (by change d.toNat + 170 + 2 ≤ 2 ^ 64; omega)] at hOk
    -- 6. adjBase (104 → 96) with `baseSp - crossMax ≤ adjBase`
    obtain ⟨adjBase, sCur, hAdjGe, hInv, hOk⟩ := r_inv (rem := 96) (k := 8) hInv
      (r_ite (P := fun v : UInt64 => (s.readU64 (d + AmmOff.baseSpreadBps)).toNat - (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64.toNat ≤ v.toNat)
        (fun _ h => r_bind (k2 := 8) (sd_pureM (pureM_sumCorrGroupMmSideLoop _ _ _ _ _ _ _ _)) (by have := hInv.spLo; omega) hInv.spHi
          (fun _ _ _ hSp hHi h => r_bind (k2 := 8) (sd_pureM (pureM_sumCorrGroupMmSideLoop _ _ _ _ _ _ _ _)) hSp hHi
            (fun _ _ _ hSp hHi h => r_ite
              (fun _ h => r_bind (k2 := 0) (sd_md64 _ _ _) hSp hHi (fun rawC _ _ _ _ h => r_ite
                (fun _ => r_pure (adjBase_sub_ge _ _ rawC))
                (fun _ h => let ⟨v, hv, hk⟩ := peel_add h; r_done (by omega) hk) h) h)
              (fun _ => r_pure (by omega)) h) h) h)
        (fun _ => r_pure (by omega)) hOk)
    -- 7. volPad (96 → 88), toxicPad (88 → 80), basisPad (80 → 64), mktFeeBps, edgeBps
    peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 88) (k := 8) hInv
      (r_ite (fun _ => r_md_pure (by have := hInv.spLo; omega) hInv.spHi) (fun _ => r_pureT) hOk)
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 80) (k := 8) hInv
      (r_ite (fun _ => r_md_pure (by have := hInv.spLo; omega) hInv.spHi) (fun _ => r_pureT) hOk)
    peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 64) (k := 16) hInv
      (r_ite (fun _ h => r_bind (k2 := 8) (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi
                (fun _ _ _ hSp hHi => r_md_pure hSp hHi) h) (fun _ => r_pureT) hOk)
    peel_loads hOk; rw [hInv.r16 hsLo (by change sPtr.toNat + 4 + 2 ≤ 2 ^ 64; omega)] at hOk
    rcases peel_add hOk with ⟨a0, hA0, hOk⟩; rcases peel_add hOk with ⟨_, _, hOk⟩
    rcases peel_add hOk with ⟨edge0, hE0, hOk⟩; rcases peel_add hOk with ⟨_, _, hOk⟩
    rcases peel_add hOk with ⟨b1, hB1, hOk⟩; rcases peel_add hOk with ⟨edge1, hE1, hOk⟩
    rcases peel_add hOk with ⟨edgeBps, hEB, hOk⟩
    have hSpQuote : 8 ≤ sCur.stackSp.toNat := by have := hInv.spLo; omega
    have hEdgeLower : ((s.readU64 (d + AmmOff.baseSpreadBps)).toNat - (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64.toNat) +
        (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64.toNat ≤ edgeBps.toNat := by omega
    let fillQty := if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty else s.readU64 (sPtr + AmmSlotOff.maxFillQty)
    have hFillEqMin : fillQty.toNat = min maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat := u64_min_toNat _ _
    have hPostInvLeMax : ammInv.toNat + fillQty.toNat ≤ (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat := by
      have : postInv.toNat ≤ (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hPostLeMax)
      dsimp only [ammInv, fillQty]; omega
    have hMarkHiEq : markHi.toNat = markP.toNat + (markP.toNat * maxMove.toNat) / BPS_DEN.toNat := by rw [hMarkHiNat, hMMDNat]
    have hMarkLoEq : (if markP > maxMoveDelta then markP - maxMoveDelta else 1).toNat =
        if markP.toNat > (markP.toNat * maxMove.toNat) / BPS_DEN.toNat then
          markP.toNat - (markP.toNat * maxMove.toNat) / BPS_DEN.toNat else 1 := by
      rw [← hMMDNat]; split <;> rename_i hgt
      · have hgtN : maxMoveDelta.toNat < markP.toNat := UInt64.lt_iff_toNat_lt.mp hgt
        simp only [hgtN, ↓reduceIte]; exact u64_sub_toNat_noWrap (Nat.le_of_lt hgtN)
      · have hleN : ¬ (maxMoveDelta.toNat < markP.toNat) := fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [hleN, ↓reduceIte]; rfl
    -- 8. Quote branch (Buy / Sell) + trailing stores readback
    refine ⟨feedP, feedC, edgeBps, hPF_s, ?_⟩
    cases hBuy : isBuying
    · simp only [isBuying] at hBuy; simp only [hBuy, Bool.false_eq_true, ↓reduceIte] at hOk
      rcases peel_req hOk with ⟨hLoGtConf, hOk⟩
      rw [bind_ok_iff] at hOk; rcases hOk with ⟨dlt, _, hDlt, hOk⟩
      have ⟨_, hDltNat0, _, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hSpQuote hDlt
      rcases peel_req hOk with ⟨hRefGtDlt, hOk⟩; rcases peel_req hOk with ⟨hBidGeLo, hOk⟩
      rw [bind_ok_iff] at hOk; rcases hOk with ⟨execPrice, _, hPure, hTail⟩
      rcases (pure_ok_iff _ _ _ _).mp hPure with ⟨hExecEqBid, rfl⟩
      have ⟨hRP, hRQ, hPos, hMaxP⟩ := amm_jp_readback d execPrice fillQty reqSeq _ s' hdNW hTail
      let lo := if markP < feedP then markP else feedP
      let markLo := if markP > maxMoveDelta then markP - maxMoveDelta else 1
      have hMin : lo.toNat = min markP.toNat feedP.toNat := u64_min_toNat _ _
      have hLoGtNat : confPad.toNat < min markP.toNat feedP.toNat := by rw [← hMin]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLoGtConf)
      have hRefNat : (lo - confPad).toNat = min markP.toNat feedP.toNat - confPad.toNat := by rw [u64_sub_toNat_noWrap (by omega), hMin]
      have hDltNat : dlt.toNat = ((min markP.toNat feedP.toNat - confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat := by rw [hDltNat0, ← hRefNat]
      have hRefGtNat : dlt.toNat < min markP.toNat feedP.toNat - confPad.toNat := by rw [← hRefNat]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hRefGtDlt)
      have hBidNat : execPrice.toNat = (min markP.toNat feedP.toNat - confPad.toNat) - ((min markP.toNat feedP.toNat - confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat := by
        rw [hExecEqBid, u64_sub_toNat_noWrap (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hRefGtDlt))), hRefNat, hDltNat]
      have hBidGeNat : markLo.toNat ≤ execPrice.toNat := by rw [hExecEqBid]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBidGeLo)
      refine ⟨by rw [hRQ]; exact hFillEqMin, by rw [hRQ]; exact hPostInvLeMax,
        by rw [hRP]; exact hPos, by rw [hRP]; exact hMaxP, hEdgeLower, fun h => by simp [hBuy] at h, fun _ => ?_⟩
      rw [hRP, ← hConfPadNat, ← hMarkLoEq]; unfold ammNonReducingSellQuote; dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show min markP.toNat feedP.toNat > confPad.toNat from hLoGtNat)),
          ite_eq_left_of_eq_true _ _ (eq_true (by rw [← hDltNat]; exact hRefGtNat)),
          ite_eq_left_of_eq_true _ _ (eq_true (by rw [← hBidNat]; exact hBidGeNat))]
      exact congrArg some hBidNat.symm
    · simp only [isBuying] at hBuy; simp only [hBuy, ↓reduceIte] at hOk
      rcases peel_add hOk with ⟨refP, hRefNat, hOk⟩
      rw [bind_ok_iff] at hOk; rcases hOk with ⟨dlt, _, hDlt, hOk⟩
      have ⟨_, hDltNat0, _, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hSpQuote hDlt
      rcases peel_add hOk with ⟨ask, hAskNat, hOk⟩; rcases peel_req hOk with ⟨hAskLeHi, hOk⟩
      rw [bind_ok_iff] at hOk; rcases hOk with ⟨execPrice, _, hPure, hTail⟩
      rcases (pure_ok_iff _ _ _ _).mp hPure with ⟨hExecEqAsk, rfl⟩
      have ⟨hRP, hRQ, hPos, hMaxP⟩ := amm_jp_readback d execPrice fillQty reqSeq _ s' hdNW hTail
      have hAskEq : execPrice.toNat = (max markP.toNat feedP.toNat + confPad.toNat) + ((max markP.toNat feedP.toNat + confPad.toNat) * edgeBps.toNat) / BPS_DEN.toNat := by
        rw [hExecEqAsk, hAskNat, hDltNat0, hRefNat, u64_max_toNat]
      have hAskLe : execPrice.toNat ≤ markHi.toNat := by rw [hExecEqAsk]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hAskLeHi)
      refine ⟨by rw [hRQ]; exact hFillEqMin, by rw [hRQ]; exact hPostInvLeMax,
        by rw [hRP]; exact hPos, by rw [hRP]; exact hMaxP, hEdgeLower, fun _ => ?_, fun h => by simp [hBuy] at h⟩
      rw [hRP, ← hConfPadNat, ← hMarkHiEq]; unfold ammNonReducingBuyQuote; dsimp only
      rw [← hAskEq, ite_eq_left_of_eq_true _ _ (eq_true hAskLe)]

/-- **T8H (`compiled_oracleAmmQuoteBody_s3_any_taker_bound` — Un-Vacuated End-to-End S3 Bound)** -/
theorem compiled_oracleAmmQuoteBody_s3_any_taker_bound
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64) (mode takerIsLong isRamping : UInt8) (s s' : SvmState)
    (hdLo : ACC_MEM_LO.toNat ≤ d.toNat) (hdHi : d.toNat + AmmOff.size.toNat ≤ 2 ^ 64)
    (hsLo : ACC_MEM_LO.toNat ≤ sPtr.toNat) (hsHi : sPtr.toNat + AmmOff.slotStride.toNat ≤ 2 ^ 64)
    (hfLo : ACC_MEM_LO.toNat ≤ feedAcc.toNat) (hfHi : feedAcc.toNat + 88 + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk  : OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
              reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s') :
    ∃ ammSlot : UInt64,
      OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok ammSlot s ∧
      let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
      let ammSide : UInt8 := if ammSlot < MAX_LEGS then s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side) else SIDE_FLAT
      let ammInv : UInt64 := if ammSlot < MAX_LEGS then s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0
      let isReducing : Bool := (isBuying && ammSide == SIDE_LONG && ammInv > 0) || (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
      let maxFill := s.readU64 (sPtr + AmmSlotOff.maxFillQty); let maxInv := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let confMult := s.readU64 (d + AmmOff.confMultBps); let baseSp := s.readU64 (d + AmmOff.baseSpreadBps)
      let crossMax := (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64; let mktFeeBps := (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64
      let execPrice := (s'.readU64 (d + AmmOff.quotesBase)).toNat; let fillQty := (s'.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      isReducing = true ∨
      (∃ feedP feedC edgeBps : UInt64,
        OracleAdapter.parseOracleFeed feedAcc (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner) (sPtr + AmmSlotOff.feedId)
          (s.readU8 (sPtr + AmmSlotOff.feedType)) ((s.readU8 (sPtr + AmmSlotOff.flags) &&& 1) != 0) false
          (s.readU64 (sPtr + AmmSlotOff.maxFeedAge)) s.slot s.unixTimestamp s = .ok (feedP, feedC) s ∧
        let confPad := if feedC.toNat > 0 ∧ confMult.toNat > 0 then (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat else 0
        fillQty = min maxQty.toNat maxFill.toNat ∧ ammInv.toNat + fillQty ≤ maxInv.toNat ∧
        (baseSp.toNat - crossMax.toNat) + mktFeeBps.toNat ≤ edgeBps.toNat ∧
        (∀ P_true Δ_age takerFee : Nat, isBuying = true → P_true ≤ feedP.toNat + Δ_age →
          let dlt := ((max markP.toNat feedP.toNat + confPad) * edgeBps.toNat) / BPS_DEN.toNat
          P_true - (execPrice + takerFee) ≤ Δ_age - (confPad + dlt + takerFee) ∧
          ((P_true - (execPrice + takerFee)) * fillQty) / POS_SCALE.toNat ≤ ((Δ_age - (confPad + dlt + takerFee)) * maxInv.toNat) / POS_SCALE.toNat ∧
          (Δ_age ≤ confPad + dlt + takerFee → P_true ≤ execPrice + takerFee)) ∧
        (∀ P_true Δ_age takerFee : Nat, isBuying = false → feedP.toNat ≤ P_true + Δ_age →
          let dlt := ((min markP.toNat feedP.toNat - confPad) * edgeBps.toNat) / BPS_DEN.toNat
          (execPrice - takerFee) - P_true ≤ Δ_age - (confPad + dlt + takerFee) ∧
          (((execPrice - takerFee) - P_true) * fillQty) / POS_SCALE.toNat ≤ ((Δ_age - (confPad + dlt + takerFee)) * maxInv.toNat) / POS_SCALE.toNat ∧
          (Δ_age ≤ confPad + dlt + takerFee → execPrice ≤ P_true + takerFee))) := by
  obtain ⟨ammSlot, hSlot, hBody⟩ := compiled_oracleAmmQuoteBody_nonReducing_refines_quote
    d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping
    s s' hdLo hdHi hsLo hsHi hfLo hfHi hSpLo hSpHi hOk
  refine ⟨ammSlot, hSlot, ?_⟩
  rcases hBody with hRed | ⟨feedP, feedC, edgeBps, hPF, hFillEq, hPostLe, _, _, hEdgeLo, hBuy, hSell⟩
  · exact Or.inl hRed
  · right
    have hQtyLe : (s'.readU64 (d + (AmmOff.quotesBase + 8))).toNat ≤ (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat := by omega
    refine ⟨feedP, feedC, edgeBps, hPF, hFillEq, hPostLe, hEdgeLo, ?_, ?_⟩
    · intro P Δ f hB hD
      have ⟨h1, h2, h3⟩ := amm_any_taker_pyth_staleness_buy_edge_bounded markP.toNat feedP.toNat _ edgeBps.toNat _ _ P Δ f _ _ (hBuy hB) hD hQtyLe
      exact ⟨h1, h2, fun hC => (h3 hC).1⟩
    · intro P Δ f hS hD
      have ⟨h1, h2, h3⟩ := amm_any_taker_pyth_staleness_sell_edge_bounded markP.toNat feedP.toNat _ edgeBps.toNat _ _ P Δ f _ _ (hSell hS) hD hQtyLe
      exact ⟨h1, h2, fun hC => (h3 hC).1⟩

/-- **T8I (`compiled_oracleAmmQuoteBody_flat_forces_nonReducing` — Non-Vacuity Sanity Check)** -/
theorem compiled_oracleAmmQuoteBody_flat_forces_nonReducing
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64) (mode takerIsLong isRamping : UInt8) (s s' : SvmState)
    (hdLo : ACC_MEM_LO.toNat ≤ d.toNat) (hdHi : d.toNat + AmmOff.size.toNat ≤ 2 ^ 64)
    (hsLo : ACC_MEM_LO.toNat ≤ sPtr.toNat) (hsHi : sPtr.toNat + AmmOff.slotStride.toNat ≤ 2 ^ 64)
    (hfLo : ACC_MEM_LO.toNat ≤ feedAcc.toNat) (hfHi : feedAcc.toNat + 88 + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFlat : ∀ slot : UInt64, OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok slot s →
      slot < MAX_LEGS → s.readU64 (fData + PflOff.headerSize + slot * PflOff.legStride + LegOff.rawBasis) = 0)
    (hOk  : OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
              reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s') :
    let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
    let maxFill := s.readU64 (sPtr + AmmSlotOff.maxFillQty); let maxInv := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
    let confMult := s.readU64 (d + AmmOff.confMultBps); let baseSp := s.readU64 (d + AmmOff.baseSpreadBps)
    let crossMax := (s.readU16 (d + AmmOff.crossBetaBps)).toUInt64; let mktFeeBps := (s.readU16 (sPtr + AmmSlotOff.tradeFeeBps)).toUInt64
    let maxMoveDelta := (markP.toNat * maxMove.toNat) / BPS_DEN.toNat
    let markHi := markP.toNat + maxMoveDelta; let markLo := if markP.toNat > maxMoveDelta then markP.toNat - maxMoveDelta else 1
    let execPrice := (s'.readU64 (d + AmmOff.quotesBase)).toNat; let fillQty := (s'.readU64 (d + (AmmOff.quotesBase + 8))).toNat
    ∃ feedP feedC edgeBps : UInt64,
      OracleAdapter.parseOracleFeed feedAcc (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner) (sPtr + AmmSlotOff.feedId)
        (s.readU8 (sPtr + AmmSlotOff.feedType)) ((s.readU8 (sPtr + AmmSlotOff.flags) &&& 1) != 0) false
        (s.readU64 (sPtr + AmmSlotOff.maxFeedAge)) s.slot s.unixTimestamp s = .ok (feedP, feedC) s ∧
      let confPad := if feedC.toNat > 0 ∧ confMult.toNat > 0 then (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat else 0
      fillQty = min maxQty.toNat maxFill.toNat ∧ fillQty ≤ maxInv.toNat ∧
      0 < execPrice ∧ execPrice ≤ MAX_PRICE.toNat ∧ (baseSp.toNat - crossMax.toNat) + mktFeeBps.toNat ≤ edgeBps.toNat ∧
      (isBuying = true → ammNonReducingBuyQuote markP.toNat feedP.toNat confPad edgeBps.toNat markHi = some execPrice) ∧
      (isBuying = false → ammNonReducingSellQuote markP.toNat feedP.toNat confPad edgeBps.toNat markLo = some execPrice) := by
  obtain ⟨ammSlot, hSlot, hBody⟩ := compiled_oracleAmmQuoteBody_nonReducing_refines_quote
    d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping
    s s' hdLo hdHi hsLo hsHi hfLo hfHi hSpLo hSpHi hOk
  have hInvZero : (if ammSlot < MAX_LEGS then
      s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0) = 0 := by
    split
    · exact hFlat ammSlot hSlot ‹_›
    · rfl
  rcases hBody with hRed | ⟨feedP, feedC, edgeBps, hPF, hFillEq, hPostLe, hPos, hMaxP, hEdgeLo, hBuy, hSell⟩
  · simp only [hInvZero] at hRed; simp at hRed
  · rw [hInvZero] at hPostLe
    exact ⟨feedP, feedC, edgeBps, hPF, hFillEq, by simpa using hPostLe, hPos, hMaxP, hEdgeLo, hBuy, hSell⟩

/-! ===========================================================================
    SECTION 5: COMPILED `OracleAmmMatcher` DEX-PINNING, ANTI-DOS & POST-ADL PROOFS
    =========================================================================== -/

private theorem pureM_parseOracleFeed (feed : AccountView) (expKeyPtr expOwnerPtr expFidPtr : Ptr)
    (feedType : UInt8) (pinFid allowStale : Bool) (maxAge curSlot curTs : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed expKeyPtr expOwnerPtr expFidPtr
      feedType pinFid allowStale maxAge curSlot curTs) := by
  intro s r s' h
  have hPk : ∀ p q : Ptr, MemTr s s (pubkeyEq p q) := fun p q b s1 h1 => by
    have hs := ((pubkeyEq_ok_iff ..).mp h1).2; subst hs; exact ⟨rfl, h1⟩
  have hMt : MemTr s s (OracleAdapter.parseOracleFeed feed expKeyPtr expOwnerPtr expFidPtr
      feedType pinFid allowStale maxAge curSlot curTs) := by
    unfold OracleAdapter.parseOracleFeed AccountView.dataLen
    refine mt_bind (hPk _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
      mt_bind (hPk _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
      mt_bind (mt_raw64 rfl) fun _ _ => ?_
    refine mt_ite (fun _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_bind (mt_load32 rfl) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_bind (mt_load64 rfl) fun _ _ => mt_bind (mt_load64 rfl) fun _ _ =>
        mt_bind (mt_load64 rfl) fun _ _ => mt_stale_jp (mt_bind (mt_req _ _) fun _ _ => mt_pure _))
      (fun _ => mt_ite (fun _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_bind (mt_load64 rfl) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_bind (mt_load8 rfl) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_ite_jp2 (fun _ => hPk _ _) (fun _ _ => mt_req _ _)
          (mt_bind (mt_load64 rfl) fun _ _ => mt_bind (mt_load64 rfl) fun _ _ =>
           mt_bind (mt_load32 rfl) fun _ _ => mt_bind (mt_load64 rfl) fun _ _ =>
           mt_bind (mt_load64 rfl) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
           mt_stale_jp (mt_ite
             (fun _ => mt_bind (indep_scaleU64ToE6 _ _ s s) fun _ _ => mt_bind (indep_scaleU64ToE6 _ _ s s) fun _ _ =>
                       mt_bind (mt_req _ _) fun _ _ => mt_pure _)
             (fun _ => mt_bind (mt_req _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ => mt_pure _))))
      (fun _ => mt_ite (fun _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_bind (mt_load64 rfl) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_bind (mt_load8 rfl) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_bind (mt_load8 rfl) fun _ _ => mt_bind (mt_load32 rfl) fun _ _ =>
        mt_bind (mt_load32 rfl) fun _ _ => mt_bind (mt_load32 rfl) fun _ _ =>
        mt_bind (mt_req _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_bind (mt_load64 rfl) fun _ _ => mt_bind (mt_load64 rfl) fun _ _ =>
        mt_bind (mt_load64 rfl) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_stale_jp (mt_bind (indep_scaleU128ToE6 _ _ _ s s) fun _ _ => mt_bind (mt_req _ _) fun _ _ => mt_pure _))
      (fun _ => mt_ite (fun _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_bind (mt_load64 rfl) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_bind (mt_load64 rfl) fun _ _ => mt_bind (mt_load64 rfl) fun _ _ =>
        mt_bind (mt_load64 rfl) fun _ _ => mt_bind (mt_load64 rfl) fun _ _ =>
        mt_bind (mt_load8 rfl) fun _ _ => mt_bind (mt_load64 rfl) fun _ _ =>
        mt_bind (mt_req _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ => mt_bind (mt_req _ _) fun _ _ =>
        mt_stale_jp (mt_bind (indep_divU128By64 _ _ _ s s) fun _ _ => mt_bind (indep_divU128By64 _ _ _ s s) fun _ _ =>
                     mt_bind (mt_req _ _) fun _ _ => mt_pure _))
      (fun _ => mt_fail _))))
  exact (hMt r s' h).1

private theorem pureM_findAmmMarketSlotLoop (d mid idx count : UInt64) :
    PureM (OracleAmmMatcher.findAmmMarketSlotLoop d mid idx count) := by
  intro s r s' h; unfold OracleAmmMatcher.findAmmMarketSlotLoop at h; split at h
  · rw [bind_loadU64_ok] at h; split at h
    · exact ((pure_ok_iff ..).mp h).2
    · exact pureM_findAmmMarketSlotLoop d mid (idx + 1) count s r s' h
  · exact ((pure_ok_iff ..).mp h).2
termination_by count.toNat - idx.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hLt : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp ‹idx < count›
  have := u64_add_nw (a := idx) (b := 1) (by have := count.toNat_lt; omega); omega

private theorem pureM_ammIsWritable (acc : AccountView) : PureM (AccountView.isWritable acc) :=
  fun _ _ _ h => by
    unfold AccountView.isWritable at h
    rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, k1⟩
    rcases (rawLoadU8_ok_iff ..).mp h1 with ⟨_, rfl⟩
    exact ((pure_ok_iff ..).mp k1).2

private theorem amm_trailing_stores_outside (d execPrice fillQty reqSeq : UInt64) (s0 s' : SvmState)
    (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (hTail : (do storeU64 d AmmOff.quotesBase execPrice; storeU64 d (AmmOff.quotesBase + 8) fillQty
                 storeU32 d AmmOff.magic MAGIC_MRET; storeU32 d AmmOff.status 0; storeU64 d AmmOff.seq reqSeq) s0 = .ok () s') :
    ∀ x : UInt64, (x.toNat < d.toNat ∨ d.toNat + 32 ≤ x.toNat) → s'.mem x = s0.mem x := by
  simp only [bind_ok_iff, storeU64_ok_iff, storeU32_ok_iff] at hTail
  rcases hTail with ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl⟩
  have h0  : (d + AmmOff.magic).toNat = d.toNat := by change (d + 0).toNat = d.toNat; rw [u64_add_0]
  have h4  : (d + AmmOff.status).toNat = d.toNat + 4 := u64_add_nw (by change d.toNat + 4 < 2 ^ 64; omega)
  have h8  : (d + AmmOff.seq).toNat = d.toNat + 8 := u64_add_nw (by change d.toNat + 8 < 2 ^ 64; omega)
  have h16 : (d + AmmOff.quotesBase).toNat = d.toNat + 16 := u64_add_nw (by change d.toNat + 16 < 2 ^ 64; omega)
  have h24 : (d + (AmmOff.quotesBase + 8)).toNat = d.toNat + 24 := u64_add_nw (by change d.toNat + 24 < 2 ^ 64; omega)
  have h4n : (4 : UInt64).toNat = 4 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  intro x hx
  rw [mem_writeU64_outside_span _ _ x _ (by omega) (by unfold inSpan; omega),
      mem_writeU32_outside _ _ x _ (by omega) (by unfold inSpan; change ¬ (_ ∧ _); omega),
      mem_writeU32_outside _ _ x _ (by omega) (by unfold inSpan; change ¬ (_ ∧ _); omega),
      mem_writeU64_outside_span _ _ x _ (by omega) (by unfold inSpan; omega),
      mem_writeU64_outside_span _ _ x _ (by omega) (by unfold inSpan; omega)]

private theorem amm_ewma_stores_outside (sPtr feedP curSlot curVol curFlow ammInv : UInt64) (ammSide : UInt8)
    (s0 s1 : SvmState) (hsNW : sPtr.toNat + AmmOff.slotStride.toNat ≤ 2 ^ 64)
    (hE : (do storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
              storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
              storeU32 sPtr AmmSlotOff.volEwmaBps curVol.toUInt32
              storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
              storeU64 sPtr AmmSlotOff.lastAmmInv ammInv
              storeU8  sPtr AmmSlotOff.lastAmmSide ammSide) s0 = .ok () s1) :
    ∀ x : UInt64, (x.toNat < sPtr.toNat ∨ sPtr.toNat + AmmOff.slotStride.toNat ≤ x.toNat) →
      s1.mem x = s0.mem x := by
  have hsSz : AmmOff.slotStride.toNat = 176 := rfl
  simp only [bind_ok_iff, storeU64_ok_iff, storeU32_ok_iff, storeU8_ok_iff] at hE
  rcases hE with ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl⟩
  have h136 : (sPtr + AmmSlotOff.lastFeedPrice).toNat = sPtr.toNat + 136 := u64_add_nw (by change sPtr.toNat + 136 < 2 ^ 64; omega)
  have h144 : (sPtr + AmmSlotOff.lastQuoteSlot).toNat = sPtr.toNat + 144 := u64_add_nw (by change sPtr.toNat + 144 < 2 ^ 64; omega)
  have h152 : (sPtr + AmmSlotOff.volEwmaBps).toNat = sPtr.toNat + 152 := u64_add_nw (by change sPtr.toNat + 152 < 2 ^ 64; omega)
  have h156 : (sPtr + AmmSlotOff.flowEwmaBiased).toNat = sPtr.toNat + 156 := u64_add_nw (by change sPtr.toNat + 156 < 2 ^ 64; omega)
  have h160 : (sPtr + AmmSlotOff.lastAmmInv).toNat = sPtr.toNat + 160 := u64_add_nw (by change sPtr.toNat + 160 < 2 ^ 64; omega)
  have h168 : (sPtr + AmmSlotOff.lastAmmSide).toNat = sPtr.toNat + 168 := u64_add_nw (by change sPtr.toNat + 168 < 2 ^ 64; omega)
  have h4n : (4 : UInt64).toNat = 4 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  intro x hx
  rw [mem_writeU8_ne _ _ x _ (fun heq => by subst heq; omega),
      mem_writeU64_outside_span _ _ x _ (by omega) (by unfold inSpan; omega),
      mem_writeU32_outside _ _ x _ (by omega) (by unfold inSpan; change ¬ (_ ∧ _); omega),
      mem_writeU32_outside _ _ x _ (by omega) (by unfold inSpan; change ¬ (_ ∧ _); omega),
      mem_writeU64_outside_span _ _ x _ (by omega) (by unfold inSpan; omega),
      mem_writeU64_outside_span _ _ x _ (by omega) (by unfold inSpan; omega)]

/-- Unified memory-footprint lemma for compiled `OracleAmmMatcher.oracleAmmQuoteBody`:
    1. Every byte `≥ ACC_MEM_LO` outside `[d, d+32)` and `[sPtr, sPtr+176)` is UNCHANGED.
    2. Whenever `authMag = 0` (`ammAuthFlowMag prevSide ammSide prevInv ammInv = 0`),
       EVERY byte `≥ ACC_MEM_LO` outside `[d, d+32)` (including ALL EWMA fields in `sPtr`) is UNCHANGED! -/
private theorem oracleAmmQuoteBody_mem_footprint
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8) (s s' : SvmState)
    (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (hsLo : ACC_MEM_LO.toNat ≤ sPtr.toNat) (hsNW : sPtr.toNat + AmmOff.slotStride.toNat ≤ 2 ^ 64)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk  : OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
              reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s') :
    ∃ ammSlot : UInt64,
      OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok ammSlot s ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        (x.toNat < d.toNat ∨ d.toNat + 32 ≤ x.toNat) →
        (x.toNat < sPtr.toNat ∨ sPtr.toNat + AmmOff.slotStride.toNat ≤ x.toNat) →
        s'.mem x = s.mem x) ∧
      (let ammSide := if ammSlot < MAX_LEGS then s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side) else SIDE_FLAT
       let ammInv  := if ammSlot < MAX_LEGS then s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0
       ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide)) ammSide (s.readU64 (sPtr + AmmSlotOff.lastAmmInv)) ammInv = 0 →
       ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
         (x.toNat < d.toNat ∨ d.toNat + 32 ≤ x.toNat) → s'.mem x = s.mem x) := by
  have hsSz : AmmOff.slotStride.toNat = 176 := rfl
  unfold OracleAmmMatcher.oracleAmmQuoteBody at hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨ammSlot, s1, hS1, hOk⟩
  have hs1Eq : s1 = s := pureM_findPflLegSlotLoop fData mid 0 s ammSlot s1 hS1; subst s1
  refine ⟨ammSlot, hS1, ?_⟩
  have hOk := peel_ite_pure _ (fun _ _ h => (loadU8_ok_iff ..).mp h) (fun _ _ h => (pure_ok_iff ..).mp h) hOk
  have hOk := peel_ite_pure _ (fun _ _ h => (loadU64_ok_iff ..).mp h) (fun _ _ h => (pure_ok_iff ..).mp h) hOk
  -- 1. lpEquity, Clock (256 → 216), parseOracleFeed, maxC (216 → 208)
  peel_loads hOk; rcases peel_add hOk with ⟨_, _, hOk⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨curSlot, curTs⟩, sCur, hClk, hOk⟩
  have ⟨_, hspLo, hspHi, hMem⟩ := getClockSlotAndTs_spec (by omega) hSpHi hClk
  have hInv : StackInv s sCur 216 := ⟨by omega, Nat.le_trans hspHi hSpHi, hMem⟩; clear hClk hspLo hspHi hMem
  peel_loads hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨feedP, feedC⟩, s10, hPF, hOk⟩
  have hs10 : s10 = sCur := pureM_parseOracleFeed _ _ _ _ _ _ _ _ _ _ _ _ _ hPF; subst s10; clear hPF
  obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 208) hInv (r_last (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi hOk)
  have hOk := (peel_req hOk).2; peel_loads hOk
  -- 2. confPad (208 → 200), maxMoveDelta (200 → 192), active-leg check, prev EWMA reads
  obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 200) (k := 8) hInv
    (r_ite (fun _ h => r_last (sd_md64c _ _ _) (by have := hInv.spLo; omega) hInv.spHi h) (fun _ => r_pureT) hOk)
  obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 192) hInv (r_last (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi hOk)
  rcases peel_add hOk with ⟨_, _, hOk⟩; peel_loads hOk
  have hOk := peel_ite_active_leg hOk; peel_loads hOk
  rw [hInv.r64 hsLo (by change sPtr.toNat + 160 + 8 ≤ 2 ^ 64; omega),
      hInv.r8 hsLo (by change sPtr.toNat + 168 < 2 ^ 64; omega)] at hOk
  -- 3. curVol (192 → 176), curFlow (176 → 160)
  obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 176) (k := 16) hInv
    (r_ite (fun _ h => r_jp (k1 := 8) (k2 := 8) (Q := fun _ => True)
        (r_ite (fun _ => r_pureT) (fun _ h => r_last (sd_md64c _ _ _) (by have := hInv.spLo; omega) hInv.spHi h) h)
        (by have := hInv.spLo; omega) hInv.spHi fun _ _ _ hSp hHi h =>
          r_jp (k1 := 8) (k2 := 0) (Q := fun _ => True)
            (r_ite (fun _ => r_md_pure hSp hHi) (fun _ => r_pureT) h) hSp hHi fun _ _ _ _ _ => r_pureT)
      (fun _ => r_pureT) hOk)
  obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 160) (k := 16) hInv
    (r_ite (fun _ h => r_jp (k1 := 8) (k2 := 8) (Q := fun _ => True)
        (r_ite (fun _ => r_pureT)
          (fun _ h => r_ite (fun _ => r_mdc_pure (by have := hInv.spLo; omega) hInv.spHi)
                            (fun _ => r_mdc_pure (by have := hInv.spLo; omega) hInv.spHi) h) h)
        (by have := hInv.spLo; omega) hInv.spHi fun _ _ _ hSp hHi h =>
          r_ite (fun _ h => r_bind (k2 := 0) (sd_md64 _ _ _) hSp hHi (fun _ _ _ _ _ => r_ite (fun _ => r_pureT) (fun _ => r_pureT)) h)
                (fun _ => r_pureT) h)
      (fun _ => r_pureT) hOk)
  -- 4. execPrice computation (split `isReducing` flatly like T8G — zero nested metavariables!)
  have hCheckAddSD : ∀ a b, StackDropLe 0 (checkedAdd64 a b) := fun a b => sd_pureM (PureM.checkedAdd64 a b)
  let ammSide := if ammSlot < MAX_LEGS then s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side) else SIDE_FLAT
  let ammInv  := if ammSlot < MAX_LEGS then s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0
  let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  have hTailFinish : ∀ (decaySlots execPrice fillQty curVol curFlow : UInt64) (sPre : SvmState),
      StackInv s sPre 0 →
      (do SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams
          if decaySlots > 0 &&
             ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide)) ammSide (s.readU64 (sPtr + AmmSlotOff.lastAmmInv)) ammInv > 0 then
            storeU64 sPtr AmmSlotOff.lastFeedPrice  feedP
            storeU64 sPtr AmmSlotOff.lastQuoteSlot  curSlot
            storeU32 sPtr AmmSlotOff.volEwmaBps     curVol.toUInt32
            storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
            storeU64 sPtr AmmSlotOff.lastAmmInv     ammInv
            storeU8  sPtr AmmSlotOff.lastAmmSide    ammSide
          storeU64 d AmmOff.quotesBase       execPrice
          storeU64 d (AmmOff.quotesBase + 8) fillQty
          storeU32 d AmmOff.magic  MAGIC_MRET
          storeU32 d AmmOff.status 0
          storeU64 d AmmOff.seq    reqSeq) sPre = .ok () s' →
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        (x.toNat < d.toNat ∨ d.toNat + 32 ≤ x.toNat) →
        (x.toNat < sPtr.toNat ∨ sPtr.toNat + AmmOff.slotStride.toNat ≤ x.toNat) →
        s'.mem x = s.mem x) ∧
      (ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide)) ammSide (s.readU64 (sPtr + AmmSlotOff.lastAmmInv)) ammInv = 0 →
       ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
         (x.toNat < d.toNat ∨ d.toNat + 32 ≤ x.toNat) → s'.mem x = s.mem x) := by
    intro decaySlots execPrice fillQty curVol curFlow sPre hInvPre hAfterExec
    have hAfterReq := (peel_req hAfterExec).2
    constructor
    · intro x hxLo hxD hxS
      by_cases hEw : (decide (decaySlots > 0) &&
          decide (ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide)) ammSide (s.readU64 (sPtr + AmmSlotOff.lastAmmInv)) ammInv > 0)) = true
      · simp only [hEw, ↓reduceIte] at hAfterReq
        rw [bind_ok_iff] at hAfterReq; rcases hAfterReq with ⟨_, sE1, h1, hAfterReq⟩
        rw [bind_ok_iff] at hAfterReq; rcases hAfterReq with ⟨_, sE2, h2, hAfterReq⟩
        rw [bind_ok_iff] at hAfterReq; rcases hAfterReq with ⟨_, sE3, h3, hAfterReq⟩
        rw [bind_ok_iff] at hAfterReq; rcases hAfterReq with ⟨_, sE4, h4, hAfterReq⟩
        rw [bind_ok_iff] at hAfterReq; rcases hAfterReq with ⟨_, sE5, h5, hAfterReq⟩
        rw [bind_ok_iff] at hAfterReq; rcases hAfterReq with ⟨_, sE6, h6, hTail⟩
        have hEwAll : (do storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
                          storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
                          storeU32 sPtr AmmSlotOff.volEwmaBps curVol.toUInt32
                          storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
                          storeU64 sPtr AmmSlotOff.lastAmmInv ammInv
                          storeU8  sPtr AmmSlotOff.lastAmmSide ammSide) sPre = .ok () sE6 :=
          (bind_ok_iff ..).mpr ⟨(), sE1, h1, (bind_ok_iff ..).mpr ⟨(), sE2, h2, (bind_ok_iff ..).mpr ⟨(), sE3, h3,
            (bind_ok_iff ..).mpr ⟨(), sE4, h4, (bind_ok_iff ..).mpr ⟨(), sE5, h5, h6⟩⟩⟩⟩⟩
        exact (amm_trailing_stores_outside d execPrice fillQty reqSeq sE6 s' hdNW hTail x hxD).trans
          ((amm_ewma_stores_outside sPtr _ _ _ _ _ _ sPre sE6 hsNW hEwAll x hxS).trans (hInvPre.mem x hxLo))
      · simp only [hEw, Bool.false_eq_true, ↓reduceIte] at hAfterReq
        exact (amm_trailing_stores_outside d execPrice fillQty reqSeq sPre s' hdNW hAfterReq x hxD).trans (hInvPre.mem x hxLo)
    · intro hAuth0 x hxLo hxD
      have hAuthFalse : (decide (decaySlots > 0) &&
          decide (ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide)) ammSide (s.readU64 (sPtr + AmmSlotOff.lastAmmInv)) ammInv > 0)) = false := by
        rw [hAuth0]; simp
      simp only [hAuthFalse, Bool.false_eq_true, ↓reduceIte] at hAfterReq
      exact (amm_trailing_stores_outside d execPrice fillQty reqSeq sPre s' hdNW hAfterReq x hxD).trans (hInvPre.mem x hxLo)
  by_cases hRed : ((isBuying && ammSide == SIDE_LONG && ammInv > 0) || (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = true
  · dsimp only [ammSide, ammInv, isBuying] at hRed
    simp -zeta only [hRed, Bool.true_and, ↓reduceIte] at hOk
    have hOk := (peel_req (peel_req hOk).2).2
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 152) hInv (r_last (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi hOk)
    rw [bind_loadU64_ok] at hOk
    by_cases hBuy : isBuying = true
    · dsimp only [isBuying] at hBuy; simp -zeta only [hBuy, ↓reduceIte] at hOk
      rcases peel_add hOk with ⟨_, _, hOk⟩
      obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 144) (k := 8) hInv
        (r_ite (fun _ => r_md_pure (by have := hInv.spLo; omega) hInv.spHi)
               (fun _ h => r_bind (k2 := 0) (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi
                 (fun _ _ _ hSp hHi h => r_last (hCheckAddSD _ _) (by omega) hHi h) h) hOk)
      have hOk := (peel_req hOk).2
      rw [bind_ok_iff] at hOk; rcases hOk with ⟨execPrice, sPre, hP, hAfterExec⟩
      rcases (pure_ok_iff ..).mp hP with ⟨_, rfl⟩
      exact hTailFinish _ execPrice _ _ _ sPre ⟨Nat.zero_le _, hInv.spHi, hInv.mem⟩ hAfterExec
    · have hBuyF : isBuying = false := Bool.eq_false_iff.mpr hBuy
      dsimp only [isBuying] at hBuyF; simp -zeta only [hBuyF, Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 144) (k := 8) hInv
        (r_ite (fun _ h => r_bind (k2 := 0) (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi
                 (fun _ _ _ hSp hHi h => r_last (hCheckAddSD _ _) (by omega) hHi h) h)
               (fun _ => r_md_pure (by have := hInv.spLo; omega) hInv.spHi) hOk)
      have hOk := (peel_req hOk).2
      rw [bind_ok_iff] at hOk; rcases hOk with ⟨execPrice, sPre, hP, hAfterExec⟩
      rcases (pure_ok_iff ..).mp hP with ⟨_, rfl⟩
      exact hTailFinish _ execPrice _ _ _ sPre ⟨Nat.zero_le _, hInv.spHi, hInv.mem⟩ hAfterExec
  · have hRedF : ((isBuying && ammSide == SIDE_LONG && ammInv > 0) || (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = false :=
      Bool.eq_false_iff.mpr hRed
    dsimp only [ammSide, ammInv, isBuying] at hRedF
    simp -zeta only [hRedF, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hOk
    peel_loads hOk; have hOk := (peel_req hOk).2
    rcases peel_add hOk with ⟨_, _, hOk⟩; have hOk := (peel_req hOk).2; peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 144) (k := 16) hInv
      (r_ite (fun _ h => r_bind (k2 := 8) (sd_md64c _ _ _) (by have := hInv.spLo; omega) hInv.spHi
                (fun _ _ _ hSp hHi h => r_bind (k2 := 0) (sd_md64 _ _ _) hSp hHi (fun _ _ _ _ _ h => r_doneT (x := ()) (peel_req h).2) h) h)
             (fun _ => r_doneT (x := ())) hOk)
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 136) hInv (r_last (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi hOk)
    peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 128) hInv (r_last (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi hOk)
    peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 104) (k := 24) hInv
      (r_ite (fun _ h => r_bind (k2 := 16) (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi (fun _ _ _ hSp hHi h =>
                r_bind (k2 := 8) (sd_md64 _ _ _) hSp hHi (fun _ _ _ hSp hHi h => r_last (sd_md64 _ _ _) hSp hHi h) h) h)
             (fun _ => r_pureT) hOk)
    peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 96) (k := 8) hInv
      (r_ite (fun _ h => r_bind (k2 := 8) (sd_pureM (pureM_sumCorrGroupMmSideLoop _ _ _ _ _ _ _ _)) (by have := hInv.spLo; omega) hInv.spHi
        (fun _ _ _ hSp hHi h => r_bind (k2 := 8) (sd_pureM (pureM_sumCorrGroupMmSideLoop _ _ _ _ _ _ _ _)) hSp hHi
          (fun _ _ _ hSp hHi h => r_ite
            (fun _ h => r_bind (k2 := 0) (sd_md64 _ _ _) hSp hHi (fun _ _ _ hSp2 hHi2 h => r_ite
              (fun _ => r_pureT) (fun _ h => r_last (hCheckAddSD _ _) (by omega) hHi2 h) h) h)
            (fun _ => r_pureT) h) h) h)
        (fun _ => r_pureT) hOk)
    peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 88) (k := 8) hInv
      (r_ite (fun _ => r_md_pure (by have := hInv.spLo; omega) hInv.spHi) (fun _ => r_pureT) hOk)
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 80) (k := 8) hInv
      (r_ite (fun _ => r_md_pure (by have := hInv.spLo; omega) hInv.spHi) (fun _ => r_pureT) hOk)
    peel_loads hOk
    obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 64) (k := 16) hInv
      (r_ite (fun _ h => r_bind (k2 := 8) (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi
                (fun _ _ _ hSp hHi => r_md_pure hSp hHi) h) (fun _ => r_pureT) hOk)
    peel_loads hOk
    rcases peel_add hOk with ⟨_, _, hOk⟩; rcases peel_add hOk with ⟨_, _, hOk⟩
    rcases peel_add hOk with ⟨_, _, hOk⟩; rcases peel_add hOk with ⟨_, _, hOk⟩
    rcases peel_add hOk with ⟨_, _, hOk⟩; rcases peel_add hOk with ⟨_, _, hOk⟩
    rcases peel_add hOk with ⟨_, _, hOk⟩
    by_cases hBuy : isBuying = true
    · dsimp only [isBuying] at hBuy; simp -zeta only [hBuy, ↓reduceIte] at hOk
      rcases peel_add hOk with ⟨_, _, hOk⟩
      obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 56) hInv (r_last (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi hOk)
      rcases peel_add hOk with ⟨_, _, hOk⟩; have hOk := (peel_req hOk).2
      rw [bind_ok_iff] at hOk; rcases hOk with ⟨execPrice, sPre, hP, hAfterExec⟩
      rcases (pure_ok_iff ..).mp hP with ⟨_, rfl⟩
      exact hTailFinish _ execPrice _ _ _ sPre ⟨Nat.zero_le _, hInv.spHi, hInv.mem⟩ hAfterExec
    · have hBuyF : isBuying = false := Bool.eq_false_iff.mpr hBuy
      dsimp only [isBuying] at hBuyF; simp -zeta only [hBuyF, Bool.false_eq_true, ↓reduceIte] at hOk
      have hOk := (peel_req hOk).2
      obtain ⟨_, sCur, hInv, hOk⟩ := r_invT (rem := 56) hInv (r_last (sd_md64 _ _ _) (by have := hInv.spLo; omega) hInv.spHi hOk)
      have hOk := (peel_req (peel_req hOk).2).2
      rw [bind_ok_iff] at hOk; rcases hOk with ⟨execPrice, sPre, hP, hAfterExec⟩
      rcases (pure_ok_iff ..).mp hP with ⟨_, rfl⟩
      exact hTailFinish _ execPrice _ _ _ sPre ⟨Nat.zero_le _, hInv.spHi, hInv.mem⟩ hAfterExec

/-- **T8J (`amm_quote_dex_pinned`)**:
    Directly on compiled `OracleAmmMatcher.handleOracleAmmQuote`:
    EVERY succeeding `Op 2 (OracleAmmQuote)` verifies that `lpPfl.dex = ctx.dex`
    (blocking cross-DEX `marketId`-collision spoofing) AND leaves `AmmOff.dex` untouched in `s'`! -/
theorem amm_quote_dex_pinned {input : Ptr} {s s' : SvmState}
    (hOk : OracleAmmMatcher.handleOracleAmmQuote input s = .ok () s') :
    ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
      accOwner s ctx = readPubkey s progId ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = AmmOff.size ∧
      s.readU32 (AccountView.dataPtr ctx + AmmOff.magic) = MAGIC_MRET ∧
      accOwner s lpPfl = readPubkey s (AccountView.dataPtr ctx + AmmOff.percolatorProg) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.dex) =
        readPubkey s (AccountView.dataPtr ctx + AmmOff.dex) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) = accKey s ctx ∧
      (ACC_MEM_LO.toNat ≤ (AccountView.dataPtr ctx).toNat →
       (AccountView.dataPtr ctx).toNat + AmmOff.size.toNat ≤ 2 ^ 64 →
       256 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
       readPubkey s' (AccountView.dataPtr ctx + AmmOff.dex) =
         readPubkey s (AccountView.dataPtr ctx + AmmOff.dex)) := by
  unfold OracleAmmMatcher.handleOracleAmmQuote at hOk
  rw [DoStep.do_bind_pure_ok_iff (PureM.parseStrict3 input PErr.aliasedAccounts)] at hOk
  rcases hOk with ⟨⟨ctx, feedAcc, lpPfl, ix, progId⟩, hP, k⟩
  have k := (peel_req k).2
  rw [DoStep.do_bind_pure_ok_iff (pureM_ammIsWritable ctx)] at k; rcases k with ⟨_, _, k⟩
  have k := (peel_req k).2
  rw [bind_ok_iff] at k; rcases k with ⟨_, s1, hCtxO, k⟩; rcases (pubkeyEq_ok_iff ..).mp hCtxO with ⟨rfl, hS1⟩; subst s1
  rcases peel_req k with ⟨hCtxOB, k⟩
  rw [bind_ok_iff] at k; rcases k with ⟨_, s1, hCtxL, k⟩; unfold AccountView.dataLen at hCtxL; rcases (rawLoadU64_ok_iff ..).mp hCtxL with ⟨rfl, hS1⟩; subst s1
  rcases peel_req k with ⟨hCtxLB, k⟩
  rw [bind_loadU32_ok] at k; rcases peel_req k with ⟨hCtxMB, k⟩
  rw [bind_loadU8_ok] at k; have k := (peel_req k).2
  peel_loads k; have k := (peel_req k).2
  rw [bind_loadU8_ok] at k; rcases peel_req k with ⟨hNAllB, k⟩
  rw [bind_ok_iff] at k; rcases k with ⟨mSlot, s1, hFind, k⟩
  have hs1 := pureM_findAmmMarketSlotLoop _ _ _ _ _ _ _ hFind; subst s1
  rcases peel_req k with ⟨hMSlotLtB, k⟩
  -- `lpPfl` checks:
  rw [bind_ok_iff] at k; rcases k with ⟨_, s1, hLpO, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpO with ⟨rfl, hS1⟩; subst s1
  rcases peel_req k with ⟨hLpOB, k⟩
  rw [bind_ok_iff] at k; rcases k with ⟨_, s1, hLpL, k⟩; unfold AccountView.dataLen at hLpL; rcases (rawLoadU64_ok_iff ..).mp hLpL with ⟨rfl, hS1⟩; subst s1
  have k := (peel_req k).2
  rw [bind_loadU32_ok] at k; have k := (peel_req k).2
  rw [bind_ok_iff] at k; rcases k with ⟨_, s1, hLpDex, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpDex with ⟨rfl, hS1⟩; subst s1
  rcases peel_req k with ⟨hLpDexB, k⟩
  rw [bind_ok_iff] at k; rcases k with ⟨_, s1, hLpMc, k⟩; rcases (pubkeyEq_ok_iff ..).mp hLpMc with ⟨rfl, hS1⟩; subst s1
  rcases peel_req k with ⟨hLpMcB, hBody⟩
  refine ⟨ctx, feedAcc, lpPfl, ix, progId, hP,
    of_decide_eq_true hCtxOB, beq_iff_eq.mp hCtxLB, beq_iff_eq.mp hCtxMB,
    of_decide_eq_true hLpOB, of_decide_eq_true hLpDexB, of_decide_eq_true hLpMcB, ?_⟩
  intro hdLo hdHi hSpLo hSpHi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hNAllB hMSlotLtB
  have hSz : AmmOff.size.toNat = 1712 := rfl; have hMax : MAX_LEGS.toNat = 8 := rfl
  have hBase : AmmOff.slotsBase.toNat = 304 := rfl; have hStride : AmmOff.slotStride.toNat = 176 := rfl
  have hDexOff : AmmOff.dex.toNat = 112 := rfl
  have hNLe8 : (s.readU8 (AccountView.dataPtr ctx + AmmOff.allowedCount)).toUInt64.toNat ≤ 8 := by
    rw [← hMax]; exact UInt64.le_iff_toNat_le.mp hNAllB.2
  have hMLt8 : mSlot.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hMSlotLtB) hNLe8
  have hMul : (mSlot * AmmOff.slotStride).toNat = mSlot.toNat * 176 := by
    rw [UInt64.toNat_mul, hStride]; exact Nat.mod_eq_of_lt (by omega)
  have hBaseAdd : (AccountView.dataPtr ctx + AmmOff.slotsBase).toNat = (AccountView.dataPtr ctx).toNat + 304 :=
    u64_add_nw (by omega)
  have hSPtrNat : (AccountView.dataPtr ctx + AmmOff.slotsBase + mSlot * AmmOff.slotStride).toNat =
      (AccountView.dataPtr ctx).toNat + 304 + mSlot.toNat * 176 := by
    rw [u64_add_nw (by omega), hBaseAdd, hMul]
  obtain ⟨_, _, hFoot, _⟩ := oracleAmmQuoteBody_mem_footprint
    (AccountView.dataPtr ctx) (AccountView.dataPtr ctx + AmmOff.slotsBase + mSlot * AmmOff.slotStride)
    (AccountView.dataPtr lpPfl) feedAcc _ _ _ _ _ mSlot _ _ _ _ s s'
    (by omega) (by omega) (by omega) hSpLo hSpHi hBody
  have hDexPtr : (AccountView.dataPtr ctx + AmmOff.dex).toNat = (AccountView.dataPtr ctx).toNat + 112 :=
    u64_add_nw (by omega)
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
    unfold inSpan at hx; have h32 : (32 : UInt64).toNat = 32 := rfl
    exact hFoot x (by omega) (Or.inr (by omega)) (Or.inl (by omega))

/-- **T8K (`amm_unauthenticated_op2_no_vol_mutation`)**:
    Directly on compiled `OracleAmmMatcher.oracleAmmQuoteBody`:
    whenever `authMag = 0` (direct unauthenticated `Op 2` without any real Percolator `lpPfl` fill),
    ALL persistent Hawkes / VPIN / inventory state (`lastFeedPrice`, `lastQuoteSlot`, `volEwmaBps`,
    `flowEwmaBiased`, `lastAmmInv`, `lastAmmSide`) is bit-for-bit UNCHANGED — ruling out
    unauthenticated vol-inflation / VPIN-spoofing DoS! -/
theorem amm_unauthenticated_op2_no_vol_mutation
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (mode takerIsLong isRamping : UInt8) (s s' : SvmState)
    (hdNW : d.toNat + 32 ≤ 2 ^ 64)
    (hsLo : ACC_MEM_LO.toNat ≤ sPtr.toNat) (hsNW : sPtr.toNat + AmmOff.slotStride.toNat ≤ 2 ^ 64)
    (hDisj : d.toNat + 32 ≤ sPtr.toNat ∨ sPtr.toNat + AmmOff.slotStride.toNat ≤ d.toNat)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAuth0 : ∀ ammSlot : UInt64, OracleAmmMatcher.findPflLegSlotLoop fData mid 0 s = .ok ammSlot s →
      ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide))
        (if ammSlot < MAX_LEGS then s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side) else SIDE_FLAT)
        (s.readU64 (sPtr + AmmSlotOff.lastAmmInv))
        (if ammSlot < MAX_LEGS then s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0) = 0)
    (hOk : OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
             reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s = .ok () s') :
    s'.readU64 (sPtr + AmmSlotOff.lastFeedPrice)  = s.readU64 (sPtr + AmmSlotOff.lastFeedPrice) ∧
    s'.readU64 (sPtr + AmmSlotOff.lastQuoteSlot)  = s.readU64 (sPtr + AmmSlotOff.lastQuoteSlot) ∧
    s'.readU32 (sPtr + AmmSlotOff.volEwmaBps)     = s.readU32 (sPtr + AmmSlotOff.volEwmaBps) ∧
    s'.readU32 (sPtr + AmmSlotOff.flowEwmaBiased) = s.readU32 (sPtr + AmmSlotOff.flowEwmaBiased) ∧
    s'.readU64 (sPtr + AmmSlotOff.lastAmmInv)     = s.readU64 (sPtr + AmmSlotOff.lastAmmInv) ∧
    s'.readU8  (sPtr + AmmSlotOff.lastAmmSide)    = s.readU8  (sPtr + AmmSlotOff.lastAmmSide) := by
  have hsSz : AmmOff.slotStride.toNat = 176 := rfl
  obtain ⟨ammSlot, hSlot, _, hNoEwma⟩ := oracleAmmQuoteBody_mem_footprint
    d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping
    s s' hdNW hsLo hsNW hSpLo hSpHi hOk
  have hMem : ∀ x : UInt64, sPtr.toNat ≤ x.toNat → x.toNat < sPtr.toNat + 176 → s'.mem x = s.mem x :=
    fun x h1 h2 => hNoEwma (hAuth0 ammSlot hSlot) x (by omega) (by rcases hDisj with h | h <;> omega)
  have h4 : (4 : UInt64).toNat = 4 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have r64 : ∀ off : UInt64, off.toNat + 8 ≤ 176 → s'.readU64 (sPtr + off) = s.readU64 (sPtr + off) := fun off ho => by
    have hP := u64_add_nw (a := sPtr) (b := off) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by unfold inSpan at hx; exact hMem x (by omega) (by omega)
  have r32 : ∀ off : UInt64, off.toNat + 4 ≤ 176 → s'.readU32 (sPtr + off) = s.readU32 (sPtr + off) := fun off ho => by
    have hP := u64_add_nw (a := sPtr) (b := off) (by omega)
    exact readU32_eq_of_memEqRange (by omega) fun x hx => by unfold inSpan at hx; exact hMem x (by omega) (by omega)
  refine ⟨r64 AmmSlotOff.lastFeedPrice (by decide), r64 AmmSlotOff.lastQuoteSlot (by decide),
    r32 AmmSlotOff.volEwmaBps (by decide), r32 AmmSlotOff.flowEwmaBiased (by decide),
    r64 AmmSlotOff.lastAmmInv (by decide), ?_⟩
  have h168 : AmmSlotOff.lastAmmSide.toNat = 168 := rfl
  have hP := u64_add_nw (a := sPtr) (b := AmmSlotOff.lastAmmSide) (by omega)
  exact hMem (sPtr + AmmSlotOff.lastAmmSide) (by omega) (by omega)

private def ReachesAny {α β : Type} (K : α → SolanaM β) (r : β) (s' : SvmState) : Prop :=
  ∃ x st1, K x st1 = .ok r s'

private theorem ra_last {α β : Type} {m : SolanaM α} {K : α → SolanaM β} {s0 s' : SvmState} {r : β}
    (h : (m >>= K) s0 = .ok r s') : ReachesAny K r s' :=
  let ⟨x, st1, _, hk⟩ := (bind_ok_iff ..).mp h; ⟨x, st1, hk⟩

private theorem ra_bind {α γ β : Type} {m : SolanaM γ} {f : γ → SolanaM β} {K : α → SolanaM β}
    {s0 s' : SvmState} {r : β} (hf : ∀ x st1, f x st1 = .ok r s' → ReachesAny K r s')
    (h : (m >>= f) s0 = .ok r s') : ReachesAny K r s' :=
  let ⟨x, st1, _, hk⟩ := (bind_ok_iff ..).mp h; hf x st1 hk

private theorem ra_ite {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM β} {K : α → SolanaM β}
    {s0 s' : SvmState} {r : β}
    (ha : c → a s0 = .ok r s' → ReachesAny K r s')
    (hb : ¬ c → b s0 = .ok r s' → ReachesAny K r s')
    (h : (if c then a else b) s0 = .ok r s') : ReachesAny K r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact ha hc h
  · exact hb hc h

private theorem ra_jp {α γ β : Type} {jp : γ → SolanaM β} {K : α → SolanaM β} {s' : SvmState} {r : β}
    (h1 : ReachesAny jp r s') (h2 : ∀ x st1, jp x st1 = .ok r s' → ReachesAny K r s') :
    ReachesAny K r s' :=
  let ⟨x, st1, hjp⟩ := h1; h2 x st1 hjp

private theorem ra_bind1 {α β : Type} {m : SolanaM α} {K : α → SolanaM β} {st s' : SvmState} {r : β}
    (h : (m >>= K) st = .ok r s') : ∃ x st1, K x st1 = .ok r s' :=
  let ⟨x, st1, _, hk⟩ := (bind_ok_iff ..).mp h; ⟨x, st1, hk⟩

private theorem ra_bind_last {α γ β : Type} {m : SolanaM γ} {f : γ → SolanaM α} {K : α → SolanaM β}
    {s0 s' : SvmState} {r : β} (h : (m >>= fun x => f x >>= K) s0 = .ok r s') : ReachesAny K r s' :=
  let ⟨_, _, _, h1⟩ := (bind_ok_iff ..).mp h
  let ⟨y, st2, _, h2⟩ := (bind_ok_iff ..).mp h1
  ⟨y, st2, h2⟩

private theorem ra_bind_ite_last {α γ β : Type} {c : γ → Prop} [∀ x, Decidable (c x)]
    {m : SolanaM γ} {a b : γ → SolanaM α} {K : α → SolanaM β} {s0 s' : SvmState} {r : β}
    (h : (m >>= fun x => if c x then (a x >>= K) else (b x >>= K)) s0 = .ok r s') : ReachesAny K r s' := by
  rcases (bind_ok_iff ..).mp h with ⟨x, st1, _, h1⟩
  by_cases hc : c x <;> simp only [hc, ↓reduceIte] at h1
  · exact ra_last h1
  · exact ra_last h1

/-- **T8L (`amm_post_adl_mode4_not_reducing`)**:
    Directly on compiled `OracleAmmMatcher.oracleAmmQuoteBody`:
    whenever `mode = 4` (auto-netted flip) AND `(isRamping &&& 2) ≠ 0` (ADL active bit 1 set),
    `oracleAmmQuoteBody` CANNOT succeed (`.ok () s'` is impossible on BOTH the reducing and
    non-reducing branches — preventing `mode = 4` from bypassing spread/inventory checks or
    flipping a paused Liquidation Vault during active ADL)! -/
theorem amm_post_adl_mode4_not_reducing
    (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64)
    (takerIsLong isRamping : UInt8) (s s' : SvmState)
    (hAdl : (isRamping &&& 2) ≠ 0) :
    OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
      reqSeq mid maxQty markP maxMove mSlot nAllowed 4 takerIsLong isRamping s ≠ .ok () s' := by
  intro hOk
  suffices ∀ mode : UInt8, mode = 4 →
      OracleAmmMatcher.oracleAmmQuoteBody d sPtr fData feedAcc
        reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping s ≠ .ok () s' from
    this 4 rfl hOk
  intro mode hMode hOk
  unfold OracleAmmMatcher.oracleAmmQuoteBody at hOk
  rcases ra_bind1 hOk with ⟨ammSlot, s1, hOk⟩
  have hOk := peel_ite_pure _ (fun _ _ h => (loadU8_ok_iff ..).mp h) (fun _ _ h => (pure_ok_iff ..).mp h) hOk
  have hOk := peel_ite_pure _ (fun _ _ h => (loadU64_ok_iff ..).mp h) (fun _ _ h => (pure_ok_iff ..).mp h) hOk
  peel_loads hOk; rcases ra_bind1 hOk with ⟨_, _, hOk⟩
  rcases ra_bind1 hOk with ⟨⟨_, _⟩, _, hOk⟩
  peel_loads hOk; rcases ra_bind1 hOk with ⟨⟨_, _⟩, _, hOk⟩
  rcases ra_bind1 hOk with ⟨_, _, hOk⟩; have hOk := (peel_req hOk).2
  peel_loads hOk
  rcases ra_ite (fun _ => ra_last) (fun _ => ra_last) hOk with ⟨_, _, hOk⟩
  rcases ra_bind1 hOk with ⟨_, _, hOk⟩; rcases ra_bind1 hOk with ⟨_, _, hOk⟩
  peel_loads hOk; have hOk := peel_ite_active_leg hOk; peel_loads hOk
  -- Peel `curVol`:
  rcases ra_ite
    (fun _ h => ra_jp (ra_ite (fun _ => ra_last) (fun _ => ra_last) h) fun _ _ h =>
      ra_jp (ra_ite (fun _ => ra_bind_last) (fun _ => ra_last) h) fun _ _ => ra_last)
    (fun _ => ra_last) hOk with ⟨_, _, hOk⟩
  -- Peel `curFlow`:
  rcases ra_ite
    (fun _ h => ra_jp (ra_ite (fun _ => ra_last) (fun _ => ra_ite (fun _ => ra_bind_last) (fun _ => ra_bind_last)) h)
      fun _ _ h => ra_ite (fun _ => ra_bind_ite_last) (fun _ => ra_last) h)
    (fun _ => ra_last) hOk with ⟨_, _, hOk⟩
  have hRampNe0 : isRamping ≠ 0 := fun h0 => hAdl (by rw [h0]; rfl)
  let ammSide := if ammSlot < MAX_LEGS then s1.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side) else SIDE_FLAT
  let ammInv  := if ammSlot < MAX_LEGS then s1.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0
  let isBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  by_cases hRed : ((isBuying && ammSide == SIDE_LONG && ammInv > 0) || (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = true
  · dsimp only [ammSide, ammInv, isBuying] at hRed
    simp -zeta only [hRed, Bool.true_and, ↓reduceIte] at hOk
    have ⟨hReq, _⟩ := peel_req hOk
    subst hMode
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hReq
    rcases hReq with h41 | ⟨_, hZero⟩
    · exact absurd h41 (by decide)
    · exact hAdl hZero
  · have hRedF : ((isBuying && ammSide == SIDE_LONG && ammInv > 0) || (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)) = false :=
      Bool.eq_false_iff.mpr hRed
    dsimp only [ammSide, ammInv, isBuying] at hRedF
    simp -zeta only [hRedF, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hOk
    rw [bind_loadU8_ok] at hOk
    have ⟨hReq, _⟩ := peel_req hOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hReq
    exact hRampNe0 hReq.2

end Percolator.Verify.T7T8
