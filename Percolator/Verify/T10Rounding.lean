/-
  Percolator.Verify.T10Rounding
  **T10 (`rounding_favors_protocol` — S2 Rounding, Anti-Dust Extraction & 100%-to-Rewards Conservation)**:

  Every division on user-facing paths in Percolator, PercolatorVault, OracleAmmMatcher, and
  RewardModule rounds strictly AGAINST the initiating user (in favor of the protocol / incumbent
  pool / counterparty), AND the live fee + spread floor strictly exceeds any 1-atom rounding dust.
  On `Program.creditTradeFee`, 100% of trade fees route to `MktOff.rewardAccrued`/`DexOff.totalRewards`
  ($0 to insurance) with exact 4-bucket DEX conservation (`C' + I' + R' + F' = C + I + R + F`).

  Built directly on `LeanSVM.Verify.MathSpecs` & `LeanSVM.Verify.DoStep`.
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.Verify.T9RewardModule

namespace Percolator.Verify.T10

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator

/-! ===========================================================================
    SECTION 1: EXACT INTEGER FLOOR / CEIL RATIONAL ROUNDING LAWS (`MathSpecs`)
    =========================================================================== -/

/-- Exact integer floor-mul-div `⌊a * b / d⌋`. -/
abbrev floorMulDiv := MathSpecs.floorMulDiv

/-- Exact integer ceil-mul-div `⌈a * b / d⌉` (`0` if `d = 0`). -/
abbrev ceilMulDiv := MathSpecs.ceilMulDiv

/-- **Floor rounds strictly DOWN (`≤` exact rational, deficit `< d`)**. -/
theorem floorMulDiv_le_exact (a b d : Nat) (hd : 0 < d) :
    floorMulDiv a b d * d ≤ a * b ∧ a * b < (floorMulDiv a b d + 1) * d :=
  MathSpecs.floorMulDiv_exact_sandwich a b d hd

/-- **Ceil rounds strictly UP (`≥` exact rational, excess `< d`)**. -/
theorem exact_le_ceilMulDiv (a b d : Nat) (hd : 0 < d) :
    a * b ≤ ceilMulDiv a b d * d ∧ ceilMulDiv a b d * d < a * b + d :=
  MathSpecs.ceilMulDiv_exact_sandwich a b d hd

/-- **Strict Positivity of Ceil-Fee**: any nonzero charge under `ceilMulDiv` is `≥ 1` atom. -/
theorem ceilMulDiv_pos_of_pos (a b d : Nat) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    1 ≤ ceilMulDiv a b d :=
  MathSpecs.ceilMulDiv_pos_of_pos a b d ha hb hd

/-- **Ceil-minus-Floor Dust Bound**: `floorMulDiv ≤ ceilMulDiv ≤ floorMulDiv + 1`. -/
theorem ceil_sub_floor_le_one (a b d : Nat) (hd : 0 < d) :
    floorMulDiv a b d ≤ ceilMulDiv a b d ∧ ceilMulDiv a b d ≤ floorMulDiv a b d + 1 :=
  MathSpecs.ceilMulDiv_sub_floorMulDiv_le_one a b d hd

/-! ===========================================================================
    SECTION 2: COMPILED `LeanSVM.Math.mulDiv64` & `mulDiv64Ceil` BRIDGES
    =========================================================================== -/

/-- Compiled `Math.mulDiv64 a b d` ALWAYS rounds strictly DOWN (`r * d ≤ a * b`). -/
theorem compiled_mulDiv64_rounds_down {a b d r : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64 a b d s = .ok r s') :
    0 < d.toNat ∧ r.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧
    r.toNat * d.toNat ≤ a.toNat * b.toNat := by
  have ⟨hdPos, hEq, _, _⟩ := Math.mulDiv64_ok_spec a b d r s s' hSp h
  exact ⟨hdPos, hEq, by rw [hEq]; exact MathSpecs.floorMulDiv_mul_le _ _ _ hdPos⟩

/-- Compiled `Math.mulDiv64Ceil a b d` ALWAYS rounds strictly UP (`a * b ≤ r * d`, `1 ≤ r` when `a, b > 0`). -/
theorem compiled_mulDiv64Ceil_rounds_up {a b d r : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64Ceil a b d s = .ok r s') :
    0 < d.toNat ∧ r.toNat = ceilMulDiv a.toNat b.toNat d.toNat ∧
    a.toNat * b.toNat ≤ r.toNat * d.toNat ∧ (0 < a.toNat → 0 < b.toNat → 1 ≤ r.toNat) := by
  have ⟨hdPos, hEq, _, _⟩ := Math.mulDiv64Ceil_ok_spec a b d r s s' hSp h
  refine ⟨hdPos, hEq, by rw [hEq]; exact MathSpecs.ceilMulDiv_mul_ge _ _ _ hdPos,
    fun ha hb => by rw [hEq]; exact MathSpecs.ceilMulDiv_pos_of_pos _ _ _ ha hb hdPos⟩

/-! ===========================================================================
    SECTION 3: T10 MASTER THEOREMS — PROTOCOL-FAVORING ROUNDING & ANTI-DUST
    =========================================================================== -/

/-- **T10A (`rounding_favors_protocol` — Complete 8-Path User-Facing Rounding Table)**:
    Every single user-facing division in Percolator, PercolatorVault, OracleAmmMatcher, and
    RewardModule rounds strictly AGAINST the initiating user. -/
theorem rounding_favors_protocol
    (notional tradeFeeBps qty diff reqBps liqFeeBps rawQty adlFactor : Nat)
    (posPnl realizedPool totalPosPnl amt totSh nav sh qPot bidAmt denom : Nat)
    (hTotPnl : 0 < totalPosPnl) (hNav : 0 < nav) (hTotSh : 0 < totSh) (hDenom : 0 < denom) :
    notional * tradeFeeBps ≤ ceilMulDiv notional tradeFeeBps BPS_DEN.toNat * BPS_DEN.toNat ∧
    qty * diff ≤ ceilMulDiv qty diff POS_SCALE.toNat * POS_SCALE.toNat ∧
    notional * reqBps ≤ ceilMulDiv notional reqBps BPS_DEN.toNat * BPS_DEN.toNat ∧
    floorMulDiv notional liqFeeBps BPS_DEN.toNat * BPS_DEN.toNat ≤ notional * liqFeeBps ∧
    floorMulDiv rawQty adlFactor ADL_ONE.toNat * ADL_ONE.toNat ≤ rawQty * adlFactor ∧
    floorMulDiv posPnl realizedPool totalPosPnl * totalPosPnl ≤ posPnl * realizedPool ∧
    floorMulDiv amt totSh nav * nav ≤ amt * totSh ∧
    floorMulDiv sh nav totSh * totSh ≤ sh * nav ∧
    floorMulDiv qPot bidAmt denom * denom ≤ qPot * bidAmt :=
  ⟨MathSpecs.ceilMulDiv_mul_ge _ _ _ (by decide),
   MathSpecs.ceilMulDiv_mul_ge _ _ _ (by decide),
   MathSpecs.ceilMulDiv_mul_ge _ _ _ (by decide),
   MathSpecs.floorMulDiv_mul_le _ _ _ (by decide),
   MathSpecs.floorMulDiv_mul_le _ _ _ (by decide),
   MathSpecs.floorMulDiv_mul_le _ _ _ hTotPnl,
   MathSpecs.floorMulDiv_mul_le _ _ _ hNav,
   MathSpecs.floorMulDiv_mul_le _ _ _ hTotSh,
   MathSpecs.floorMulDiv_mul_le _ _ _ hDenom⟩

/-- **T10B (`fee_plus_spread_dominates_rounding_dust` — Anti-1-µUSDC-Extraction Theorem)**:
    On ANY live trade (`tradeFeeBps ≥ 2` per side, AMM `baseSpreadBps ≥ 5`, `notional > 0`),
    ceil open fee is `≥ 1 µUSDC`, round-trip fee is `≥ 2 µUSDC`, and for `notional ≥ 10_000`
    `openFee + ammEdge ≥ 7 µUSDC`. -/
theorem fee_plus_spread_dominates_rounding_dust
    (notional tradeFeeBps baseSpreadBps : Nat)
    (hNotPos : 0 < notional) (hFee : 2 ≤ tradeFeeBps) (hSpread : 5 ≤ baseSpreadBps) :
    let openFee  := ceilMulDiv notional tradeFeeBps BPS_DEN.toNat
    let closeFee := ceilMulDiv notional tradeFeeBps BPS_DEN.toNat
    let ammEdge  := floorMulDiv notional baseSpreadBps BPS_DEN.toNat
    1 ≤ openFee ∧ 2 ≤ openFee + closeFee ∧ (10_000 ≤ notional → 7 ≤ openFee + ammEdge) := by
  have hBps : 0 < BPS_DEN.toNat := by decide
  have hF1 : 1 ≤ ceilMulDiv notional tradeFeeBps BPS_DEN.toNat :=
    MathSpecs.ceilMulDiv_pos_of_pos notional tradeFeeBps BPS_DEN.toNat hNotPos (by omega) hBps
  refine ⟨hF1, by omega, fun hN => ?_⟩
  have hCeilGe := MathSpecs.ceilMulDiv_mul_ge notional tradeFeeBps BPS_DEN.toNat hBps
  have hFloorGe : 5 ≤ floorMulDiv notional baseSpreadBps BPS_DEN.toNat := by
    have hMul : 10_000 * 5 ≤ notional * baseSpreadBps := Nat.mul_le_mul hN hSpread
    exact (Nat.le_div_iff_mul_le hBps).mpr (by change 5 * 10_000 ≤ _; omega)
  have hCeilGe2 : 2 ≤ ceilMulDiv notional tradeFeeBps BPS_DEN.toNat := by
    have hMul : 10_000 * 2 ≤ notional * tradeFeeBps := Nat.mul_le_mul hN hFee
    change notional * tradeFeeBps ≤ ceilMulDiv notional tradeFeeBps 10_000 * 10_000 at hCeilGe
    change 2 ≤ ceilMulDiv notional tradeFeeBps 10_000; omega
  omega

/-! ===========================================================================
    SECTION 4: COMPILED HANDLER-LEVEL ROUNDING & 100%-TO-REWARDS CONSERVATION
    =========================================================================== -/

/-- **T10C (`compiled_computeMarginReq_rounds_up`)**:
    Directly on compiled `Program.computeMarginReq`, every margin requirement rounds UP
    against the trader (`effQty * markPrice * bps ≤ r * (POS_SCALE * BPS_DEN)`), `≥ 1` if positive. -/
theorem compiled_computeMarginReq_rounds_up (effQty markPrice bps r : UInt64) (s s' : SvmState)
    (hSp : 16 ≤ s.stackSp.toNat)
    (hOk : Program.computeMarginReq effQty markPrice bps s = .ok r s') :
    let notional := ceilMulDiv effQty.toNat markPrice.toNat POS_SCALE.toNat
    r.toNat = (if effQty = 0 then 0 else ceilMulDiv notional bps.toNat BPS_DEN.toNat) ∧
    effQty.toNat * markPrice.toNat * bps.toNat ≤ r.toNat * (POS_SCALE.toNat * BPS_DEN.toNat) ∧
    (0 < effQty.toNat → 0 < markPrice.toNat → 0 < bps.toNat → 1 ≤ r.toNat) := by
  unfold Program.computeMarginReq at hOk
  by_cases hz : effQty = 0
  · subst hz; simp only [beq_self_eq_true, ↓reduceIte, DoStep.do_pure_ok_iff] at hOk
    rcases hOk with ⟨rfl, rfl⟩; exact ⟨by simp, by simp, fun h => by simp at h⟩
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, DoStep.do_bind_ok_iff] at hOk
    rcases hOk with ⟨notionalU64, s1, hNot, hReq⟩
    have ⟨hd1, hNotEq, hsp1, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by omega) hNot
    have hSp1 : 8 ≤ s1.stackSp.toNat := by
      rcases hsp1 with hEq | hEq <;> rw [hEq]
      · omega
      · rw [u64_sub_toNat_noWrap (by change 8 ≤ s.stackSp.toNat; omega)]; change 8 ≤ s.stackSp.toNat - 8; omega
    have ⟨hd2, hReqEq, _, hReqPos⟩ := compiled_mulDiv64Ceil_rounds_up hSp1 hReq
    have hR : r.toNat = ceilMulDiv (ceilMulDiv effQty.toNat markPrice.toNat POS_SCALE.toNat) bps.toNat BPS_DEN.toNat := by
      rw [hReqEq, hNotEq]; rfl
    refine ⟨by simp [hz, hR], by rw [hR]; exact MathSpecs.ceilMulDiv_chained_ge _ _ _ _ _ hd1 hd2, fun ha hm hb => ?_⟩
    exact hReqPos (by rw [hNotEq]; exact Nat.lt_of_lt_of_le (by decide) (MathSpecs.ceilMulDiv_pos_of_pos _ _ _ ha hm hd1)) hb

/-- **T10D (`compiled_deriveAdlU64_rounds_down`)**:
    Directly on compiled `Program.deriveAdlU64`, when `oi < rawBasis`, ADL rounds strictly DOWN. -/
theorem compiled_deriveAdlU64_rounds_down (oi rawBasis adl : UInt64) (s s' : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) (hLt : oi.toNat < rawBasis.toNat)
    (hOk : Program.deriveAdlU64 oi rawBasis s = .ok adl s') :
    adl.toNat = floorMulDiv ADL_ONE.toNat oi.toNat rawBasis.toNat ∧
    adl.toNat * rawBasis.toNat ≤ ADL_ONE.toNat * oi.toNat := by
  unfold Program.deriveAdlU64 at hOk
  have hNotZero : (rawBasis == 0) = false := beq_false_of_ne (fun h => by subst h; simp at hLt)
  have hNotGe : ¬ (rawBasis ≤ oi) := fun hle => by have := UInt64.le_iff_toNat_le.mp hle; omega
  have hCond : (rawBasis == 0 || decide (oi ≥ rawBasis)) = false := by simp [hNotZero, hNotGe]
  simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hOk
  have ⟨_, hEq, hLe⟩ := compiled_mulDiv64_rounds_down hSp hOk
  exact ⟨hEq, hLe⟩

/-- **T10E (`compiled_haircutPayoutU64_rounds_down`)**:
    Directly on compiled `Program.haircutPayoutU64`, every positive-PnL pro-rata payout rounds DOWN. -/
theorem compiled_haircutPayoutU64_rounds_down (p realizedPool posPnlTot pay : UInt64) (s s' : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat)
    (hOk : Program.haircutPayoutU64 p realizedPool posPnlTot s = .ok pay s') :
    pay.toNat = (if posPnlTot = 0 then 0
                 else floorMulDiv p.toNat (min realizedPool.toNat posPnlTot.toNat) posPnlTot.toNat) ∧
    pay.toNat * posPnlTot.toNat ≤ p.toNat * min realizedPool.toNat posPnlTot.toNat := by
  unfold Program.haircutPayoutU64 at hOk
  by_cases hCond : (posPnlTot == 0 || p == 0 || realizedPool == 0) = true
  · simp only [hCond, ↓reduceIte, DoStep.do_pure_ok_iff] at hOk; rcases hOk with ⟨rfl, rfl⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hCond
    rcases hCond with (rfl | rfl) | rfl
    · simp
    · exact ⟨by split <;> simp [MathSpecs.floorMulDiv], by simp⟩
    · exact ⟨by split <;> simp [MathSpecs.floorMulDiv], by simp⟩
  · have hCondF : (posPnlTot == 0 || p == 0 || realizedPool == 0) = false := Bool.eq_false_iff.mpr hCond
    simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hOk
    have hTotNe : posPnlTot ≠ 0 := fun hz => by subst hz; simp at hCondF
    have ⟨_, hEq, hLe⟩ := compiled_mulDiv64_rounds_down hSp hOk
    have hMin : (if realizedPool < posPnlTot then realizedPool else posPnlTot).toNat =
        min realizedPool.toNat posPnlTot.toNat := by
      split <;> rename_i hCmp
      · have := UInt64.lt_iff_toNat_lt.mp hCmp; omega
      · have : ¬ (realizedPool.toNat < posPnlTot.toNat) := fun h => hCmp (UInt64.lt_iff_toNat_lt.mpr h); omega
    rw [hMin] at hEq hLe; exact ⟨by simp [hTotNe, hEq], hLe⟩

/-- **T10F (`compiled_postAdlRawAddU64_rounds_down`)**:
    Directly on compiled `Program.postAdlRawAddU64`, post-ADL raw basis minted rounds DOWN
    (`r * oiSide ≤ qty * rawSide` — ZERO post-ADL dilution on opens) while preserving `qty ≤ r`
    (so `oi' ≤ raw'`) and `0 < oiSide ≤ rawSide`. -/
theorem compiled_postAdlRawAddU64_rounds_down (qty oiSide rawSide r : UInt64) (s s' : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) (hRawPos : 0 < rawSide.toNat)
    (hOk : Program.postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    0 < oiSide.toNat ∧ oiSide.toNat ≤ rawSide.toNat ∧
    qty.toNat ≤ r.toNat ∧ r.toNat * oiSide.toNat ≤ qty.toNat * rawSide.toNat := by
  unfold Program.postAdlRawAddU64 at hOk
  have hRawNe : (rawSide == 0) = false := beq_false_of_ne (fun hz => by subst hz; simp at hRawPos)
  simp only [hRawNe, Bool.false_eq_true, ↓reduceIte] at hOk
  rcases (DoStep.do_require_bind_ok ..).mp hOk with ⟨hOiPosB, hRest⟩
  have hOiPos : 0 < oiSide.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hOiPosB)
  by_cases hEqOi : oiSide = rawSide
  · subst hEqOi; simp only [beq_self_eq_true, ↓reduceIte, DoStep.do_pure_ok_iff] at hRest
    rcases hRest with ⟨rfl, rfl⟩; exact ⟨hOiPos, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · simp only [beq_false_of_ne hEqOi, Bool.false_eq_true, ↓reduceIte] at hRest
    rcases (DoStep.do_require_bind_ok ..).mp hRest with ⟨hOiLtB, hRest⟩
    have hOiLt : oiSide.toNat < rawSide.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hOiLtB)
    rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨r0, s1, hFloor, hPure⟩
    rcases (DoStep.do_pure_ok_iff ..).mp hPure with ⟨rfl, rfl⟩
    have ⟨_, hEq, hLe⟩ := compiled_mulDiv64_rounds_down hSp hFloor
    have hQtyLeR0 : qty.toNat ≤ r0.toNat := by
      rw [hEq]; exact (Nat.le_div_iff_mul_le hOiPos).mpr (Nat.mul_le_mul_left qty.toNat (Nat.le_of_lt hOiLt))
    have hNotLt : ¬ (r0 < qty) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    simp only [hNotLt, ↓reduceIte]
    exact ⟨hOiPos, Nat.le_of_lt hOiLt, hQtyLeR0, hLe⟩

/-- **T10G (`compiled_applyExecSpread_rounds_up`)**:
    Directly on compiled `Program.applyExecSpread`, whenever `execPrice ≠ 0 ∧ execPrice ≠ markP`,
    the spread debited equals `ceilMulDiv qty diff POS_SCALE` (`≥ 1` when `qty > 0`, covered by payer capital). -/
theorem compiled_applyExecSpread_rounds_up
    (mData fLData fSData qty execPrice : UInt64) (clampSpread : Bool) (s s' : SvmState)
    (hSp : 16 ≤ s.stackSp.toNat)
    (hAboveL : s.stackSp.toNat ≤ (fLData + PflOff.capital).toNat ∧ (fLData + PflOff.capital).toNat + 8 ≤ 2 ^ 64)
    (hAboveS : s.stackSp.toNat ≤ (fSData + PflOff.capital).toNat ∧ (fSData + PflOff.capital).toNat + 8 ≤ 2 ^ 64)
    (hExecNe0 : execPrice ≠ 0)
    (hExecNeM : execPrice ≠ s.readU64 (mData + MktOff.markPrice))
    (hOk : Program.applyExecSpread mData fLData fSData qty execPrice clampSpread s = .ok () s') :
    let markP := s.readU64 (mData + MktOff.markPrice)
    let diff  := if execPrice > markP then execPrice.toNat - markP.toNat else markP.toNat - execPrice.toNat
    let spread := ceilMulDiv qty.toNat diff POS_SCALE.toNat
    qty.toNat * diff ≤ spread * POS_SCALE.toNat ∧
    (0 < qty.toNat → 1 ≤ spread) ∧
    (execPrice > markP → spread ≤ (s.readU64 (fLData + PflOff.capital)).toNat) ∧
    (execPrice < markP → spread ≤ (s.readU64 (fSData + PflOff.capital)).toNat) := by
  have hReadAbove : ∀ (sA sB : SvmState) (a : UInt64), sA.stackSp.toNat ≤ a.toNat → a.toNat + 8 ≤ 2 ^ 64 →
      (∀ x : UInt64, (x < sA.stackSp - 8 ∨ sA.stackSp ≤ x) → sB.mem x = sA.mem x) → sB.readU64 a = sA.readU64 a :=
    fun sA sB a hLo hHi hMem => readU64_eq_of_memEqRange hHi fun i hi =>
      hMem i (Or.inr (UInt64.le_iff_toNat_le.mpr (by unfold inSpan at hi; omega)))
  unfold Program.applyExecSpread at hOk
  simp only [beq_false_of_ne hExecNe0, Bool.false_eq_true, ↓reduceIte, DoStep.do_bind_ok_iff] at hOk
  rcases hOk with ⟨markP, s1, hLoadM, hOk⟩
  rcases DoStep.do_readU64_ok hLoadM with ⟨rfl, hS1⟩; subst s1
  simp only [beq_false_of_ne hExecNeM, Bool.false_eq_true, ↓reduceIte] at hOk
  have ⟨s2, hSp2, hSp2Le, hCapL, hCapS, hOk2⟩ :
      ∃ s2, 8 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ s.stackSp.toNat ∧
        s2.readU64 (fLData + PflOff.capital) = s.readU64 (fLData + PflOff.capital) ∧
        s2.readU64 (fSData + PflOff.capital) = s.readU64 (fSData + PflOff.capital) ∧
        (do
          let diff := if execPrice > s.readU64 (mData + MktOff.markPrice)
                      then execPrice - s.readU64 (mData + MktOff.markPrice)
                      else s.readU64 (mData + MktOff.markPrice) - execPrice
          let spread ← Math.mulDiv64Ceil qty diff POS_SCALE
          if spread > 0 then
            if execPrice > s.readU64 (mData + MktOff.markPrice) then
              let cL ← loadU64 fLData PflOff.capital
              SolanaM.require (cL >= spread) PErr.insufficientFunds
              storeU64 fLData PflOff.capital (cL - spread)
              Program.addU64At fSData PflOff.capital spread
            else
              let cS ← loadU64 fSData PflOff.capital
              SolanaM.require (cS >= spread) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cS - spread)
              Program.addU64At fLData PflOff.capital spread) s2 = .ok () s' := by
    cases clampSpread
    · simp only [Bool.false_eq_true, ↓reduceIte] at hOk; exact ⟨s, by omega, Nat.le_refl _, rfl, rfl, hOk⟩
    · simp only [↓reduceIte, DoStep.do_bind_ok_iff] at hOk
      rcases hOk with ⟨_, sA, hLM, maxSlip, s1', hMD, _, sReq, hReq, hRest⟩
      rcases DoStep.do_readU64_ok hLM with ⟨_, hSA⟩; subst sA
      rcases (DoStep.do_require_ok_iff ..).mp hReq with ⟨_, hSReq⟩; subst sReq
      have ⟨_, _, hsp1', hMem1'⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hMD
      have ⟨hSp1Lo, hSp1Le⟩ : 8 ≤ s1'.stackSp.toNat ∧ s1'.stackSp.toNat ≤ s.stackSp.toNat := by
        rcases hsp1' with hEq | hEq <;> rw [hEq]
        · omega
        · rw [u64_sub_toNat_noWrap (by change 8 ≤ s.stackSp.toNat; omega)]
          change 8 ≤ s.stackSp.toNat - 8 ∧ s.stackSp.toNat - 8 ≤ s.stackSp.toNat; omega
      exact ⟨s1', hSp1Lo, hSp1Le, hReadAbove s s1' _ hAboveL.1 hAboveL.2 hMem1',
        hReadAbove s s1' _ hAboveS.1 hAboveS.2 hMem1', (DoStep.do_bind_ok_iff ..).mpr hRest⟩
  rcases (DoStep.do_bind_ok_iff ..).mp hOk2 with ⟨spreadU64, s3, hCeil, hBranch⟩
  have ⟨_, hSpreadEq, hSpreadGe, hSpreadPos⟩ := compiled_mulDiv64Ceil_rounds_up hSp2 hCeil
  have ⟨_, _, _, hMem3⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hSp2 hCeil
  have hCapL3 := (hReadAbove s2 s3 _ (by omega) hAboveL.2 hMem3).trans hCapL
  have hCapS3 := (hReadAbove s2 s3 _ (by omega) hAboveS.2 hMem3).trans hCapS
  have hDiffEq : (if execPrice > s.readU64 (mData + MktOff.markPrice)
      then execPrice - s.readU64 (mData + MktOff.markPrice)
      else s.readU64 (mData + MktOff.markPrice) - execPrice).toNat =
      (if execPrice > s.readU64 (mData + MktOff.markPrice)
      then execPrice.toNat - (s.readU64 (mData + MktOff.markPrice)).toNat
      else (s.readU64 (mData + MktOff.markPrice)).toNat - execPrice.toNat) := by
    split <;> rename_i hCmp
    · exact u64_sub_toNat_noWrap (by have := UInt64.lt_iff_toNat_lt.mp hCmp; omega)
    · exact u64_sub_toNat_noWrap (by have : ¬ ((s.readU64 (mData + MktOff.markPrice)).toNat < execPrice.toNat) := fun h => hCmp (UInt64.lt_iff_toNat_lt.mpr h); omega)
  have hDiffPos : 0 < (if execPrice > s.readU64 (mData + MktOff.markPrice)
      then execPrice - s.readU64 (mData + MktOff.markPrice)
      else s.readU64 (mData + MktOff.markPrice) - execPrice).toNat := by
    rw [hDiffEq]; have hNeNat : execPrice.toNat ≠ (s.readU64 (mData + MktOff.markPrice)).toNat := fun h => hExecNeM (UInt64.toNat_inj.mp h)
    split <;> rename_i hCmp
    · have := UInt64.lt_iff_toNat_lt.mp hCmp; omega
    · have : ¬ ((s.readU64 (mData + MktOff.markPrice)).toNat < execPrice.toNat) := fun h => hCmp (UInt64.lt_iff_toNat_lt.mpr h); omega
  rw [hDiffEq] at hSpreadEq hSpreadGe
  refine ⟨by rw [← hSpreadEq]; exact hSpreadGe,
          fun hQtyPos => by rw [← hSpreadEq]; exact hSpreadPos hQtyPos hDiffPos, ?_, ?_⟩
  · intro hGt
    by_cases hSpPos : spreadU64 > 0
    · simp only [hSpPos, hGt, ↓reduceIte, DoStep.do_bind_ok_iff] at hBranch
      rcases hBranch with ⟨cL, _, hCL, _, _, hReq, _⟩
      rcases DoStep.do_readU64_ok hCL with ⟨rfl, rfl⟩
      rcases (DoStep.do_require_ok_iff ..).mp hReq with ⟨hGe, _⟩
      have hGeNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
      rw [hCapL3, hSpreadEq] at hGeNat; exact hGeNat
    · have hZero : spreadU64.toNat = 0 := by have : ¬ (0 < spreadU64.toNat) := fun h => hSpPos (UInt64.lt_iff_toNat_lt.mpr h); omega
      rw [← hSpreadEq, hZero]; exact Nat.zero_le _
  · intro hLt
    have hNotGt : ¬ (execPrice > s.readU64 (mData + MktOff.markPrice)) := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h; have := UInt64.lt_iff_toNat_lt.mp hLt; omega
    by_cases hSpPos : spreadU64 > 0
    · simp only [hSpPos, hNotGt, ↓reduceIte, DoStep.do_bind_ok_iff] at hBranch
      rcases hBranch with ⟨cS, _, hCS, _, _, hReq, _⟩
      rcases DoStep.do_readU64_ok hCS with ⟨rfl, rfl⟩
      rcases (DoStep.do_require_ok_iff ..).mp hReq with ⟨hGe, _⟩
      have hGeNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
      rw [hCapS3, hSpreadEq] at hGeNat; exact hGeNat
    · have hZero : spreadU64.toNat = 0 := by have : ¬ (0 < spreadU64.toNat) := fun h => hSpPos (UInt64.lt_iff_toNat_lt.mpr h); omega
      rw [← hSpreadEq, hZero]; exact Nat.zero_le _

/-- **T10H (`compiled_creditTradeFee_all_to_rewards_and_conservation` — 100%-to-Rewards Full `s → s'` Spec)**:
    Directly on compiled `Program.creditTradeFee` (v2 compact `DexOff` 128 B / `MktOff` 400 B,
    100%-trade-fees-to-rewards ABI, `MktOff.rewardAccrued = 304`):
      - `$0` routes to `MktOff.insurance` and `DexOff.totalInsurance` (strictly unchanged),
      - `100%` of `totalFee` routes to `MktOff.rewardAccrued` and `DexOff.totalRewards`,
      - `DexOff.totalCapital` decreases by exact `totalFee` (`C' + totalFee = C`),
      - `DexOff.totalResidual` and `DexOff.vaultBalance` are untouched,
      - Exact 4-bucket DEX conservation holds: `C' + I' + R' + F' = C + I + R + F`! -/
theorem compiled_creditTradeFee_all_to_rewards_and_conservation
    (dData mData totalFee : UInt64) (s s' : SvmState)
    (hDexOk : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hDisj : dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨
             mData.toNat + MktOff.size.toNat ≤ dData.toNat)
    (hOk : Program.creditTradeFee dData mData totalFee s = .ok () s') :
    s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
    s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
    (s'.readU64 (mData + MktOff.rewardAccrued)).toNat =
      (s.readU64 (mData + MktOff.rewardAccrued)).toNat + totalFee.toNat ∧
    (s'.readU64 (dData + DexOff.totalRewards)).toNat =
      (s.readU64 (dData + DexOff.totalRewards)).toNat + totalFee.toNat ∧
    (s'.readU64 (dData + DexOff.totalCapital)).toNat + totalFee.toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
    s'.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) ∧
    s'.readU64 (dData + DexOff.vaultBalance) = s.readU64 (dData + DexOff.vaultBalance) ∧
    (s'.readU64 (dData + DexOff.totalCapital)).toNat +
      (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s'.readU64 (dData + DexOff.totalResidual)).toNat +
      (s'.readU64 (dData + DexOff.totalRewards)).toNat =
    (s.readU64 (dData + DexOff.totalCapital)).toNat +
      (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat +
      (s.readU64 (dData + DexOff.totalRewards)).toNat := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDexSz : DexOff.size.toNat = 128 := rfl; have hMktSz : MktOff.size.toNat = 400 := rfl
  have hDV : DexOff.vaultBalance.toNat = 88 := rfl; have hDC : DexOff.totalCapital.toNat = 96 := rfl
  have hDI : DexOff.totalInsurance.toNat = 104 := rfl; have hDR : DexOff.totalResidual.toNat = 112 := rfl
  have hDF : DexOff.totalRewards.toNat = 120 := rfl
  have hMI : MktOff.insurance.toNat = 184 := rfl; have hMF : MktOff.rewardAccrued.toNat = 304 := rfl
  have hDOff : ∀ o : UInt64, o.toNat + 8 ≤ 128 → (dData + o).toNat = dData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hMOff : ∀ o : UInt64, o.toNat + 8 ≤ 400 → (mData + o).toNat = mData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hDDisj : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ 128 → o2.toNat + 8 ≤ 128 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (dData + o1) v).readU64 (dData + o2) = st.readU64 (dData + o2) := fun st o1 o2 v h1 h2 hd =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff o1 h1]; omega) (by rw [hDOff o2 h2]; omega)
      (by unfold spansDisjoint; rw [hDOff o1 h1, hDOff o2 h2, h8]; omega)
  have hMDisj : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ 400 → o2.toNat + 8 ≤ 400 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (mData + o1) v).readU64 (mData + o2) = st.readU64 (mData + o2) := fun st o1 o2 v h1 h2 hd =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff o1 h1]; omega) (by rw [hMOff o2 h2]; omega)
      (by unfold spansDisjoint; rw [hMOff o1 h1, hMOff o2 h2, h8]; omega)
  have hDMDisj : ∀ (st : SvmState) (od om v : UInt64), od.toNat + 8 ≤ 128 → om.toNat + 8 ≤ 400 →
      (st.writeU64 (dData + od) v).readU64 (mData + om) = st.readU64 (mData + om) := fun st od om v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff od h1]; omega) (by rw [hMOff om h2]; omega)
      (by unfold spansDisjoint; rw [hDOff od h1, hMOff om h2, h8]; rcases hDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hMDDisj : ∀ (st : SvmState) (om od v : UInt64), om.toNat + 8 ≤ 400 → od.toNat + 8 ≤ 128 →
      (st.writeU64 (mData + om) v).readU64 (dData + od) = st.readU64 (dData + od) := fun st om od v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff om h1]; omega) (by rw [hDOff od h2]; omega)
      (by unfold spansDisjoint; rw [hMOff om h1, hDOff od h2, h8]; rcases hDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  unfold Program.creditTradeFee at hOk
  rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨⟨⟩, s1, hSubC, hOk⟩
  rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨⟨⟩, s2, hAddMF, hAddDF⟩
  rcases (prog_subU64At_ok_iff ..).mp hSubC with ⟨hFeeLeCap, rfl⟩
  rcases (prog_addU64At_ok_iff ..).mp hAddMF with ⟨hNWMF, rfl⟩
  rcases (prog_addU64At_ok_iff ..).mp hAddDF with ⟨hNWDF, rfl⟩
  rw [hDMDisj s DexOff.totalCapital MktOff.rewardAccrued _ (by omega) (by omega)] at hNWMF ⊢
  rw [hMDDisj _ MktOff.rewardAccrued DexOff.totalRewards _ (by omega) (by omega),
      hDDisj s DexOff.totalCapital DexOff.totalRewards _ (by omega) (by omega) (by omega)] at hNWDF ⊢
  have hMIns :
      (((s.writeU64 (dData + DexOff.totalCapital) (s.readU64 (dData + DexOff.totalCapital) - totalFee)).writeU64
        (mData + MktOff.rewardAccrued) (s.readU64 (mData + MktOff.rewardAccrued) + totalFee)).writeU64
        (dData + DexOff.totalRewards) (s.readU64 (dData + DexOff.totalRewards) + totalFee)).readU64
        (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) := by
    rw [hDMDisj _ DexOff.totalRewards MktOff.insurance _ (by omega) (by omega),
        hMDisj _ MktOff.rewardAccrued MktOff.insurance _ (by omega) (by omega) (by omega),
        hDMDisj _ DexOff.totalCapital MktOff.insurance _ (by omega) (by omega)]
  have hDIns :
      (((s.writeU64 (dData + DexOff.totalCapital) (s.readU64 (dData + DexOff.totalCapital) - totalFee)).writeU64
        (mData + MktOff.rewardAccrued) (s.readU64 (mData + MktOff.rewardAccrued) + totalFee)).writeU64
        (dData + DexOff.totalRewards) (s.readU64 (dData + DexOff.totalRewards) + totalFee)).readU64
        (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) := by
    rw [hDDisj _ DexOff.totalRewards DexOff.totalInsurance _ (by omega) (by omega) (by omega),
        hMDDisj _ MktOff.rewardAccrued DexOff.totalInsurance _ (by omega) (by omega),
        hDDisj _ DexOff.totalCapital DexOff.totalInsurance _ (by omega) (by omega) (by omega)]
  have hMRew :
      ((((s.writeU64 (dData + DexOff.totalCapital) (s.readU64 (dData + DexOff.totalCapital) - totalFee)).writeU64
        (mData + MktOff.rewardAccrued) (s.readU64 (mData + MktOff.rewardAccrued) + totalFee)).writeU64
        (dData + DexOff.totalRewards) (s.readU64 (dData + DexOff.totalRewards) + totalFee)).readU64
        (mData + MktOff.rewardAccrued)).toNat = (s.readU64 (mData + MktOff.rewardAccrued)).toNat + totalFee.toNat := by
    rw [hDMDisj _ DexOff.totalRewards MktOff.rewardAccrued _ (by omega) (by omega),
        SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hNWMF]
  have hDRew :
      ((((s.writeU64 (dData + DexOff.totalCapital) (s.readU64 (dData + DexOff.totalCapital) - totalFee)).writeU64
        (mData + MktOff.rewardAccrued) (s.readU64 (mData + MktOff.rewardAccrued) + totalFee)).writeU64
        (dData + DexOff.totalRewards) (s.readU64 (dData + DexOff.totalRewards) + totalFee)).readU64
        (dData + DexOff.totalRewards)).toNat = (s.readU64 (dData + DexOff.totalRewards)).toNat + totalFee.toNat := by
    rw [SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hNWDF]
  have hDCap :
      ((((s.writeU64 (dData + DexOff.totalCapital) (s.readU64 (dData + DexOff.totalCapital) - totalFee)).writeU64
        (mData + MktOff.rewardAccrued) (s.readU64 (mData + MktOff.rewardAccrued) + totalFee)).writeU64
        (dData + DexOff.totalRewards) (s.readU64 (dData + DexOff.totalRewards) + totalFee)).readU64
        (dData + DexOff.totalCapital)).toNat + totalFee.toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat := by
    rw [hDDisj _ DexOff.totalRewards DexOff.totalCapital _ (by omega) (by omega) (by omega),
        hMDDisj _ MktOff.rewardAccrued DexOff.totalCapital _ (by omega) (by omega),
        SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hFeeLeCap]; omega
  have hDRes :
      (((s.writeU64 (dData + DexOff.totalCapital) (s.readU64 (dData + DexOff.totalCapital) - totalFee)).writeU64
        (mData + MktOff.rewardAccrued) (s.readU64 (mData + MktOff.rewardAccrued) + totalFee)).writeU64
        (dData + DexOff.totalRewards) (s.readU64 (dData + DexOff.totalRewards) + totalFee)).readU64
        (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) := by
    rw [hDDisj _ DexOff.totalRewards DexOff.totalResidual _ (by omega) (by omega) (by omega),
        hMDDisj _ MktOff.rewardAccrued DexOff.totalResidual _ (by omega) (by omega),
        hDDisj _ DexOff.totalCapital DexOff.totalResidual _ (by omega) (by omega) (by omega)]
  have hDVlt :
      (((s.writeU64 (dData + DexOff.totalCapital) (s.readU64 (dData + DexOff.totalCapital) - totalFee)).writeU64
        (mData + MktOff.rewardAccrued) (s.readU64 (mData + MktOff.rewardAccrued) + totalFee)).writeU64
        (dData + DexOff.totalRewards) (s.readU64 (dData + DexOff.totalRewards) + totalFee)).readU64
        (dData + DexOff.vaultBalance) = s.readU64 (dData + DexOff.vaultBalance) := by
    rw [hDDisj _ DexOff.totalRewards DexOff.vaultBalance _ (by omega) (by omega) (by omega),
        hMDDisj _ MktOff.rewardAccrued DexOff.vaultBalance _ (by omega) (by omega),
        hDDisj _ DexOff.totalCapital DexOff.vaultBalance _ (by omega) (by omega) (by omega)]
  refine ⟨hMIns, hDIns, hMRew, hDRew, hDCap, hDRes, hDVlt, ?_⟩
  rw [hDIns, hDRes, hDRew]; omega

/-- **T10I (`compiled_rewardClaimQuote_rounds_down` — Un-Vacuated `s → s'` SPL Outflow Rounding)**:
    Directly on compiled `RewardModule.handleClaimQuote` and Agave's `defaultCpiHandler`
    (via `T9.claimQuote_authorized_prorata_and_once` / `SplTokenSpecs.tokenTransferCheckedSigned_ok`):
    the ACTUAL `s → s'` SPL `quoteVault` debit `splOut` rounds strictly DOWN! -/
theorem compiled_rewardClaimQuote_rounds_down {input : Ptr} {s s' : SvmState}
    (hSpLo : 457 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : RewardModule.handleClaimQuote input s = .ok () s') :
    ∃ (n : UInt64)
      (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      LeanSVM.Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ 9 ≤ n.toNat ∧
      AccountView.nextCursor cfg s = .ok epochAcc s ∧ AccountView.nextCursor epochAcc s = .ok bidReceipt s ∧
      AccountView.nextCursor bidReceipt s = .ok bidder s ∧ AccountView.nextCursor bidder s = .ok rewAuthPda s ∧
      AccountView.nextCursor rewAuthPda s = .ok quoteVault s ∧ AccountView.nextCursor quoteVault s = .ok bidderQuoteTok s ∧
      AccountView.nextCursor bidderQuoteTok s = .ok quoteMint s ∧ AccountView.nextCursor quoteMint s = .ok quoteTokProg s ∧
      (s.cpiHandler = defaultCpiHandler →
       s.readU32 (AccountView.dataPtr quoteVault + 72) = 0 →
       s.readU32 (AccountView.dataPtr quoteVault + 109) = 0 →
       T9.ClaimQuoteLayoutOk cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok quoteMint quoteTokProg →
       let qPot     := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.quotePot)).toNat
       let bidAmt   := (s.readU64 (AccountView.dataPtr bidReceipt + RewardModule.BidOff.amount)).toNat
       let totBids  := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.totalBids)).toNat
       let virtBids := (s.readU64 (AccountView.dataPtr epochAcc + RewardModule.EpochOff.virtBids)).toNat
       let splOut   := (s.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat -
                       (s'.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat
       splOut ≤ floorMulDiv qPot bidAmt (totBids + virtBids) ∧
       splOut * (totBids + virtBids) ≤ qPot * bidAmt) := by
  rcases T9.claimQuote_authorized_prorata_and_once hSpLo hSpHi hOk with
    ⟨n, cfg, epochAcc, bidReceipt, bidder, rewAuthPda, quoteVault, bidderQuoteTok, quoteMint, quoteTokProg,
     ix, progId, h0, hn, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, _, _, hPost⟩
  refine ⟨n, cfg, epochAcc, bidReceipt, bidder, rewAuthPda, quoteVault, bidderQuoteTok, quoteMint, quoteTokProg,
    ix, progId, h0, hn, h2, h3, h4, h5, h6, h7, h8, h9, fun hCpi hDel0 hNonNat hLay => ?_⟩
  have hPayLe := (hPost hCpi hDel0 hNonNat hLay).2.2.2.2
  unfold RewardModule.batchPayoutNat at hPayLe
  split at hPayLe
  · have hZ : (s.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat -
              (s'.readU64 (AccountView.dataPtr quoteVault + SPL_TOKEN_AMOUNT_OFF)).toNat = 0 :=
      Nat.eq_zero_of_le_zero hPayLe
    exact ⟨by rw [hZ]; exact Nat.zero_le _, by rw [hZ, Nat.zero_mul]; exact Nat.zero_le _⟩
  · rename_i hDenNe
    exact ⟨hPayLe, Nat.le_trans (Nat.mul_le_mul_right _ hPayLe)
      (MathSpecs.floorMulDiv_mul_le _ _ _ (by omega))⟩

/-! ===========================================================================
    SECTION 5: ASYMMETRIC-ADL ZERO-SUM ORACLE `Δk` SETTLEMENT (USED BY TRUE P4)
    =========================================================================== -/

private theorem sum_floorMulDiv_le (xs : List Nat) (c d : Nat) (hd : 0 < d) :
    (xs.map (fun b => floorMulDiv b c d)).sum * d ≤ xs.sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (MathSpecs.floorMulDiv_mul_le x c d hd) ih

private theorem sum_le_ceilMulDiv (xs : List Nat) (c d : Nat) (hd : 0 < d) :
    xs.sum * c ≤ (xs.map (fun b => ceilMulDiv b c d)).sum * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (MathSpecs.ceilMulDiv_mul_ge x c d hd) ih

/-- **T10J (`oracle_delta_k_zero_sum` — Asymmetric-ADL Zero-Sum Oracle `Δk` Settlement, Used by P4)**:
    Aggregate winner PnL credits (`∑ ⌊b_i * dkW / POS_SCALE⌋`) NEVER exceed aggregate loser PnL debits
    (`∑ ⌈b_j * dkL / POS_SCALE⌉`), even by `1 µUSDC`! -/
theorem oracle_delta_k_zero_sum
    (oiW oiL rawW rawL adlW diff : Nat)
    (hAdlW : adlW * rawW ≤ ADL_ONE.toNat * oiW) (hOiLe : oiW ≤ oiL) (hRawL : 0 < rawL) :
    let dkW := floorMulDiv adlW diff ADL_ONE.toNat
    let dkL := ceilMulDiv oiL diff rawL
    rawW * dkW ≤ oiW * diff ∧ oiL * diff ≤ rawL * dkL ∧ rawW * dkW ≤ rawL * dkL ∧
    floorMulDiv rawW dkW POS_SCALE.toNat ≤ ceilMulDiv rawL dkL POS_SCALE.toNat ∧
    ∀ (winLegs loseLegs : List Nat),
      winLegs.sum ≤ rawW → rawL ≤ loseLegs.sum →
      (winLegs.map (fun b => floorMulDiv b dkW POS_SCALE.toNat)).sum ≤
      (loseLegs.map (fun b => ceilMulDiv b dkL POS_SCALE.toNat)).sum := by
  have hAdlPos : 0 < ADL_ONE.toNat := by decide
  have hPosScale : 0 < POS_SCALE.toNat := by decide
  let dkW := floorMulDiv adlW diff ADL_ONE.toNat
  let dkL := ceilMulDiv oiL diff rawL
  have hWin : rawW * dkW ≤ oiW * diff := by
    apply Nat.le_of_mul_le_mul_right _ hAdlPos
    calc rawW * dkW * ADL_ONE.toNat
        = rawW * (dkW * ADL_ONE.toNat) := Nat.mul_assoc _ _ _
      _ ≤ rawW * (adlW * diff) := Nat.mul_le_mul_left rawW (MathSpecs.floorMulDiv_mul_le adlW diff ADL_ONE.toNat hAdlPos)
      _ = (adlW * rawW) * diff := by rw [← Nat.mul_assoc, Nat.mul_comm rawW adlW]
      _ ≤ (ADL_ONE.toNat * oiW) * diff := Nat.mul_le_mul_right diff hAdlW
      _ = oiW * diff * ADL_ONE.toNat := by rw [Nat.mul_assoc, Nat.mul_comm ADL_ONE.toNat (oiW * diff)]
  have hLose : oiL * diff ≤ rawL * dkL := by
    rw [Nat.mul_comm rawL dkL]; exact MathSpecs.ceilMulDiv_mul_ge oiL diff rawL hRawL
  have hZeroSum : rawW * dkW ≤ rawL * dkL :=
    Nat.le_trans hWin (Nat.le_trans (Nat.mul_le_mul_right diff hOiLe) hLose)
  have hListBound : ∀ (winLegs loseLegs : List Nat),
      winLegs.sum ≤ rawW → rawL ≤ loseLegs.sum →
      (winLegs.map (fun b => floorMulDiv b dkW POS_SCALE.toNat)).sum ≤
      (loseLegs.map (fun b => ceilMulDiv b dkL POS_SCALE.toNat)).sum := fun winLegs loseLegs hWSum hLSum => by
    apply Nat.le_of_mul_le_mul_right _ hPosScale
    calc (winLegs.map (fun b => floorMulDiv b dkW POS_SCALE.toNat)).sum * POS_SCALE.toNat
        ≤ winLegs.sum * dkW := sum_floorMulDiv_le winLegs dkW POS_SCALE.toNat hPosScale
      _ ≤ rawW * dkW := Nat.mul_le_mul_right dkW hWSum
      _ ≤ rawL * dkL := hZeroSum
      _ ≤ loseLegs.sum * dkL := Nat.mul_le_mul_right dkL hLSum
      _ ≤ (loseLegs.map (fun b => ceilMulDiv b dkL POS_SCALE.toNat)).sum * POS_SCALE.toNat :=
            sum_le_ceilMulDiv loseLegs dkL POS_SCALE.toNat hPosScale
  exact ⟨hWin, hLose, hZeroSum, by simpa using hListBound [rawW] [rawL] (by simp) (by simp), hListBound⟩

/-- Compiled bridge for `oracle_delta_k_zero_sum` connecting `Math.mulDiv64` and `Math.mulDiv64Ceil`. -/
theorem compiled_oracle_delta_k_zero_sum
    (oiW oiL rawW rawL adlW diff dkW dkL : UInt64) (s1 s1' s2 s2' : SvmState)
    (hSp1 : 8 ≤ s1.stackSp.toNat) (hSp2 : 8 ≤ s2.stackSp.toNat)
    (hAdlW : adlW.toNat * rawW.toNat ≤ ADL_ONE.toNat * oiW.toNat) (hOiLe : oiW.toNat ≤ oiL.toNat)
    (hDkW : Math.mulDiv64 adlW diff ADL_ONE s1 = .ok dkW s1')
    (hDkL : Math.mulDiv64Ceil oiL diff rawL s2 = .ok dkL s2') :
    rawW.toNat * dkW.toNat ≤ oiW.toNat * diff.toNat ∧
    oiL.toNat * diff.toNat ≤ rawL.toNat * dkL.toNat ∧
    rawW.toNat * dkW.toNat ≤ rawL.toNat * dkL.toNat ∧
    floorMulDiv rawW.toNat dkW.toNat POS_SCALE.toNat ≤ ceilMulDiv rawL.toNat dkL.toNat POS_SCALE.toNat ∧
    ∀ (winLegs loseLegs : List Nat),
      winLegs.sum ≤ rawW.toNat → rawL.toNat ≤ loseLegs.sum →
      (winLegs.map (fun b => floorMulDiv b dkW.toNat POS_SCALE.toNat)).sum ≤
      (loseLegs.map (fun b => ceilMulDiv b dkL.toNat POS_SCALE.toNat)).sum := by
  have ⟨_, hW, _⟩ := compiled_mulDiv64_rounds_down hSp1 hDkW
  have ⟨hRawLPos, hL, _, _⟩ := compiled_mulDiv64Ceil_rounds_up hSp2 hDkL
  rw [hW, hL]
  exact oracle_delta_k_zero_sum oiW.toNat oiL.toNat rawW.toNat rawL.toNat adlW.toNat diff.toNat
    hAdlW hOiLe hRawLPos

/-! ===========================================================================
    SECTION 6: COMPILED WINNER PAYOUT LOWER BOUNDS, SENIOR REPAYMENT &
    FRONTING GUARDS (GAPS 6, 7, 10)
    =========================================================================== -/

private theorem u64_and_ff32 (x : UInt64) : (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % 2 ^ 32 := by
  have hff : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  rw [UInt64.toNat_and, hff, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr32 (x : UInt64) : (x >>> (32 : UInt64)).toNat = x.toNat / 2 ^ 32 := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [UInt64.toNat_shiftRight, h32]
  change x.toNat >>> 32 = x.toNat / 2 ^ 32
  exact Nat.shiftRight_eq_div_pow x.toNat 32

private theorem mulHi64_toNat (a b : UInt64) :
    (Program.mulHi64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold Program.mulHi64; dsimp only
  let aLo := a &&& (0xFFFFFFFF : UInt64)
  let aHi := a >>> (32 : UInt64)
  let bLo := b &&& (0xFFFFFFFF : UInt64)
  let bHi := b >>> (32 : UInt64)
  let p0 := aLo * bLo; let p1 := aLo * bHi; let p2 := aHi * bLo; let p3 := aHi * bHi
  let mid := (p0 >>> 32) + (p1 &&& 0xFFFFFFFF) + (p2 &&& 0xFFFFFFFF)
  change (p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)).toNat = (a.toNat * b.toNat) / 2 ^ 64
  have haLo : aLo.toNat = a.toNat % 2 ^ 32 := u64_and_ff32 a
  have haHi : aHi.toNat = a.toNat / 2 ^ 32 := u64_shr32 a
  have hbLo : bLo.toNat = b.toNat % 2 ^ 32 := u64_and_ff32 b
  have hbHi : bHi.toNat = b.toNat / 2 ^ 32 := u64_shr32 b
  have haLoLt : aLo.toNat < 2 ^ 32 := by rw [haLo]; exact Nat.mod_lt _ (by decide)
  have hbLoLt : bLo.toNat < 2 ^ 32 := by rw [hbLo]; exact Nat.mod_lt _ (by decide)
  have haHiLt : aHi.toNat < 2 ^ 32 := by rw [haHi]; have := a.toNat_lt; omega
  have hbHiLt : bHi.toNat < 2 ^ 32 := by rw [hbHi]; have := b.toNat_lt; omega
  have haEq : a.toNat = aHi.toNat * 2 ^ 32 + aLo.toNat := by
    rw [haHi, haLo, Nat.mul_comm]; exact (Nat.div_add_mod a.toNat (2 ^ 32)).symm
  have hbEq : b.toNat = bHi.toNat * 2 ^ 32 + bLo.toNat := by
    rw [hbHi, hbLo, Nat.mul_comm]; exact (Nat.div_add_mod b.toNat (2 ^ 32)).symm
  have hProdLt : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y < 2 ^ 64 := fun x y hx hy => by
    calc x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 64 := by decide
  have hp0 : p0.toNat = aLo.toNat * bLo.toNat := by
    change (aLo * bLo).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haLoLt hbLoLt)]
  have hp1 : p1.toNat = aLo.toNat * bHi.toNat := by
    change (aLo * bHi).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haLoLt hbHiLt)]
  have hp2 : p2.toNat = aHi.toNat * bLo.toNat := by
    change (aHi * bLo).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haHiLt hbLoLt)]
  have hp3 : p3.toNat = aHi.toNat * bHi.toNat := by
    change (aHi * bHi).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haHiLt hbHiLt)]
  have hMidLt1 : (p0 >>> 32).toNat + (p1 &&& 0xFFFFFFFF).toNat < 2 ^ 64 := by
    rw [u64_shr32, u64_and_ff32]; have := p0.toNat_lt; have := Nat.mod_lt p1.toNat (by decide : 0 < 2 ^ 32); omega
  have hMidLt2 : ((p0 >>> 32) + (p1 &&& 0xFFFFFFFF)).toNat + (p2 &&& 0xFFFFFFFF).toNat < 2 ^ 64 := by
    rw [u64_add_toNat_noWrap hMidLt1, u64_shr32, u64_and_ff32, u64_and_ff32]
    have := p0.toNat_lt; have := Nat.mod_lt p1.toNat (by decide : 0 < 2 ^ 32)
    have := Nat.mod_lt p2.toNat (by decide : 0 < 2 ^ 32); omega
  have hMidEq : mid.toNat = p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32 := by
    change ((p0 >>> 32) + (p1 &&& 0xFFFFFFFF) + (p2 &&& 0xFFFFFFFF)).toNat = _
    rw [u64_add_toNat_noWrap hMidLt2, u64_add_toNat_noWrap hMidLt1, u64_shr32, u64_and_ff32, u64_and_ff32]
  have hFull : a.toNat * b.toNat =
      (p3.toNat + p1.toNat / 2 ^ 32 + p2.toNat / 2 ^ 32 +
        (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) / 2 ^ 32) * 2 ^ 64 +
      ((p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) % 2 ^ 32 * 2 ^ 32 + p0.toNat % 2 ^ 32) := by
    have hP0d := Nat.div_add_mod p0.toNat (2 ^ 32)
    have hP1d := Nat.div_add_mod p1.toNat (2 ^ 32)
    have hP2d := Nat.div_add_mod p2.toNat (2 ^ 32)
    let M := p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32
    have hMd := Nat.div_add_mod M (2 ^ 32)
    have hAB : a.toNat * b.toNat = p3.toNat * 2 ^ 64 + (p1.toNat + p2.toNat) * 2 ^ 32 + p0.toNat := by
      rw [haEq, hbEq, hp0, hp1, hp2, hp3]
      have h64 : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
      calc (aHi.toNat * 2 ^ 32 + aLo.toNat) * (bHi.toNat * 2 ^ 32 + bLo.toNat)
          = aHi.toNat * bHi.toNat * (2 ^ 32 * 2 ^ 32) +
            (aLo.toNat * bHi.toNat + aHi.toNat * bLo.toNat) * 2 ^ 32 +
            aLo.toNat * bLo.toNat := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]; omega
        _ = aHi.toNat * bHi.toNat * 2 ^ 64 +
            (aLo.toNat * bHi.toNat + aHi.toNat * bLo.toNat) * 2 ^ 32 +
            aLo.toNat * bLo.toNat := by rw [h64]
    rw [hAB]; omega
  have hRemLt :
      ((p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) % 2 ^ 32 * 2 ^ 32 +
        p0.toNat % 2 ^ 32) < 2 ^ 64 := by
    have h1 := Nat.mod_lt (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) (by decide : 0 < 2 ^ 32)
    have h2 := Nat.mod_lt p0.toNat (by decide : 0 < 2 ^ 32)
    omega
  have hQeq : (a.toNat * b.toNat) / 2 ^ 64 =
      p3.toNat + p1.toNat / 2 ^ 32 + p2.toNat / 2 ^ 32 +
        (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) / 2 ^ 32 := by
    rw [hFull, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (by decide : 0 < 2 ^ 64),
        Nat.div_eq_of_lt hRemLt, Nat.add_zero]
  have hQLt : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := by
    have ha := a.toNat_lt; have hb := b.toNat_lt
    apply Nat.div_lt_of_lt_mul
    calc a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 64 * 2 ^ 64 := by decide
  rw [hQeq] at hQLt ⊢
  have hMidShr : (mid >>> 32).toNat = (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) / 2 ^ 32 := by
    rw [u64_shr32, hMidEq]
  have hP1s : (p1 >>> 32).toNat = p1.toNat / 2 ^ 32 := u64_shr32 p1
  have hP2s : (p2 >>> 32).toNat = p2.toNat / 2 ^ 32 := u64_shr32 p2
  rw [u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), hP1s, hP2s]; omega),
            u64_add_toNat_noWrap (by omega), hP1s, hP2s, hMidShr]; omega),
      u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), hP1s, hP2s]; omega),
      u64_add_toNat_noWrap (by omega), hP1s, hP2s, hMidShr]

private theorem readU64_above_stack (sA sB : SvmState) (a : UInt64)
    (hLo : sA.stackSp.toNat ≤ a.toNat) (hHi : a.toNat + 8 ≤ 2 ^ 64)
    (hMem : ∀ x : UInt64, (x < sA.stackSp - 8 ∨ sA.stackSp ≤ x) → sB.mem x = sA.mem x) :
    sB.readU64 a = sA.readU64 a :=
  readU64_eq_of_memEqRange hHi fun i hi =>
    hMem i (Or.inr (UInt64.le_iff_toNat_le.mpr (by unfold inSpan at hi; omega)))

private theorem readU64_writeU8_disj (s : SvmState) (a b : UInt64) (v : UInt8)
    (hNW : a.toNat + 8 ≤ 2 ^ 64) (hDisj : b.toNat < a.toNat ∨ a.toNat + 8 ≤ b.toNat) :
    (s.writeU8 b v).readU64 a = s.readU64 a := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact readU64_eq_of_memEqRange hNW fun i hi =>
    mem_writeU8_ne s b i v (fun heq => by subst heq; unfold inSpan at hi; omega)

/-- **Gap 6 (`compiled_mulDiv64Sat_exact`)**:
    Directly on compiled `Program.mulDiv64Sat`, the returned value equals exact
    `min (2^64 - 1) (mulDivNat a b denom)` — and whenever `mulDivNat a b denom < 2^64`,
    equals exact `mulDivNat a b denom` (not merely `≤`). -/
theorem compiled_mulDiv64Sat_exact
    (a b denom r : UInt64) (s s' : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) (hDen : 0 < denom.toNat)
    (hOk : Program.mulDiv64Sat a b denom s = .ok r s') :
    r.toNat = min (2 ^ 64 - 1) (mulDivNat a.toNat b.toNat denom.toNat) ∧
    (mulDivNat a.toNat b.toNat denom.toNat < 2 ^ 64 →
      r.toNat = mulDivNat a.toNat b.toNat denom.toNat) ∧
    (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) := by
  unfold Program.mulDiv64Sat at hOk
  by_cases hHi : Program.mulHi64 a b ≥ denom
  · simp only [hHi, ↓reduceIte, DoStep.do_pure_ok_iff] at hOk
    rcases hOk with ⟨rfl, rfl⟩
    have hHiGe : denom.toNat ≤ (a.toNat * b.toNat) / 2 ^ 64 := by
      rw [← mulHi64_toNat]; exact UInt64.le_iff_toNat_le.mp hHi
    have hDivGe : 2 ^ 64 ≤ mulDivNat a.toNat b.toNat denom.toNat := by
      unfold mulDivNat
      exact (Nat.le_div_iff_mul_le hDen).mpr (Nat.le_trans (Nat.mul_le_mul_left _ hHiGe) (Nat.mul_div_le _ _))
    have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    exact ⟨by omega, fun hLt => by omega, Or.inl rfl, fun _ _ => rfl⟩
  · simp only [hHi, ↓reduceIte] at hOk
    have ⟨_, hrEq, hSp', hMem'⟩ := Math.mulDiv64_ok_spec a b denom r s s' hSp hOk
    have hrNat : r.toNat = mulDivNat a.toNat b.toNat denom.toNat := by
      rw [hrEq]; rfl
    have hrLt := r.toNat_lt
    exact ⟨by omega, fun _ => hrNat, hSp', hMem'⟩

/-- **Gap 6 (`compiled_creditSatGain_exact`)**:
    Directly on compiled `Program.creditSatGain`, proves BOTH exact `posPnl'` AND exact
    `totalPosPnl'` equality (saturating at `u64::MAX`, and equal to exact `posPnl + rawGain`
    and `totalPosPnl + rawGain` whenever no `u64` saturation occurs — not merely `≤`!). -/
theorem compiled_creditSatGain_exact
    (mData posPnl rawGain posPnl' : UInt64) (s s' : SvmState)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hOk : Program.creditSatGain mData posPnl rawGain s = .ok posPnl' s') :
    let curTot := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let gain := min rawGain.toNat (min (2 ^ 64 - 1 - posPnl.toNat) (2 ^ 64 - 1 - curTot))
    posPnl'.toNat = posPnl.toNat + gain ∧
    (s'.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + gain ∧
    (posPnl.toNat + rawGain.toNat < 2 ^ 64 → curTot + rawGain.toNat < 2 ^ 64 →
      posPnl'.toNat = posPnl.toNat + rawGain.toNat ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + rawGain.toNat) ∧
    s'.stackSp = s.stackSp ∧
    memEqOutside s'.mem s.mem (inSpan (mData + MktOff.totalPosPnl) 8) := by
  have hMktSz : MktOff.size.toNat = 400 := rfl
  have hMTot : MktOff.totalPosPnl.toNat = 192 := rfl
  have hTotNW : (mData + MktOff.totalPosPnl).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]; omega
  unfold Program.creditSatGain at hOk
  rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨curTot, s1, hLd, hRest⟩
  rcases DoStep.do_readU64_ok hLd with ⟨rfl, hS1⟩; subst s1
  rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨⟨⟩, s2, hSt, hRet⟩
  rw [storeU64_ok_iff] at hSt; subst s2
  rcases (DoStep.do_pure_ok_iff ..).mp hRet with ⟨rfl, rfl⟩
  have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hpLt := posPnl.toNat_lt
  have htLt := (s.readU64 (mData + MktOff.totalPosPnl)).toNat_lt
  have hGainNat :
      (Program.satAddGain rawGain posPnl (s.readU64 (mData + MktOff.totalPosPnl))).toNat =
      min rawGain.toNat
        (min (2 ^ 64 - 1 - posPnl.toNat) (2 ^ 64 - 1 - (s.readU64 (mData + MktOff.totalPosPnl)).toNat)) := by
    unfold Program.satAddGain; dsimp only
    have hr1 : (0xFFFFFFFFFFFFFFFF - posPnl).toNat = 2 ^ 64 - 1 - posPnl.toNat := by
      rw [u64_sub_toNat_noWrap (by rw [hMax]; omega), hMax]
    have hr2 : (0xFFFFFFFFFFFFFFFF - s.readU64 (mData + MktOff.totalPosPnl)).toNat =
        2 ^ 64 - 1 - (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
      rw [u64_sub_toNat_noWrap (by rw [hMax]; omega), hMax]
    by_cases h1 : (0xFFFFFFFFFFFFFFFF - posPnl) < (0xFFFFFFFFFFFFFFFF - s.readU64 (mData + MktOff.totalPosPnl))
    · simp only [h1, ↓reduceIte]
      have h1N := UInt64.lt_iff_toNat_lt.mp h1
      by_cases h2 : rawGain < (0xFFFFFFFFFFFFFFFF - posPnl)
      · simp only [h2, ↓reduceIte]; have h2N := UInt64.lt_iff_toNat_lt.mp h2; omega
      · simp only [h2, ↓reduceIte]
        have h2N : ¬ (rawGain.toNat < (0xFFFFFFFFFFFFFFFF - posPnl).toNat) := fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h)
        omega
    · simp only [h1, ↓reduceIte]
      have h1N : ¬ ((0xFFFFFFFFFFFFFFFF - posPnl).toNat < (0xFFFFFFFFFFFFFFFF - s.readU64 (mData + MktOff.totalPosPnl)).toNat) :=
        fun h => h1 (UInt64.lt_iff_toNat_lt.mpr h)
      by_cases h2 : rawGain < (0xFFFFFFFFFFFFFFFF - s.readU64 (mData + MktOff.totalPosPnl))
      · simp only [h2, ↓reduceIte]; have h2N := UInt64.lt_iff_toNat_lt.mp h2; omega
      · simp only [h2, ↓reduceIte]
        have h2N : ¬ (rawGain.toNat < (0xFFFFFFFFFFFFFFFF - s.readU64 (mData + MktOff.totalPosPnl)).toNat) :=
          fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h)
        omega
  have hPosEq : (posPnl + Program.satAddGain rawGain posPnl (s.readU64 (mData + MktOff.totalPosPnl))).toNat =
      posPnl.toNat + min rawGain.toNat
        (min (2 ^ 64 - 1 - posPnl.toNat) (2 ^ 64 - 1 - (s.readU64 (mData + MktOff.totalPosPnl)).toNat)) := by
    rw [u64_add_toNat_noWrap (by rw [hGainNat]; omega), hGainNat]
  have hTotEq :
      ((s.writeU64 (mData + MktOff.totalPosPnl)
        (s.readU64 (mData + MktOff.totalPosPnl) +
          Program.satAddGain rawGain posPnl (s.readU64 (mData + MktOff.totalPosPnl)))).readU64
        (mData + MktOff.totalPosPnl)).toNat =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + min rawGain.toNat
        (min (2 ^ 64 - 1 - posPnl.toNat) (2 ^ 64 - 1 - (s.readU64 (mData + MktOff.totalPosPnl)).toNat)) := by
    rw [SvmState.readU64_writeU64_same, u64_add_toNat_noWrap (by rw [hGainNat]; omega), hGainNat]
  refine ⟨hPosEq, hTotEq, fun hNoSatP hNoSatT => ⟨by omega, by omega⟩, rfl, ?_⟩
  intro x hx; exact mem_writeU64_outside_span s _ x _ hTotNW hx

/-- **Gap 6 (`compiled_settleGain_exact`)**:
    Composed winning settlement path `mulDiv64Sat rawB dK POS_SCALE >>= creditSatGain mData posPnl`:
    when no `u64` saturation occurs, BOTH `posPnl'` AND `totalPosPnl'` advance by EXACT
    `mulDivNat rawB dK POS_SCALE` (not merely `≤`)! -/
theorem compiled_settleGain_exact
    (mData posPnl rawB dK posPnl' : UInt64) (s s' : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hMktAbove : s.stackSp.toNat ≤ mData.toNat)
    (hOk : (do
      let rawGain ← Program.mulDiv64Sat rawB dK POS_SCALE
      Program.creditSatGain mData posPnl rawGain) s = .ok posPnl' s') :
    let curTot := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let rawNat := mulDivNat rawB.toNat dK.toNat POS_SCALE.toNat
    let gain   := min rawNat (min (2 ^ 64 - 1 - posPnl.toNat) (2 ^ 64 - 1 - curTot))
    posPnl'.toNat = posPnl.toNat + gain ∧
    (s'.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + gain ∧
    (posPnl.toNat + rawNat < 2 ^ 64 → curTot + rawNat < 2 ^ 64 →
      posPnl'.toNat = posPnl.toNat + rawNat ∧
      (s'.readU64 (mData + MktOff.totalPosPnl)).toNat = curTot + rawNat) := by
  have hMktSz : MktOff.size.toNat = 400 := rfl
  have hMTot : MktOff.totalPosPnl.toNat = 192 := rfl
  rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨rawGain, s1, hMul, hCred⟩
  have ⟨hRawEq, _, _, hMem1⟩ := compiled_mulDiv64Sat_exact rawB dK POS_SCALE rawGain s s1 hSp (by decide) hMul
  have ⟨hPosEq, hTotEq, _, _, _⟩ := compiled_creditSatGain_exact mData posPnl rawGain posPnl' s1 s' hMktOk hCred
  have hTotRead1 : s1.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) :=
    readU64_above_stack s s1 (mData + MktOff.totalPosPnl)
      (by rw [u64_add_toNat_noWrap (by omega)]; omega)
      (by rw [u64_add_toNat_noWrap (by omega)]; omega) hMem1
  rw [hTotRead1, hRawEq] at hPosEq hTotEq
  have hMinEq :
      min (min (2 ^ 64 - 1) (mulDivNat rawB.toNat dK.toNat POS_SCALE.toNat))
          (min (2 ^ 64 - 1 - posPnl.toNat) (2 ^ 64 - 1 - (s.readU64 (mData + MktOff.totalPosPnl)).toNat)) =
      min (mulDivNat rawB.toNat dK.toNat POS_SCALE.toNat)
          (min (2 ^ 64 - 1 - posPnl.toNat) (2 ^ 64 - 1 - (s.readU64 (mData + MktOff.totalPosPnl)).toNat)) := by
    omega
  rw [hMinEq] at hPosEq hTotEq
  exact ⟨hPosEq, hTotEq, fun h1 h2 => ⟨by omega, by omega⟩⟩

/-- **Gap 7 (`compiled_creditMarketFromLoser_senior_repayment`)**:
    Directly on compiled `Program.creditMarketFromLoser`, every loser payment repays
    `MktOff.insFronted` senior FIRST (`repaid = min amt insFronted`, `poolAdd = amt - repaid`),
    restores `MktOff.insurance` and `DexOff.totalInsurance` by `repaid`, credits only `poolAdd`
    to `MktOff.realizedPool` and `DexOff.totalResidual`, conserves `ins' + insFronted' = ins + insFronted`,
    and guarantees **`poolAdd > 0 → insFronted' = 0`** (not a single atom enters `realizedPool`
    while `insFronted > 0`)! -/
theorem compiled_creditMarketFromLoser_senior_repayment
    (dData mData amt : UInt64) (s s' : SvmState)
    (hDexOk : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hDisj : dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨
             mData.toNat + MktOff.size.toNat ≤ dData.toNat)
    (hOk : Program.creditMarketFromLoser dData mData amt s = .ok () s') :
    let ins        := (s.readU64 (mData + MktOff.insurance)).toNat
    let insFronted := (s.readU64 (mData + MktOff.insFronted)).toNat
    let rPool      := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let totIns     := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let totRes     := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let repaid     := min amt.toNat insFronted
    let poolAdd    := amt.toNat - repaid
    (s'.readU64 (mData + MktOff.insurance)).toNat = ins + repaid ∧
    (s'.readU64 (mData + MktOff.insFronted)).toNat = insFronted - repaid ∧
    (s'.readU64 (mData + MktOff.realizedPool)).toNat = rPool + poolAdd ∧
    (s'.readU64 (dData + DexOff.totalInsurance)).toNat = totIns + repaid ∧
    (s'.readU64 (dData + DexOff.totalResidual)).toNat = totRes + poolAdd ∧
    (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
      ins + insFronted ∧
    (0 < poolAdd → (s'.readU64 (mData + MktOff.insFronted)).toNat = 0) ∧
    s'.stackSp = s.stackSp := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDexSz : DexOff.size.toNat = 128 := rfl; have hMktSz : MktOff.size.toNat = 400 := rfl
  have hDI : DexOff.totalInsurance.toNat = 104 := rfl; have hDR : DexOff.totalResidual.toNat = 112 := rfl
  have hMR : MktOff.realizedPool.toNat = 176 := rfl; have hMI : MktOff.insurance.toNat = 184 := rfl
  have hMF : MktOff.insFronted.toNat = 360 := rfl
  have hDOff : ∀ o : UInt64, o.toNat + 8 ≤ 128 → (dData + o).toNat = dData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hMOff : ∀ o : UInt64, o.toNat + 8 ≤ 400 → (mData + o).toNat = mData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hDDisj : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ 128 → o2.toNat + 8 ≤ 128 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (dData + o1) v).readU64 (dData + o2) = st.readU64 (dData + o2) := fun st o1 o2 v h1 h2 hd =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff o1 h1]; omega) (by rw [hDOff o2 h2]; omega)
      (by unfold spansDisjoint; rw [hDOff o1 h1, hDOff o2 h2, h8]; omega)
  have hMDisj : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ 400 → o2.toNat + 8 ≤ 400 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (mData + o1) v).readU64 (mData + o2) = st.readU64 (mData + o2) := fun st o1 o2 v h1 h2 hd =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff o1 h1]; omega) (by rw [hMOff o2 h2]; omega)
      (by unfold spansDisjoint; rw [hMOff o1 h1, hMOff o2 h2, h8]; omega)
  have hDMDisj : ∀ (st : SvmState) (od om v : UInt64), od.toNat + 8 ≤ 128 → om.toNat + 8 ≤ 400 →
      (st.writeU64 (dData + od) v).readU64 (mData + om) = st.readU64 (mData + om) := fun st od om v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff od h1]; omega) (by rw [hMOff om h2]; omega)
      (by unfold spansDisjoint; rw [hDOff od h1, hMOff om h2, h8]; rcases hDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hMDDisj : ∀ (st : SvmState) (om od v : UInt64), om.toNat + 8 ≤ 400 → od.toNat + 8 ≤ 128 →
      (st.writeU64 (mData + om) v).readU64 (dData + od) = st.readU64 (dData + od) := fun st om od v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff om h1]; omega) (by rw [hDOff od h2]; omega)
      (by unfold spansDisjoint; rw [hMOff om h1, hDOff od h2, h8]; rcases hDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  unfold Program.creditMarketFromLoser at hOk
  rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨fronted, s0, hLdF, hRest⟩
  rcases DoStep.do_readU64_ok hLdF with ⟨rfl, hS0⟩; subst s0
  let repay := if amt < s.readU64 (mData + MktOff.insFronted) then amt else s.readU64 (mData + MktOff.insFronted)
  have hRepayNat : repay.toNat = min amt.toNat (s.readU64 (mData + MktOff.insFronted)).toNat := by
    change (if amt < s.readU64 (mData + MktOff.insFronted) then amt else s.readU64 (mData + MktOff.insFronted)).toNat = _
    split <;> rename_i hCmp
    · have := UInt64.lt_iff_toNat_lt.mp hCmp; omega
    · have : ¬ (amt.toNat < (s.readU64 (mData + MktOff.insFronted)).toNat) := fun h => hCmp (UInt64.lt_iff_toNat_lt.mpr h); omega
  let toR := amt - repay
  have hToRNat : toR.toNat = amt.toNat - repay.toNat := u64_sub_toNat_noWrap (by omega)
  -- Block 1: senior repayment of `insFronted` -> `insurance` / `totalInsurance`
  have ⟨s1, h1I, h1F, h1R, h1DI, h1DR, h1Sp, hBlk2⟩ :
      ∃ s1,
        (s1.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat + repay.toNat ∧
        (s1.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat - repay.toNat ∧
        (s1.readU64 (mData + MktOff.realizedPool)) = s.readU64 (mData + MktOff.realizedPool) ∧
        (s1.readU64 (dData + DexOff.totalInsurance)).toNat = (s.readU64 (dData + DexOff.totalInsurance)).toNat + repay.toNat ∧
        (s1.readU64 (dData + DexOff.totalResidual)) = s.readU64 (dData + DexOff.totalResidual) ∧
        s1.stackSp = s.stackSp ∧
        (if toR > 0 then do
            Program.addU64At mData MktOff.realizedPool toR
            Program.addU64At dData DexOff.totalResidual toR
          else pure ()) s1 = .ok () s' := by
    by_cases hPos : repay > 0
    · simp only [repay, hPos, ↓reduceIte] at hRest
      rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨⟨⟩, sA, hSubF, hRest⟩
      rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨⟨⟩, sB, hAddMI, hRest⟩
      rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨⟨⟩, s1, hAddDI, hCont⟩
      rcases (prog_subU64At_ok_iff ..).mp hSubF with ⟨hLeF, rfl⟩
      rcases (prog_addU64At_ok_iff ..).mp hAddMI with ⟨hNWMI, rfl⟩
      rcases (prog_addU64At_ok_iff ..).mp hAddDI with ⟨hNWDI, hS1Eq⟩
      rw [hMDisj s MktOff.insFronted MktOff.insurance _ (by omega) (by omega) (by omega)] at hNWMI
      rw [hMDDisj _ MktOff.insurance DexOff.totalInsurance _ (by omega) (by omega),
          hMDDisj s MktOff.insFronted DexOff.totalInsurance _ (by omega) (by omega)] at hNWDI
      refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_, hCont⟩
      · rw [hS1Eq, hDMDisj _ DexOff.totalInsurance MktOff.insurance _ (by omega) (by omega),
            SvmState.readU64_writeU64_same,
            hMDisj s MktOff.insFronted MktOff.insurance _ (by omega) (by omega) (by omega),
            u64_add_toNat_noWrap hNWMI]
      · rw [hS1Eq, hDMDisj _ DexOff.totalInsurance MktOff.insFronted _ (by omega) (by omega),
            hMDisj _ MktOff.insurance MktOff.insFronted _ (by omega) (by omega) (by omega),
            SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hLeF]
      · rw [hS1Eq, hDMDisj _ DexOff.totalInsurance MktOff.realizedPool _ (by omega) (by omega),
            hMDisj _ MktOff.insurance MktOff.realizedPool _ (by omega) (by omega) (by omega),
            hMDisj _ MktOff.insFronted MktOff.realizedPool _ (by omega) (by omega) (by omega)]
      · rw [hS1Eq, SvmState.readU64_writeU64_same,
            hMDDisj _ MktOff.insurance DexOff.totalInsurance _ (by omega) (by omega),
            hMDDisj s MktOff.insFronted DexOff.totalInsurance _ (by omega) (by omega),
            u64_add_toNat_noWrap hNWDI]
      · rw [hS1Eq, hDDisj _ DexOff.totalInsurance DexOff.totalResidual _ (by omega) (by omega) (by omega),
            hMDDisj _ MktOff.insurance DexOff.totalResidual _ (by omega) (by omega),
            hMDDisj _ MktOff.insFronted DexOff.totalResidual _ (by omega) (by omega)]
      · rw [hS1Eq]; rfl
    · simp only [repay, hPos, ↓reduceIte] at hRest
      have hZ : repay.toNat = 0 := by have : ¬ (0 < repay.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨s, by omega, by omega, rfl, by omega, rfl, rfl, hRest⟩
  -- Block 2: remainder `toR` -> `realizedPool` / `totalResidual`
  have hS2 :
      s'.readU64 (mData + MktOff.insurance) = s1.readU64 (mData + MktOff.insurance) ∧
      s'.readU64 (mData + MktOff.insFronted) = s1.readU64 (mData + MktOff.insFronted) ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat = (s1.readU64 (mData + MktOff.realizedPool)).toNat + toR.toNat ∧
      s'.readU64 (dData + DexOff.totalInsurance) = s1.readU64 (dData + DexOff.totalInsurance) ∧
      (s'.readU64 (dData + DexOff.totalResidual)).toNat = (s1.readU64 (dData + DexOff.totalResidual)).toNat + toR.toNat ∧
      s'.stackSp = s1.stackSp := by
    by_cases hPos : toR > 0
    · simp only [hPos, ↓reduceIte, DoStep.do_bind_ok_iff] at hBlk2
      rcases hBlk2 with ⟨⟨⟩, sA, hAddMR, hAddDR⟩
      rcases (prog_addU64At_ok_iff ..).mp hAddMR with ⟨hNWMR, rfl⟩
      rcases (prog_addU64At_ok_iff ..).mp hAddDR with ⟨hNWDR, rfl⟩
      rw [hMDDisj s1 MktOff.realizedPool DexOff.totalResidual _ (by omega) (by omega)] at hNWDR ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [hDMDisj _ DexOff.totalResidual MktOff.insurance _ (by omega) (by omega),
            hMDisj _ MktOff.realizedPool MktOff.insurance _ (by omega) (by omega) (by omega)]
      · rw [hDMDisj _ DexOff.totalResidual MktOff.insFronted _ (by omega) (by omega),
            hMDisj _ MktOff.realizedPool MktOff.insFronted _ (by omega) (by omega) (by omega)]
      · rw [hDMDisj _ DexOff.totalResidual MktOff.realizedPool _ (by omega) (by omega),
            SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hNWMR]
      · rw [hDDisj _ DexOff.totalResidual DexOff.totalInsurance _ (by omega) (by omega) (by omega),
            hMDDisj _ MktOff.realizedPool DexOff.totalInsurance _ (by omega) (by omega)]
      · rw [SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hNWDR]
    · simp only [hPos, ↓reduceIte, DoStep.do_pure_ok_iff] at hBlk2
      rcases hBlk2 with ⟨_, rfl⟩
      have hZ : toR.toNat = 0 := by have : ¬ (0 < toR.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨rfl, rfl, by omega, rfl, by omega, rfl⟩
  rcases hS2 with ⟨h2I, h2F, h2R, h2DI, h2DR, h2Sp⟩
  refine ⟨by rw [h2I, h1I, hRepayNat], by rw [h2F, h1F, hRepayNat],
          by rw [h2R, h1R, hToRNat, hRepayNat], by rw [h2DI, h1DI, hRepayNat],
          by rw [h2DR, h1DR, hToRNat, hRepayNat], ?_, ?_, h2Sp.trans h1Sp⟩
  · rw [h2I, h2F, h1I, h1F, hRepayNat]; omega
  · intro hPoolPos; rw [h2F, h1F, hRepayNat]; omega

/-- **Pot Mutex Invariant (`mktPotMutex`)**:
    A market NEVER simultaneously holds a positive `realizedPool` and positive `insFronted`:
    either `realizedPool = 0` or `insFronted = 0`. -/
def mktPotMutex (mData : Ptr) (s : SvmState) : Prop :=
  s.readU64 (mData + MktOff.realizedPool) = 0 ∨
  s.readU64 (mData + MktOff.insFronted) = 0

/-- **Refactor #3 (`compiled_creditMarketFromLoser_preserves_potMutex`)**:
    Directly from `compiled_creditMarketFromLoser_senior_repayment`:
    senior repayment preserves `mktPotMutex` (`0 < poolAdd → insFronted' = 0`, and
    `poolAdd = 0 → realizedPool' = realizedPool ∧ insFronted' ≤ insFronted`). -/
theorem compiled_creditMarketFromLoser_preserves_potMutex
    (dData mData amt : UInt64) (s s' : SvmState)
    (hDexOk : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hDisj : dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨
             mData.toNat + MktOff.size.toNat ≤ dData.toNat)
    (hMutex : mktPotMutex mData s)
    (hOk : Program.creditMarketFromLoser dData mData amt s = .ok () s') :
    mktPotMutex mData s' := by
  have ⟨_, hFr', hPool', _, _, _, hPoolPos, _⟩ :=
    compiled_creditMarketFromLoser_senior_repayment dData mData amt s s' hDexOk hMktOk hDisj hOk
  have h0 : (0 : UInt64).toNat = 0 := rfl
  unfold mktPotMutex at hMutex ⊢
  by_cases hAdd : 0 < amt.toNat - min amt.toNat (s.readU64 (mData + MktOff.insFronted)).toNat
  · exact Or.inr (UInt64.toNat_inj.mp (hPoolPos hAdd))
  · rcases hMutex with hR0 | hF0
    · exact Or.inl (UInt64.toNat_inj.mp (by rw [hPool', hR0, h0]; omega))
    · exact Or.inr (UInt64.toNat_inj.mp (by rw [hFr', hF0, h0]; omega))

/-- Private CPS helper for the 5-line payout block shared by Branches A & B of `Program.realizeWinnerPnl`. -/
private theorem payoutBlock_ok {α : Type} {k : Unit → SolanaM α} {r : α}
    (dData mData fData pay posPnl : UInt64) (s s' : SvmState)
    (hDexOk : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPflOk : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hDM : dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat)
    (hDF : dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat)
    (hMF : mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat)
    (hOk : (do
      if pay > 0 then
        Program.subU64At mData MktOff.realizedPool pay
        Program.subU64At dData DexOff.totalResidual pay
        Program.addU64At fData PflOff.capital pay
        Program.addU64At dData DexOff.totalCapital pay
      let u ← Program.subU64At mData MktOff.totalPosPnl posPnl
      k u) s = .ok r s') :
    ∃ sP,
      (sP.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + pay.toNat ∧
      (sP.readU64 (mData + MktOff.realizedPool)).toNat + pay.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
      (sP.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
      sP.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
      sP.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) ∧
      sP.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
      sP.stackSp = s.stackSp ∧
      k () sP = .ok r s' := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDexSz : DexOff.size.toNat = 128 := rfl
  have hMktSz : MktOff.size.toNat = 400 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hDC : DexOff.totalCapital.toNat = 96 := rfl
  have hDI : DexOff.totalInsurance.toNat = 104 := rfl
  have hDR : DexOff.totalResidual.toNat = 112 := rfl
  have hMR : MktOff.realizedPool.toNat = 176 := rfl
  have hMI : MktOff.insurance.toNat = 184 := rfl
  have hMP : MktOff.totalPosPnl.toNat = 192 := rfl
  have hMFo : MktOff.insFronted.toNat = 360 := rfl
  have hFC : PflOff.capital.toNat = 88 := rfl
  have hDOff : ∀ o : UInt64, o.toNat + 8 ≤ 128 → (dData + o).toNat = dData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hMOff : ∀ o : UInt64, o.toNat + 8 ≤ 400 → (mData + o).toNat = mData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hFOff : ∀ o : UInt64, o.toNat + 8 ≤ 976 → (fData + o).toNat = fData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hDDisj : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ 128 → o2.toNat + 8 ≤ 128 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (dData + o1) v).readU64 (dData + o2) = st.readU64 (dData + o2) := fun st o1 o2 v h1 h2 hd =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff o1 h1]; omega) (by rw [hDOff o2 h2]; omega)
      (by unfold spansDisjoint; rw [hDOff o1 h1, hDOff o2 h2, h8]; omega)
  have hMDisj : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ 400 → o2.toNat + 8 ≤ 400 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (mData + o1) v).readU64 (mData + o2) = st.readU64 (mData + o2) := fun st o1 o2 v h1 h2 hd =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff o1 h1]; omega) (by rw [hMOff o2 h2]; omega)
      (by unfold spansDisjoint; rw [hMOff o1 h1, hMOff o2 h2, h8]; omega)
  have hDMDisj : ∀ (st : SvmState) (od om v : UInt64), od.toNat + 8 ≤ 128 → om.toNat + 8 ≤ 400 →
      (st.writeU64 (dData + od) v).readU64 (mData + om) = st.readU64 (mData + om) := fun st od om v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff od h1]; omega) (by rw [hMOff om h2]; omega)
      (by unfold spansDisjoint; rw [hDOff od h1, hMOff om h2, h8]; rcases hDM with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hMDDisj : ∀ (st : SvmState) (om od v : UInt64), om.toNat + 8 ≤ 400 → od.toNat + 8 ≤ 128 →
      (st.writeU64 (mData + om) v).readU64 (dData + od) = st.readU64 (dData + od) := fun st om od v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff om h1]; omega) (by rw [hDOff od h2]; omega)
      (by unfold spansDisjoint; rw [hMOff om h1, hDOff od h2, h8]; rcases hDM with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  have hDFDisj : ∀ (st : SvmState) (od of_ v : UInt64), od.toNat + 8 ≤ 128 → of_.toNat + 8 ≤ 976 →
      (st.writeU64 (dData + od) v).readU64 (fData + of_) = st.readU64 (fData + of_) := fun st od of_ v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff od h1]; omega) (by rw [hFOff of_ h2]; omega)
      (by unfold spansDisjoint; rw [hDOff od h1, hFOff of_ h2, h8]; rcases hDF with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hFDDisj : ∀ (st : SvmState) (of_ od v : UInt64), of_.toNat + 8 ≤ 976 → od.toNat + 8 ≤ 128 →
      (st.writeU64 (fData + of_) v).readU64 (dData + od) = st.readU64 (dData + od) := fun st of_ od v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hFOff of_ h1]; omega) (by rw [hDOff od h2]; omega)
      (by unfold spansDisjoint; rw [hFOff of_ h1, hDOff od h2, h8]; rcases hDF with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  have hMFDisj : ∀ (st : SvmState) (om of_ v : UInt64), om.toNat + 8 ≤ 400 → of_.toNat + 8 ≤ 976 →
      (st.writeU64 (mData + om) v).readU64 (fData + of_) = st.readU64 (fData + of_) := fun st om of_ v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff om h1]; omega) (by rw [hFOff of_ h2]; omega)
      (by unfold spansDisjoint; rw [hMOff om h1, hFOff of_ h2, h8]; rcases hMF with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hFMDisj : ∀ (st : SvmState) (of_ om v : UInt64), of_.toNat + 8 ≤ 976 → om.toNat + 8 ≤ 400 →
      (st.writeU64 (fData + of_) v).readU64 (mData + om) = st.readU64 (mData + om) := fun st of_ om v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hFOff of_ h1]; omega) (by rw [hMOff om h2]; omega)
      (by unfold spansDisjoint; rw [hFOff of_ h1, hMOff om h2, h8]; rcases hMF with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  have ⟨s1, h1Cap, h1R, h1Pnl, h1I, h1F, h1DI, h1Sp, hAfterPay⟩ :
      ∃ s1,
        (s1.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + pay.toNat ∧
        (s1.readU64 (mData + MktOff.realizedPool)).toNat + pay.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
        s1.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) ∧
        s1.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
        s1.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) ∧
        s1.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
        s1.stackSp = s.stackSp ∧
        (Program.subU64At mData MktOff.totalPosPnl posPnl >>= k) s1 = .ok r s' := by
    by_cases hPos : pay > 0
    · simp only [hPos, ↓reduceIte] at hOk
      rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨⟨⟩, sA, hSubR, hOk⟩
      rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨⟨⟩, sB, hSubDR, hOk⟩
      rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨⟨⟩, sC, hAddFC, hOk⟩
      rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨⟨⟩, s1, hAddDC, hCont⟩
      rcases (prog_subU64At_ok_iff ..).mp hSubR with ⟨hLeR, rfl⟩
      rcases (prog_subU64At_ok_iff ..).mp hSubDR with ⟨_, rfl⟩
      rcases (prog_addU64At_ok_iff ..).mp hAddFC with ⟨hNWFC, rfl⟩
      rcases (prog_addU64At_ok_iff ..).mp hAddDC with ⟨_, hS1Eq⟩
      rw [hDFDisj _ DexOff.totalResidual PflOff.capital _ (by omega) (by omega),
          hMFDisj s MktOff.realizedPool PflOff.capital _ (by omega) (by omega)] at hNWFC
      refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCont⟩
      · rw [hS1Eq, hDFDisj _ DexOff.totalCapital PflOff.capital _ (by omega) (by omega),
            SvmState.readU64_writeU64_same,
            hDFDisj _ DexOff.totalResidual PflOff.capital _ (by omega) (by omega),
            hMFDisj s MktOff.realizedPool PflOff.capital _ (by omega) (by omega),
            u64_add_toNat_noWrap hNWFC]
      · rw [hS1Eq, hDMDisj _ DexOff.totalCapital MktOff.realizedPool _ (by omega) (by omega),
            hFMDisj _ PflOff.capital MktOff.realizedPool _ (by omega) (by omega),
            hDMDisj _ DexOff.totalResidual MktOff.realizedPool _ (by omega) (by omega),
            SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hLeR]; omega
      · rw [hS1Eq, hDMDisj _ DexOff.totalCapital MktOff.totalPosPnl _ (by omega) (by omega),
            hFMDisj _ PflOff.capital MktOff.totalPosPnl _ (by omega) (by omega),
            hDMDisj _ DexOff.totalResidual MktOff.totalPosPnl _ (by omega) (by omega),
            hMDisj _ MktOff.realizedPool MktOff.totalPosPnl _ (by omega) (by omega) (by omega)]
      · rw [hS1Eq, hDMDisj _ DexOff.totalCapital MktOff.insurance _ (by omega) (by omega),
            hFMDisj _ PflOff.capital MktOff.insurance _ (by omega) (by omega),
            hDMDisj _ DexOff.totalResidual MktOff.insurance _ (by omega) (by omega),
            hMDisj _ MktOff.realizedPool MktOff.insurance _ (by omega) (by omega) (by omega)]
      · rw [hS1Eq, hDMDisj _ DexOff.totalCapital MktOff.insFronted _ (by omega) (by omega),
            hFMDisj _ PflOff.capital MktOff.insFronted _ (by omega) (by omega),
            hDMDisj _ DexOff.totalResidual MktOff.insFronted _ (by omega) (by omega),
            hMDisj _ MktOff.realizedPool MktOff.insFronted _ (by omega) (by omega) (by omega)]
      · rw [hS1Eq, hDDisj _ DexOff.totalCapital DexOff.totalInsurance _ (by omega) (by omega) (by omega),
            hFDDisj _ PflOff.capital DexOff.totalInsurance _ (by omega) (by omega),
            hDDisj _ DexOff.totalResidual DexOff.totalInsurance _ (by omega) (by omega) (by omega),
            hMDDisj _ MktOff.realizedPool DexOff.totalInsurance _ (by omega) (by omega)]
      · rw [hS1Eq]; rfl
    · simp only [hPos, ↓reduceIte] at hOk
      have hZ : pay.toNat = 0 := by have : ¬ (0 < pay.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨s, by omega, by omega, rfl, rfl, rfl, rfl, rfl, hOk⟩
  rcases (DoStep.do_bind_ok_iff ..).mp hAfterPay with ⟨⟨⟩, sP, hSubPnl, hK⟩
  rcases (prog_subU64At_ok_iff ..).mp hSubPnl with ⟨hLePnl, rfl⟩
  refine ⟨s1.writeU64 (mData + MktOff.totalPosPnl) (s1.readU64 (mData + MktOff.totalPosPnl) - posPnl),
          ?_, ?_, ?_, ?_, ?_, ?_, h1Sp, hK⟩
  · rw [hMFDisj s1 MktOff.totalPosPnl PflOff.capital _ (by omega) (by omega), h1Cap]
  · rw [hMDisj s1 MktOff.totalPosPnl MktOff.realizedPool _ (by omega) (by omega) (by omega), h1R]
  · rw [SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hLePnl, h1Pnl]; rw [h1Pnl] at hLePnl; omega
  · rw [hMDisj s1 MktOff.totalPosPnl MktOff.insurance _ (by omega) (by omega) (by omega), h1I]
  · rw [hMDisj s1 MktOff.totalPosPnl MktOff.insFronted _ (by omega) (by omega) (by omega), h1F]
  · rw [hMDDisj s1 MktOff.totalPosPnl DexOff.totalInsurance _ (by omega) (by omega), h1DI]

private theorem compiled_realizeFrontedPnl_core
    (dData mData fData posPnl rPool totPnl availIns remPnl : UInt64) (s s' : SvmState)
    (hDexOk : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPflOk : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hDM : dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat)
    (hDF : dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat)
    (hMF : mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat)
    (hOk : Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns s = .ok remPnl s') :
    let fromR   := min posPnl.toNat rPool.toNat
    let fromIns := posPnl.toNat - fromR
    (rPool.toNat + availIns.toNat ≥ totPnl.toNat ∧ posPnl.toNat ≤ totPnl.toNat ∧
      remPnl = 0 ∧ fromIns ≤ availIns.toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + posPnl.toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat + fromIns = (s.readU64 (mData + MktOff.insurance)).toNat ∧
      (s'.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat + fromIns ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
      (s'.readU64 (dData + DexOff.totalInsurance)).toNat + fromIns =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat + fromR =
        (s.readU64 (mData + MktOff.realizedPool)).toNat) ∨
    (remPnl = posPnl ∧ s' = s) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDexSz : DexOff.size.toNat = 128 := rfl
  have hMktSz : MktOff.size.toNat = 400 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hDC : DexOff.totalCapital.toNat = 96 := rfl
  have hDI : DexOff.totalInsurance.toNat = 104 := rfl
  have hDR : DexOff.totalResidual.toNat = 112 := rfl
  have hMR : MktOff.realizedPool.toNat = 176 := rfl
  have hMI : MktOff.insurance.toNat = 184 := rfl
  have hMP : MktOff.totalPosPnl.toNat = 192 := rfl
  have hMFo : MktOff.insFronted.toNat = 360 := rfl
  have hFC : PflOff.capital.toNat = 88 := rfl
  have hDOff : ∀ o : UInt64, o.toNat + 8 ≤ 128 → (dData + o).toNat = dData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hMOff : ∀ o : UInt64, o.toNat + 8 ≤ 400 → (mData + o).toNat = mData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hFOff : ∀ o : UInt64, o.toNat + 8 ≤ 976 → (fData + o).toNat = fData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hDDisj : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ 128 → o2.toNat + 8 ≤ 128 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (dData + o1) v).readU64 (dData + o2) = st.readU64 (dData + o2) := fun st o1 o2 v h1 h2 hd =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff o1 h1]; omega) (by rw [hDOff o2 h2]; omega)
      (by unfold spansDisjoint; rw [hDOff o1 h1, hDOff o2 h2, h8]; omega)
  have hMDisj : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ 400 → o2.toNat + 8 ≤ 400 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (mData + o1) v).readU64 (mData + o2) = st.readU64 (mData + o2) := fun st o1 o2 v h1 h2 hd =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff o1 h1]; omega) (by rw [hMOff o2 h2]; omega)
      (by unfold spansDisjoint; rw [hMOff o1 h1, hMOff o2 h2, h8]; omega)
  have hDMDisj : ∀ (st : SvmState) (od om v : UInt64), od.toNat + 8 ≤ 128 → om.toNat + 8 ≤ 400 →
      (st.writeU64 (dData + od) v).readU64 (mData + om) = st.readU64 (mData + om) := fun st od om v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff od h1]; omega) (by rw [hMOff om h2]; omega)
      (by unfold spansDisjoint; rw [hDOff od h1, hMOff om h2, h8]; rcases hDM with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hMDDisj : ∀ (st : SvmState) (om od v : UInt64), om.toNat + 8 ≤ 400 → od.toNat + 8 ≤ 128 →
      (st.writeU64 (mData + om) v).readU64 (dData + od) = st.readU64 (dData + od) := fun st om od v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff om h1]; omega) (by rw [hDOff od h2]; omega)
      (by unfold spansDisjoint; rw [hMOff om h1, hDOff od h2, h8]; rcases hDM with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  have hDFDisj : ∀ (st : SvmState) (od of_ v : UInt64), od.toNat + 8 ≤ 128 → of_.toNat + 8 ≤ 976 →
      (st.writeU64 (dData + od) v).readU64 (fData + of_) = st.readU64 (fData + of_) := fun st od of_ v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff od h1]; omega) (by rw [hFOff of_ h2]; omega)
      (by unfold spansDisjoint; rw [hDOff od h1, hFOff of_ h2, h8]; rcases hDF with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hFDDisj : ∀ (st : SvmState) (of_ od v : UInt64), of_.toNat + 8 ≤ 976 → od.toNat + 8 ≤ 128 →
      (st.writeU64 (fData + of_) v).readU64 (dData + od) = st.readU64 (dData + od) := fun st of_ od v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hFOff of_ h1]; omega) (by rw [hDOff od h2]; omega)
      (by unfold spansDisjoint; rw [hFOff of_ h1, hDOff od h2, h8]; rcases hDF with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  have hMFDisj : ∀ (st : SvmState) (om of_ v : UInt64), om.toNat + 8 ≤ 400 → of_.toNat + 8 ≤ 976 →
      (st.writeU64 (mData + om) v).readU64 (fData + of_) = st.readU64 (fData + of_) := fun st om of_ v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff om h1]; omega) (by rw [hFOff of_ h2]; omega)
      (by unfold spansDisjoint; rw [hMOff om h1, hFOff of_ h2, h8]; rcases hMF with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hFMDisj : ∀ (st : SvmState) (of_ om v : UInt64), of_.toNat + 8 ≤ 976 → om.toNat + 8 ≤ 400 →
      (st.writeU64 (fData + of_) v).readU64 (mData + om) = st.readU64 (mData + om) := fun st of_ om v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hFOff of_ h1]; omega) (by rw [hMOff om h2]; omega)
      (by unfold spansDisjoint; rw [hFOff of_ h1, hMOff om h2, h8]; rcases hMF with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
  unfold Program.realizeFrontedPnl at hOk
  rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨totAvail, s0, hAdd, hRest⟩
  rcases (checkedAdd64_ok_iff ..).mp hAdd with ⟨hNoOv, rfl, hTotAvNat, hS0⟩; subst s0
  by_cases hCov : (rPool + availIns ≥ totPnl && posPnl ≤ totPnl) = true
  · simp only [hCov, ↓reduceIte] at hRest
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCov
    have hCovGe : totPnl.toNat ≤ rPool.toNat + availIns.toNat := by
      rw [← hTotAvNat]; exact UInt64.le_iff_toNat_le.mp hCov.1
    have hPosLe : posPnl.toNat ≤ totPnl.toNat := UInt64.le_iff_toNat_le.mp hCov.2
    let fromR := if posPnl < rPool then posPnl else rPool
    let fromIns := posPnl - fromR
    have hFromRNat : fromR.toNat = min posPnl.toNat rPool.toNat := by
      change (if posPnl < rPool then posPnl else rPool).toNat = _
      split <;> rename_i hCmp
      · have := UInt64.lt_iff_toNat_lt.mp hCmp; omega
      · have : ¬ (posPnl.toNat < rPool.toNat) := fun h => hCmp (UInt64.lt_iff_toNat_lt.mpr h); omega
    have hFromInsNat : fromIns.toNat = posPnl.toNat - min posPnl.toNat rPool.toNat := by
      rw [u64_sub_toNat_noWrap (by omega), hFromRNat]
    -- Block R: untouched `capital`, `insurance`, `insFronted`, `totalInsurance`, `realizedPool` debited by `fromR`
    have ⟨s1, h1C, h1I, h1F, h1DI, h1R, hRest1⟩ :
        ∃ s1,
          s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧
          s1.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
          s1.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) ∧
          s1.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
          (s1.readU64 (mData + MktOff.realizedPool)).toNat + fromR.toNat =
            (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
          (do
            if fromIns > 0 then
              Program.subU64At mData MktOff.insurance fromIns
              Program.subU64At dData DexOff.totalInsurance fromIns
              Program.addU64At mData MktOff.insFronted fromIns
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            return (0 : UInt64)) s1 = .ok remPnl s' := by
      by_cases hPos : fromR > 0
      · simp only [fromR, hPos, ↓reduceIte] at hRest
        rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨⟨⟩, sA, hSubR, hRest⟩
        rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨⟨⟩, s1, hSubDR, hCont⟩
        rcases (prog_subU64At_ok_iff ..).mp hSubR with ⟨hLeR, rfl⟩
        rcases (prog_subU64At_ok_iff ..).mp hSubDR with ⟨_, hS1Eq⟩
        exact ⟨s1,
               by rw [hS1Eq, hDFDisj _ DexOff.totalResidual PflOff.capital _ (by omega) (by omega),
                      hMFDisj _ MktOff.realizedPool PflOff.capital _ (by omega) (by omega)],
               by rw [hS1Eq, hDMDisj _ DexOff.totalResidual MktOff.insurance _ (by omega) (by omega),
                      hMDisj _ MktOff.realizedPool MktOff.insurance _ (by omega) (by omega) (by omega)],
               by rw [hS1Eq, hDMDisj _ DexOff.totalResidual MktOff.insFronted _ (by omega) (by omega),
                      hMDisj _ MktOff.realizedPool MktOff.insFronted _ (by omega) (by omega) (by omega)],
               by rw [hS1Eq, hDDisj _ DexOff.totalResidual DexOff.totalInsurance _ (by omega) (by omega) (by omega),
                      hMDDisj _ MktOff.realizedPool DexOff.totalInsurance _ (by omega) (by omega)],
               by rw [hS1Eq, hDMDisj _ DexOff.totalResidual MktOff.realizedPool _ (by omega) (by omega),
                      SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hLeR]
                  dsimp only [fromR]; omega,
               hCont⟩
      · simp only [fromR, hPos, ↓reduceIte] at hRest
        have hZR : fromR.toNat = 0 := by
          have : ¬ (0 < fromR.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
        exact ⟨s, rfl, rfl, rfl, rfl, by omega, hRest⟩
    -- Block I: `insurance`, `totalInsurance`, `insFronted` shifted by `fromIns`; `realizedPool` untouched
    have ⟨s2, h2C, h2I, h2F, h2DI, h2R, hRest2⟩ :
        ∃ s2,
          s2.readU64 (fData + PflOff.capital) = s1.readU64 (fData + PflOff.capital) ∧
          (s2.readU64 (mData + MktOff.insurance)).toNat + fromIns.toNat = (s1.readU64 (mData + MktOff.insurance)).toNat ∧
          (s2.readU64 (mData + MktOff.insFronted)).toNat = (s1.readU64 (mData + MktOff.insFronted)).toNat + fromIns.toNat ∧
          (s2.readU64 (dData + DexOff.totalInsurance)).toNat + fromIns.toNat = (s1.readU64 (dData + DexOff.totalInsurance)).toNat ∧
          s2.readU64 (mData + MktOff.realizedPool) = s1.readU64 (mData + MktOff.realizedPool) ∧
          (do
            Program.addU64At fData PflOff.capital posPnl
            Program.addU64At dData DexOff.totalCapital posPnl
            Program.subU64At mData MktOff.totalPosPnl posPnl
            return (0 : UInt64)) s2 = .ok remPnl s' := by
      by_cases hPos : fromIns > 0
      · simp only [hPos, ↓reduceIte] at hRest1
        rcases (DoStep.do_bind_ok_iff ..).mp hRest1 with ⟨⟨⟩, sA, hSubI, hRest1⟩
        rcases (DoStep.do_bind_ok_iff ..).mp hRest1 with ⟨⟨⟩, sB, hSubDI, hRest1⟩
        rcases (DoStep.do_bind_ok_iff ..).mp hRest1 with ⟨⟨⟩, s2, hAddF, hCont⟩
        rcases (prog_subU64At_ok_iff ..).mp hSubI with ⟨hLeI, rfl⟩
        rcases (prog_subU64At_ok_iff ..).mp hSubDI with ⟨hLeDI, rfl⟩
        rcases (prog_addU64At_ok_iff ..).mp hAddF with ⟨hNWF, hS2Eq⟩
        rw [hMDDisj s1 MktOff.insurance DexOff.totalInsurance _ (by omega) (by omega)] at hLeDI
        rw [hDMDisj _ DexOff.totalInsurance MktOff.insFronted _ (by omega) (by omega),
            hMDisj s1 MktOff.insurance MktOff.insFronted _ (by omega) (by omega) (by omega)] at hNWF
        refine ⟨s2, ?_, ?_, ?_, ?_, ?_, hCont⟩
        · rw [hS2Eq, hMFDisj _ MktOff.insFronted PflOff.capital _ (by omega) (by omega),
              hDFDisj _ DexOff.totalInsurance PflOff.capital _ (by omega) (by omega),
              hMFDisj _ MktOff.insurance PflOff.capital _ (by omega) (by omega)]
        · rw [hS2Eq, hMDisj _ MktOff.insFronted MktOff.insurance _ (by omega) (by omega) (by omega),
              hDMDisj _ DexOff.totalInsurance MktOff.insurance _ (by omega) (by omega),
              SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hLeI]; omega
        · rw [hS2Eq, SvmState.readU64_writeU64_same,
              hDMDisj _ DexOff.totalInsurance MktOff.insFronted _ (by omega) (by omega),
              hMDisj s1 MktOff.insurance MktOff.insFronted _ (by omega) (by omega) (by omega),
              u64_add_toNat_noWrap hNWF]
        · rw [hS2Eq, hMDDisj _ MktOff.insFronted DexOff.totalInsurance _ (by omega) (by omega),
              SvmState.readU64_writeU64_same,
              hMDDisj s1 MktOff.insurance DexOff.totalInsurance _ (by omega) (by omega),
              u64_sub_toNat_noWrap hLeDI]; omega
        · rw [hS2Eq, hMDisj _ MktOff.insFronted MktOff.realizedPool _ (by omega) (by omega) (by omega),
              hDMDisj _ DexOff.totalInsurance MktOff.realizedPool _ (by omega) (by omega),
              hMDisj _ MktOff.insurance MktOff.realizedPool _ (by omega) (by omega) (by omega)]
      · simp only [hPos, ↓reduceIte] at hRest1
        have hZ : fromIns.toNat = 0 := by have : ¬ (0 < fromIns.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
        exact ⟨s1, rfl, by omega, by omega, by omega, rfl, hRest1⟩
    -- Tail: `addU64At fData capital`, `addU64At dData totalCapital`, `subU64At mData totalPosPnl`, `return 0`
    rcases (DoStep.do_bind_ok_iff ..).mp hRest2 with ⟨⟨⟩, s3, hAddFC, hRest2⟩
    rcases (DoStep.do_bind_ok_iff ..).mp hRest2 with ⟨⟨⟩, s4, hAddDC, hRest2⟩
    rcases (DoStep.do_bind_ok_iff ..).mp hRest2 with ⟨⟨⟩, s5, hSubTP, hRet⟩
    rcases (DoStep.do_pure_ok_iff ..).mp hRet with ⟨rfl, hS5⟩; subst s'
    rcases (prog_addU64At_ok_iff ..).mp hAddFC with ⟨hNWFC, rfl⟩
    rcases (prog_addU64At_ok_iff ..).mp hAddDC with ⟨_, rfl⟩
    rcases (prog_subU64At_ok_iff ..).mp hSubTP with ⟨_, hS5Eq⟩
    have hCap' : (s5.readU64 (fData + PflOff.capital)).toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + posPnl.toNat := by
      rw [hS5Eq, hMFDisj _ MktOff.totalPosPnl PflOff.capital _ (by omega) (by omega),
          hDFDisj _ DexOff.totalCapital PflOff.capital _ (by omega) (by omega),
          SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hNWFC, h2C, h1C]
    have hIns' : (s5.readU64 (mData + MktOff.insurance)).toNat + fromIns.toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat := by
      rw [hS5Eq, hMDisj _ MktOff.totalPosPnl MktOff.insurance _ (by omega) (by omega) (by omega),
          hDMDisj _ DexOff.totalCapital MktOff.insurance _ (by omega) (by omega),
          hFMDisj _ PflOff.capital MktOff.insurance _ (by omega) (by omega), h2I, h1I]
    have hFr' : (s5.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insFronted)).toNat + fromIns.toNat := by
      rw [hS5Eq, hMDisj _ MktOff.totalPosPnl MktOff.insFronted _ (by omega) (by omega) (by omega),
          hDMDisj _ DexOff.totalCapital MktOff.insFronted _ (by omega) (by omega),
          hFMDisj _ PflOff.capital MktOff.insFronted _ (by omega) (by omega), h2F, h1F]
    have hDI' : (s5.readU64 (dData + DexOff.totalInsurance)).toNat + fromIns.toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat := by
      rw [hS5Eq, hMDDisj _ MktOff.totalPosPnl DexOff.totalInsurance _ (by omega) (by omega),
          hDDisj _ DexOff.totalCapital DexOff.totalInsurance _ (by omega) (by omega) (by omega),
          hFDDisj _ PflOff.capital DexOff.totalInsurance _ (by omega) (by omega), h2DI, h1DI]
    have hR' : (s5.readU64 (mData + MktOff.realizedPool)).toNat + fromR.toNat =
        (s.readU64 (mData + MktOff.realizedPool)).toNat := by
      rw [hS5Eq, hMDisj _ MktOff.totalPosPnl MktOff.realizedPool _ (by omega) (by omega) (by omega),
          hDMDisj _ DexOff.totalCapital MktOff.realizedPool _ (by omega) (by omega),
          hFMDisj _ PflOff.capital MktOff.realizedPool _ (by omega) (by omega), h2R, h1R]
    refine Or.inl ⟨hCovGe, hPosLe, rfl, by omega, hCap', ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hFromInsNat]; exact hIns'
    · rw [← hFromInsNat]; exact hFr'
    · omega
    · rw [← hFromInsNat]; exact hDI'
    · rw [← hFromRNat]; exact hR'
  · have hCovF : (rPool + availIns ≥ totPnl && posPnl ≤ totPnl) = false := Bool.eq_false_iff.mpr hCov
    simp only [hCovF, Bool.false_eq_true, ↓reduceIte, DoStep.do_pure_ok_iff] at hRest
    rcases hRest with ⟨rfl, rfl⟩
    exact Or.inr ⟨rfl, rfl⟩

/-- **Gaps 6 & 10 (`compiled_realizeFrontedPnl_spec`)**:
    Exact compiled `SolanaM` specification of `Program.realizeFrontedPnl`:
    - Either `rPool + availIns ≥ totPnl ∧ posPnl ≤ totPnl`, in which case `remPnl = 0`,
      winner receives full `capital' = capital + posPnl`, `fromIns = posPnl - min posPnl rPool ≤ availIns`,
      `ins' + fromIns = ins`, `insFronted' = insFronted + fromIns`, and `ins' + insFronted' = ins + insFronted`;
    - Or it is a complete no-op (`remPnl = posPnl`, `s' = s`). -/
theorem compiled_realizeFrontedPnl_spec
    (dData mData fData posPnl rPool totPnl availIns remPnl : UInt64) (s s' : SvmState)
    (hDexOk : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPflOk : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hDM : dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat)
    (hDF : dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat)
    (hMF : mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat)
    (hOk : Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns s = .ok remPnl s') :
    let fromR   := min posPnl.toNat rPool.toNat
    let fromIns := posPnl.toNat - fromR
    (rPool.toNat + availIns.toNat ≥ totPnl.toNat ∧ posPnl.toNat ≤ totPnl.toNat ∧
      remPnl = 0 ∧ fromIns ≤ availIns.toNat ∧
      (s'.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + posPnl.toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat + fromIns = (s.readU64 (mData + MktOff.insurance)).toNat ∧
      (s'.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat + fromIns ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
      (s'.readU64 (dData + DexOff.totalInsurance)).toNat + fromIns =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat) ∨
    (remPnl = posPnl ∧ s' = s) := by
  rcases compiled_realizeFrontedPnl_core dData mData fData posPnl rPool totPnl availIns remPnl s s'
    hDexOk hMktOk hPflOk hDM hDF hMF hOk with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ | hNoop
  · exact Or.inl ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact Or.inr hNoop

/-- **Refactor #3 (`compiled_realizeFrontedPnl_preserves_potMutex`)**:
    `Program.realizeFrontedPnl` preserves `mktPotMutex` whenever `rPool = s.readU64 (mData + MktOff.realizedPool)`:
    whenever `fromIns > 0`, `fromR = rPool` so `realizedPool' = 0`;
    whenever `fromIns = 0`, `insFronted' = insFronted` and `realizedPool' ≤ realizedPool`. -/
theorem compiled_realizeFrontedPnl_preserves_potMutex
    (dData mData fData posPnl rPool totPnl availIns remPnl : UInt64) (s s' : SvmState)
    (hDexOk : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPflOk : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hDM : dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat)
    (hDF : dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat)
    (hMF : mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat)
    (hRPool : rPool = s.readU64 (mData + MktOff.realizedPool))
    (hMutex : mktPotMutex mData s)
    (hOk : Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns s = .ok remPnl s') :
    mktPotMutex mData s' := by
  rcases compiled_realizeFrontedPnl_core dData mData fData posPnl rPool totPnl availIns remPnl s s'
    hDexOk hMktOk hPflOk hDM hDF hMF hOk with ⟨_, _, _, _, _, _, hFr', _, _, hR'⟩ | ⟨_, rfl⟩
  · have h0 : (0 : UInt64).toNat = 0 := rfl
    unfold mktPotMutex at hMutex ⊢
    by_cases hIns : 0 < posPnl.toNat - min posPnl.toNat rPool.toNat
    · exact Or.inl (UInt64.toNat_inj.mp (by rw [h0]; rw [hRPool] at hR' hIns; omega))
    · rcases hMutex with hR0 | hF0
      · exact Or.inl (UInt64.toNat_inj.mp (by rw [h0]; rw [hR0, h0] at hR'; omega))
      · exact Or.inr (UInt64.toNat_inj.mp (by rw [h0]; rw [hF0, h0] at hFr'; omega))
  · exact hMutex

private theorem compiled_realizeWinnerPnl_core
    (dData mData fData posPnl curSlot remPnl : UInt64) (forceHaircut : Bool) (s s' : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat)
    (hDexAbove : s.stackSp.toNat ≤ dData.toNat)
    (hMktAbove : s.stackSp.toNat ≤ mData.toNat)
    (hPflAbove : s.stackSp.toNat ≤ fData.toNat)
    (hDexOk : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPflOk : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hDM : dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat)
    (hDF : dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat)
    (hMF : mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat)
    (hOk : Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut s = .ok remPnl s') :
    let status      := s.readU8 (mData + MktOff.status)
    let defMode     := s.readU8 (mData + MktOff.deficitMode)
    let maxFrontBps := (s.readU16 (mData + MktOff.maxFrontBps)).toNat
    let rampSlot    := (s.readU64 (mData + MktOff.lastRampSlot)).toNat
    let rPool       := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let totPnl      := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let rawL        := (s.readU64 (mData + MktOff.rawBasisLong)).toNat
    let rawS        := (s.readU64 (mData + MktOff.rawBasisShort)).toNat
    let adlL        := s.readU64 (mData + MktOff.adlLong)
    let adlS        := s.readU64 (mData + MktOff.adlShort)
    let ins         := (s.readU64 (mData + MktOff.insurance)).toNat
    let insFronted  := (s.readU64 (mData + MktOff.insFronted)).toNat
    let totIns      := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let cap         := (s.readU64 (fData + PflOff.capital)).toNat
    let ins'        := (s'.readU64 (mData + MktOff.insurance)).toNat
    let insFronted' := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let totIns'     := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let cap'        := (s'.readU64 (fData + PflOff.capital)).toNat
    let capIns      := floorMulDiv (ins + insFronted) maxFrontBps BPS_DEN.toNat
    let availIns    := min (capIns - insFronted) ins
    -- Branch A: Healthy fully funded -> ZERO haircut, exact 100% winner payout, insurance untouched
    ((defMode = 0 ∧ rPool ≥ totPnl ∧ 0 < totPnl ∧ 0 < posPnl.toNat) →
      remPnl = 0 ∧ cap' = cap + posPnl.toNat ∧
      ins' = ins ∧ insFronted' = insFronted ∧ totIns' = totIns) ∧
    -- Branch B: Deficit mode / forced haircut, flat market -> EXACT pro-rata floor payout, insurance untouched
    (((defMode ≠ 0 ∨ (forceHaircut = true ∧ rPool < totPnl)) ∧ rawL = 0 ∧ rawS = 0) →
      remPnl = 0 ∧ cap' = cap + mulDivNat posPnl.toNat (min rPool totPnl) totPnl ∧
      ins' = ins ∧ insFronted' = insFronted ∧ totIns' = totIns) ∧
    -- Branch C: Deficit mode / forced haircut, open raw > 0 -> pending untouched, insurance untouched
    (((defMode ≠ 0 ∨ (forceHaircut = true ∧ rPool < totPnl)) ∧ (0 < rawL ∨ 0 < rawS)) →
      remPnl = posPnl ∧ cap' = cap ∧
      ins' = ins ∧ insFronted' = insFronted ∧ totIns' = totIns) ∧
    -- Branch D: Insurance fronting -> ALL 6 timing-bridge guards + full payout + insurance conservation
    ((ins' < ins ∨ insFronted < insFronted') →
      status = STATUS_ACTIVE ∧
      defMode = 0 ∧
      adlL = ADL_ONE ∧ adlS = ADL_ONE ∧
      (rampSlot = 0 ∨ curSlot.toNat < rampSlot ∨ RAMP_FRONT_COOLDOWN.toNat < curSlot.toNat - rampSlot) ∧
      0 < maxFrontBps ∧
      rPool + availIns ≥ totPnl ∧
      insFronted' * BPS_DEN.toNat ≤ (ins + insFronted) * maxFrontBps ∧
      remPnl = 0 ∧
      cap' = cap + posPnl.toNat ∧
      ins' + insFronted' = ins + insFronted) ∧
    -- Pot mutex preservation across all branches
    (mktPotMutex mData s → mktPotMutex mData s') := by
  have hDexSz : DexOff.size.toNat = 128 := rfl
  have hMktSz : MktOff.size.toNat = 400 := rfl
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hMDef : MktOff.deficitMode.toNat = 5 := rfl
  have hMR : MktOff.realizedPool.toNat = 176 := rfl
  have hMI : MktOff.insurance.toNat = 184 := rfl
  have hMP : MktOff.totalPosPnl.toNat = 192 := rfl
  have hMFo : MktOff.insFronted.toNat = 360 := rfl
  have hDI : DexOff.totalInsurance.toNat = 104 := rfl
  have hFC : PflOff.capital.toNat = 88 := rfl
  have hDOff : ∀ o : UInt64, o.toNat + 8 ≤ 128 → (dData + o).toNat = dData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hMOff : ∀ o : UInt64, o.toNat + 8 ≤ 400 → (mData + o).toNat = mData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hFOff : ∀ o : UInt64, o.toNat + 8 ≤ 976 → (fData + o).toNat = fData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hHaircutPres : ∀ (p rP tP pay : UInt64) (sA sB : SvmState),
      8 ≤ sA.stackSp.toNat →
      sA.stackSp.toNat ≤ dData.toNat → sA.stackSp.toNat ≤ mData.toNat → sA.stackSp.toNat ≤ fData.toNat →
      Program.haircutPayoutU64 p rP tP sA = .ok pay sB →
      (∀ o : UInt64, o.toNat + 8 ≤ 128 → sB.readU64 (dData + o) = sA.readU64 (dData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 400 → sB.readU64 (mData + o) = sA.readU64 (mData + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ 976 → sB.readU64 (fData + o) = sA.readU64 (fData + o)) := by
    intro p rP tP pay sA sB hSpA hDA hMA hFA hH
    unfold Program.haircutPayoutU64 at hH
    by_cases hC : (tP == 0 || p == 0 || rP == 0) = true
    · simp only [hC, ↓reduceIte, DoStep.do_pure_ok_iff] at hH
      rcases hH with ⟨_, rfl⟩; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · have hCF : (tP == 0 || p == 0 || rP == 0) = false := Bool.eq_false_iff.mpr hC
      simp only [hCF, Bool.false_eq_true, ↓reduceIte] at hH
      have ⟨_, _, _, hMem⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hSpA hH
      exact ⟨fun o ho => readU64_above_stack sA sB _ (by rw [hDOff o ho]; omega) (by rw [hDOff o ho]; omega) hMem,
             fun o ho => readU64_above_stack sA sB _ (by rw [hMOff o ho]; omega) (by rw [hMOff o ho]; omega) hMem,
             fun o ho => readU64_above_stack sA sB _ (by rw [hFOff o ho]; omega) (by rw [hFOff o ho]; omega) hMem⟩
  unfold Program.realizeWinnerPnl at hOk
  by_cases hPos0 : posPnl = 0
  · subst hPos0; simp only [beq_self_eq_true, ↓reduceIte, DoStep.do_pure_ok_iff] at hOk
    rcases hOk with ⟨rfl, rfl⟩
    have h0 : (0 : UInt64).toNat = 0 := rfl
    refine ⟨fun h => by omega, fun _ => ⟨rfl, by simp [mulDivNat], rfl, rfl, rfl⟩,
            fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => by omega, fun hM => hM⟩
  · simp only [beq_false_of_ne hPos0, Bool.false_eq_true, ↓reduceIte] at hOk
    rcases (DoStep.do_bind_ok_iff ..).mp hOk with ⟨rPoolU, s1, hLdR, hRest⟩
    rcases DoStep.do_readU64_ok hLdR with ⟨rfl, hS1⟩; subst s1
    rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨totPnlU, s2, hLdT, hRest⟩
    rcases DoStep.do_readU64_ok hLdT with ⟨rfl, hS2⟩; subst s2
    rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨defModeU, s3, hLdD, hRest⟩
    rcases DoStep.do_readU8_ok hLdD with ⟨rfl, hS3⟩; subst s3
    -- Case split on the first `if`: deficitMode != 0 || (forceHaircut && rPool < totPnl)
    by_cases hDefBranch :
        (s.readU8 (mData + MktOff.deficitMode) != 0 ||
          (forceHaircut && decide (s.readU64 (mData + MktOff.realizedPool) < s.readU64 (mData + MktOff.totalPosPnl)))) = true
    · simp only [hDefBranch, ↓reduceIte] at hRest
      have hNotA : ¬ (s.readU8 (mData + MktOff.deficitMode) = 0 ∧
          (s.readU64 (mData + MktOff.realizedPool)).toNat ≥ (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
          0 < (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧ 0 < posPnl.toNat) := by
        intro ⟨hD0, hRGe, _, _⟩
        simp only [hD0, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hDefBranch
        have := UInt64.lt_iff_toNat_lt.mp hDefBranch.2; omega
      rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨rawLU, s4, hLdRL, hRest⟩
      rcases DoStep.do_readU64_ok hLdRL with ⟨rfl, hS4⟩; subst s4
      rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨rawSU, s5, hLdRS, hRest⟩
      rcases DoStep.do_readU64_ok hLdRS with ⟨rfl, hS5⟩; subst s5
      by_cases hOpenRaw :
          (decide (s.readU64 (mData + MktOff.rawBasisLong) > 0) ||
            decide (s.readU64 (mData + MktOff.rawBasisShort) > 0)) = true
      · -- Open raw > 0: returns `posPnl` with `s' = s`
        simp only [hOpenRaw, ↓reduceIte, DoStep.do_pure_ok_iff] at hRest
        rcases hRest with ⟨rfl, hS'⟩; subst s'
        have hNotFlat : ¬ ((s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 ∧
            (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0) := by
          intro ⟨hL0, hS0⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hOpenRaw
          rcases hOpenRaw with hL | hS
          · have := UInt64.lt_iff_toNat_lt.mp hL; omega
          · have := UInt64.lt_iff_toNat_lt.mp hS; omega
        exact ⟨fun hA => absurd hA hNotA,
               fun ⟨_, hL0, hS0⟩ => absurd ⟨hL0, hS0⟩ hNotFlat,
               fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
               fun hF => by omega,
               fun hM => hM⟩
      · -- Flat market (`rawL = 0 ∧ rawS = 0`)
        have hOpenRawF : (decide (s.readU64 (mData + MktOff.rawBasisLong) > 0) ||
            decide (s.readU64 (mData + MktOff.rawBasisShort) > 0)) = false := Bool.eq_false_iff.mpr hOpenRaw
        simp only [hOpenRawF, Bool.false_eq_true, ↓reduceIte] at hRest
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hOpenRawF
        have hL0 : (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 := by
          have : ¬ (0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat) :=
            fun h => hOpenRawF.1 (UInt64.lt_iff_toNat_lt.mpr h); omega
        have hS0 : (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0 := by
          have : ¬ (0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) :=
            fun h => hOpenRawF.2 (UInt64.lt_iff_toNat_lt.mpr h); omega
        rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨pay, sH, hHaircut, hRest⟩
        have ⟨hPayEq, _⟩ := compiled_haircutPayoutU64_rounds_down _ _ _ _ _ _ hSp hHaircut
        have ⟨hHD, hHM, hHF⟩ := hHaircutPres _ _ _ _ _ _ hSp hDexAbove hMktAbove hPflAbove hHaircut
        have ⟨sP, hPCap, hPR, hPPnl, hPIns, hPFr, hPDI, _, hRest'⟩ :=
          payoutBlock_ok dData mData fData pay posPnl sH s' hDexOk hMktOk hPflOk hDM hDF hMF hRest
        rcases (DoStep.do_bind_ok_iff ..).mp hRest' with ⟨tpAfter, s6, hLdTP, hRest2⟩
        rcases DoStep.do_readU64_ok hLdTP with ⟨rfl, hS6⟩; subst s6
        -- Optional `storeU8 mData MktOff.deficitMode 0` followed by `return 0`
        have ⟨hRem0, h7C, h7I, h7F, h7DI, h7R⟩ :
            remPnl = 0 ∧
            s'.readU64 (fData + PflOff.capital) = sP.readU64 (fData + PflOff.capital) ∧
            s'.readU64 (mData + MktOff.insurance) = sP.readU64 (mData + MktOff.insurance) ∧
            s'.readU64 (mData + MktOff.insFronted) = sP.readU64 (mData + MktOff.insFronted) ∧
            s'.readU64 (dData + DexOff.totalInsurance) = sP.readU64 (dData + DexOff.totalInsurance) ∧
            s'.readU64 (mData + MktOff.realizedPool) = sP.readU64 (mData + MktOff.realizedPool) := by
          have hDefOff : (mData + MktOff.deficitMode).toNat = mData.toNat + 5 :=
            u64_add_toNat_noWrap (by omega)
          by_cases hZ : (sP.readU64 (mData + MktOff.totalPosPnl) == 0) = true
          · simp only [hZ, ↓reduceIte, DoStep.do_bind_ok_iff] at hRest2
            rcases hRest2 with ⟨⟨⟩, s7, hClrDef, hRet⟩
            rw [storeU8_ok_iff] at hClrDef; subst s7
            rcases (DoStep.do_pure_ok_iff ..).mp hRet with ⟨rfl, rfl⟩
            refine ⟨rfl,
                    readU64_writeU8_disj sP _ _ 0 (by rw [hFOff PflOff.capital (by omega)]; omega)
                      (by rw [hDefOff, hFOff PflOff.capital (by omega)]; rcases hMF with h | h <;> omega),
                    readU64_writeU8_disj sP _ _ 0 (by rw [hMOff MktOff.insurance (by omega)]; omega)
                      (by rw [hDefOff, hMOff MktOff.insurance (by omega)]; omega),
                    readU64_writeU8_disj sP _ _ 0 (by rw [hMOff MktOff.insFronted (by omega)]; omega)
                      (by rw [hDefOff, hMOff MktOff.insFronted (by omega)]; omega),
                    readU64_writeU8_disj sP _ _ 0 (by rw [hDOff DexOff.totalInsurance (by omega)]; omega)
                      (by rw [hDefOff, hDOff DexOff.totalInsurance (by omega)]; rcases hDM with h | h <;> omega),
                    readU64_writeU8_disj sP _ _ 0 (by rw [hMOff MktOff.realizedPool (by omega)]; omega)
                      (by rw [hDefOff, hMOff MktOff.realizedPool (by omega)]; omega)⟩
          · have hZF : (sP.readU64 (mData + MktOff.totalPosPnl) == 0) = false := Bool.eq_false_iff.mpr hZ
            simp only [hZF, Bool.false_eq_true, ↓reduceIte, DoStep.do_pure_ok_iff] at hRest2
            rcases hRest2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hTotNe0 : s.readU64 (mData + MktOff.totalPosPnl) ≠ 0 := by
          intro hz
          have hPosNe : posPnl.toNat ≠ 0 := fun h0 => hPos0 (UInt64.toNat_inj.mp h0)
          rw [hHM MktOff.totalPosPnl (by omega), hz] at hPPnl
          simp at hPPnl; omega
        simp only [hTotNe0, ↓reduceIte] at hPayEq
        have hCapEq : (s'.readU64 (fData + PflOff.capital)).toNat =
            (s.readU64 (fData + PflOff.capital)).toNat +
            mulDivNat posPnl.toNat (min (s.readU64 (mData + MktOff.realizedPool)).toNat
              (s.readU64 (mData + MktOff.totalPosPnl)).toNat)
              (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
          rw [h7C, hPCap, hHF PflOff.capital (by omega), hPayEq]; rfl
        have hInsEq : s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) := by
          rw [h7I, hPIns, hHM MktOff.insurance (by omega)]
        have hFrEq : s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) := by
          rw [h7F, hPFr, hHM MktOff.insFronted (by omega)]
        have hDIEq : s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) := by
          rw [h7DI, hPDI, hHD DexOff.totalInsurance (by omega)]
        have hPot : mktPotMutex mData s → mktPotMutex mData s' := by
          intro hM; unfold mktPotMutex at hM ⊢
          rcases hM with hR0 | hF0
          · left; apply UInt64.toNat_inj.mp
            have h0 : (0 : UInt64).toNat = 0 := rfl
            rw [h7R, h0]; rw [hHM MktOff.realizedPool (by omega), hR0, h0] at hPR; omega
          · right; rw [hFrEq, hF0]
        exact ⟨fun hA => absurd hA hNotA,
               fun _ => ⟨hRem0, hCapEq, congrArg UInt64.toNat hInsEq, congrArg UInt64.toNat hFrEq, congrArg UInt64.toNat hDIEq⟩,
               fun ⟨_, hOpen⟩ => by omega,
               fun hFr => by rw [hInsEq, hFrEq] at hFr; omega,
               hPot⟩
    · -- NOT in deficit / forced-haircut branch!
      have hDefBranchF :
          (s.readU8 (mData + MktOff.deficitMode) != 0 ||
            (forceHaircut && decide (s.readU64 (mData + MktOff.realizedPool) < s.readU64 (mData + MktOff.totalPosPnl)))) = false :=
        Bool.eq_false_iff.mpr hDefBranch
      simp only [hDefBranchF, Bool.false_eq_true, ↓reduceIte] at hRest
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hDefBranchF
      have hDef0 : s.readU8 (mData + MktOff.deficitMode) = 0 := hDefBranchF.1
      have hNotBC : ¬ (s.readU8 (mData + MktOff.deficitMode) ≠ 0 ∨
          (forceHaircut = true ∧ (s.readU64 (mData + MktOff.realizedPool)).toNat <
            (s.readU64 (mData + MktOff.totalPosPnl)).toNat)) := by
        rintro (hNe | ⟨hF, hLt⟩)
        · exact hNe hDef0
        · rcases hDefBranchF.2 with hFF | hNotLt
          · rw [hF] at hFF; cases hFF
          · exact hNotLt (UInt64.lt_iff_toNat_lt.mpr hLt)
      -- Case split on Branch A: `rPool >= totPnl && totPnl > 0`
      by_cases hHealthy :
          (decide (s.readU64 (mData + MktOff.realizedPool) ≥ s.readU64 (mData + MktOff.totalPosPnl)) &&
            decide (s.readU64 (mData + MktOff.totalPosPnl) > 0)) = true
      · simp only [hHealthy, ↓reduceIte] at hRest
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hHealthy
        have hRGe : (s.readU64 (mData + MktOff.totalPosPnl)).toNat ≤ (s.readU64 (mData + MktOff.realizedPool)).toNat :=
          UInt64.le_iff_toNat_le.mp hHealthy.1
        have hTotPos : 0 < (s.readU64 (mData + MktOff.totalPosPnl)).toNat :=
          UInt64.lt_iff_toNat_lt.mp hHealthy.2
        have hTotNe0 : s.readU64 (mData + MktOff.totalPosPnl) ≠ 0 := fun hz => by rw [hz] at hTotPos; simp at hTotPos
        rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨pay, sH, hHaircut, hRest⟩
        have ⟨hPayEq, _⟩ := compiled_haircutPayoutU64_rounds_down _ _ _ _ _ _ hSp hHaircut
        have ⟨hHD, hHM, hHF⟩ := hHaircutPres _ _ _ _ _ _ hSp hDexAbove hMktAbove hPflAbove hHaircut
        have ⟨sP, hPCap, hPR, _, hPIns, hPFr, hPDI, _, hRet⟩ :=
          payoutBlock_ok dData mData fData pay posPnl sH s' hDexOk hMktOk hPflOk hDM hDF hMF hRest
        rcases (DoStep.do_pure_ok_iff ..).mp hRet with ⟨rfl, hSP⟩; subst s'
        -- Exact 100% payout: `pay.toNat = posPnl.toNat` (ZERO haircut!)
        have hPayFull : pay.toNat = posPnl.toNat := by
          simp only [hTotNe0, ↓reduceIte] at hPayEq
          rw [hPayEq, Nat.min_eq_right hRGe]
          exact Nat.mul_div_cancel posPnl.toNat hTotPos
        have hCapEq : (sP.readU64 (fData + PflOff.capital)).toNat =
            (s.readU64 (fData + PflOff.capital)).toNat + posPnl.toNat := by
          rw [hPCap, hHF PflOff.capital (by omega), hPayFull]
        have hInsEq : sP.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) := by
          rw [hPIns, hHM MktOff.insurance (by omega)]
        have hFrEq : sP.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) := by
          rw [hPFr, hHM MktOff.insFronted (by omega)]
        have hDIEq : sP.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) := by
          rw [hPDI, hHD DexOff.totalInsurance (by omega)]
        have hPot : mktPotMutex mData s → mktPotMutex mData sP := by
          intro hM; unfold mktPotMutex at hM ⊢
          rcases hM with hR0 | hF0
          · left; apply UInt64.toNat_inj.mp
            have h0 : (0 : UInt64).toNat = 0 := rfl
            rw [h0]; rw [hHM MktOff.realizedPool (by omega), hR0, h0] at hPR; omega
          · right; rw [hFrEq, hF0]
        exact ⟨fun _ => ⟨rfl, hCapEq, congrArg UInt64.toNat hInsEq, congrArg UInt64.toNat hFrEq, congrArg UInt64.toNat hDIEq⟩,
               fun ⟨hBC, _⟩ => absurd hBC hNotBC,
               fun ⟨hBC, _⟩ => absurd hBC hNotBC,
               fun hFr => by rw [hInsEq, hFrEq] at hFr; omega,
               hPot⟩
      · -- Else branch: timing-bridge fronting (or pending return)
        have hHealthyF :
            (decide (s.readU64 (mData + MktOff.realizedPool) ≥ s.readU64 (mData + MktOff.totalPosPnl)) &&
              decide (s.readU64 (mData + MktOff.totalPosPnl) > 0)) = false := Bool.eq_false_iff.mpr hHealthy
        simp only [hHealthyF, Bool.false_eq_true, ↓reduceIte] at hRest
        have hNotA : ¬ (s.readU8 (mData + MktOff.deficitMode) = 0 ∧
            (s.readU64 (mData + MktOff.realizedPool)).toNat ≥ (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
            0 < (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧ 0 < posPnl.toNat) := by
          intro ⟨_, hRGe, hTPos, _⟩
          have hT : (decide (s.readU64 (mData + MktOff.realizedPool) ≥ s.readU64 (mData + MktOff.totalPosPnl)) &&
              decide (s.readU64 (mData + MktOff.totalPosPnl) > 0)) = true := by
            have hGt0 : s.readU64 (mData + MktOff.totalPosPnl) > 0 := UInt64.lt_iff_toNat_lt.mpr hTPos
            simp [UInt64.le_iff_toNat_le.mpr hRGe, hGt0]
          rw [hT] at hHealthyF; cases hHealthyF
        rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨maxFrontBpsU, s4, hLdMF, hRest⟩
        rcases DoStep.do_readU16_ok hLdMF with ⟨rfl, hS4⟩; subst s4
        rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨rampSlotU, s5, hLdRS, hRest⟩
        rcases DoStep.do_readU64_ok hLdRS with ⟨rfl, hS5⟩; subst s5
        rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨stU, s6, hLdSt, hRest⟩
        rcases DoStep.do_readU8_ok hLdSt with ⟨rfl, hS6⟩; subst s6
        rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨adlLU, s7, hLdAL, hRest⟩
        rcases DoStep.do_readU64_ok hLdAL with ⟨rfl, hS7⟩; subst s7
        rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨adlSU, s8, hLdAS, hRest⟩
        rcases DoStep.do_readU64_ok hLdAS with ⟨rfl, hS8⟩; subst s8
        refine ⟨fun hA => absurd hA hNotA,
                fun ⟨hBC, _⟩ => absurd hBC hNotBC,
                fun ⟨hBC, _⟩ => absurd hBC hNotBC, ?_⟩
        by_cases hGuard :
            (decide (s.readU16 (mData + MktOff.maxFrontBps) > 0) &&
             decide (s.readU64 (mData + MktOff.totalPosPnl) > 0) &&
             (s.readU64 (mData + MktOff.lastRampSlot) == 0 ||
              decide (curSlot < s.readU64 (mData + MktOff.lastRampSlot)) ||
              decide (curSlot - s.readU64 (mData + MktOff.lastRampSlot) > RAMP_FRONT_COOLDOWN)) &&
             (s.readU8 (mData + MktOff.status) == STATUS_ACTIVE) &&
             (s.readU64 (mData + MktOff.adlLong) == ADL_ONE) &&
             (s.readU64 (mData + MktOff.adlShort) == ADL_ONE)) = true
        · simp only [hGuard, ↓reduceIte] at hRest
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGuard
          rcases hGuard with ⟨⟨⟨⟨⟨hMfbPosU, _⟩, hNR⟩, hSt⟩, hAL⟩, hAS⟩
          -- Inside the 6-guard body!
          rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨insU, s9, hLdI, hRest⟩
          rcases DoStep.do_readU64_ok hLdI with ⟨rfl, hS9⟩; subst s9
          rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨frU, s10, hLdF, hRest⟩
          rcases DoStep.do_readU64_ok hLdF with ⟨rfl, hS10⟩; subst s10
          rcases (DoStep.do_bind_ok_iff ..).mp hRest with ⟨navU, s11, hNav, hRest⟩
          rcases (checkedAdd64_ok_iff ..).mp hNav with ⟨hNavNoOv, rfl, hNavNat, hS11⟩; subst s11
          -- Exact `capIns` value, account preservation across optional `mulDiv64`, and `realizeFrontedPnl` continuation
          have hMfbToU64 : (s.readU16 (mData + MktOff.maxFrontBps)).toUInt64.toNat =
              (s.readU16 (mData + MktOff.maxFrontBps)).toNat :=
            UInt16.toNat_toUInt64 _
          have ⟨capInsU, sCap, hCapNat, hCapMulLe, hSC, hSI, hSF, hSDI, hSR, hRealize⟩ :
              ∃ (capInsU : UInt64) (sCap : SvmState),
                capInsU.toNat = floorMulDiv
                  ((s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat)
                  (s.readU16 (mData + MktOff.maxFrontBps)).toNat BPS_DEN.toNat ∧
                capInsU.toNat * BPS_DEN.toNat ≤
                  ((s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat) *
                  (s.readU16 (mData + MktOff.maxFrontBps)).toNat ∧
                sCap.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧
                sCap.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
                sCap.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) ∧
                sCap.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
                sCap.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) ∧
                Program.realizeFrontedPnl dData mData fData posPnl
                  (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl))
                  (if capInsU > s.readU64 (mData + MktOff.insFronted) then
                    let remCap := capInsU - s.readU64 (mData + MktOff.insFronted)
                    if remCap < s.readU64 (mData + MktOff.insurance) then remCap else s.readU64 (mData + MktOff.insurance)
                   else 0) sCap = .ok remPnl s' := by
            by_cases hEqBps : (s.readU16 (mData + MktOff.maxFrontBps)).toUInt64 = BPS_DEN
            · simp only [hEqBps, beq_self_eq_true, ↓reduceIte, DoStep.do_bind_ok_iff] at hRest
              rcases hRest with ⟨capInsU, sCap, hPure, hCont⟩
              rcases (DoStep.do_pure_ok_iff ..).mp hPure with ⟨rfl, hSCap⟩; subst sCap
              have hMfbEq : (s.readU16 (mData + MktOff.maxFrontBps)).toNat = BPS_DEN.toNat := by
                rw [← hMfbToU64, hEqBps]
              have hBpsPos : 0 < BPS_DEN.toNat := by decide
              refine ⟨_, s, ?_, ?_, rfl, rfl, rfl, rfl, rfl, hCont⟩
              · rw [hNavNat, hMfbEq]; exact (Nat.mul_div_cancel _ hBpsPos).symm
              · rw [hNavNat, hMfbEq]; exact Nat.le_refl _
            · simp only [beq_false_of_ne hEqBps, Bool.false_eq_true, ↓reduceIte, DoStep.do_bind_ok_iff] at hRest
              rcases hRest with ⟨capInsU, sCap, hMD, hCont⟩
              have ⟨_, hEqMD, hLeMD⟩ := compiled_mulDiv64_rounds_down hSp hMD
              have ⟨_, _, _, hMemMD⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ hSp hMD
              rw [hNavNat, hMfbToU64] at hEqMD hLeMD
              exact ⟨capInsU, sCap, hEqMD, hLeMD,
                readU64_above_stack s sCap _ (by rw [hFOff PflOff.capital (by omega)]; omega) (by rw [hFOff PflOff.capital (by omega)]; omega) hMemMD,
                readU64_above_stack s sCap _ (by rw [hMOff MktOff.insurance (by omega)]; omega) (by rw [hMOff MktOff.insurance (by omega)]; omega) hMemMD,
                readU64_above_stack s sCap _ (by rw [hMOff MktOff.insFronted (by omega)]; omega) (by rw [hMOff MktOff.insFronted (by omega)]; omega) hMemMD,
                readU64_above_stack s sCap _ (by rw [hDOff DexOff.totalInsurance (by omega)]; omega) (by rw [hDOff DexOff.totalInsurance (by omega)]; omega) hMemMD,
                readU64_above_stack s sCap _ (by rw [hMOff MktOff.realizedPool (by omega)]; omega) (by rw [hMOff MktOff.realizedPool (by omega)]; omega) hMemMD,
                hCont⟩
          let availInsU :=
            if capInsU > s.readU64 (mData + MktOff.insFronted) then
              let remCap := capInsU - s.readU64 (mData + MktOff.insFronted)
              if remCap < s.readU64 (mData + MktOff.insurance) then remCap else s.readU64 (mData + MktOff.insurance)
            else 0
          have hAvailNat : availInsU.toNat =
              min (capInsU.toNat - (s.readU64 (mData + MktOff.insFronted)).toNat)
                  (s.readU64 (mData + MktOff.insurance)).toNat := by
            change (if capInsU > s.readU64 (mData + MktOff.insFronted) then
              let remCap := capInsU - s.readU64 (mData + MktOff.insFronted)
              if remCap < s.readU64 (mData + MktOff.insurance) then remCap else s.readU64 (mData + MktOff.insurance)
            else 0).toNat = _
            by_cases hGt : capInsU > s.readU64 (mData + MktOff.insFronted)
            · simp only [hGt, ↓reduceIte]
              have hGtN := UInt64.lt_iff_toNat_lt.mp hGt
              have hSubN : (capInsU - s.readU64 (mData + MktOff.insFronted)).toNat =
                  capInsU.toNat - (s.readU64 (mData + MktOff.insFronted)).toNat :=
                u64_sub_toNat_noWrap (by omega)
              split <;> rename_i hCmp
              · have := UInt64.lt_iff_toNat_lt.mp hCmp; omega
              · have : ¬ ((capInsU - s.readU64 (mData + MktOff.insFronted)).toNat <
                  (s.readU64 (mData + MktOff.insurance)).toNat) := fun h => hCmp (UInt64.lt_iff_toNat_lt.mpr h); omega
            · simp only [hGt, ↓reduceIte]
              have hLeN : ¬ ((s.readU64 (mData + MktOff.insFronted)).toNat < capInsU.toNat) :=
                fun h => hGt (UInt64.lt_iff_toNat_lt.mpr h)
              change 0 = _; omega
          refine ⟨?_, ?_⟩
          · intro hFronted
            -- Apply `compiled_realizeFrontedPnl_spec`
            have hRF := compiled_realizeFrontedPnl_spec dData mData fData posPnl
              (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl))
              availInsU remPnl sCap s' hDexOk hMktOk hPflOk hDM hDF hMF hRealize
            rcases hRF with ⟨hCov, _, hRem0, hFrLeAv, hCap', hIns', hFr', hCons', _⟩ | ⟨_, rfl⟩
            · -- Fronting succeeded!
              rw [hSC] at hCap'; rw [hSI] at hIns' hCons'; rw [hSF] at hFr' hCons'
              have hMfbPos : 0 < (s.readU16 (mData + MktOff.maxFrontBps)).toNat :=
                UInt16.lt_iff_toNat_lt.mp hMfbPosU
              have hNotRamp :
                  (s.readU64 (mData + MktOff.lastRampSlot)).toNat = 0 ∨
                  curSlot.toNat < (s.readU64 (mData + MktOff.lastRampSlot)).toNat ∨
                  RAMP_FRONT_COOLDOWN.toNat < curSlot.toNat - (s.readU64 (mData + MktOff.lastRampSlot)).toNat := by
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hNR
                rcases hNR with (hZ | hLt) | hGt
                · exact Or.inl (by rw [hZ]; rfl)
                · exact Or.inr (Or.inl (UInt64.lt_iff_toNat_lt.mp hLt))
                · by_cases hLt2 : curSlot.toNat < (s.readU64 (mData + MktOff.lastRampSlot)).toNat
                  · exact Or.inr (Or.inl hLt2)
                  · have hGtN := UInt64.lt_iff_toNat_lt.mp hGt
                    rw [u64_sub_toNat_noWrap (by omega)] at hGtN
                    exact Or.inr (Or.inr hGtN)
              -- Prove `insFronted' ≤ capInsU` (since `0 < fromIns ≤ availInsU ≤ capInsU - insFronted`)
              have hFromInsPos : 0 < posPnl.toNat - min posPnl.toNat (s.readU64 (mData + MktOff.realizedPool)).toNat := by
                omega
              have hFr'LeCap : (s'.readU64 (mData + MktOff.insFronted)).toNat ≤ capInsU.toNat := by
                rw [hAvailNat] at hFrLeAv; omega
              have hCapBound :
                  (s'.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
                  ((s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat) *
                  (s.readU16 (mData + MktOff.maxFrontBps)).toNat :=
                Nat.le_trans (Nat.mul_le_mul_right _ hFr'LeCap) hCapMulLe
              rw [hAvailNat, hCapNat] at hCov
              exact ⟨hSt, hDef0, hAL, hAS, hNotRamp, hMfbPos, hCov, hCapBound, hRem0, hCap', hCons'⟩
            · -- `realizeFrontedPnl` was a no-op -> contradicts `hFronted`!
              rw [hSI, hSF] at hFronted; omega
          · intro hM
            exact compiled_realizeFrontedPnl_preserves_potMutex dData mData fData posPnl
              (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl))
              availInsU remPnl sCap s' hDexOk hMktOk hPflOk hDM hDF hMF hSR.symm
              (by unfold mktPotMutex at hM ⊢; rw [hSR, hSF]; exact hM) hRealize
        · have hGuardF :
              (decide (s.readU16 (mData + MktOff.maxFrontBps) > 0) &&
               decide (s.readU64 (mData + MktOff.totalPosPnl) > 0) &&
               (s.readU64 (mData + MktOff.lastRampSlot) == 0 ||
                decide (curSlot < s.readU64 (mData + MktOff.lastRampSlot)) ||
                decide (curSlot - s.readU64 (mData + MktOff.lastRampSlot) > RAMP_FRONT_COOLDOWN)) &&
               (s.readU8 (mData + MktOff.status) == STATUS_ACTIVE) &&
               (s.readU64 (mData + MktOff.adlLong) == ADL_ONE) &&
               (s.readU64 (mData + MktOff.adlShort) == ADL_ONE)) = false :=
            Bool.eq_false_iff.mpr hGuard
          simp only [hGuardF, Bool.false_eq_true, ↓reduceIte, DoStep.do_pure_ok_iff] at hRest
          rcases hRest with ⟨_, rfl⟩
          exact ⟨fun hFronted => by omega, fun hM => hM⟩

/-- **Gaps 6, 7 & 10 (`compiled_realizeWinnerPnl_exact_payout_and_fronting_guards`)**:
    Directly on compiled `Program.realizeWinnerPnl`, proves ALL 4 branches explicitly:
    - **Branch A (Healthy fully funded: `defMode = 0 ∧ rPool ≥ totPnl ∧ totPnl > 0 ∧ posPnl > 0`)**:
      `remPnl = 0`, `capital' = capital + posPnl` (**ZERO haircut — exact 100% winner payout!**),
      `ins' = ins`, `insFronted' = insFronted`, `totIns' = totIns`.
    - **Branch B (Deficit mode or forced haircut, flat market `rawL = 0 ∧ rawS = 0`)**:
      `remPnl = 0`, `capital' = capital + mulDivNat posPnl (min rPool totPnl) totPnl`
      (**EXACT pro-rata payout equality!**), `ins' = ins`, `insFronted' = insFronted`, `totIns' = totIns`
      (insurance NEVER touched on deficit haircut!).
    - **Branch C (Deficit mode or forced haircut, open raw > 0)**:
      `remPnl = posPnl`, `capital' = capital`, `ins' = ins`, `insFronted' = insFronted`, `totIns' = totIns`.
    - **Branch D (Timing-bridge fronting: `ins' < ins ∨ insFronted' > insFronted`)**:
      Implies ALL 6 timing-bridge guards (`status = STATUS_ACTIVE`, `defMode = 0`,
      `adlLong = ADL_ONE ∧ adlShort = ADL_ONE`, `notRamping`, `maxFrontBps > 0`, AND
      all-winners coverage `rPool + availIns ≥ totPnl` with `insFronted' * BPS_DEN ≤ (ins + insFronted) * maxFrontBps`),
      PLUS `remPnl = 0`, `capital' = capital + posPnl` (full 100% winner payout), and
      `ins' + insFronted' = ins + insFronted` (exact insurance conservation)! -/
theorem compiled_realizeWinnerPnl_exact_payout_and_fronting_guards
    (dData mData fData posPnl curSlot remPnl : UInt64) (forceHaircut : Bool) (s s' : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat)
    (hDexAbove : s.stackSp.toNat ≤ dData.toNat)
    (hMktAbove : s.stackSp.toNat ≤ mData.toNat)
    (hPflAbove : s.stackSp.toNat ≤ fData.toNat)
    (hDexOk : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPflOk : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hDM : dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat)
    (hDF : dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat)
    (hMF : mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat)
    (hOk : Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut s = .ok remPnl s') :
    let status      := s.readU8 (mData + MktOff.status)
    let defMode     := s.readU8 (mData + MktOff.deficitMode)
    let maxFrontBps := (s.readU16 (mData + MktOff.maxFrontBps)).toNat
    let rampSlot    := (s.readU64 (mData + MktOff.lastRampSlot)).toNat
    let rPool       := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let totPnl      := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let rawL        := (s.readU64 (mData + MktOff.rawBasisLong)).toNat
    let rawS        := (s.readU64 (mData + MktOff.rawBasisShort)).toNat
    let adlL        := s.readU64 (mData + MktOff.adlLong)
    let adlS        := s.readU64 (mData + MktOff.adlShort)
    let ins         := (s.readU64 (mData + MktOff.insurance)).toNat
    let insFronted  := (s.readU64 (mData + MktOff.insFronted)).toNat
    let totIns      := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let cap         := (s.readU64 (fData + PflOff.capital)).toNat
    let ins'        := (s'.readU64 (mData + MktOff.insurance)).toNat
    let insFronted' := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let totIns'     := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let cap'        := (s'.readU64 (fData + PflOff.capital)).toNat
    let capIns      := floorMulDiv (ins + insFronted) maxFrontBps BPS_DEN.toNat
    let availIns    := min (capIns - insFronted) ins
    -- Branch A: Healthy fully funded -> ZERO haircut, exact 100% winner payout, insurance untouched
    ((defMode = 0 ∧ rPool ≥ totPnl ∧ 0 < totPnl ∧ 0 < posPnl.toNat) →
      remPnl = 0 ∧ cap' = cap + posPnl.toNat ∧
      ins' = ins ∧ insFronted' = insFronted ∧ totIns' = totIns) ∧
    -- Branch B: Deficit mode / forced haircut, flat market -> EXACT pro-rata floor payout, insurance untouched
    (((defMode ≠ 0 ∨ (forceHaircut = true ∧ rPool < totPnl)) ∧ rawL = 0 ∧ rawS = 0) →
      remPnl = 0 ∧ cap' = cap + mulDivNat posPnl.toNat (min rPool totPnl) totPnl ∧
      ins' = ins ∧ insFronted' = insFronted ∧ totIns' = totIns) ∧
    -- Branch C: Deficit mode / forced haircut, open raw > 0 -> pending untouched, insurance untouched
    (((defMode ≠ 0 ∨ (forceHaircut = true ∧ rPool < totPnl)) ∧ (0 < rawL ∨ 0 < rawS)) →
      remPnl = posPnl ∧ cap' = cap ∧
      ins' = ins ∧ insFronted' = insFronted ∧ totIns' = totIns) ∧
    -- Branch D: Insurance fronting -> ALL 6 timing-bridge guards + full payout + insurance conservation
    ((ins' < ins ∨ insFronted < insFronted') →
      status = STATUS_ACTIVE ∧
      defMode = 0 ∧
      adlL = ADL_ONE ∧ adlS = ADL_ONE ∧
      (rampSlot = 0 ∨ curSlot.toNat < rampSlot ∨ RAMP_FRONT_COOLDOWN.toNat < curSlot.toNat - rampSlot) ∧
      0 < maxFrontBps ∧
      rPool + availIns ≥ totPnl ∧
      insFronted' * BPS_DEN.toNat ≤ (ins + insFronted) * maxFrontBps ∧
      remPnl = 0 ∧
      cap' = cap + posPnl.toNat ∧
      ins' + insFronted' = ins + insFronted) := by
  have ⟨hA, hB, hC, hD, _⟩ :=
    compiled_realizeWinnerPnl_core dData mData fData posPnl curSlot remPnl forceHaircut s s'
      hSp hDexAbove hMktAbove hPflAbove hDexOk hMktOk hPflOk hDM hDF hMF hOk
  exact ⟨hA, hB, hC, hD⟩

/-- **Refactor #3 (`compiled_realizeWinnerPnl_preserves_potMutex`)**:
    `Program.realizeWinnerPnl` preserves `mktPotMutex` across all branches (healthy 1:1 payout,
    deficit/forced flat-market haircut, open-raw pending no-op, timing-bridge fronting, and
    guard-failed no-op). -/
theorem compiled_realizeWinnerPnl_preserves_potMutex
    (dData mData fData posPnl curSlot remPnl : UInt64) (forceHaircut : Bool) (s s' : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat)
    (hDexAbove : s.stackSp.toNat ≤ dData.toNat)
    (hMktAbove : s.stackSp.toNat ≤ mData.toNat)
    (hPflAbove : s.stackSp.toNat ≤ fData.toNat)
    (hDexOk : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMktOk : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPflOk : fData.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hDM : dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat)
    (hDF : dData.toNat + DexOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ dData.toNat)
    (hMF : mData.toNat + MktOff.size.toNat ≤ fData.toNat ∨ fData.toNat + PflOff.size.toNat ≤ mData.toNat)
    (hMutex : mktPotMutex mData s)
    (hOk : Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut s = .ok remPnl s') :
    mktPotMutex mData s' :=
  (compiled_realizeWinnerPnl_core dData mData fData posPnl curSlot remPnl forceHaircut s s'
    hSp hDexAbove hMktAbove hPflAbove hDexOk hMktOk hPflOk hDM hDF hMF hOk).2.2.2.2 hMutex

end Percolator.Verify.T10
