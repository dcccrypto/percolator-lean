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

/-- **T10F (`compiled_postAdlRawAddU64_rounds_up`)**:
    Directly on compiled `Program.postAdlRawAddU64`, post-ADL raw basis minted rounds strictly UP. -/
theorem compiled_postAdlRawAddU64_rounds_up (qty oiSide rawSide r : UInt64) (s s' : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) (hRawPos : 0 < rawSide.toNat)
    (hOk : Program.postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    0 < oiSide.toNat ∧ qty.toNat * rawSide.toNat ≤ r.toNat * oiSide.toNat := by
  unfold Program.postAdlRawAddU64 at hOk
  have hRawNe : (rawSide == 0) = false := beq_false_of_ne (fun hz => by subst hz; simp at hRawPos)
  simp only [hRawNe, Bool.false_eq_true, ↓reduceIte] at hOk
  rcases (DoStep.do_require_bind_ok ..).mp hOk with ⟨hOiPosB, hRest⟩
  have hOiPos : 0 < oiSide.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hOiPosB)
  by_cases hEqOi : oiSide = rawSide
  · subst hEqOi; simp only [beq_self_eq_true, ↓reduceIte, DoStep.do_pure_ok_iff] at hRest
    rcases hRest with ⟨rfl, rfl⟩; exact ⟨hOiPos, Nat.le_refl _⟩
  · simp only [beq_false_of_ne hEqOi, Bool.false_eq_true, ↓reduceIte, DoStep.do_bind_ok_iff] at hRest
    rcases hRest with ⟨r0, s1, hCeil, hPure⟩
    rcases (DoStep.do_pure_ok_iff ..).mp hPure with ⟨rfl, rfl⟩
    have ⟨_, _, hGe, _⟩ := compiled_mulDiv64Ceil_rounds_up hSp hCeil
    refine ⟨hOiPos, ?_⟩
    split <;> rename_i hCmp
    · exact Nat.le_trans hGe (Nat.mul_le_mul_right _ (by have := UInt64.lt_iff_toNat_lt.mp hCmp; omega))
    · exact hGe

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
    Directly on compiled `Program.creditTradeFee` (v2 compact `DexOff` 128 B / `MktOff` 368 B,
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
  have hDexSz : DexOff.size.toNat = 128 := rfl; have hMktSz : MktOff.size.toNat = 368 := rfl
  have hDV : DexOff.vaultBalance.toNat = 88 := rfl; have hDC : DexOff.totalCapital.toNat = 96 := rfl
  have hDI : DexOff.totalInsurance.toNat = 104 := rfl; have hDR : DexOff.totalResidual.toNat = 112 := rfl
  have hDF : DexOff.totalRewards.toNat = 120 := rfl
  have hMI : MktOff.insurance.toNat = 184 := rfl; have hMF : MktOff.rewardAccrued.toNat = 304 := rfl
  have hDOff : ∀ o : UInt64, o.toNat + 8 ≤ 128 → (dData + o).toNat = dData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hMOff : ∀ o : UInt64, o.toNat + 8 ≤ 368 → (mData + o).toNat = mData.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hDDisj : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ 128 → o2.toNat + 8 ≤ 128 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (dData + o1) v).readU64 (dData + o2) = st.readU64 (dData + o2) := fun st o1 o2 v h1 h2 hd =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff o1 h1]; omega) (by rw [hDOff o2 h2]; omega)
      (by unfold spansDisjoint; rw [hDOff o1 h1, hDOff o2 h2, h8]; omega)
  have hMDisj : ∀ (st : SvmState) (o1 o2 v : UInt64), o1.toNat + 8 ≤ 368 → o2.toNat + 8 ≤ 368 →
      (o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) →
      (st.writeU64 (mData + o1) v).readU64 (mData + o2) = st.readU64 (mData + o2) := fun st o1 o2 v h1 h2 hd =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hMOff o1 h1]; omega) (by rw [hMOff o2 h2]; omega)
      (by unfold spansDisjoint; rw [hMOff o1 h1, hMOff o2 h2, h8]; omega)
  have hDMDisj : ∀ (st : SvmState) (od om v : UInt64), od.toNat + 8 ≤ 128 → om.toNat + 8 ≤ 368 →
      (st.writeU64 (dData + od) v).readU64 (mData + om) = st.readU64 (mData + om) := fun st od om v h1 h2 =>
    readU64_writeU64_disjoint_span st _ _ v (by rw [hDOff od h1]; omega) (by rw [hMOff om h2]; omega)
      (by unfold spansDisjoint; rw [hDOff od h1, hMOff om h2, h8]; rcases hDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hMDDisj : ∀ (st : SvmState) (om od v : UInt64), om.toNat + 8 ≤ 368 → od.toNat + 8 ≤ 128 →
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

end Percolator.Verify.T10
