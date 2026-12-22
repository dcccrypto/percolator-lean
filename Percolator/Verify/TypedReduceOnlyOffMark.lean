import Percolator.Verify.TypedReduceOnlyAdmission
import Percolator.Verify.TypedReduceOnlyForward
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedLiqMode1Exists
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.StructFrameAuto

/-!
# Off-mark reduce-only admission (issue #104)

Closes the proof gap in `TypedReduceOnlyAdmission` (#90):
1. Characterizes Core's compiled divergence guard (`applyExecSpread` `PErr.execPriceClamp` and
   `validateMatcherLeg`) and proves that compiled `OracleAmmMatcher.oracleAmmQuoteBody` quotes
   respect it (unconditionally in `mode = 4` when `maxMove = imBps - mmBps`, and under explicit
   feed/spread/skew bounds in `mode = 1` when `allowWideClose = 0`).
2. Proves constructive forward admission directly on compiled Core (`tradeCore` `mode = 1`,
   `tradeNettedCore` `mode = 4`, and `handleTrade` Op 11) at off-mark `execPrice`, capturing the
   exact asymmetric `requirePortfolioIm` and spread-solvency conditions.
3. Composes compiled `OracleAmmMatcher` forward execution with compiled Core off-mark reducing
   close (`tradeCore`/`tradeNettedCore` and Op 23 `handleTradeWithMatcher`).
-/

namespace Percolator.Verify.TypedReduceOnlyOffMark

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.DoStep LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedCompanionSuite Percolator.Verify.TypedReduceOnlyAdmission
open Percolator.Verify.TypedReduceOnlyForwardPrefix Percolator.Verify.TypedReduceOnlyForwardStep
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedLiqForwardHelpers Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1Exists (foreign_leg hdr_pfl Below)
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedMultiMarketOutageExit

private theorem u64_eq_ofNat_of_lt {a : UInt64} {n : Nat} (ha : a.toNat = n) (hb : n < 2 ^ 64) :
    a = UInt64.ofNat n :=
  UInt64.toNat_inj.mp (ha.trans (Nat.mod_eq_of_lt hb).symm)

private theorem u64_ofNat_eq_of_eq {a : UInt64} {n : Nat} (ha : a.toNat = n) :
    UInt64.ofNat n = a :=
  UInt64.toNat_inj.mp (by rw [← ha, UInt64.ofNat_toNat])

private theorem stackStep_of_sp_eq {s1 s2 s3 : SvmState} {n : Nat}
    (h12 : StackStep s1 s2 n) (h23 : s3.stackSp = s2.stackSp) : StackStep s1 s3 n :=
  ⟨h23 ▸ h12.1, h23 ▸ h12.2⟩

private theorem stackStep_of_sp_pre {s1 s2 s3 : SvmState} {n : Nat}
    (h12 : s2.stackSp = s1.stackSp) (h23 : StackStep s2 s3 n) : StackStep s1 s3 n :=
  ⟨h12 ▸ h23.1, h12 ▸ h23.2⟩

private theorem stackStep_of_sp_eq_room {s1 s2 : SvmState} {n : Nat}
    (hSp : s2.stackSp = s1.stackSp) (_room : MathSpecs.StackRoom s1 n) : StackStep s1 s2 n :=
  ⟨hSp ▸ Nat.sub_le _ _, hSp ▸ Nat.le_refl _⟩

/-! ### Part 1: Matcher off-mark quote & Core divergence guard -/

/-- Absolute difference of two `Nat` values. -/
def absDiffNat (a b : Nat) : Nat :=
  if a > b then a - b else b - a

private theorem absDiffNat_le {a b d : Nat} (h1 : a ≤ b + d) (h2 : b ≤ a + d) :
    absDiffNat a b ≤ d := by
  unfold absDiffNat
  split
  all_goals omega

private theorem le_of_absDiffNat_add {a b c d : Nat} (h : absDiffNat a b + c ≤ d) :
    a + c ≤ b + d ∧ b + c ≤ a + d := by
  unfold absDiffNat at h
  split at h
  all_goals exact ⟨by omega, by omega⟩

/-- Core's compiled `applyExecSpread` divergence bound `⌊markP · (imBps - mmBps) / BPS_DEN⌋`. -/
def coreMaxSlipNat (markP imBps mmBps : Nat) : Nat :=
  floorMulDiv markP (imBps - mmBps) BPS_DEN.toNat

/-- Response-buffer writeback exposing all five written header and quote fields. -/
theorem response_writes_rb_full (d : Ptr) (execPrice fillQty reqSeq : UInt64) (s : SvmState)
    (W : Ptr → Prop) (hv : SpanValid d AmmOff.size) (hw : ∀ x, inSpan d AmmOff.size x → W x) :
    ∃ u, (do
      storeU64 d AmmOff.quotesBase execPrice
      storeU64 d (AmmOff.quotesBase + 8) fillQty
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.seq reqSeq : SolanaM Unit) s = .ok () u ∧ MemStackOr s u W ∧
      u.readU64 (d + AmmOff.quotesBase) = execPrice ∧
      u.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
      u.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      u.readU32 (d + AmmOff.status) = 0 ∧
      u.readU64 (d + AmmOff.seq) = reqSeq :=
  response_writes_rb_full_fwd d execPrice fillQty reqSeq s W hv hw

/-- Quoted execution price produced by `oracleAmmQuoteBody` on a reducing fill, as a pure function
    of the entry state `s` and live feed `(feedP, feedC)`. -/
def quotedReducingExecPrice (d sPtr fData : Ptr) (markP maxMove : UInt64)
    (mode takerIsLong isRamping : UInt8) (s : SvmState) (k feedP feedC : UInt64) : UInt64 :=
  let buying := isBuyingB mode takerIsLong
  let ammInv := s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)
  let maxInv := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
  let maxSkew := s.readU64 (d + AmmOff.maxSkewBps)
  let redSp := s.readU64 (d + AmmOff.reduceSpreadBps)
  let pad := UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)))
  let md := UInt64.ofNat (floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat)
  let effInv := if ammInv < maxInv then ammInv else maxInv
  let rs := UInt64.ofNat (floorMulDiv effInv.toNat maxSkew.toNat maxInv.toNat)
  let refP := redRef buying markP feedP pad
  let skew := redSkew isRamping rs maxSkew
  let markLo := if markP > md then markP - md else 1
  let markHi := markP + md
  reducingBandValue mode buying (reducingRawValue buying refP skew redSp) markLo markHi

private theorem rs_lt_u64 (ammInv maxInv maxSkew : UInt64) :
    floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat maxSkew.toNat maxInv.toNat < 2 ^ 64 := by
  have le : (if ammInv < maxInv then ammInv else maxInv).toNat ≤ maxInv.toNat := by
    split
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
    · exact Nat.le_refl _
  exact Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ le) maxSkew.toNat_lt

/-- Forward existence of compiled `oracleAmmQuoteBody` exposing the exact written off-mark
    `execPrice`, `fillQty`, and `MatcherReturn` header `(MAGIC_MRET, 0, reqSeq)`. -/
theorem oracleAmmQuoteBody_reducing_price_exists {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64}
    (H : QuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong
      isRamping s st k feedP feedC) :
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping s = .ok () t ∧ MemStackOr s t (inSpan d AmmOff.size) ∧
      t.readU64 (d + AmmOff.quotesBase) =
        quotedReducingExecPrice d sPtr fData markP maxMove mode takerIsLong isRamping s k feedP feedC ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat =
        execQty maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf s fData k) ∧
      t.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      t.readU32 (d + AmmOff.status) = 0 ∧
      t.readU64 (d + AmmOff.seq) = reqSeq := by
  obtain ⟨u, run, mem, pad, md, rs, px, hpad, hmd, hrs, hpx', rp, rq, rmg, rst2, rsq⟩ :=
    oracleAmmQuoteBody_reducing_full H
  refine ⟨u, run, mem, ?_, rq, rmg, rst2, rsq⟩
  unfold quotedReducingExecPrice
  dsimp only
  rw [rp, hpx', ← u64_eq_ofNat_of_lt hpad H.cpb, ← u64_eq_ofNat_of_lt hmd H.mmb,
    ← u64_eq_ofNat_of_lt hrs (rs_lt_u64 _ _ _)]

/-- In `mode = 4`, any reducing quote satisfying `PriceOk` lies in `[markP - md, markP + md]`
    when `md < markP` and `markP + md < 2 ^ 64`, hence passes Core's `applyExecSpread` divergence guard. -/
theorem reducingBandValue_mode4_within_divergence (buying : Bool) (refP skewBps redSp markP md : UInt64)
    (hLt : md.toNat < markP.toNat) (hAdd : markP.toNat + md.toNat < 2 ^ 64)
    (hOk : PriceOk buying 4 refP skewBps redSp (if markP > md then markP - md else 1) (markP + md)) :
    let px := reducingBandValue 4 buying (reducingRawValue buying refP skewBps redSp)
      (if markP > md then markP - md else 1) (markP + md)
    0 < px.toNat ∧ absDiffNat px.toNat markP.toNat ≤ md.toNat := by
  have hGt : markP > md := UInt64.lt_iff_toNat_lt.mpr hLt
  have hLoNat : (markP - md).toNat = markP.toNat - md.toNat :=
    MathAuto.toNat_sub_eq (Nat.le_of_lt hLt)
  have hHiNat : (markP + md).toNat = markP.toNat + md.toNat := MathAuto.toNat_add_eq hAdd
  have hGuard := hOk.2.2.1 (by decide)
  have hPos := hOk.2.2.2.1
  dsimp only
  simp only [hGt, ↓reduceIte, reducingBandValue, show ((4 : UInt8) == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hGuard hPos ⊢
  cases buying
  · simp only [Bool.false_eq_true, ↓reduceIte] at hGuard hPos ⊢
    have hGe := hLoNat ▸ UInt64.le_iff_toNat_le.mp hGuard
    by_cases hCap : reducingRawValue false refP skewBps redSp > markP + md
    · simp only [hCap, ↓reduceIte, hHiNat] at hPos ⊢
      exact ⟨hPos, absDiffNat_le (by omega) (by omega)⟩
    · simp only [hCap, ↓reduceIte] at hPos ⊢
      have hLe : (reducingRawValue false refP skewBps redSp).toNat ≤ markP.toNat + md.toNat := by
        simpa [UInt64.le_iff_toNat_le, hHiNat] using UInt64.not_lt.mp hCap
      exact ⟨hPos, absDiffNat_le (by omega) (by omega)⟩
  · simp only [↓reduceIte] at hGuard hPos ⊢
    have hLe := hHiNat ▸ UInt64.le_iff_toNat_le.mp hGuard
    by_cases hCap : reducingRawValue true refP skewBps redSp < markP - md
    · simp only [hCap, ↓reduceIte, hLoNat] at hPos ⊢
      exact ⟨hPos, absDiffNat_le (by omega) (by omega)⟩
    · simp only [hCap, ↓reduceIte] at hPos ⊢
      have hGe : markP.toNat - md.toNat ≤ (reducingRawValue true refP skewBps redSp).toNat := by
        simpa [UInt64.le_iff_toNat_le, hLoNat] using UInt64.not_lt.mp hCap
      exact ⟨hPos, absDiffNat_le (by omega) (by omega)⟩

/-- Exact divergence bound for `mode = 1` (`reducingRawValue` without matcher band clamp): whenever
    `|refP - markP| + reducingDelta refP skewBps redSp ≤ md` (and `md < markP`, no u64 wrap on add),
    the raw reducing quote stays within `md` of `markP` and passes Core's `PErr.execPriceClamp`. -/
theorem reducingRawValue_within_divergence (buying : Bool) (refP skewBps redSp markP : UInt64) (md : Nat)
    (hBnd : reducingDelta refP skewBps redSp < 2 ^ 64)
    (hAdd : reducingAdds buying skewBps redSp = true →
      refP.toNat + reducingDelta refP skewBps redSp < 2 ^ 64)
    (hLt : md < markP.toNat)
    (hClose : absDiffNat refP.toNat markP.toNat + reducingDelta refP skewBps redSp ≤ md) :
    absDiffNat (reducingRawValue buying refP skewBps redSp).toNat markP.toNat ≤ md := by
  unfold reducingRawValue
  dsimp only
  obtain ⟨hC1, hC2⟩ := le_of_absDiffNat_add hClose
  have hd : (UInt64.ofNat (reducingDelta refP skewBps redSp)).toNat = reducingDelta refP skewBps redSp :=
    Nat.mod_eq_of_lt hBnd
  by_cases ha : reducingAdds buying skewBps redSp = true
  · simp only [ha, ↓reduceIte]
    rw [MathAuto.toNat_add_eq (by
      rw [hd]
      exact hAdd ha), hd]
    exact absDiffNat_le (by omega) (by omega)
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : refP > UInt64.ofNat (reducingDelta refP skewBps redSp)
    · simp only [hgt, ↓reduceIte]
      rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp (UInt64.le_of_lt hgt)), hd]
      exact absDiffNat_le (by omega) (by omega)
    · simp only [hgt, ↓reduceIte]
      have hLe : refP.toNat ≤ reducingDelta refP skewBps redSp := by
        simpa [UInt64.le_iff_toNat_le, hd] using UInt64.not_lt.mp hgt
      change absDiffNat (1 : UInt64).toNat markP.toNat ≤ md
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1]
      exact absDiffNat_le (by omega) (by omega)

/-- Clean specialization for `mode = 1` at `feedP = markP`, `confPad = 0`:
    any spread/skew delta `reducingDelta markP skewBps redSp ≤ md < markP` stays inside `md`. -/
theorem reducingRawValue_aligned_within_divergence (buying : Bool) (skewBps redSp markP : UInt64) (md : Nat)
    (hMarkPos : 0 < markP.toNat)
    (hBnd : reducingDelta markP skewBps redSp < 2 ^ 64)
    (hAdd : reducingAdds buying skewBps redSp = true →
      markP.toNat + reducingDelta markP skewBps redSp < 2 ^ 64)
    (hLt : md < markP.toNat)
    (hDelta : reducingDelta markP skewBps redSp ≤ md) :
    absDiffNat (reducingRawValue buying (redRef buying markP markP 0) skewBps redSp).toNat markP.toNat ≤ md := by
  have hRef : redRef buying markP markP 0 = markP := by
    unfold redRef
    cases buying
    · simp only [UInt64.lt_irrefl, ↓reduceIte]
      have hgt0 : markP > 0 := UInt64.lt_iff_toNat_lt.mpr hMarkPos
      simp [hgt0]
    · simp
  rw [hRef]
  refine reducingRawValue_within_divergence buying markP skewBps redSp markP md hBnd hAdd hLt ?_
  simpa [absDiffNat] using hDelta

/-- Compiled `oracleAmmQuoteBody` produces an off-mark quote satisfying Core's divergence guard
    `coreMaxSlipNat markP imBps mmBps` when `maxMove = imBps - mmBps` (as passed by Core Op 23):
    unconditionally in `mode = 4`, and under `hMode1` in `mode = 1`, where `hMode1` is EXACTLY Core's
    divergence guard on the raw reducing quote (off-mark quotes beyond the triangle bound
    `|refP - markP| + delta ≤ md` are accepted too). `reducingRawValue_within_divergence` remains
    the convenient sufficient corollary that discharges `hMode1`. -/
theorem oracleAmmQuoteBody_reducing_within_core_guard {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP imBps mmBps mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64}
    (hImMm : mmBps ≤ imBps)
    (H : QuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed mode takerIsLong
      isRamping s st k feedP feedC)
    (hMdLt : coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat < markP.toNat)
    (hMode1 : mode = 1 →
      let buying := isBuyingB mode takerIsLong
      let pad := UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)))
      let ammInv := s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)
      let maxInv := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let maxSkew := s.readU64 (d + AmmOff.maxSkewBps)
      let redSp := s.readU64 (d + AmmOff.reduceSpreadBps)
      let effInv := if ammInv < maxInv then ammInv else maxInv
      let rs := UInt64.ofNat (floorMulDiv effInv.toNat maxSkew.toNat maxInv.toNat)
      let refP := redRef buying markP feedP pad
      let skew := redSkew isRamping rs maxSkew
      absDiffNat (reducingRawValue buying refP skew redSp).toNat markP.toNat ≤
        coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat) :
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed
      mode takerIsLong isRamping s = .ok () t ∧ MemStackOr s t (inSpan d AmmOff.size) ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat =
        execQty maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf s fData k) ∧
      0 < (t.readU64 (d + AmmOff.quotesBase)).toNat ∧
      (t.readU64 (d + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat ∧
      absDiffNat (t.readU64 (d + AmmOff.quotesBase)).toNat markP.toNat ≤
        coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat ∧
      t.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      t.readU32 (d + AmmOff.status) = 0 ∧
      t.readU64 (d + AmmOff.seq) = reqSeq := by
  obtain ⟨t, run, mem, pxEq, fillEq, hMag, hSt, hSeq⟩ := oracleAmmQuoteBody_reducing_price_exists H
  have hSub : (imBps - mmBps).toNat = imBps.toNat - mmBps.toNat := UInt64.toNat_sub_of_le _ _ hImMm
  have hSlipEq : floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat =
      coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat := by rw [coreMaxSlipNat, hSub]
  have hPadNat : (UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)))).toNat = _ :=
    Nat.mod_eq_of_lt H.cpb
  have hMdNat : (UInt64.ofNat (floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat)).toNat = _ :=
    Nat.mod_eq_of_lt H.mmb
  have hRsBound := rs_lt_u64
    (s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis))
    (s.readU64 (sPtr + AmmSlotOff.maxInvQty)) (s.readU64 (d + AmmOff.maxSkewBps))
  have hRsNat : (UInt64.ofNat (floorMulDiv _ _ _)).toNat = _ := Nat.mod_eq_of_lt hRsBound
  have hPok := H.hpx _ _ _ hPadNat hMdNat hRsNat
  refine ⟨t, run, mem, fillEq, pxEq ▸ hPok.2.2.2.1, pxEq ▸ hPok.2.2.2.2, ?_, hMag, hSt, hSeq⟩
  rw [pxEq]
  unfold quotedReducingExecPrice
  dsimp only
  rcases Bool.or_eq_true _ _ |>.mp H.hmode with hm1 | hm4
  · obtain rfl : mode = 1 := beq_iff_eq.mp hm1
    simp only [reducingBandValue, beq_self_eq_true, ↓reduceIte]
    exact hMode1 rfl
  · obtain rfl : mode = 4 := beq_iff_eq.mp hm4
    have hBound := (reducingBandValue_mode4_within_divergence (isBuyingB 4 takerIsLong) _ _ _ markP _
      (by rw [hMdNat, hSlipEq]
          exact hMdLt) (by rw [hMdNat]
                           exact H.mhb) hPok).2
    have hEqR : (UInt64.ofNat (floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat)).toNat =
        coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat := by
      rw [hMdNat, hSlipEq]
    rw [hEqR] at hBound
    exact hBound

/-! ### Part 2: Compiled Core off-mark reduce-only admission -/

/-- Exact `sideCapAndRedU64` when no ADL is active (`oiSide = rMktSide`) and `0 < qty ≤ rLeg ≤ rMktSide`. -/
theorem sideCapAndRedU64_noAdl_ok (oi rLeg qty : UInt64) (s : SvmState)
    (hq : 0 < qty.toNat) (hl : qty ≤ rLeg) (hm : rLeg ≤ oi) :
    sideCapAndRedU64 oi oi rLeg qty s = .ok qty s := by
  have hqLe : qty.toNat ≤ rLeg.toNat := UInt64.le_iff_toNat_le.mp hl
  have hrLe : rLeg.toNat ≤ oi.toNat := UInt64.le_iff_toNat_le.mp hm
  have ho : qty ≤ oi := UInt64.le_trans hl hm
  have hz : (0 : UInt64).toNat = 0 := rfl
  have hrPos : (0 : UInt64) < rLeg := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hoPos : (0 : UInt64) < oi := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hqPos : (0 : UInt64) < qty := UInt64.lt_iff_toNat_lt.mpr hq
  have hcap : (if qty < rLeg then qty else rLeg) = qty := by
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hl
  have hcap2 : (if rLeg < oi then rLeg else oi) = rLeg := by
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hm
  have hprop : proportionalRawRedU64 qty rLeg oi oi s = .ok qty s := by
    unfold proportionalRawRedU64
    have ho0 : (oi == 0) = false := beq_eq_false_iff_ne.mpr fun e => by
      subst e
      simp at hoPos
    simp [ho0, hcap]
  unfold sideCapAndRedU64
  have h1 : (decide (qty ≤ oi) && decide (rLeg > 0) && decide (oi > 0)) = true := by
    simp [ho, hrPos, hoPos]
  have h2 : (if qty == rLeg then rLeg else qty) = qty := by
    split
    · exact (beq_iff_eq.mp ‹_›).symm
    · rfl
  have hEnd : (decide (qty > 0) && decide (rLeg ≥ qty) && decide (oi ≥ qty)) = true := by
    simp [hqPos, hl, ho]
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, h1, ↓reduceIte, beq_self_eq_true,
    Pure.pure, SolanaM.pure, hcap2, decide_eq_true hl, hprop]
  rw [h2]
  simp only [hEnd, ↓reduceIte]
  rfl

/-- Exact `deriveAdlU64` when `oi ≤ raw` and `oi = raw` (no ADL). -/
theorem deriveAdlU64_eq_ok (oi : UInt64) (s : SvmState) :
    deriveAdlU64 oi oi s = .ok ADL_ONE s := by
  unfold deriveAdlU64
  simp

/-- Exact `legCloseCap` when `oi = raw` and `raw > 0`. -/
theorem legCloseCap_eq_ok (rem oi : UInt64) (ho : 0 < oi.toNat) (s : SvmState) :
    legCloseCap rem oi oi s = .ok rem s := by
  unfold legCloseCap
  have ho0 : (oi == 0) = false := beq_eq_false_iff_ne.mpr fun e => by
    subst e
    simp at ho
  simp [ho0]

/-- `syncLegMargins` forward existence on an open leg (`side ≠ SIDE_FLAT`, `rawBasis > 0`). -/
theorem syncLegMargins_act_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ t nM nI, syncLegMargins m p i curSlot s = .ok () t ∧ StackStep s t 40 ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨_, t, run, _⟩ := TypedLiqMode1Helpers.sync_act pf hi curSlot c room hs hr hF
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ :=
    syncLegMargins_spec pf hi curSlot s t c.rd c.rm c.rh c.rl room run
  exact ⟨t, nM, nI, run, TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s t room run,
    hnM, hnI, c.trans cs, hLF⟩

/-- Expected leg after `debitLegRaw` by `rawSub`. -/
def debitedLeg (L : Leg) (rawSub : UInt64) : Leg :=
  if L.rawBasis = rawSub then { L with rawBasis := 0, side := SIDE_FLAT }
  else { L with rawBasis := L.rawBasis - rawSub }

/-- Expected market after `debitLegRaw` by `rawSub` (`activeLegs` decrements iff full close). -/
def debitedMkt (M : Market) (L : Leg) (rawSub : UInt64) : Market :=
  if L.rawBasis = rawSub then { M with activeLegs := M.activeLegs - 1 } else M

/-- Forward existence for `debitLegRaw` covering BOTH full close (`rawSub = L.rawBasis`) and
    partial close (`rawSub < L.rawBasis`). -/
theorem debitLegRaw_reduce_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (rawSub curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (_hPos : 0 < rawSub.toNat) (hle : rawSub ≤ L.rawBasis)
    (hCnt : L.rawBasis = rawSub → 1 ≤ M.activeLegs.toNat)
    (hFullMm : L.rawBasis = rawSub →
      (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullIm : L.rawBasis = rawSub →
      (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFits : SyncFits (debitedLeg L rawSub) (debitedMkt M L rawSub) H) :
    ∃ t nM nI, debitLegRaw m p i rawSub curSlot s = .ok () t ∧ StackStep s t 40 ∧
      nM.toNat = newMarginNat (debitedLeg L rawSub) (debitedMkt M L rawSub) M.mmBps ∧
      nI.toNat = newMarginNat (debitedLeg L rawSub) (debitedMkt M L rawSub) M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D (debitedMkt M L rawSub)
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { debitedLeg L rawSub with
          cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
          lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, r1, sp1, c1⟩ := ctx_set_Leg_rawBasis f c (L.rawBasis - rawSub)
  by_cases hFull : L.rawBasis = rawSub
  · have hRem0 : L.rawBasis - rawSub = 0 := by rw [hFull, UInt64.sub_self]
    have hEqB : (L.rawBasis - rawSub == 0) = true := beq_iff_eq.mpr hRem0
    obtain ⟨s2, r2, sp2, c2⟩ := ctx_set_Leg_side f c1 SIDE_FLAT
    obtain ⟨_, s3, r3, sp3, c3⟩ := ctx_sub_Market_activeLegs f c2 1 (hCnt hFull)
    simp only [debitedLeg, debitedMkt, hFull, ↓reduceIte] at hFits ⊢
    obtain ⟨-, -, -, -, -, -, -, hlock, hcap⟩ := hFits
    have room3 := room.of_sp_eq (sp3.trans (sp2.trans sp1))
    obtain ⟨t, nM, nI, sync, spt, -, -, flat, ct, lf⟩ :=
      sync_run pf hi curSlot (by simpa [hRem0] using c3) room3 (Or.inl rfl)
        (by simpa using hFullMm hFull) (by simpa using hFullIm hFull) hlock hcap
    obtain ⟨rfl, rfl⟩ := flat rfl
    refine ⟨t, 0, 0, ?_, stackStep_of_sp_pre (sp3.trans (sp2.trans sp1))
      (stackStep_of_sp_eq_room spt room3),
      by simp [newMarginNat, effNat, marginAdlFloorNat],
      by simp [newMarginNat, effNat, marginAdlFloorNat], ct, lf⟩
    unfold debitLegRaw
    refine bind_step (fieldRun Leg.rawBasis c.rl) (bind_step r1 ?_)
    simp only [hEqB, ↓reduceIte]
    exact bind_step r2 (bind_step r3 sync)
  · have hRemPos : 0 < (L.rawBasis - rawSub).toNat := by
      have hne : L.rawBasis.toNat ≠ rawSub.toNat := fun h => hFull (UInt64.toNat_inj.mp h)
      rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hle)]
      have := UInt64.le_iff_toNat_le.mp hle
      omega
    have hRemNe : (L.rawBasis - rawSub == 0) = false := beq_eq_false_iff_ne.mpr fun e => by
      rw [e] at hRemPos
      simp at hRemPos
    simp only [debitedLeg, debitedMkt, hFull, ↓reduceIte] at hFits ⊢
    obtain ⟨t, nM, nI, sync, spt, hm, hi', ct, lf⟩ :=
      syncLegMargins_act_exists pf hi curSlot c1 (room.of_sp_eq sp1) hs hRemPos hFits
    refine ⟨t, nM, nI, ?_, stackStep_of_sp_pre sp1 spt, hm, hi', ct, lf⟩
    unfold debitLegRaw
    refine bind_step (fieldRun Leg.rawBasis c.rl) (bind_step r1 ?_)
    simp only [hRemNe, Bool.false_eq_true, ↓reduceIte]
    exact sync

/-- Frame transport across two disjoint portfolios inside `QuadFrame` (yielding a fresh `Ctx s1 s1`). -/
theorem quad_transport_other_pfl {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {iB : UInt64} (hiB : iB.toNat < 8)
    {s0 s1 : SvmState} {D D1 : Dex} {M M1 : Market} {HA : PortfolioHeader} {LA : Leg}
    {HB : PortfolioHeader} {LB : Leg} {iA : UInt64} (hiA : iA.toNat < 8)
    (cA : Ctx s0 s1 d m pA (legPtrAt pA iA) D1 M1 HA LA)
    (cB : Ctx s0 s0 d m pB (legPtrAt pB iB) D M HB LB) :
    Ctx s1 s1 d m pB (legPtrAt pB iB) D1 M1 HB LB :=
  TypedLiqMode1Exists.Ctx.foreign qf hiA hiB cA cB

/-- Pre-debit market state after bilateral OI/rawBasis decrement and ADL reset to `ADL_ONE`. -/
def baseRedMkt (M : Market) (qty : UInt64) : Market :=
  { M with oiLong := M.oiLong - qty, oiShort := M.oiShort - qty,
           rawBasisLong := M.rawBasisLong - qty, rawBasisShort := M.rawBasisShort - qty,
           adlLong := ADL_ONE, adlShort := ADL_ONE }

private theorem debitedMkt_preserves (M : Market) (L : Leg) (q : UInt64) :
    (debitedMkt M L q).mmBps = M.mmBps ∧ (debitedMkt M L q).imBps = M.imBps ∧
    (debitedMkt M L q).minMm = M.minMm ∧ (debitedMkt M L q).markPrice = M.markPrice ∧
    (debitedMkt M L q).lastOracleSlot = M.lastOracleSlot ∧
    (debitedMkt M L q).oiLong = M.oiLong ∧ (debitedMkt M L q).oiShort = M.oiShort ∧
    (debitedMkt M L q).rawBasisLong = M.rawBasisLong ∧
    (debitedMkt M L q).rawBasisShort = M.rawBasisShort := by
  unfold debitedMkt
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem op17Wall_quadL {d m pL pS : Ptr} {slotL : UInt64} (pfL : PFrame d m pL) (hiL : slotL.toNat < 8)
    {s0 s1 : SvmState} (h : MemStackOr s0 s1 (Op17Wall d m pL (legPtrAt pL slotL))) :
    MemStackOr s0 s1 (QuadWall d m pL pS) :=
  MemStackOr.weaken (fun _ hx => by
    rcases hx with hx | hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inl (hdr_pfl hx)))
    · exact Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl pfL hiL hx)))) h

private theorem op17Wall_quadR {d m pL pS : Ptr} {slotS : UInt64} (pfS : PFrame d m pS) (hiS : slotS.toNat < 8)
    {s0 s1 : SvmState} (h : MemStackOr s0 s1 (Op17Wall d m pS (legPtrAt pS slotS))) :
    MemStackOr s0 s1 (QuadWall d m pL pS) :=
  MemStackOr.weaken (fun _ hx => by
    rcases hx with hx | hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inr (hdr_pfl hx)))
    · exact Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl pfS hiS hx)))) h

private theorem bilateral_remCap_step {rem oi raw qty : UInt64} {s s' : SvmState}
    (hle : qty ≤ rem) (hOiEq : oi - qty = raw - qty) (hqRaw : qty ≤ raw)
    (hNoAdl : oi = raw) (hMkt : rem ≤ oi)
    {K : SolanaM Unit} (hK : K s = .ok () s') :
    (do
      if rem - qty > 0 then
        SolanaM.require ((← legCloseCap (rem - qty) (oi - qty) (raw - qty)) > 0) PErr.invalidParams
      K) s = .ok () s' := by
  by_cases h0 : rem - qty > 0
  · simp only [h0, ↓reduceIte]
    have h0n : 0 < (rem - qty).toNat := UInt64.lt_iff_toNat_lt.mp h0
    have hoiPos : 0 < (raw - qty).toNat := by
      have := UInt64.le_iff_toNat_le.mp hle
      have := UInt64.le_iff_toNat_le.mp hMkt
      rw [hNoAdl] at this
      rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hle)] at h0n
      rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hqRaw)]
      omega
    refine bind_step (by
      rw [hOiEq]
      exact legCloseCap_eq_ok _ _ hoiPos s) (bind_step (guard (decide_eq_true h0)) hK)
  · simpa only [h0, ↓reduceIte] using hK

/-- Forward step over one effective-reduction selection of `bilateralReduceCore`
    (`requirePosRemEff = true`, #236/#237) when the remainder `rem` is zero: it returns `red`. -/
theorem pick_red_zero {β : Type} {rem other oi raw red full : UInt64} {k : UInt64 → SolanaM β}
    {s t : SvmState} {r : β} (h0 : ¬ rem > 0) (hk : k red s = .ok r t) :
    ((do
      let v ←
        if true && rem > 0 then
          let cap ← legCloseCap rem oi raw
          if other > 0 then
            SolanaM.require (cap > 0) PErr.invalidParams
            pure red
          else if cap == 0 then
            pure full
          else
            pure red
        else
          pure red
      k v) : SolanaM β) s = .ok r t := by
  simp only [Bool.true_and, decide_eq_true_eq, h0, ↓reduceIte]
  exact (bind_ok_iff ..).mpr ⟨red, s, rfl, hk⟩

/-- Forward step over one effective-reduction selection of `bilateralReduceCore`
    (`requirePosRemEff = true`, #236/#237) when the remainder keeps a positive close cap:
    it returns the requested `red`. -/
theorem pick_red_pos {β : Type} {rem other oi raw red full c : UInt64} {k : UInt64 → SolanaM β}
    {s u t : SvmState} {r : β} (h0 : rem > 0) (hcap : legCloseCap rem oi raw s = .ok c u) (hc : 0 < c)
    (hk : k red u = .ok r t) :
    ((do
      let v ←
        if true && rem > 0 then
          let cap ← legCloseCap rem oi raw
          if other > 0 then
            SolanaM.require (cap > 0) PErr.invalidParams
            pure red
          else if cap == 0 then
            pure full
          else
            pure red
        else
          pure red
      k v) : SolanaM β) s = .ok r t := by
  simp only [Bool.true_and, decide_eq_true_eq, h0, ↓reduceIte]
  refine (bind_ok_iff ..).mpr ⟨c, u, hcap, ?_⟩
  by_cases ho : other > 0
  · simp only [ho, ↓reduceIte]
    exact (bind_ok_iff ..).mpr ⟨(), u, (require_ok_iff ..).mpr ⟨decide_eq_true hc, rfl⟩,
      (bind_ok_iff ..).mpr ⟨red, u, rfl, hk⟩⟩
  · have hc0 : (c == 0) = false := beq_eq_false_iff_ne.mpr (UInt64.pos_iff_ne_zero.mp hc)
    simp only [ho, hc0, Bool.false_eq_true, ↓reduceIte]
    exact (bind_ok_iff ..).mpr ⟨red, u, rfl, hk⟩

/-- No-ADL selection step: with `oi = raw` the remainder's close cap is the remainder itself. -/
private theorem bilateral_pick_step {rem other oi raw qty full : UInt64} {s s' : SvmState}
    (hle : qty ≤ rem) (hOiEq : oi - qty = raw - qty) (hqRaw : qty ≤ raw)
    (hNoAdl : oi = raw) (hMkt : rem ≤ oi)
    {K : UInt64 → SolanaM Unit} (hK : K qty s = .ok () s') :
    ((do
      let v ←
        if true && rem - qty > 0 then
          let cap ← legCloseCap (rem - qty) (oi - qty) (raw - qty)
          if other > 0 then
            SolanaM.require (cap > 0) PErr.invalidParams
            pure qty
          else if cap == 0 then
            pure full
          else
            pure qty
        else
          pure qty
      K v) : SolanaM Unit) s = .ok () s' := by
  by_cases h0 : rem - qty > 0
  · have h0n : 0 < (rem - qty).toNat := UInt64.lt_iff_toNat_lt.mp h0
    have hoiPos : 0 < (raw - qty).toNat := by
      have := UInt64.le_iff_toNat_le.mp hle
      have := UInt64.le_iff_toNat_le.mp hMkt
      rw [hNoAdl] at this
      rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hle)] at h0n
      rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hqRaw)]
      omega
    have hcap : legCloseCap (rem - qty) (oi - qty) (raw - qty) s = .ok (rem - qty) s := by
      rw [hOiEq]
      exact legCloseCap_eq_ok _ _ hoiPos s
    exact pick_red_pos h0 hcap h0 hK
  · exact pick_red_zero h0 hK

/-- `bilateralReduceCore` forward existence (with `requirePosRemEff = true`) when no ADL is active
    (`oiLong = rawBasisLong`, `oiShort = rawBasisShort`) and `0 < qty ≤ min rLegL rLegS`. -/
theorem bilateralReduceCore_noAdl_exists {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS : UInt64} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (qty curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {HL HS : PortfolioHeader} {LL LS : Leg}
    (cL : Ctx s0 s d m pL (legPtrAt pL slotL) D M HL LL)
    (cS : Ctx s0 s d m pS (legPtrAt pS slotS) D M HS LS)
    (room : MathSpecs.StackRoom s 80)
    (hsL : LL.side ≠ SIDE_FLAT) (hsS : LS.side ≠ SIDE_FLAT)
    (hNoAdlL : M.oiLong = M.rawBasisLong) (hNoAdlS : M.oiShort = M.rawBasisShort)
    (hq : 0 < qty.toNat) (hleL : qty ≤ LL.rawBasis) (hleS : qty ≤ LS.rawBasis)
    (hMktL : LL.rawBasis ≤ M.oiLong) (hMktS : LS.rawBasis ≤ M.oiShort)
    (hCntL : LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat)
    (hCntS : LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat)
    (hFullMmL : LL.rawBasis = qty →
      (if HL.totalMm ≥ LL.cachedMm then HL.totalMm - LL.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullImL : LL.rawBasis = qty →
      (if HL.totalIm ≥ LL.cachedIm then HL.totalIm - LL.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullMmS : LS.rawBasis = qty →
      (if HS.totalMm ≥ LS.cachedMm then HS.totalMm - LS.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFullImS : LS.rawBasis = qty →
      (if HS.totalIm ≥ LS.cachedIm then HS.totalIm - LS.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hFitsL : SyncFits (debitedLeg LL qty) (debitedMkt (baseRedMkt M qty) LL qty) HL)
    (hFitsS : SyncFits (debitedLeg LS qty) (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty) HS) :
    let M1 := baseRedMkt M qty
    let M2 := debitedMkt M1 LL qty
    let M3 := debitedMkt M2 LS qty
    let nML := UInt64.ofNat (newMarginNat (debitedLeg LL qty) M2 M.mmBps)
    let nIL := UInt64.ofNat (newMarginNat (debitedLeg LL qty) M2 M.imBps)
    let nMS := UInt64.ofNat (newMarginNat (debitedLeg LS qty) M3 M.mmBps)
    let nIS := UInt64.ofNat (newMarginNat (debitedLeg LS qty) M3 M.imBps)
    ∃ t, bilateralReduceCore m pL pS slotL slotS qty qty qty curSlot true s = .ok () t ∧
      StackStep s t 80 ∧
      MemStackOr s t (QuadWall d m pL pS) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL → Leg.read t (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS → Leg.read t (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
      Ctx t t d m pL (legPtrAt pL slotL) D M3
        { HL with totalMm := (if HL.totalMm ≥ LL.cachedMm then HL.totalMm - LL.cachedMm else 0) + nML
                  totalIm := (if HL.totalIm ≥ LL.cachedIm then HL.totalIm - LL.cachedIm else 0) + nIL
                  capital := (lockRebal LL.lockedMm nML HL.capital HL.totalLockedMm).2.1
                  totalLockedMm := (lockRebal LL.lockedMm nML HL.capital HL.totalLockedMm).2.2 }
        { debitedLeg LL qty with
          cachedMm := nML, cachedIm := nIL, lastRefreshSlot := curSlot, bankruptMark := 0,
          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
          lockedMm := (lockRebal LL.lockedMm nML HL.capital HL.totalLockedMm).1 } ∧
      Ctx t t d m pS (legPtrAt pS slotS) D M3
        { HS with totalMm := (if HS.totalMm ≥ LS.cachedMm then HS.totalMm - LS.cachedMm else 0) + nMS
                  totalIm := (if HS.totalIm ≥ LS.cachedIm then HS.totalIm - LS.cachedIm else 0) + nIS
                  capital := (lockRebal LS.lockedMm nMS HS.capital HS.totalLockedMm).2.1
                  totalLockedMm := (lockRebal LS.lockedMm nMS HS.capital HS.totalLockedMm).2.2 }
        { debitedLeg LS qty with
          cachedMm := nMS, cachedIm := nIS, lastRefreshSlot := curSlot, bankruptMark := 0,
          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
          lockedMm := (lockRebal LS.lockedMm nMS HS.capital HS.totalLockedMm).1 } := by
  have fL := qf.pfL.leg hiL
  have fS := qf.pfS.leg hiS
  have cL0 : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL := ⟨cL.rd, cL.rm, cL.rh, cL.rl, MemStackOr.refl _ _⟩
  have cS0 : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS := ⟨cS.rd, cS.rm, cS.rh, cS.rl, MemStackOr.refl _ _⟩
  have hqMktL : qty ≤ M.oiLong := UInt64.le_trans hleL hMktL
  have hqMktS : qty ≤ M.oiShort := UInt64.le_trans hleS hMktS
  have hqRawL : qty ≤ M.rawBasisLong := hNoAdlL ▸ hqMktL
  have hqRawS : qty ≤ M.rawBasisShort := hNoAdlS ▸ hqMktS
  have hqU : (0 : UInt64) < qty := UInt64.lt_iff_toNat_lt.mpr hq
  have hReq1 : (decide (qty ≤ M.oiLong) && decide (qty ≤ M.oiShort) && decide (qty > 0) && decide (qty > 0) &&
      decide (M.rawBasisLong ≥ qty) && decide (M.rawBasisShort ≥ qty)) = true := by
    simp [hqMktL, hqMktS, hqRawL, hqRawS, hqU]
  have hReq2 : (decide (LL.rawBasis ≥ qty) && decide (LS.rawBasis ≥ qty) &&
      decide (M.rawBasisLong ≥ LL.rawBasis) && decide (M.rawBasisShort ≥ LS.rawBasis)) = true := by
    simp [hleL, hleS, hNoAdlL ▸ hMktL, hNoAdlS ▸ hMktS]
  have hOiEqL : M.oiLong - qty = M.rawBasisLong - qty := by rw [hNoAdlL]
  have hOiEqS : M.oiShort - qty = M.rawBasisShort - qty := by rw [hNoAdlS]
  have hReq3 : (decide (M.oiLong - qty ≤ M.rawBasisLong - qty) &&
      decide (M.oiShort - qty ≤ M.rawBasisShort - qty)) = true := by
    simp [hOiEqL, hOiEqS]
  have hAdlL : deriveAdlU64 (M.oiLong - qty) (M.rawBasisLong - qty) s = .ok ADL_ONE s := by
    rw [hOiEqL]
    exact deriveAdlU64_eq_ok _ s
  have hAdlS : deriveAdlU64 (M.oiShort - qty) (M.rawBasisShort - qty) s = .ok ADL_ONE s := by
    rw [hOiEqS]
    exact deriveAdlU64_eq_ok _ s
  obtain ⟨s1, hs1, sp1, c1L⟩ := ctx_set_Market_oiLong fL cL0 (M.oiLong - qty)
  obtain ⟨s2, hs2, sp2, c2L⟩ := ctx_set_Market_oiShort fL c1L (M.oiShort - qty)
  obtain ⟨s3, hs3, sp3, c3L⟩ := ctx_set_Market_rawBasisLong fL c2L (M.rawBasisLong - qty)
  obtain ⟨s4, hs4, sp4, c4L⟩ := ctx_set_Market_rawBasisShort fL c3L (M.rawBasisShort - qty)
  obtain ⟨s5, hs5, sp5, c5L⟩ := ctx_set_Market_adlLong fL c4L ADL_ONE
  obtain ⟨s6, hs6, sp6, c6L⟩ := ctx_set_Market_adlShort fL c5L ADL_ONE
  have sp6Eq : s6.stackSp = s.stackSp := sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))
  have room6 : MathSpecs.StackRoom s6 40 := (room.mono (by omega)).of_sp_eq sp6Eq
  have c6L' : Ctx s s6 d m pL (legPtrAt pL slotL) D (baseRedMkt M qty) HL LL := c6L
  have hCntL' : LL.rawBasis = qty → 1 ≤ (baseRedMkt M qty).activeLegs.toNat := hCntL
  obtain ⟨s7, nML, nIL, hDebL, sp7, hnML, hnIL, c7L, _⟩ :=
    debitLegRaw_reduce_exists qf.pfL hiL qty curSlot c6L' room6 hsL hq hleL hCntL' hFullMmL hFullImL hFitsL
  have c7S : Ctx s7 s7 d m pS (legPtrAt pS slotS) D _ HS LS :=
    quad_transport_other_pfl qf hiS hiL c7L cS0
  have room7 : MathSpecs.StackRoom s7 40 := by
    have h1 := sp7.1
    have h2 := sp7.2
    rw [sp6Eq] at h1 h2
    exact ⟨by
      have := room.1
      omega, by
      have := room.2
      omega⟩
  have hM2p := debitedMkt_preserves (baseRedMkt M qty) LL qty
  have hM3p := debitedMkt_preserves (debitedMkt (baseRedMkt M qty) LL qty) LS qty
  have hBaseOr : (baseRedMkt M qty).lastOracleSlot = M.lastOracleSlot := rfl
  have hM2mm : (debitedMkt (baseRedMkt M qty) LL qty).mmBps = M.mmBps := hM2p.1
  have hM2im : (debitedMkt (baseRedMkt M qty) LL qty).imBps = M.imBps := hM2p.2.1
  have hM2min : (debitedMkt (baseRedMkt M qty) LL qty).minMm = M.minMm := hM2p.2.2.1
  have hM2or : (debitedMkt (baseRedMkt M qty) LL qty).lastOracleSlot = M.lastOracleSlot := hM2p.2.2.2.2.1
  have hM3mm : (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty).mmBps = M.mmBps := hM3p.1.trans hM2mm
  have hM3im : (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty).imBps = M.imBps := hM3p.2.1.trans hM2im
  have hCntS' : LS.rawBasis = qty → 1 ≤ (debitedMkt (baseRedMkt M qty) LL qty).activeLegs.toNat := by
    intro hEq
    have h0 := hCntS hEq
    unfold debitedMkt at h0 ⊢
    split
    all_goals simp_all [baseRedMkt]
  have hFullMmS' : LS.rawBasis = qty →
      (if HS.totalMm ≥ LS.cachedMm then HS.totalMm - LS.cachedMm else 0).toNat +
        (debitedMkt (baseRedMkt M qty) LL qty).minMm.toNat < 2 ^ 64 :=
    fun hEq => hM2min.symm ▸ hFullMmS hEq
  have hFullImS' : LS.rawBasis = qty →
      (if HS.totalIm ≥ LS.cachedIm then HS.totalIm - LS.cachedIm else 0).toNat +
        (debitedMkt (baseRedMkt M qty) LL qty).minMm.toNat < 2 ^ 64 :=
    fun hEq => hM2min.symm ▸ hFullImS hEq
  obtain ⟨s8, nMS, nIS, hDebS, sp8, hnMS, hnIS, c8S, _⟩ :=
    debitLegRaw_reduce_exists qf.pfS hiS qty curSlot c7S room7 hsS hq hleS hCntS' hFullMmS' hFullImS' hFitsS
  have c7L0 : Ctx s7 s7 d m pL (legPtrAt pL slotL) D _ _ _ :=
    ⟨c7L.rd, c7L.rm, c7L.rh, c7L.rl, MemStackOr.refl _ _⟩
  have c8L_mid : Ctx s8 s8 d m pL (legPtrAt pL slotL) D _ _ _ :=
    quad_transport_other_pfl qf.swap hiL hiS c8S c7L0
  have hW07 : MemStackOr s s7 (Op17Wall d m pL (legPtrAt pL slotL)) := op17_wall_of_ctx fL c7L
  have hW78 : MemStackOr s7 s8 (Op17Wall d m pS (legPtrAt pS slotS)) := op17_wall_of_ctx fS c8S
  have hWall78 : MemStackOr s s8 (QuadWall d m pL pS) :=
    (op17Wall_quadL qf.pfL hiL hW07).trans_same (op17Wall_quadR qf.pfS hiS hW78)
  have hSp8 : StackStep s s8 80 := by
    have h1 := sp7.1
    have h2 := sp7.2
    have h3 := sp8.1
    have h4 := sp8.2
    rw [sp6Eq] at h1 h2
    exact ⟨by omega, Nat.le_trans h4 h2⟩
  have hOtherL : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      Leg.read s8 (legPtrAt pL j) = Leg.read s (legPtrAt pL j) :=
    fun j hj hne => (foreign_leg qf.swap hiS hj hW78).trans (Ctx.other_leg qf.pfL hiL hj hne.symm c7L)
  have hOtherS : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      Leg.read s8 (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    fun j hj hne => (Ctx.other_leg qf.pfS hiS hj hne.symm c8S).trans (foreign_leg qf hiL hj hW07)
  have hTail : (do
      Market.set_oiLong m (M.oiLong - qty)
      Market.set_oiShort m (M.oiShort - qty)
      Market.set_rawBasisLong m (M.rawBasisLong - qty)
      Market.set_rawBasisShort m (M.rawBasisShort - qty)
      Market.set_adlLong m ADL_ONE
      Market.set_adlShort m ADL_ONE
      debitLegRaw m pL slotL qty curSlot
      debitLegRaw m pS slotS qty curSlot : SolanaM Unit) s = .ok () s8 :=
    bind_step hs1 (bind_step hs2 (bind_step hs3 (bind_step hs4
      (bind_step hs5 (bind_step hs6 (bind_step hDebL hDebS))))))
  have run : bilateralReduceCore m pL pS slotL slotS qty qty qty curSlot true s = .ok () s8 := by
    unfold bilateralReduceCore
    refine bind_step (fieldRun Market.oiLong cL.rm) (bind_step (fieldRun Market.oiShort cL.rm) ?_)
    refine bind_step (fieldRun Market.rawBasisLong cL.rm) (bind_step (fieldRun Market.rawBasisShort cL.rm) ?_)
    refine bind_step (guard hReq1)
      (bind_step (fieldRun Leg.rawBasis cL.rl) (bind_step (fieldRun Leg.rawBasis cS.rl) ?_))
    refine bind_step (guard hReq2) (bind_step (guard hReq3) ?_)
    refine bilateral_pick_step hleL hOiEqL hqRawL hNoAdlL hMktL ?_
    refine bilateral_pick_step hleS hOiEqS hqRawS hNoAdlS hMktS ?_
    exact bind_step (guard hReq3) (bind_step hAdlL (bind_step hAdlS hTail))
  have hNML_w : UInt64.ofNat (newMarginNat (debitedLeg LL qty)
      (debitedMkt (baseRedMkt M qty) LL qty) M.mmBps) = nML :=
    UInt64.toNat_inj.mp (by rw [← show (baseRedMkt M qty).mmBps = M.mmBps from rfl, ← hnML, UInt64.ofNat_toNat])
  have hNIL_w : UInt64.ofNat (newMarginNat (debitedLeg LL qty)
      (debitedMkt (baseRedMkt M qty) LL qty) M.imBps) = nIL :=
    UInt64.toNat_inj.mp (by rw [← show (baseRedMkt M qty).imBps = M.imBps from rfl, ← hnIL, UInt64.ofNat_toNat])
  have hNMS_w : UInt64.ofNat (newMarginNat (debitedLeg LS qty)
      (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty) M.mmBps) = nMS :=
    UInt64.toNat_inj.mp (by rw [← hM2mm, ← hnMS, UInt64.ofNat_toNat])
  have hNIS_w : UInt64.ofNat (newMarginNat (debitedLeg LS qty)
      (debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty) M.imBps) = nIS :=
    UInt64.toNat_inj.mp (by rw [← hM2im, ← hnIS, UInt64.ofNat_toNat])
  refine ⟨s8, run, hSp8, hWall78, hOtherL, hOtherS, ?_, ?_⟩
  · refine ⟨c8L_mid.rd, c8L_mid.rm, ?_, ?_, MemStackOr.refl _ _⟩
    · simpa only [hNML_w, hNIL_w] using c8L_mid.rh
    · simpa only [hNML_w, hNIL_w, hBaseOr] using c8L_mid.rl
  · refine ⟨c8S.rd, c8S.rm, ?_, ?_, MemStackOr.refl _ _⟩
    · simpa only [hNMS_w, hNIS_w, hM3mm, hM3im] using c8S.rh
    · simpa only [hNMS_w, hNIS_w, hM3mm, hM3im, hM2or] using c8S.rl

/-- Exact off-mark spread computed by `applyExecSpread`. -/
def execSpreadNat (qty execPrice markPrice : Nat) : Nat :=
  if execPrice = 0 ∨ execPrice = markPrice then 0
  else ceilMulDiv qty (absDiffNat execPrice markPrice) POS_SCALE.toNat

private theorem applyExecSpread_transfer {d m pP pR : Ptr} (qf : QuadFrame d m pP pR)
    {slotP slotR : UInt64} (hiP : slotP.toNat < 8) (hiR : slotR.toNat < 8)
    (sprVal : UInt64) {s sS : SvmState} {D : Dex} {M : Market} {HP HR : PortfolioHeader} {LP LR : Leg}
    (cP : Ctx s s d m pP (legPtrAt pP slotP) D M HP LP)
    (cR : Ctx s s d m pR (legPtrAt pR slotR) D M HR LR)
    (hCumMem : MemStackOr s sS (fun _ => False)) (hStepTot : StackStep s sS 16)
    (hPay : sprVal.toNat ≤ HP.capital.toNat) (hRecv : HR.capital.toNat + sprVal.toNat < 2 ^ 64) :
    ∃ s2,
      (do
        let capP ← PortfolioHeader.get_capital pP
        SolanaM.require (capP >= sprVal) PErr.insufficientFunds
        PortfolioHeader.set_capital pP (capP - sprVal)
        let _ ← PortfolioHeader.add_capital pR sprVal : SolanaM Unit) sS = .ok () s2 ∧
      StackStep s s2 16 ∧ MemStackOr s s2 (QuadWall d m pP pR) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pP j) = Leg.read s (legPtrAt pP j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt pR j) = Leg.read s (legPtrAt pR j)) ∧
      Ctx s2 s2 d m pP (legPtrAt pP slotP) D M { HP with capital := HP.capital - sprVal } LP ∧
      Ctx s2 s2 d m pR (legPtrAt pR slotR) D M { HR with capital := HR.capital + sprVal } LR := by
  have fP := qf.pfL.leg hiP
  have fR := qf.pfS.leg hiR
  have cSP := cP.stackOnly fP hCumMem
  have cSR := cR.stackOnly fR hCumMem
  obtain ⟨s1, hs1, sp1, c1P⟩ := ctx_set_PortfolioHeader_capital fP (⟨cSP.rd, cSP.rm, cSP.rh, cSP.rl,
    MemStackOr.refl _ _⟩ : Ctx sS sS ..) (HP.capital - sprVal)
  have c1R := quad_transport_other_pfl qf hiR hiP c1P
    (⟨cSR.rd, cSR.rm, cSR.rh, cSR.rl, MemStackOr.refl _ _⟩ : Ctx sS sS ..)
  obtain ⟨_, s2, hs2, sp2, c2R⟩ := ctx_add_PortfolioHeader_capital fR c1R sprVal hRecv
  have hW01 : MemStackOr s s1 (Op17Wall d m pP (legPtrAt pP slotP)) :=
    (MemStackOr.weaken (fun _ h => h.elim) hCumMem).trans_same (op17_wall_of_ctx fP c1P)
  have hW12 := op17_wall_of_ctx fR c2R
  have c2P := quad_transport_other_pfl qf.swap hiP hiR c2R
    (⟨c1P.rd, c1P.rm, c1P.rh, c1P.rl, MemStackOr.refl _ _⟩ : Ctx s1 s1 ..)
  refine ⟨s2, bind_step (fieldRun PortfolioHeader.capital cSP.rh)
    (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr hPay)))
      (bind_step hs1 (bind_step hs2 rfl))),
    stackStep_of_sp_eq hStepTot (sp2.trans sp1),
    (op17Wall_quadL qf.pfL hiP hW01).trans_same (op17Wall_quadR qf.pfS hiR hW12),
    fun j hj => by
      by_cases e : j = slotP
      · subst e
        exact c2P.rl.trans cP.rl.symm
      · exact (foreign_leg qf.swap hiR hj hW12).trans ((Ctx.other_leg qf.pfL hiP hj (Ne.symm e) c1P).trans
          (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCumMem fun _ _ h => h)),
    fun j hj => by
      by_cases e : j = slotR
      · subst e
        exact c2R.rl.trans cR.rl.symm
      · exact (Ctx.other_leg qf.pfS hiR hj (Ne.symm e) c2R).trans (foreign_leg qf hiP hj hW01),
    c2P, ⟨c2R.rd, c2R.rm, c2R.rh, c2R.rl, MemStackOr.refl _ _⟩⟩

private theorem applyExecSpread_clamp_step {d m pA lpA : Ptr} {D : Dex} {M : Market} {HA : PortfolioHeader}
    {LA : Leg} {s0 s : SvmState} (fA : Frame d m pA lpA) (cA : Ctx s0 s d m pA lpA D M HA LA)
    (execPrice : UInt64) (clamp : Bool) (room : MathSpecs.StackRoom s 16)
    (h0 : execPrice ≠ 0) (hm : execPrice ≠ M.markPrice)
    (hClamp : clamp = true → execPrice ≠ 0 → execPrice ≠ M.markPrice →
      M.mmBps ≤ M.imBps ∧
      floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat execPrice.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat)
    (hDiffNat : (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice).toNat =
      absDiffNat execPrice.toNat M.markPrice.toNat) :
    ∃ sC, StackStep s sC 8 ∧ MemStackOr s sC (fun _ => False) ∧ Market.read sC m = M ∧
      (∀ (K : SolanaM Unit) {t : SvmState}, K sC = .ok () t →
        (do if clamp = true then do
              let imBps ← Market.get_imBps m
              let mmBps ← Market.get_mmBps m
              let maxSlip ← LeanSVM.Math.mulDiv64 M.markPrice (imBps - mmBps) BPS_DEN
              let diff := if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice
              SolanaM.require (decide (diff ≤ maxSlip)) PErr.execPriceClamp
            K) s = .ok () t) := by
  by_cases hc : clamp = true
  · obtain ⟨hImMm, hSlipBnd, hDiffLe⟩ := hClamp hc h0 hm
    have hSub : (M.imBps - M.mmBps).toNat = M.imBps.toNat - M.mmBps.toNat := UInt64.toNat_sub_of_le _ _ hImMm
    obtain ⟨maxSlip, sC, hMul, hVal, _, hSt, hFr, _⟩ :=
      mulDiv64_succeeds_full M.markPrice (M.imBps - M.mmBps) BPS_DEN s (by decide) (hSub ▸ hSlipBnd)
        (room.mono (by omega))
    have hMem : MemStackOr s sC (fun _ => False) := fun x hx => hFr x (fun h => hx (Or.inl h))
    have hReq : decide ((if execPrice > M.markPrice then execPrice - M.markPrice
        else M.markPrice - execPrice) ≤ maxSlip) = true := by
      rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hDiffNat, hVal, hSub]
      exact hDiffLe
    refine ⟨sC, hSt, hMem, (Market.read_eq_of_memStackOr fA.vm hMem fun _ _ h => h).trans cA.rm,
      fun K t hK => by
        simp only [hc, ↓reduceIte]
        exact bind_step (fieldRun Market.imBps cA.rm) (bind_step (fieldRun Market.mmBps cA.rm)
          (bind_step hMul (bind_step (guard hReq) hK)))⟩
  · refine ⟨s, StackStep.refl s 8, MemStackOr.refl s _, cA.rm, fun K t hK => by
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hK⟩

/-- Constructive forward existence for `applyExecSpread m pA pB qty execPrice clamp`:
    when `clamp = true`, requires `|execPrice - markP| ≤ coreMaxSlipNat markP imBps mmBps`, and
    when `clamp = false`, no divergence guard is enforced.
    When `execPrice > markP`, `pA` pays `spread` to `pB`, and when `execPrice < markP`,
    `pB` pays `spread` to `pA`. -/
theorem applyExecSpread_exists {d m pA pB : Ptr} (qf : QuadFrame d m pA pB)
    {slotA slotB : UInt64} (hiA : slotA.toNat < 8) (hiB : slotB.toNat < 8)
    (qty execPrice : UInt64) (clamp : Bool) {s0 s : SvmState}
    {D : Dex} {M : Market} {HA HB : PortfolioHeader} {LA LB : Leg}
    (cA : Ctx s0 s d m pA (legPtrAt pA slotA) D M HA LA)
    (cB : Ctx s0 s d m pB (legPtrAt pB slotB) D M HB LB)
    (room : MathSpecs.StackRoom s 16)
    (hClamp : clamp = true → execPrice ≠ 0 → execPrice ≠ M.markPrice →
      M.mmBps ≤ M.imBps ∧
      floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat execPrice.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat)
    (hSprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64)
    (hPayA : execPrice ≠ 0 → execPrice > M.markPrice →
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤ HA.capital.toNat)
    (hRecvB : execPrice ≠ 0 → execPrice > M.markPrice →
      HB.capital.toNat + execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64)
    (hPayB : execPrice ≠ 0 → execPrice < M.markPrice →
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤ HB.capital.toNat)
    (hRecvA : execPrice ≠ 0 → execPrice < M.markPrice →
      HA.capital.toNat + execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64) :
    let sprW := UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat)
    let HA' := if execPrice = 0 ∨ execPrice = M.markPrice then HA
      else if execPrice > M.markPrice then { HA with capital := HA.capital - sprW }
      else { HA with capital := HA.capital + sprW }
    let HB' := if execPrice = 0 ∨ execPrice = M.markPrice then HB
      else if execPrice > M.markPrice then { HB with capital := HB.capital + sprW }
      else { HB with capital := HB.capital - sprW }
    ∃ t, applyExecSpread m pA pB qty execPrice clamp s = .ok () t ∧
      StackStep s t 16 ∧ MemStackOr s t (QuadWall d m pA pB) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pA j) = Leg.read s (legPtrAt pA j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt pB j) = Leg.read s (legPtrAt pB j)) ∧
      Ctx t t d m pA (legPtrAt pA slotA) D M HA' LA ∧
      Ctx t t d m pB (legPtrAt pB slotB) D M HB' LB := by
  have fA := qf.pfL.leg hiA
  have fB := qf.pfS.leg hiB
  have cA0 : Ctx s s d m pA (legPtrAt pA slotA) D M HA LA := ⟨cA.rd, cA.rm, cA.rh, cA.rl, MemStackOr.refl _ _⟩
  have cB0 : Ctx s s d m pB (legPtrAt pB slotB) D M HB LB := ⟨cB.rd, cB.rm, cB.rh, cB.rl, MemStackOr.refl _ _⟩
  by_cases h0 : execPrice = 0
  · have hRun0 : applyExecSpread m pA pB qty execPrice clamp s = .ok () s := by
      unfold applyExecSpread
      simp [h0]
    refine ⟨s, hRun0, StackStep.refl s 16, MemStackOr.refl s _, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · simp [h0]
      exact cA0
    · simp [h0]
      exact cB0
  by_cases hm : execPrice = M.markPrice
  · have h0n : ¬ (execPrice == 0) = true := by simp [h0]
    have hRunM : applyExecSpread m pA pB qty execPrice clamp s = .ok () s := by
      unfold applyExecSpread
      refine (congrFun (ite_eq_right h0n) s).trans (bind_step (fieldRun Market.markPrice cA.rm) ?_)
      simp [beq_iff_eq.mpr hm]
    refine ⟨s, hRunM, StackStep.refl s 16, MemStackOr.refl s _, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · simp [hm]
      exact cA0
    · simp [hm]
      exact cB0
  have h0n : ¬ (execPrice == 0) = true := by simp [h0]
  have hmn : ¬ (execPrice == M.markPrice) = true := by simp [hm]
  have hDiffNat : (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice).toNat =
      absDiffNat execPrice.toNat M.markPrice.toNat := by
    unfold absDiffNat
    by_cases hgt : execPrice > M.markPrice
    · have hgtN := UInt64.lt_iff_toNat_lt.mp hgt
      simp only [hgt, hgtN, ↓reduceIte]
      exact MathAuto.toNat_sub_eq (Nat.le_of_lt hgtN)
    · have hleN := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hgt)
      have hneN : execPrice.toNat ≠ M.markPrice.toNat := fun e => hm (UInt64.toNat_inj.mp e)
      simp only [hgt, show ¬ (execPrice.toNat > M.markPrice.toNat) by omega, ↓reduceIte]
      exact MathAuto.toNat_sub_eq hleN
  obtain ⟨sC, hCst, hCmem, hCm, hCbind⟩ := applyExecSpread_clamp_step fA cA0 execPrice clamp room h0 hm hClamp hDiffNat
  have hSprEq : ceilMulDiv qty.toNat
      (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice).toNat
      POS_SCALE.toNat = execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat := by
    unfold execSpreadNat
    have h0n' : execPrice.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have hmn' : execPrice.toNat ≠ M.markPrice.toNat := fun e => hm (UInt64.toNat_inj.mp e)
    simp only [h0n', hmn', or_self, ↓reduceIte, hDiffNat]
  obtain ⟨sprVal, sS, hSprRun, hSprVal, _, hSst, hSfr, _⟩ :=
    mulDiv64Ceil_succeeds_full qty
      (if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice)
      POS_SCALE sC (by decide) (by
        change ceilMulDiv .. < 2 ^ 64
        rwa [hSprEq]) (hCst.room_after (room.mono (by omega)))
  have hCumMem : MemStackOr s sS (fun _ => False) := hCmem.trans_same fun x hx => hSfr x (fun h => hx (Or.inl h))
  have hSpWord := u64_eq_ofNat_of_lt (hSprVal.trans hSprEq) hSprBound
  have hSpNat : sprVal.toNat = execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat := by
    rw [hSpWord]
    exact UInt64.toNat_ofNat_of_lt hSprBound
  have hStepTot : StackStep s sS 16 :=
    ⟨by have := (hCst.trans hSst).1
        omega, (hCst.trans hSst).2⟩
  have hWrap {t : SvmState} (hTx : (if sprVal > 0 then if execPrice > M.markPrice then do
        let capP ← PortfolioHeader.get_capital pA
        SolanaM.require (capP >= sprVal) PErr.insufficientFunds
        PortfolioHeader.set_capital pA (capP - sprVal)
        let _ ← PortfolioHeader.add_capital pB sprVal
      else do
        let capP ← PortfolioHeader.get_capital pB
        SolanaM.require (capP >= sprVal) PErr.insufficientFunds
        PortfolioHeader.set_capital pB (capP - sprVal)
        let _ ← PortfolioHeader.add_capital pA sprVal
      else pure ()) sS = .ok () t) :
      applyExecSpread m pA pB qty execPrice clamp s = .ok () t := by
    unfold applyExecSpread
    refine (congrFun (ite_eq_right h0n) s).trans (bind_step (fieldRun Market.markPrice cA.rm) ?_)
    exact (congrFun (ite_eq_right hmn) s).trans (hCbind _ (bind_step hSprRun hTx))
  by_cases hPosSp : sprVal > 0
  · by_cases hGt : execPrice > M.markPrice
    · obtain ⟨s2, hTx, hStep2, hWall, hLA2, hLB2, c2A, c2B⟩ := applyExecSpread_transfer qf hiA hiB sprVal cA0 cB0
        hCumMem hStepTot (hSpNat ▸ hPayA h0 hGt) (hSpNat ▸ hRecvB h0 hGt)
      refine ⟨s2, hWrap (by simpa only [hPosSp, hGt, ↓reduceIte] using hTx), hStep2, hWall, hLA2, hLB2,
        by simpa only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord] using c2A,
        by simpa only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord] using c2B⟩
    · have hLt : execPrice < M.markPrice := by
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hGt)
        have hne : execPrice.toNat ≠ M.markPrice.toNat := fun e => hm (UInt64.toNat_inj.mp e)
        exact UInt64.lt_iff_toNat_lt.mpr (by omega)
      obtain ⟨s2, hTx, hStep2, hWall, hLB2, hLA2, c2B, c2A⟩ := applyExecSpread_transfer qf.swap hiB hiA sprVal cB0 cA0
        hCumMem hStepTot (hSpNat ▸ hPayB h0 hLt) (hSpNat ▸ hRecvA h0 hLt)
      refine ⟨s2, hWrap (by simpa only [hPosSp, hGt, ↓reduceIte] using hTx), hStep2,
        MemStackOr.weaken (fun _ h => by
          rcases h with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))) hWall, hLA2, hLB2,
        by simpa only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord] using c2A,
        by simpa only [h0, hm, or_self, ↓reduceIte, hGt, ← hSpWord] using c2B⟩
  · have hsp0 : sprVal = 0 := UInt64.toNat_inj.mp (by
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPosSp)
      have h0n : (0 : UInt64).toNat = 0 := rfl
      omega)
    have cSA := cA0.stackOnly fA hCumMem
    have cSB := cB0.stackOnly fB hCumMem
    refine ⟨sS, hWrap (by simp only [hPosSp, ↓reduceIte]
                          rfl),
      hStepTot, MemStackOr.weaken (fun _ h => h.elim) hCumMem,
      fun j hj => Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCumMem fun _ _ h => h,
      fun j hj => Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCumMem fun _ _ h => h,
      by simp only [h0, hm, or_self, ↓reduceIte, ← hSpWord, hsp0]
         split
         all_goals exact ⟨cSA.rd, cSA.rm, by simpa using cSA.rh, cSA.rl, MemStackOr.refl _ _⟩,
      by simp only [h0, hm, or_self, ↓reduceIte, ← hSpWord, hsp0]
         split
         all_goals exact ⟨cSB.rd, cSB.rm, by simpa using cSB.rh, cSB.rl, MemStackOr.refl _ _⟩⟩

/-- On a full close of a single-leg portfolio (`totalIm = 0`, all legs inactive or flat),
    `requirePortfolioIm` succeeds unconditionally as long as `capital + totalLockedMm < 2 ^ 64`,
    with ZERO `supplied` market check and ZERO pre-trade IM/minMm requirement! -/
theorem requirePortfolioIm_full_close_single_exists {d m p : Ptr} (_pf : PFrame d m p)
    {k : UInt64} (_hk : k.toNat < 8) (ctx cur : Ptr) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p k) D M H L)
    (hAll : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)
    (hIm0 : H.totalIm = 0) (hFit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    requirePortfolioIm p ctx cur s = .ok () s := by
  have hLoop := checkAllLegsLockedLoop_skip p ctx cur 0 s (fun j _ hj => hAll j hj)
  unfold requirePortfolioIm
  refine bind_step hLoop (bind_step (fieldRun PortfolioHeader.capital c.rh)
    (bind_step (fieldRun PortfolioHeader.totalLockedMm c.rh)
    (bind_step (checkedAdd64_succeeds _ _ s hFit)
    (bind_step (fieldRun PortfolioHeader.totalIm c.rh) (guard ?_)))))
  rw [hIm0]
  simp

/-- Honest, exact post-spread IM / solvency gate for the paying side of a `mode = 1`
    off-mark reduce-only trade (`execPrice > markP` → Short buyer `pS` pays,
    `execPrice < markP` → Long seller `pL` pays). Notice the receiving side has NO `ImGate`! -/
structure PayingImGate (d m p : Ptr) (slot : UInt64) (freshCtx curSlot : Ptr) (sAfterSpread : SvmState)
    (H' : PortfolioHeader) (L' : Leg) : Prop where
  otherFlat : ∀ j : UInt64, j.toNat < 8 → j ≠ slot →
    (Leg.read sAfterSpread (legPtrAt p j)).active = 0 ∨
    (Leg.read sAfterSpread (legPtrAt p j)).side = SIDE_FLAT
  fitCap : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64
  coverOrFull : (L'.side = SIDE_FLAT ∧ H'.totalIm = 0) ∨
    (L'.active ≠ 0 ∧ L'.side ≠ SIDE_FLAT ∧ L'.lastRefreshSlot = curSlot ∧
      L'.bankruptMark = 0 ∧ L'.cachedMm.toNat ≤ L'.lockedMm.toNat ∧
      H'.totalIm.toNat ≤ H'.capital.toNat + H'.totalLockedMm.toNat ∧
      ∃ sup : SuppliedLiveLeg p (legPtrAt p slot) freshCtx curSlot sAfterSpread,
        L'.cachedIm.toNat = newMarginNat L' (Market.read sAfterSpread (AccountView.dataPtr sup.market))
          (Market.read sAfterSpread (AccountView.dataPtr sup.market)).imBps)

/-- Discharge `requirePortfolioIm` from `PayingImGate`. -/
theorem requirePortfolioIm_of_payingGate {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    (freshCtx curSlot : Ptr) {s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s d m p (legPtrAt p slot) D M H L)
    (room : MathSpecs.StackRoom s 40) (hNz : freshCtx ≠ 0)
    (hGate : PayingImGate d m p slot freshCtx curSlot s H L) :
    ∃ t, requirePortfolioIm p freshCtx curSlot s = .ok () t ∧
      StackStep s t 40 ∧ MemStackOr s t (fun _ => False) := by
  rcases hGate.coverOrFull with ⟨hFlat, hIm0⟩ | ⟨hAct, hOpen, hStamp, hBk, hLock, hCover, sup, hImEq⟩
  · have hAll : ∀ j : UInt64, j.toNat < 8 →
        (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT := by
      intro j hj
      by_cases e : j = slot
      · subst e
        exact Or.inr (c.rl ▸ hFlat)
      · exact hGate.otherFlat j hj e
    exact ⟨s, requirePortfolioIm_full_close_single_exists pf hi freshCtx curSlot c hAll hIm0 hGate.fitCap,
      StackStep.refl s 40, MemStackOr.refl s _⟩
  · obtain ⟨u, verify, step⟩ := verifyLegMktFresh_locked_exists sup room (by
      rw [c.rl]
      exact hImEq)
    have f := pf.leg hi
    have cu := c.stackOnly f step.2.1
    have same (j : UInt64) (hj : j.toNat < 8) : Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
      by_cases e : j = slot
      · subst e
        exact cu.rl.trans c.rl.symm
      · exact (Ctx.other_leg pf hi hj (Ne.symm e) cu).trans (Ctx.other_leg pf hi hj (Ne.symm e) c).symm
    have hLoop := checkAllLegsLockedLoop_single p freshCtx curSlot slot 0 hi s u (Nat.zero_le _) hNz
      (fun j _ hj ne => hGate.otherFlat j hj ne) same (c.rl ▸ hAct) (c.rl ▸ hOpen) (c.rl ▸ hStamp)
      (c.rl ▸ hBk) (c.rl ▸ hLock) verify
    refine ⟨u, ?_, step.1, step.2.1⟩
    unfold requirePortfolioIm
    refine bind_step hLoop (bind_step (fieldRun PortfolioHeader.capital cu.rh)
      (bind_step (fieldRun PortfolioHeader.totalLockedMm cu.rh)
      (bind_step (checkedAdd64_succeeds _ _ u hGate.fitCap)
      (bind_step (fieldRun PortfolioHeader.totalIm cu.rh) (guard ?_)))))
    simpa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt hGate.fitCap] using hCover

/-- Portfolio header after `settleAndRefreshLeg` on an already-settled leg (`entryK = kSide, posPnl = 0`). -/
def settledHdr (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  let nM := UInt64.ofNat (newMarginNat L M M.mmBps)
  let nI := UInt64.ofNat (newMarginNat L M M.imBps)
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }

/-- Leg after `settleAndRefreshLeg` on an already-settled leg. -/
def settledLeg (H : PortfolioHeader) (L : Leg) (M : Market) (curSlot : UInt64) : Leg :=
  let nM := UInt64.ofNat (newMarginNat L M M.mmBps)
  let nI := UInt64.ofNat (newMarginNat L M M.imBps)
  { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
           postOracle := (if M.lastOracleSlot == curSlot then 1 else 0),
           lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }

/-- Market after `bilateralReduceCore` with no ADL on both sides. -/
def reducedMkt (M : Market) (LL LS : Leg) (qty : UInt64) : Market :=
  debitedMkt (debitedMkt (baseRedMkt M qty) LL qty) LS qty

/-- Portfolio header after `bilateralReduceCore` (`debitLegRaw`) on a leg `L`. -/
def reducedHdr (H : PortfolioHeader) (L : Leg) (M_after : Market) (qty : UInt64) : PortfolioHeader :=
  let L' := debitedLeg L qty
  let nM := UInt64.ofNat (newMarginNat L' M_after M_after.mmBps)
  let nI := UInt64.ofNat (newMarginNat L' M_after M_after.imBps)
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }

/-- Leg after `bilateralReduceCore` (`debitLegRaw`). -/
def reducedLeg (H : PortfolioHeader) (L : Leg) (M_after : Market) (qty curSlot : UInt64) : Leg :=
  let L' := debitedLeg L qty
  let nM := UInt64.ofNat (newMarginNat L' M_after M_after.mmBps)
  let nI := UInt64.ofNat (newMarginNat L' M_after M_after.imBps)
  { L' with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
            postOracle := (if M_after.lastOracleSlot == curSlot then 1 else 0),
            lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }

/-- `findLegLoop` depends only on the `active` and `marketId` bytes of `p`. -/
theorem findLegLoop_of_mem_agree {d m : Ptr} (pf : PFrame d m p) (mid idx : UInt64) {s t : SvmState}
    (hMem : ∀ x, inSpan p PflOff.size x → t.mem x = s.mem x)
    {r : UInt64} (h : findLegLoop p mid idx s = .ok r s) :
    findLegLoop p mid idx t = .ok r t := by
  induction idx using Core.Kernels.findLegLoop.induct p with
  | case1 idx hi =>
    rw [Core.Kernels.findLegLoop, dite_eq_left hi] at h ⊢
    obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp h
    rfl
  | case2 idx hi ih =>
    rw [Core.Kernels.findLegLoop, dite_eq_right hi] at h ⊢
    have hlt : idx.toNat < 8 := Nat.lt_of_not_le fun hge => hi (UInt64.le_iff_toNat_le.mpr hge)
    have hLeg := Leg.read_eq_of_mem_agree (pf.leg hlt).vl fun x hx =>
      (hMem x (legPtrAt_inSpan_pfl pf hlt hx)).symm
    have hAct : t.readU8 (legPtrAt p idx + Leg.activeOff) = s.readU8 (legPtrAt p idx + Leg.activeOff) :=
      congrArg Leg.active hLeg
    have hMid : t.readU64 (legPtrAt p idx + Leg.marketIdOff) = s.readU64 (legPtrAt p idx + Leg.marketIdOff) :=
      congrArg Leg.marketId hLeg
    have hGetActT : Leg.get_active (legPtrAt p idx) t = .ok (s.readU8 (legPtrAt p idx + Leg.activeOff)) t := by
      have h0 : t.readU8 (legPtrAt p idx) = s.readU8 (legPtrAt p idx) := by simpa [Leg.activeOff] using hAct
      unfold Leg.get_active loadU8 rawLoadU8
      simp [Leg.activeOff, h0]
    have hGetMidT : Leg.get_marketId (legPtrAt p idx) t =
        .ok (s.readU64 (legPtrAt p idx + Leg.marketIdOff)) t := by
      unfold Leg.get_marketId loadU64 rawLoadU64
      simp [hMid]
    obtain ⟨act, s1, hActS, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hAct1, hS1⟩ : act = s.readU8 (legPtrAt p idx + Leg.activeOff) ∧ s1 = s := by
      unfold Leg.get_active loadU8 rawLoadU8 at hActS
      exact (pure_ok_iff ..).mp hActS
    rw [hAct1, hS1] at h
    refine bind_step hGetActT ?_
    by_cases hA : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true
    · simp only [hA, ↓reduceIte] at h ⊢
      obtain ⟨lmid, s2, hMidS, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hMid1, hS2⟩ : lmid = s.readU64 (legPtrAt p idx + Leg.marketIdOff) ∧ s2 = s := by
        unfold Leg.get_marketId loadU64 rawLoadU64 at hMidS
        exact (pure_ok_iff ..).mp hMidS
      rw [hMid1, hS2] at h
      refine bind_step hGetMidT ?_
      by_cases hM : (s.readU64 (legPtrAt p idx + Leg.marketIdOff) == mid) = true
      · simp only [hM, ↓reduceIte] at h ⊢
        obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp h
        rfl
      · simp only [hM, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih h
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h

/-- `settleAndRefreshLeg` forward existence on a settled open leg (`entryK = kSide, posPnl = 0`)
    for ANY market status (`STATUS_ACTIVE` or `STATUS_WINDDOWN`). -/
theorem settleAndRefreshLeg_settled_anyStatus {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) (ab : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 40)
    (side : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT) (raw : 0 < L.rawBasis.toNat)
    (entry : L.entryK = kSideOf L M) (pnl : L.posPnl = 0) (fits : SyncFits L M H) :
    ∃ t : SvmState, ∃ nM nI : UInt64, settleAndRefreshLeg d m p i curSlot ab s = .ok 0 t ∧
      StackStep s t 40 ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D M (settledHdr H L M) (settledLeg H L M curSlot) := by
  have openSide : L.side ≠ SIDE_FLAT := by
    rcases side with h | h
    · simp [h, SIDE_LONG, SIDE_FLAT]
    · simp [h, SIDE_SHORT, SIDE_FLAT]
  have f := pf.leg hi
  obtain ⟨a, putEntry, spa, ca⟩ := ctx_set_Leg_entryK f c L.entryK
  obtain ⟨b, putPnl, spb, cb⟩ := ctx_set_Leg_posPnl f (by simpa using ca : Ctx s0 a ..) L.posPnl
  obtain ⟨t, nM, nI, sync, spt, mm, im, ct, _⟩ :=
    syncLegMargins_act_exists pf hi curSlot (by simpa using cb : Ctx s0 b ..) (room.of_sp_eq (spb.trans spa))
      openSide raw fits
  refine ⟨t, nM, nI, ?_, stackStep_of_sp_pre (spb.trans spa) spt, mm, im, ?_⟩
  · unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro openSide raw)]
    have k := TypedMultiMarketOutageExit.load_sideSel s m L.side Market.kLongOff Market.kShortOff
      M.kLong M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)
    rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = L.entryK from by
      simpa [TypedGeneralLiveness.kSideOf] using entry.symm] at k
    refine bind_step k (bind_step (fieldRun Leg.entryK c.rl) ?_)
    simp only [UInt64.lt_irrefl, ↓reduceIte]
    refine bind_step putEntry ?_
    rw [pnl] at putPnl ⊢
    exact bind_step (rfl : realizeWinnerPnl d m p 0 a = .ok 0 a) (bind_step putPnl (bind_step sync rfl))
  · unfold settledHdr settledLeg
    rw [u64_ofNat_eq_of_eq mm, u64_ofNat_eq_of_eq im]
    exact ct

theorem wspan_capital_pfl {p x : Ptr} (v : SpanValid p PflOff.size)
    (h : SymExec.WSpan (p + PortfolioHeader.capitalOff) 8 x) : inSpan p PflOff.size x :=
  (SymExec.WSpan.iff_inSpan (len := PflOff.size) (by
    have := v.2
    omega)).mp ((SymExec.WSpan.of_shift h).mono (by decide))

theorem applyExecSpread_belowSp {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {qty execPrice : UInt64}
    {clamp : Bool} {s t : SvmState} (room : StackRoom s 16)
    (run : applyExecSpread m pA pB qty execPrice clamp s = .ok () t) :
    AccountFrameAuto.StepFrame (QuadWall d m pA pB) 16 s t := by
  have vm := qf.pfL.vm
  have vA := qf.pfL.vp
  have vB := qf.pfS.vp
  unfold applyExecSpread at run
  svm_symexec +split run using []
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose
  all_goals intro x hx
  all_goals first
    | exact Or.inr (Or.inr (Or.inl (wspan_capital_pfl vA hx)))
    | exact Or.inr (Or.inr (Or.inr (wspan_capital_pfl vB hx)))


theorem wspan_off {p x c sz : Ptr} (v : SpanValid p sz) (hc : c.toNat + 8 ≤ sz.toNat)
    (h : SymExec.WSpan (p + c) 8 x) : inSpan p sz x :=
  (SymExec.WSpan.iff_inSpan (len := sz) (by
    have := v.2
    omega)).mp ((SymExec.WSpan.of_shift h).mono hc)

theorem debitLegRaw_belowSp {d m p : Ptr} (pf : PFrame d m p) {i raw cur : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} (room : StackRoom s 40)
    (run : debitLegRaw m p i raw cur s = .ok () t) :
    SymExec.SymFrame (fun x => inSpan m Market.size x ∨ inSpan p PflOff.size x) s t ∧ StackStep s t 40 :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp
    (Percolator.Verify.TypedKernelInvPfl.rawLeg_frame (side := none) pf hi room run)


theorem bilateralReduceCore_belowSp {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {slotL slotS qty redL redS curSlot : UInt64} {req : Bool} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    {s t : SvmState} (room : StackRoom s 112)
    (run : bilateralReduceCore m pL pS slotL slotS qty redL redS curSlot req s = .ok () t) :
    AccountFrameAuto.StepFrame (QuadWall d m pL pS) 112 s t := by
  have vm := qf.pfL.vm
  have vA := qf.pfL.vp
  have vB := qf.pfS.vp
  unfold bilateralReduceCore at run
  have pfL := qf.pfL
  have pfS := qf.pfS
  svm_symexec +split run using [deriveAdl_frame, Percolator.Verify.TypedKernelInvPfl.closeCap_frame,
    debitLegRaw_belowSp]
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose
  all_goals first
    | exact fun x hx => Or.inr (Or.inl (wspan_off vm (by decide) hx))
    | exact fun x hx => Or.inr (Or.inl hx)
    | exact fun x hx => Or.inr (Or.inr (Or.inl hx))
    | exact fun x hx => Or.inr (Or.inr (Or.inr hx))


theorem getClockSlot_belowSp {s t : SvmState} {r : UInt64} (room : StackRoom s 41)
    (run : LeanSVM.getClockSlot s = .ok r t) :
    HandlerAuto.MemBelowSpOr s t (fun _ => False) ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  have hRoom := room.1
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hRoom)
  have hNe : s.stackSp - 40 ≠ 0 := fun h => by
    have h0 := congrArg UInt64.toNat h
    rw [hSub] at h0
    simp only [UInt64.toNat_zero] at h0
    omega
  obtain ⟨-, hsp, hmem⟩ := getClockSlot_ok_spec r s t (by omega) hNe run
  refine ⟨fun x hx => hmem x fun hIn => hx (Or.inl ?_), by
    rw [hsp, hSub]
    omega⟩
  have := hIn.2
  rw [hSub, h40] at this
  omega

theorem wall_of_triL {d m pL pS x : Ptr} (h : inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem wall_of_triS {d m pL pS x : Ptr} (h : inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pS PflOff.size x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

theorem wall_swap {d m pL pS x : Ptr} (h : QuadWall d m pS pL x) : QuadWall d m pL pS x := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))


/-- All inputs for compiled `Core.Kernels.tradeCore` (`reqMode = 1`) or
    `Core.Kernels.tradeNettedCore` (`reqMode = 4` reducing) at an off-mark execution price. -/
structure OffMarkHyps (needRoom : Nat) (reqMode : UInt8) (d m pL pS args : Ptr) (s : SvmState) where
  D : Dex
  M : Market
  HL : PortfolioHeader
  HS : PortfolioHeader
  LL : Leg
  LS : Leg
  slotL : UInt64
  slotS : UInt64
  mktKey : Ptr
  qty : UInt64
  execPrice : UInt64
  freshCtx : Ptr
  allowWide : UInt8
  hiL : slotL.toNat < 8
  hiS : slotS.toNat < 8
  room : MathSpecs.StackRoom s needRoom
  align : s.stackSp.toNat % 8 = 0
  modeRead : reqMode = 1 → s.readU8 (args + TradeArgs.modeOff) = 1
  argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
    s.readU8 (args + TradeArgs.allowWideCloseOff) = allowWide ∧
    s.readU64 (args + TradeArgs.qtyOff) = qty ∧
    s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
    s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx
  cL : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL
  cS : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS
  statusOk : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  findL : findLegLoop pL M.marketId 0 s = .ok slotL s
  findS : findLegLoop pS M.marketId 0 s = .ok slotS s
  mktKeyL : LL.market = readPubkey s mktKey
  mktKeyS : LS.market = readPubkey s mktKey
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  actL : LL.active ≠ 0
  actS : LS.active ≠ 0
  sideL : LL.side = SIDE_LONG
  sideS : LS.side = SIDE_SHORT
  entryL : LL.entryK = kSideOf LL M
  entryS : LS.entryK = kSideOf LS M
  pnlL : LL.posPnl = 0
  pnlS : LS.posPnl = 0
  noAdlL : M.oiLong = M.rawBasisLong
  noAdlS : M.oiShort = M.rawBasisShort
  qtyPos : 0 < qty.toNat
  leL : qty ≤ LL.rawBasis
  leS : qty ≤ LS.rawBasis
  mktL : LL.rawBasis ≤ M.oiLong
  mktS : LS.rawBasis ≤ M.oiShort
  cntL : LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat
  cntS : LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullMmS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fullImS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  fitsRedL : SyncFits (debitedLeg (settledLeg HL LL M s.slot) qty)
    (debitedMkt (baseRedMkt M qty) (settledLeg HL LL M s.slot) qty) (settledHdr HL LL M)
  fitsRedS : SyncFits (debitedLeg (settledLeg HS LS M s.slot) qty)
    (reducedMkt M LL LS qty) (settledHdr HS LS M)
  clampOk : allowWide = 0 → execPrice ≠ 0 → execPrice ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat execPrice.toNat M.markPrice.toNat ≤ coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvL : execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat
  recvS : execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  otherFlatL : execPrice ≠ 0 → execPrice < M.markPrice →
    ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      (Leg.read s (legPtrAt pL j)).active = 0 ∨ (Leg.read s (legPtrAt pL j)).side = SIDE_FLAT
  otherFlatS : execPrice ≠ 0 → execPrice > M.markPrice →
    ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      (Leg.read s (legPtrAt pS j)).active = 0 ∨ (Leg.read s (legPtrAt pS j)).side = SIDE_FLAT
  freshNz : execPrice ≠ 0 → execPrice ≠ M.markPrice → freshCtx ≠ 0
  singleImL : execPrice ≠ 0 → execPrice < M.markPrice → LL.rawBasis = qty → HL.totalIm ≤ LL.cachedIm
  singleImS : execPrice ≠ 0 → execPrice > M.markPrice → LS.rawBasis = qty → HS.totalIm ≤ LS.cachedIm
  fitCapFullL : execPrice ≠ 0 → execPrice < M.markPrice → LL.rawBasis = qty →
    let HL' := reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty
    (HL'.capital.toNat - execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) +
      HL'.totalLockedMm.toNat < 2 ^ 64
  fitCapFullS : execPrice ≠ 0 → execPrice > M.markPrice → LS.rawBasis = qty →
    let HS' := reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty
    (HS'.capital.toNat - execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) +
      HS'.totalLockedMm.toNat < 2 ^ 64
  partialGateL : execPrice ≠ 0 → execPrice < M.markPrice → qty < LL.rawBasis →
    let HL' := { reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    let LL' := reducedLeg (settledHdr HL LL M) (settledLeg HL LL M s.slot) (reducedMkt M LL LS qty) qty s.slot
    LL'.cachedMm.toNat ≤ LL'.lockedMm.toNat ∧
    HL'.capital.toNat + HL'.totalLockedMm.toNat < 2 ^ 64 ∧
    HL'.totalIm.toNat ≤ HL'.capital.toNat + HL'.totalLockedMm.toNat ∧
    ∀ t : SvmState, HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pL = HL' → Leg.read t (legPtrAt pL slotL) = LL' →
      Market.read t m = reducedMkt M LL LS qty →
      ∃ sup : SuppliedLiveLeg pL (legPtrAt pL slotL) freshCtx s.slot t,
        LL'.cachedIm.toNat = newMarginNat LL' (Market.read t (AccountView.dataPtr sup.market))
          (Market.read t (AccountView.dataPtr sup.market)).imBps
  partialGateS : execPrice ≠ 0 → execPrice > M.markPrice → qty < LS.rawBasis →
    let HS' := { reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty with
      capital := (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty).capital -
        UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
    let LS' := reducedLeg (settledHdr HS LS M) (settledLeg HS LS M s.slot) (reducedMkt M LL LS qty) qty s.slot
    LS'.cachedMm.toNat ≤ LS'.lockedMm.toNat ∧
    HS'.capital.toNat + HS'.totalLockedMm.toNat < 2 ^ 64 ∧
    HS'.totalIm.toNat ≤ HS'.capital.toNat + HS'.totalLockedMm.toNat ∧
    ∀ t : SvmState, HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS) →
      PortfolioHeader.read t pS = HS' → Leg.read t (legPtrAt pS slotS) = LS' →
      Market.read t m = reducedMkt M LL LS qty →
      ∃ sup : SuppliedLiveLeg pS (legPtrAt pS slotS) freshCtx s.slot t,
        LS'.cachedIm.toNat = newMarginNat LS' (Market.read t (AccountView.dataPtr sup.market))
          (Market.read t (AccountView.dataPtr sup.market)).imBps

/-- Inputs specialized to compiled `Core.Kernels.tradeCore` (`mode = 1`). -/
abbrev Mode1OffMarkHyps (d m pL pS args : Ptr) (s : SvmState) :=
  OffMarkHyps 256 1 d m pL pS args s

/-- Inputs specialized to reducing `Core.Kernels.tradeNettedCore` (`mode = 4`),
    where `pSeller` holds the Long leg and `pBuyer` holds the Short leg. -/
abbrev NettedOffMarkHyps (d m pBuyer pSeller args : Ptr) (s : SvmState) :=
  OffMarkHyps 296 4 d m pSeller pBuyer args s

private theorem findLegLoop_stackOnly {d m p : Ptr} (pf : PFrame d m p) (mid idx : UInt64)
    {s t : SvmState} (hm : MemStackOr s t (fun _ => False)) {r : UInt64}
    (h : findLegLoop p mid idx s = .ok r s) :
    findLegLoop p mid idx t = .ok r t :=
  findLegLoop_of_mem_agree pf mid idx (fun _ hx =>
    hm _ (fun hF => hF.elim (fun hlt => absurd (Nat.le_trans pf.vp.1 hx.1) (Nat.not_le_of_lt hlt)) id)) h

private theorem reducedMkt_fields (M : Market) (LL LS : Leg) (qty : UInt64) :
    (reducedMkt M LL LS qty).markPrice = M.markPrice ∧
    (reducedMkt M LL LS qty).imBps = M.imBps ∧
    (reducedMkt M LL LS qty).mmBps = M.mmBps ∧
    (reducedMkt M LL LS qty).lastOracleSlot = M.lastOracleSlot := by
  have p1 := debitedMkt_preserves (baseRedMkt M qty) LL qty
  have p2 := debitedMkt_preserves (debitedMkt (baseRedMkt M qty) LL qty) LS qty
  exact ⟨p2.2.2.2.1.trans p1.2.2.2.1, p2.2.1.trans p1.2.1, p2.1.trans p1.1, p2.2.2.2.2.1.trans p1.2.2.2.2.1⟩

private theorem offMark_payingImStep {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {s5 : SvmState} {D : Dex} {M M_after : Market} {H : PortfolioHeader} {L : Leg}
    {qty execPrice freshCtx curSlot : UInt64}
    (c5 : Ctx s5 s5 d m p (legPtrAt p slot) D M_after
      { reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty with
        capital := (reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty).capital -
          UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
      (reducedLeg (settledHdr H L M) (settledLeg H L M curSlot) M_after qty curSlot))
    (room5 : MathSpecs.StackRoom s5 40) (hNz : freshCtx ≠ 0) (hAct : L.active ≠ 0) (hOpen : L.side ≠ SIDE_FLAT)
    (hle : qty ≤ L.rawBasis) (hSprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64)
    (hPay : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty).capital.toNat)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slot →
      (Leg.read s5 (legPtrAt p j)).active = 0 ∨ (Leg.read s5 (legPtrAt p j)).side = SIDE_FLAT)
    (hSingleIm : L.rawBasis = qty → H.totalIm ≤ L.cachedIm)
    (hFitFull : L.rawBasis = qty →
      let H' := reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty
      (H'.capital.toNat - execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) + H'.totalLockedMm.toNat < 2 ^ 64)
    (hPartial : qty < L.rawBasis →
      let H' := { reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty with
        capital := (reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty).capital -
          UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat) }
      let L' := reducedLeg (settledHdr H L M) (settledLeg H L M curSlot) M_after qty curSlot
      L'.cachedMm.toNat ≤ L'.lockedMm.toNat ∧
      H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64 ∧
      H'.totalIm.toNat ≤ H'.capital.toNat + H'.totalLockedMm.toNat ∧
      (PortfolioHeader.read s5 p = H' → Leg.read s5 (legPtrAt p slot) = L' → Market.read s5 m = M_after →
        ∃ sup : SuppliedLiveLeg p (legPtrAt p slot) freshCtx curSlot s5,
          L'.cachedIm.toNat = newMarginNat L' (Market.read s5 (AccountView.dataPtr sup.market))
            (Market.read s5 (AccountView.dataPtr sup.market)).imBps)) :
    ∃ s6, requirePortfolioIm p freshCtx curSlot s5 = .ok () s6 ∧ MemStackOr s5 s6 (fun _ => False) := by
  let spr := UInt64.ofNat (execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat)
  let H' := reducedHdr (settledHdr H L M) (settledLeg H L M curSlot) M_after qty
  let L' := reducedLeg (settledHdr H L M) (settledLeg H L M curSlot) M_after qty curSlot
  have hPartOf (hNe : qty ≠ L.rawBasis) : qty < L.rawBasis := UInt64.lt_iff_toNat_lt.mpr (by
    have := UInt64.le_iff_toNat_le.mp hle
    have : qty.toNat ≠ L.rawBasis.toNat := fun e => hNe (UInt64.toNat_inj.mp e)
    omega)
  have hGate : PayingImGate d m p slot freshCtx curSlot s5 { H' with capital := H'.capital - spr } L' := by
    refine ⟨hOther, ?_, ?_⟩
    · by_cases hFull : qty = L.rawBasis
      · have hSprNat : spr.toNat = execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat :=
          UInt64.toNat_ofNat_of_lt hSprBound
        have hSub : (H'.capital - spr).toNat =
            H'.capital.toNat - execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat := by
          rw [MathAuto.toNat_sub_eq (hSprNat ▸ hPay), hSprNat]
        dsimp only
        rw [hSub]
        exact hFitFull hFull.symm
      · exact (hPartial (hPartOf hFull)).2.1
    · by_cases hFull : qty = L.rawBasis
      · left
        have hEq : L.rawBasis = qty := hFull.symm
        refine ⟨by simp [L', reducedLeg, debitedLeg, settledLeg, hEq], ?_⟩
        have hImLe := hSingleIm hEq
        have hImSettled : (settledHdr H L M).totalIm = (settledLeg H L M curSlot).cachedIm := by
          unfold settledHdr settledLeg
          have hSub0 : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) = 0 := by
            split
            · exact UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (by
                rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp ‹_›)]
                have := UInt64.le_iff_toNat_le.mp hImLe
                omega)) UInt64.zero_le
            · rfl
          simp [hSub0]
        have hNm0 : newMarginNat (debitedLeg (settledLeg H L M curSlot) qty) M_after M_after.imBps = 0 := by
          simp [debitedLeg, settledLeg, hEq, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
        simp [H', reducedHdr, hImSettled, hNm0]
      · right
        have hNe : L.rawBasis ≠ qty := fun e => hFull e.symm
        have hPG := hPartial (hPartOf hFull)
        refine ⟨by simpa [L', reducedLeg, debitedLeg, settledLeg, ite_eq_right hNe] using hAct,
          by simpa [L', reducedLeg, debitedLeg, settledLeg, ite_eq_right hNe] using hOpen,
          rfl, rfl, hPG.1, hPG.2.2.1, hPG.2.2.2 c5.rh c5.rl c5.rm⟩
  obtain ⟨s6, hReqIm, -, hM6⟩ := requirePortfolioIm_of_payingGate pf hi freshCtx curSlot c5 room5 hNz hGate
  exact ⟨s6, hReqIm, hM6⟩

theorem freeLeg_post_read {p : Ptr} {slot : UInt64} {sPre sPost : SvmState}
    {M M_after : Market} {H : PortfolioHeader} {L : Leg} {qty curSlot : UInt64}
    (hPre : Leg.read sPre (legPtrAt p slot) =
      reducedLeg (settledHdr H L M) (settledLeg H L M curSlot) M_after qty curSlot)
    (hZero : (Leg.read sPre (legPtrAt p slot)).active ≠ 0 ∧
      (Leg.read sPre (legPtrAt p slot)).side = SIDE_FLAT ∧
      (Leg.read sPre (legPtrAt p slot)).rawBasis = 0 ∧
      (Leg.read sPre (legPtrAt p slot)).posPnl = 0 ∧
      (Leg.read sPre (legPtrAt p slot)).lockedMm = 0 →
      Leg.read sPost (legPtrAt p slot) = zeroLeg)
    (hKeep : (¬ ((Leg.read sPre (legPtrAt p slot)).active ≠ 0 ∧
        (Leg.read sPre (legPtrAt p slot)).side = SIDE_FLAT ∧
        (Leg.read sPre (legPtrAt p slot)).rawBasis = 0 ∧
        (Leg.read sPre (legPtrAt p slot)).posPnl = 0 ∧
        (Leg.read sPre (legPtrAt p slot)).lockedMm = 0)) → sPost = sPre)
    (hAct : L.active ≠ 0) (hPnl : L.posPnl = 0) (hle : qty ≤ L.rawBasis) :
    (qty = L.rawBasis → Leg.read sPost (legPtrAt p slot) = zeroLeg) ∧
    (qty < L.rawBasis → (Leg.read sPost (legPtrAt p slot)).rawBasis = L.rawBasis - qty) := by
  have hLock0 (oldLock cap tot : UInt64) : (lockRebal oldLock 0 cap tot).1 = 0 := by
    unfold lockRebal
    by_cases hPos : oldLock > 0
    · simp [hPos]
    · have hZero' : oldLock = 0 := UInt64.toNat_inj.mp (by
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPos)
        have hz : (0 : UInt64).toNat = 0 := rfl
        omega)
      simp [hZero']
  constructor
  · intro hEq
    refine hZero ⟨by simp [hPre, reducedLeg, debitedLeg, settledLeg, hEq.symm, hAct],
      by simp [hPre, reducedLeg, debitedLeg, settledLeg, hEq.symm],
      by simp [hPre, reducedLeg, debitedLeg, settledLeg, hEq.symm],
      by simp [hPre, reducedLeg, debitedLeg, settledLeg, hEq.symm, hPnl], ?_⟩
    have hNm0 : UInt64.ofNat (newMarginNat (debitedLeg (settledLeg H L M curSlot) qty)
        M_after M_after.mmBps) = 0 := by
      simp [debitedLeg, settledLeg, hEq.symm, newMarginNat, effNat, marginAdlFloorNat, SIDE_FLAT]
    simp [hPre, reducedLeg, hNm0, hLock0]
  · intro hLt
    have hNe : L.rawBasis ≠ qty := fun e =>
      Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp hLt) (congrArg UInt64.toNat e.symm)
    have hs : sPost = sPre := hKeep fun h => by
      have hrb : (Leg.read sPre (legPtrAt p slot)).rawBasis = L.rawBasis - qty := by
        simp [hPre, reducedLeg, debitedLeg, settledLeg, ite_eq_right hNe]
      rw [h.2.2.1] at hrb
      have : 0 < (L.rawBasis - qty).toNat := by
        rw [MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp hle)]
        have := UInt64.lt_iff_toNat_lt.mp hLt
        omega
      rw [← hrb] at this
      simp at this
    rw [hs, hPre]
    simp [reducedLeg, debitedLeg, settledLeg, ite_eq_right hNe]

/-- Shared base preconditions for `tradeCore` (`mode = 1`) at any off-mark `execPrice`,
    reused by both single-leg (`OffMarkHyps`) and multi-leg (`MultiOffMarkHyps`) theorems. -/
structure TradeCoreBaseHyps (needRoom : Nat) (d m pL pS args : Ptr) (s : SvmState) where
  D : Dex
  M : Market
  HL : PortfolioHeader
  HS : PortfolioHeader
  LL : Leg
  LS : Leg
  slotL : UInt64
  slotS : UInt64
  mktKey : Ptr
  qty : UInt64
  execPrice : UInt64
  freshCtx : Ptr
  allowWide : UInt8
  hiL : slotL.toNat < 8
  hiS : slotS.toNat < 8
  room : MathSpecs.StackRoom s needRoom
  align : s.stackSp.toNat % 8 = 0
  modeRead : s.readU8 (args + TradeArgs.modeOff) = 1
  argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
    s.readU8 (args + TradeArgs.allowWideCloseOff) = allowWide ∧
    s.readU64 (args + TradeArgs.qtyOff) = qty ∧
    s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
    s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx
  cL : Ctx s s d m pL (legPtrAt pL slotL) D M HL LL
  cS : Ctx s s d m pS (legPtrAt pS slotS) D M HS LS
  statusOk : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  findL : findLegLoop pL M.marketId 0 s = .ok slotL s
  findS : findLegLoop pS M.marketId 0 s = .ok slotS s
  mktKeyL : LL.market = readPubkey s mktKey
  mktKeyS : LS.market = readPubkey s mktKey
  mktKeyValid : SpanValid mktKey 32
  mktKeyNotStack : ∀ x, inSpan mktKey 32 x → STACK_MEM_HI.toNat ≤ x.toNat
  actL : LL.active ≠ 0
  actS : LS.active ≠ 0
  sideL : LL.side = SIDE_LONG
  sideS : LS.side = SIDE_SHORT
  entryL : LL.entryK = kSideOf LL M
  entryS : LS.entryK = kSideOf LS M
  pnlL : LL.posPnl = 0
  pnlS : LS.posPnl = 0
  noAdlL : M.oiLong = M.rawBasisLong
  noAdlS : M.oiShort = M.rawBasisShort
  qtyPos : 0 < qty.toNat
  leL : qty ≤ LL.rawBasis
  leS : qty ≤ LS.rawBasis
  mktL : LL.rawBasis ≤ M.oiLong
  mktS : LS.rawBasis ≤ M.oiShort
  cntL : LL.rawBasis = qty → 1 ≤ M.activeLegs.toNat
  cntS : LS.rawBasis = qty → 1 ≤ (debitedMkt M LL qty).activeLegs.toNat
  fitsSettleL : SyncFits LL M HL
  fitsSettleS : SyncFits LS M HS
  fullMmL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalMm ≥ (settledLeg HL LL M s.slot).cachedMm
      then (settledHdr HL LL M).totalMm - (settledLeg HL LL M s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImL : LL.rawBasis = qty →
    (if (settledHdr HL LL M).totalIm ≥ (settledLeg HL LL M s.slot).cachedIm
      then (settledHdr HL LL M).totalIm - (settledLeg HL LL M s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullMmS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalMm ≥ (settledLeg HS LS M s.slot).cachedMm
      then (settledHdr HS LS M).totalMm - (settledLeg HS LS M s.slot).cachedMm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fullImS : LS.rawBasis = qty →
    (if (settledHdr HS LS M).totalIm ≥ (settledLeg HS LS M s.slot).cachedIm
      then (settledHdr HS LS M).totalIm - (settledLeg HS LS M s.slot).cachedIm else 0).toNat +
      M.minMm.toNat < 2 ^ 64
  fitsRedL : SyncFits (debitedLeg (settledLeg HL LL M s.slot) qty)
    (debitedMkt (baseRedMkt M qty) (settledLeg HL LL M s.slot) qty) (settledHdr HL LL M)
  fitsRedS : SyncFits (debitedLeg (settledLeg HS LS M s.slot) qty)
    (reducedMkt M LL LS qty) (settledHdr HS LS M)
  clampOk : allowWide = 0 → execPrice ≠ 0 → execPrice ≠ M.markPrice →
    M.mmBps ≤ M.imBps ∧
    floorMulDiv M.markPrice.toNat (M.imBps - M.mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
    absDiffNat execPrice.toNat M.markPrice.toNat ≤
      coreMaxSlipNat M.markPrice.toNat M.imBps.toNat M.mmBps.toNat
  sprBound : execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payS : execPrice ≠ 0 → execPrice > M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot)
        (reducedMkt M LL LS qty) qty).capital.toNat
  recvL : execPrice ≠ 0 → execPrice > M.markPrice →
    (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot)
      (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  payL : execPrice ≠ 0 → execPrice < M.markPrice →
    execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat ≤
      (reducedHdr (settledHdr HL LL M) (settledLeg HL LL M s.slot)
        (reducedMkt M LL LS qty) qty).capital.toNat
  recvS : execPrice ≠ 0 → execPrice < M.markPrice →
    (reducedHdr (settledHdr HS LS M) (settledLeg HS LS M s.slot)
      (reducedMkt M LL LS qty) qty).capital.toNat +
      execSpreadNat qty.toNat execPrice.toNat M.markPrice.toNat < 2 ^ 64
  freshNz : execPrice ≠ 0 → execPrice ≠ M.markPrice → freshCtx ≠ 0

private theorem tradeCore_clock_ok (s : SvmState) (room : MathSpecs.StackRoom s 41)
    (align : s.stackSp.toNat % 8 = 0) :
    ∃ sCk, Core.Kernels.getClockSlot s = .ok s.slot sCk ∧ StackStep s sCk 40 ∧
      MemStackOr s sCk (fun _ => False) ∧ HandlerAuto.MemBelowSpOr s sCk (fun _ => False) ∧
      sCk.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨rClk, sCk, hClkExec, hrClk, spCk⟩ := fwd_getClockSlot s room align
  subst hrClk
  have hClk : Core.Kernels.getClockSlot s = .ok s.slot sCk := by
    unfold LeanSVM.getClockSlot at hClkExec
    obtain ⟨_, _, a, rest⟩ := (bind_ok_iff ..).mp hClkExec.run
    obtain ⟨_, _, r, rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨chk, next⟩ := SvmPeel.bind_require_ok rest
    exact bind_step a (bind_step r (bind_step (guard chk)
      (by simpa only [LeanSVM.loadU64, u64_add_0] using next)))
  have hSubCk : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    MathAuto.toNat_sub_eq (Nat.le_trans (by decide) room.1)
  have hCkStep : StackStep s sCk 40 :=
    ⟨by rw [spCk, hSubCk]
        have := room.1
        omega,
     by rw [spCk, hSubCk]
        omega⟩
  obtain ⟨b1, b2⟩ := getClockSlot_belowSp room hClkExec.run
  exact ⟨sCk, hClk, hCkStep, hClkExec.mem, b1, b2⟩

private theorem freeLeg_inSpan_pfl {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {s t : SvmState} (w : StructMemWrites (legPtrAt p slot) [⟨0, Leg.size⟩] s t) :
    MemStackOr s t (inSpan p PflOff.size) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
    rw [List.mem_singleton.mp hg] at hx
    exact legPtrAt_inSpan_pfl pf hi (by simpa [inFieldSpan] using hx)) w

private theorem reqMkt_ok {p lp mktKey : Ptr} {s0 sCk : SvmState} {M : Market} {H : PortfolioHeader}
    {L : Leg} {D : Dex} {d m : Ptr} (c : Ctx s0 sCk d m p lp D M H L) (hMk : L.market = readPubkey s0 mktKey)
    (hValid : SpanValid mktKey 32) (hCkMem : MemStackOr s0 sCk (fun _ => False)) :
    Leg.require_market lp mktKey PErr.marketMismatch sCk = .ok () sCk := by
  refine (Leg.require_market_ok_iff ..).mpr ⟨?_, rfl⟩
  have hm1 := hCkMem.readPubkey_outside hValid (off := 0) (by decide) fun _ _ h => h
  rw [u64_add_0] at hm1
  exact (congrArg Leg.market c.rl).trans (hMk.trans hm1.symm)

private theorem tradeCore_paying_im_step {d m pP pR : Ptr} {slotP slotR : UInt64}
    (fP : Frame d m pP (legPtrAt pP slotP)) (fR : Frame d m pR (legPtrAt pR slotR))
    {s5 : SvmState} {D : Dex} {M_after : Market} {HP HR : PortfolioHeader} {LP LR : Leg}
    (c5P : Ctx s5 s5 d m pP (legPtrAt pP slotP) D M_after HP LP)
    (c5R : Ctx s5 s5 d m pR (legPtrAt pR slotR) D M_after HR LR)
    {freshCtx curSlot : UInt64}
    (hRun : ∃ s6, requirePortfolioIm pP freshCtx curSlot s5 = .ok () s6 ∧ MemStackOr s5 s6 (fun _ => False)) :
    ∃ s6, requirePortfolioIm pP freshCtx curSlot s5 = .ok () s6 ∧ MemStackOr s5 s6 (fun _ => False) ∧
      Market.read s6 m = M_after ∧
      Leg.read s6 (legPtrAt pP slotP) = LP ∧ Leg.read s6 (legPtrAt pR slotR) = LR := by
  obtain ⟨s6, hReq, hMem⟩ := hRun
  exact ⟨s6, hReq, hMem, (Market.read_eq_of_memStackOr fP.vm hMem fun _ _ h => h).trans c5P.rm,
    (Leg.read_eq_of_memStackOr fP.vl hMem fun _ _ h => h).trans c5P.rl,
    (Leg.read_eq_of_memStackOr fR.vl hMem fun _ _ h => h).trans c5R.rl⟩

/-- Generic `tradeCore` (`mode = 1`) forward existence parameterized over the paying-side IM gate
    for both single-leg (`OffMarkHyps`) and multi-leg (`MultiOffMarkHyps`) callers. -/
theorem tradeCore_mode1_of_imGates {needRoom : Nat} (hNeed : 256 ≤ needRoom)
    {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : TradeCoreBaseHyps needRoom d m pL pS args s)
    (hImS : ∀ (s5 : SvmState), H.execPrice ≠ 0 → H.execPrice > H.M.markPrice →
      H.freshCtx ≠ 0 →
      MathSpecs.StackRoom s5 (needRoom - 216) →
      Below s s5 (QuadWall d m pL pS) →
      Ctx s5 s5 d m pS (legPtrAt pS H.slotS) H.D (reducedMkt H.M H.LL H.LS H.qty)
        { reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
            (reducedMkt H.M H.LL H.LS H.qty) H.qty with
          capital := (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
            (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
            UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) }
        (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) →
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotS →
        Leg.read s5 (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) →
      ∃ s6, requirePortfolioIm pS H.freshCtx s.slot s5 = .ok () s6 ∧
        MemStackOr s5 s6 (fun _ => False))
    (hImL : ∀ (s5 : SvmState), H.execPrice ≠ 0 → H.execPrice < H.M.markPrice →
      H.freshCtx ≠ 0 →
      MathSpecs.StackRoom s5 (needRoom - 216) →
      Below s s5 (QuadWall d m pL pS) →
      Ctx s5 s5 d m pL (legPtrAt pL H.slotL) H.D (reducedMkt H.M H.LL H.LS H.qty)
        { reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
            (reducedMkt H.M H.LL H.LS H.qty) H.qty with
          capital := (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
            (reducedMkt H.M H.LL H.LS H.qty) H.qty).capital -
            UInt64.ofNat (execSpreadNat H.qty.toNat H.execPrice.toNat H.M.markPrice.toNat) }
        (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) →
      (∀ j : UInt64, j.toNat < 8 → j ≠ H.slotL →
        Leg.read s5 (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) →
      ∃ s6, requirePortfolioIm pL H.freshCtx s.slot s5 = .ok () s6 ∧
        MemStackOr s5 s6 (fun _ => False)) :
    ∃ sPost, tradeCore d m pL pS args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pL H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pS H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - H.qty) := by
  have fL := qf.pfL.leg H.hiL
  have fS := qf.pfS.leg H.hiS
  have hMd := H.modeRead
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := H.argsRead
  have hQpos : decide (H.qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr H.qtyPos)
  have hStOk : (H.M.status == STATUS_ACTIVE || H.M.status == STATUS_WINDDOWN) = true := by
    rcases H.statusOk with h | h
    all_goals simp [h]
  obtain ⟨sCk, hClk, hCkStep, hCkMem, bClk1, bClk2⟩ :=
    tradeCore_clock_ok s (H.room.mono (by omega)) H.align
  have roomCk : MathSpecs.StackRoom sCk (needRoom - 40) := hCkStep.room_after (H.room.mono (by omega))
  have hFindL_ck := findLegLoop_stackOnly qf.pfL H.M.marketId 0 hCkMem H.findL
  have hFindS_ck := findLegLoop_stackOnly qf.pfS H.M.marketId 0 hCkMem H.findS
  have cLCk := H.cL.stackOnly fL hCkMem
  have cSCk := H.cS.stackOnly fS hCkMem
  have hRawL : 0 < H.LL.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leL)
  have hRawS : 0 < H.LS.rawBasis.toNat := Nat.lt_of_lt_of_le H.qtyPos (UInt64.le_iff_toNat_le.mp H.leS)
  obtain ⟨s2, _, _, hSetL, spSetL, _, _, c2L⟩ :=
    settleAndRefreshLeg_settled_anyStatus qf.pfL H.hiL s.slot false
      (⟨cLCk.rd, cLCk.rm, cLCk.rh, cLCk.rl, MemStackOr.refl _ _⟩ : Ctx sCk sCk ..)
      (roomCk.mono (by omega)) (Or.inl H.sideL) hRawL H.entryL H.pnlL H.fitsSettleL
  have c2S := quad_transport_other_pfl qf H.hiS H.hiL c2L
    (⟨cSCk.rd, cSCk.rm, cSCk.rh, cSCk.rl, MemStackOr.refl _ _⟩ : Ctx sCk sCk ..)
  have room2 : MathSpecs.StackRoom s2 (needRoom - 80) := spSetL.room_after (roomCk.mono (by omega))
  obtain ⟨s3, _, _, hSetS, spSetS, _, _, c3S⟩ :=
    settleAndRefreshLeg_settled_anyStatus qf.pfS H.hiS s.slot false c2S
      (room2.mono (by omega)) (Or.inr H.sideS) hRawS H.entryS H.pnlS H.fitsSettleS
  have c3L := quad_transport_other_pfl qf.swap H.hiL H.hiS c3S
    (⟨c2L.rd, c2L.rm, c2L.rh, c2L.rl, MemStackOr.refl _ _⟩ : Ctx s2 s2 ..)
  have hWck2_op := op17_wall_of_ctx fL c2L
  have hW23_op := op17_wall_of_ctx fS c3S
  have hW03 : MemStackOr s s3 (QuadWall d m pL pS) :=
    ((MemStackOr.weaken (fun _ h => h.elim) hCkMem).trans_same
      (op17Wall_quadL qf.pfL H.hiL hWck2_op)).trans_same (op17Wall_quadR qf.pfS H.hiS hW23_op)
  have room3 : MathSpecs.StackRoom s3 (needRoom - 120) := spSetS.room_after (room2.mono (by omega))
  have hCapL : sideCapAndRedU64 H.M.oiLong H.M.rawBasisLong (settledLeg H.HL H.LL H.M s.slot).rawBasis H.qty s3 =
      .ok H.qty s3 := H.noAdlL ▸ sideCapAndRedU64_noAdl_ok H.M.oiLong H.LL.rawBasis H.qty s3 H.qtyPos H.leL H.mktL
  have hCapS : sideCapAndRedU64 H.M.oiShort H.M.rawBasisShort (settledLeg H.HS H.LS H.M s.slot).rawBasis H.qty s3 =
      .ok H.qty s3 := H.noAdlS ▸ sideCapAndRedU64_noAdl_ok H.M.oiShort H.LS.rawBasis H.qty s3 H.qtyPos H.leS H.mktS
  have hRL_eq : (settledLeg H.HL H.LL H.M s.slot).rawBasis = H.LL.rawBasis := rfl
  have hRS_eq : (settledLeg H.HS H.LS H.M s.slot).rawBasis = H.LS.rawBasis := rfl
  have hCntS' : (settledLeg H.HS H.LS H.M s.slot).rawBasis = H.qty →
      1 ≤ (debitedMkt H.M (settledLeg H.HL H.LL H.M s.slot) H.qty).activeLegs.toNat := by
    intro hEq
    simpa only [debitedMkt, hRL_eq] using H.cntS hEq
  have hSideNeL : (settledLeg H.HL H.LL H.M s.slot).side ≠ SIDE_FLAT := by
    simp [settledLeg, H.sideL, SIDE_LONG, SIDE_FLAT]
  have hSideNeS : (settledLeg H.HS H.LS H.M s.slot).side ≠ SIDE_FLAT := by
    simp [settledLeg, H.sideS, SIDE_SHORT, SIDE_FLAT]
  obtain ⟨s4, hBilat, spBilat, hW34, hBilL, hBilS, c4L, c4S⟩ :=
    bilateralReduceCore_noAdl_exists qf H.hiL H.hiS H.qty s.slot c3L
      (⟨c3S.rd, c3S.rm, c3S.rh, c3S.rl, MemStackOr.refl _ _⟩ : Ctx s3 s3 ..)
      (room3.mono (by omega)) hSideNeL hSideNeS H.noAdlL H.noAdlS H.qtyPos H.leL H.leS H.mktL H.mktS
      H.cntL hCntS' H.fullMmL H.fullImL H.fullMmS H.fullImS H.fitsRedL H.fitsRedS
  have room4 : MathSpecs.StackRoom s4 (needRoom - 200) := spBilat.room_after (room3.mono (by omega))
  have hM3_eq : debitedMkt (debitedMkt (baseRedMkt H.M H.qty)
      (settledLeg H.HL H.LL H.M s.slot) H.qty) (settledLeg H.HS H.LS H.M s.slot) H.qty =
      reducedMkt H.M H.LL H.LS H.qty := by simp only [reducedMkt, debitedMkt, hRL_eq, hRS_eq]
  obtain ⟨hM3_mark, hM3_im, hM3_mm, hM3_or⟩ := reducedMkt_fields H.M H.LL H.LS H.qty
  have hM2_nm (bps : UInt64) : newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty)
      (debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty) bps =
      newMarginNat (debitedLeg (settledLeg H.HL H.LL H.M s.slot) H.qty) (reducedMkt H.M H.LL H.LS H.qty) bps := by
    have p := debitedMkt_preserves (debitedMkt (baseRedMkt H.M H.qty) H.LL H.qty) H.LS H.qty
    rw [show debitedMkt (baseRedMkt H.M H.qty) (settledLeg H.HL H.LL H.M s.slot) H.qty =
      debitedMkt (baseRedMkt H.M H.qty) H.LL H.qty from by simp only [debitedMkt, hRL_eq]]
    unfold newMarginNat effNat marginAdlFloorNat adlDustNat
    simp only [reducedMkt, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2]
  have c4L' : Ctx s4 s4 d m pL (legPtrAt pL H.slotL) H.D (reducedMkt H.M H.LL H.LS H.qty)
      (reducedHdr (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot) (reducedMkt H.M H.LL H.LS H.qty) H.qty)
      (reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
        (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) :=
    ⟨c4L.rd, c4L.rm.trans hM3_eq, c4L.rh.trans (by simp [reducedHdr, hM3_mm, hM3_im, hM2_nm]),
      c4L.rl.trans (by simp [reducedLeg, hM3_mm, hM3_im, hM2_nm, hM3_or]), MemStackOr.refl _ _⟩
  have c4S' : Ctx s4 s4 d m pS (legPtrAt pS H.slotS) H.D (reducedMkt H.M H.LL H.LS H.qty)
      (reducedHdr (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot) (reducedMkt H.M H.LL H.LS H.qty) H.qty)
      (reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
        (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot) :=
    ⟨c4S.rd, c4S.rm.trans hM3_eq, c4S.rh.trans (by simp [reducedHdr, hM3_eq, hM3_mm, hM3_im]),
      c4S.rl.trans (by simp [reducedLeg, hM3_eq, hM3_mm, hM3_im, hM3_or]), MemStackOr.refl _ _⟩
  have hClamp' : (H.allowWide == 0) = true → H.execPrice ≠ 0 →
      H.execPrice ≠ (reducedMkt H.M H.LL H.LS H.qty).markPrice →
      (reducedMkt H.M H.LL H.LS H.qty).mmBps ≤ (reducedMkt H.M H.LL H.LS H.qty).imBps ∧
      floorMulDiv (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat
        ((reducedMkt H.M H.LL H.LS H.qty).imBps - (reducedMkt H.M H.LL H.LS H.qty).mmBps).toNat BPS_DEN.toNat < 2 ^ 64 ∧
      absDiffNat H.execPrice.toNat (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat ≤
        coreMaxSlipNat (reducedMkt H.M H.LL H.LS H.qty).markPrice.toNat
          (reducedMkt H.M H.LL H.LS H.qty).imBps.toNat (reducedMkt H.M H.LL H.LS H.qty).mmBps.toNat := fun hA h0 hNe =>
    hM3_mark ▸ hM3_im ▸ hM3_mm ▸ H.clampOk (beq_iff_eq.mp hA) h0 (hM3_mark ▸ hNe)
  obtain ⟨s5, hSpr, spSpr, hW45, hSprS, hSprL, c5S, c5L⟩ :=
    applyExecSpread_exists qf.swap H.hiS H.hiL H.qty H.execPrice (H.allowWide == 0) c4S' c4L'
      (room4.mono (by omega)) hClamp' (hM3_mark ▸ H.sprBound)
      (fun h0 hgt => by
        rw [hM3_mark] at hgt ⊢
        exact H.payS h0 hgt)
      (fun h0 hgt => by
        rw [hM3_mark] at hgt ⊢
        exact H.recvL h0 hgt)
      (fun h0 hlt => by
        rw [hM3_mark] at hlt ⊢
        exact H.payL h0 hlt)
      (fun h0 hlt => by
        rw [hM3_mark] at hlt ⊢
        exact H.recvS h0 hlt)
  have hW05 := (hW03.trans_same hW34).trans_same (MemStackOr.weaken (fun _ => wall_swap) hW45)
  have hBel05 : Below s s5 (QuadWall d m pL pS) := by
    have bL := settleAndRefreshLeg_belowSp qf.pfL H.hiL (roomCk.mono (by omega)) hSetL
    have bS := settleAndRefreshLeg_belowSp qf.pfS H.hiS (room2.mono (by omega)) hSetS
    have bB := bilateralReduceCore_belowSp qf H.hiL H.hiS (room3.mono (by omega)) hBilat
    have bX := applyExecSpread_belowSp qf.swap (room4.mono (by omega)) hSpr
    exact ((((Below.weaken (fun _ h => h.elim) ⟨bClk1, bClk2⟩).trans
      (Below.weaken (fun _ => wall_of_triL) ⟨bL.1, bL.2⟩)).trans
      (Below.weaken (fun _ => wall_of_triS) ⟨bS.1, bS.2⟩)).trans
      (Below.weaken (fun _ h => h) ⟨bB.mem, bB.stack.2⟩)).trans
      (Below.weaken (fun _ => wall_swap) ⟨bX.mem, bX.stack.2⟩)
  have hOtherL5 (j : UInt64) (hj : j.toNat < 8) (hneJ : j ≠ H.slotL) :
      Leg.read s5 (legPtrAt pL j) = Leg.read s (legPtrAt pL j) :=
    (hSprL j hj).trans ((hBilL j hj hneJ).trans ((foreign_leg qf.swap H.hiS hj hW23_op).trans
      ((Ctx.other_leg qf.pfL H.hiL hj hneJ.symm c2L).trans
        (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hCkMem fun _ _ h => h))))
  have hOtherS5 (j : UInt64) (hj : j.toNat < 8) (hneJ : j ≠ H.slotS) :
      Leg.read s5 (legPtrAt pS j) = Leg.read s (legPtrAt pS j) :=
    (hSprS j hj).trans ((hBilS j hj hneJ).trans ((Ctx.other_leg qf.pfS H.hiS hj hneJ.symm c3S).trans
      ((foreign_leg qf H.hiL hj hWck2_op).trans
        (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hCkMem fun _ _ h => h))))
  have room5 : MathSpecs.StackRoom s5 (needRoom - 216) := spSpr.room_after (room4.mono (by omega))
  have hImStep : ∃ s6, (if (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true then
        if H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice then requirePortfolioIm pS H.freshCtx s.slot
        else requirePortfolioIm pL H.freshCtx s.slot
      else pure ()) s5 = .ok () s6 ∧ MemStackOr s5 s6 (fun _ => False) ∧
      Market.read s6 m = reducedMkt H.M H.LL H.LS H.qty ∧
      Leg.read s6 (legPtrAt pL H.slotL) =
        reducedLeg (settledHdr H.HL H.LL H.M) (settledLeg H.HL H.LL H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot ∧
      Leg.read s6 (legPtrAt pS H.slotS) =
        reducedLeg (settledHdr H.HS H.LS H.M) (settledLeg H.HS H.LS H.M s.slot)
          (reducedMkt H.M H.LL H.LS H.qty) H.qty s.slot := by
    by_cases hOff : (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true
    · obtain ⟨h0b, hmb⟩ := Bool.and_eq_true _ _ |>.mp hOff
      have h0 : H.execPrice ≠ 0 := bne_iff_ne.mp h0b
      have hne : H.execPrice ≠ H.M.markPrice := hM3_mark ▸ bne_iff_ne.mp hmb
      have hCondFalse : ¬ (H.execPrice = 0 ∨ H.execPrice = H.M.markPrice) := not_or.mpr ⟨h0, hne⟩
      simp only [hOff, ↓reduceIte]
      by_cases hGt : H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice
      · have hGt' : H.execPrice > H.M.markPrice := hM3_mark ▸ hGt
        simp only [hGt, ↓reduceIte]
        obtain ⟨s6, hReq, hM6, hm6, hs6, hl6⟩ := tradeCore_paying_im_step fS fL c5S c5L
          (hImS s5 h0 hGt' (H.freshNz h0 hne) room5 hBel05
            (by simpa only [hM3_mark, hCondFalse, hGt', ↓reduceIte] using c5S) hOtherS5)
        exact ⟨s6, hReq, hM6, hm6,
          by simpa only [hM3_mark, hCondFalse, hGt', ↓reduceIte] using hl6,
          by simpa only [hM3_mark, hCondFalse, hGt', ↓reduceIte] using hs6⟩
      · have hLt' : H.execPrice < H.M.markPrice := by
          have := UInt64.le_iff_toNat_le.mp (hM3_mark ▸ UInt64.not_lt.mp hGt)
          have hneN : H.execPrice.toNat ≠ H.M.markPrice.toNat := fun e => hne (UInt64.toNat_inj.mp e)
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        have hNotGt' : ¬ H.execPrice > H.M.markPrice := hM3_mark ▸ hGt
        simp only [hGt, ↓reduceIte]
        obtain ⟨s6, hReq, hM6, hm6, hl6, hs6⟩ := tradeCore_paying_im_step fL fS c5L c5S
          (hImL s5 h0 hLt' (H.freshNz h0 hne) room5 hBel05
            (by simpa only [hM3_mark, hCondFalse, hNotGt', ↓reduceIte] using c5L) hOtherL5)
        exact ⟨s6, hReq, hM6, hm6,
          by simpa only [hM3_mark, hCondFalse, hNotGt', ↓reduceIte] using hl6,
          by simpa only [hM3_mark, hCondFalse, hNotGt', ↓reduceIte] using hs6⟩
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s5, rfl, MemStackOr.refl s5 _, c5S.rm, c5L.rl, c5S.rl⟩
  obtain ⟨s6, hImRun, hM56, hM6, hL6, hS6⟩ := hImStep
  obtain ⟨s7, hFreeL⟩ := op17_freeLeg_total pL H.slotL s6
  obtain ⟨wL7, zL7, kL7, _, _, _, hM7⟩ := freeLegIfEmpty_spec qf.pfL H.slotL H.hiL s6 s7 hFreeL
  obtain ⟨s8, hFreeS⟩ := op17_freeLeg_total pS H.slotS s7
  obtain ⟨wS8, zS8, kS8, _, _, _, hM8⟩ := freeLegIfEmpty_spec qf.pfS H.slotS H.hiS s7 s8 hFreeS
  have hL7_pfl := freeLeg_inSpan_pfl qf.pfL H.hiL wL7
  have hS8_pfl := freeLeg_inSpan_pfl qf.pfS H.hiS wS8
  have hW08 : MemStackOr s s8 (QuadWall d m pL pS) :=
    ((hW05.trans_same (MemStackOr.weaken (fun _ h => h.elim) hM56)).trans_same
      (MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inl h))) hL7_pfl)).trans_same
      (MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inr h))) hS8_pfl)
  have hS7_eq : Leg.read s7 (legPtrAt pS H.slotS) = Leg.read s6 (legPtrAt pS H.slotS) :=
    Leg.read_eq_of_memStackOr fS.vl hL7_pfl fun _ hx h =>
      not_inSpan_of_spansDisjoint qf.disjLS (legPtrAt_inSpan_pfl qf.pfS H.hiS hx) h
  have hL8_eq : Leg.read s8 (legPtrAt pL H.slotL) = Leg.read s7 (legPtrAt pL H.slotL) :=
    Leg.read_eq_of_memStackOr fL.vl hS8_pfl fun _ hx h =>
      not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) (legPtrAt_inSpan_pfl qf.pfL H.hiL hx) h
  have hRunCore : tradeCore d m pL pS args s = .ok () s8 := by
    unfold tradeCore
    refine bind_step (show TradeArgs.get_mktKey args s = .ok H.mktKey s from by
      simpa [TradeArgs.get_mktKey, loadU64, rawLoadU64, TradeArgs.mktKeyOff, u64_add_0] using hMk)
      (bind_step (show TradeArgs.get_mode args s = .ok 1 s from by
        simpa [TradeArgs.get_mode, loadU8, rawLoadU8] using hMd)
      (bind_step (show TradeArgs.get_allowWideClose args s = .ok H.allowWide s from by
        simpa [TradeArgs.get_allowWideClose, loadU8, rawLoadU8] using hAw)
      (bind_step (show TradeArgs.get_qty args s = .ok H.qty s from by
        simpa [TradeArgs.get_qty, loadU64, rawLoadU64] using hQy)
      (bind_step (show TradeArgs.get_execPrice args s = .ok H.execPrice s from by
        simpa [TradeArgs.get_execPrice, loadU64, rawLoadU64] using hPx)
      (bind_step (show TradeArgs.get_freshCtx args s = .ok H.freshCtx s from by
        simpa [TradeArgs.get_freshCtx, loadU64, rawLoadU64] using hFc)
      (bind_step (guard hQpos) (bind_step (fieldRun Market.status H.cL.rm)
      (bind_step hClk (bind_step (fieldRun Market.marketId cLCk.rm) ?_)))))))))
    simp only [show ((1 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show ((1 : UInt8) == 1) = true from rfl]
    refine bind_step (guard hStOk) (bind_step hFindL_ck (bind_step hFindS_ck
      (bind_step (guard (by simp [UInt64.lt_iff_toNat_lt, H.hiL, H.hiS, c_max]))
      (bind_step (reqMkt_ok cLCk H.mktKeyL H.mktKeyValid hCkMem)
      (bind_step (reqMkt_ok cSCk H.mktKeyS H.mktKeyValid hCkMem)
      (bind_step (fieldRun Leg.side cLCk.rl) (bind_step (fieldRun Leg.side cSCk.rl)
      (bind_step (guard (by
        rw [H.sideL, H.sideS]
        rfl)) (bind_step hSetL (bind_step hSetS
      (bind_step (fieldRun Market.oiLong c3L.rm) (bind_step (fieldRun Market.oiShort c3L.rm)
      (bind_step (fieldRun Leg.rawBasis c3L.rl) (bind_step (fieldRun Leg.rawBasis c3S.rl)
      (bind_step (fieldRun Market.rawBasisLong c3L.rm) (bind_step (fieldRun Market.rawBasisShort c3L.rm)
      (bind_step hCapL (bind_step hCapS (bind_step hBilat (bind_step hSpr
      (bind_step (fieldRun Market.markPrice c5S.rm) ?_)))))))))))))))))))))
    by_cases hOff : (H.execPrice != 0 && H.execPrice != (reducedMkt H.M H.LL H.LS H.qty).markPrice) = true
    · simp only [hOff, ↓reduceIte] at hImRun ⊢
      by_cases hGt : H.execPrice > (reducedMkt H.M H.LL H.LS H.qty).markPrice
      all_goals simp only [hGt, ↓reduceIte] at hImRun ⊢
      all_goals exact bind_step hImRun (bind_step hFreeL hFreeS)
    · simp only [hOff, Bool.false_eq_true, ↓reduceIte] at hImRun ⊢
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hImRun
      exact bind_step hFreeL hFreeS
  have hPostL := freeLeg_post_read hL6 zL7 kL7 H.actL H.pnlL H.leL
  have hPostS := freeLeg_post_read (hS7_eq.trans hS6) zS8 kS8 H.actS H.pnlS H.leS
  refine ⟨s8, hRunCore, hW08, hM8.trans (hM7.trans hM6),
    fun h => hL8_eq ▸ hPostL.1 h, fun h => hL8_eq ▸ hPostL.2 h, hPostS.1, hPostS.2⟩

/-- Constructive forward existence on compiled `Core.Kernels.tradeCore` (`mode = 1`) at ANY off-mark
    execution price `execPrice`:
    - Admits the receiving side (`pL` when `execPrice ≥ markP`, `pS` when `execPrice ≤ markP`) with ZERO
      `requirePortfolioIm` check (even when under-IM or below `minMm`!).
    - Admits the paying side even when pre-trade under-IM and below `minMm` on a full close
      (`capital + lockedMm ≥ spread`), and under `partialGate` on a partial close. -/
theorem tradeCore_mode1_offMark_exists {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s : SvmState} (H : Mode1OffMarkHyps d m pL pS args s) :
    ∃ sPost, tradeCore d m pL pS args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pL pS) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pL H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pL H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pS H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pS H.slotS)).rawBasis = H.LS.rawBasis - H.qty) :=
  tradeCore_mode1_of_imGates (Nat.le_refl 256) qf
    { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS
      slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty
      execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide
      hiL := H.hiL, hiS := H.hiS, room := H.room, align := H.align
      modeRead := H.modeRead rfl, argsRead := H.argsRead, cL := H.cL, cS := H.cS
      statusOk := H.statusOk, findL := H.findL, findS := H.findS
      mktKeyL := H.mktKeyL, mktKeyS := H.mktKeyS, mktKeyValid := H.mktKeyValid
      mktKeyNotStack := H.mktKeyNotStack, actL := H.actL, actS := H.actS
      sideL := H.sideL, sideS := H.sideS, entryL := H.entryL, entryS := H.entryS
      pnlL := H.pnlL, pnlS := H.pnlS, noAdlL := H.noAdlL, noAdlS := H.noAdlS
      qtyPos := H.qtyPos, leL := H.leL, leS := H.leS, mktL := H.mktL, mktS := H.mktS
      cntL := H.cntL, cntS := H.cntS, fitsSettleL := H.fitsSettleL, fitsSettleS := H.fitsSettleS
      fullMmL := H.fullMmL, fullImL := H.fullImL, fullMmS := H.fullMmS, fullImS := H.fullImS
      fitsRedL := H.fitsRedL, fitsRedS := H.fitsRedS, clampOk := H.clampOk, sprBound := H.sprBound
      payS := H.payS, recvL := H.recvL, payL := H.payL, recvS := H.recvS, freshNz := H.freshNz }
    (fun s5 h0 hGt' hNz room5 hBel05 c5S' hOtherS5 =>
      offMark_payingImStep qf.pfS H.hiS c5S' room5 hNz H.actS
        (by simp [H.sideS, SIDE_SHORT, SIDE_FLAT]) H.leS H.sprBound (H.payS h0 hGt')
        (fun j hj hneJ => hOtherS5 j hj hneJ ▸ H.otherFlatS h0 hGt' j hj hneJ)
        (H.singleImS h0 hGt') (H.fitCapFullS h0 hGt')
        (fun hPart => let hPG := H.partialGateS h0 hGt' hPart
          ⟨hPG.1, hPG.2.1, hPG.2.2.1, fun hp hl hm => hPG.2.2.2 s5 hBel05.1 hp hl hm⟩))
    (fun s5 h0 hLt' hNz room5 hBel05 c5L' hOtherL5 =>
      offMark_payingImStep qf.pfL H.hiL c5L' room5 hNz H.actL
        (by simp [H.sideL, SIDE_LONG, SIDE_FLAT]) H.leL H.sprBound (H.payL h0 hLt')
        (fun j hj hneJ => hOtherL5 j hj hneJ ▸ H.otherFlatL h0 hLt' j hj hneJ)
        (H.singleImL h0 hLt') (H.fitCapFullL h0 hLt')
        (fun hPart => let hPG := H.partialGateL h0 hLt' hPart
          ⟨hPG.1, hPG.2.1, hPG.2.2.1, fun hp hl hm => hPG.2.2.2 s5 hBel05.1 hp hl hm⟩))

private theorem legCloseCapU64_side_ok {oi raw rLeg : UInt64} {s : SvmState}
    (hNoAdl : oi = raw) (hMkt : rLeg ≤ oi) (hPos : 0 < rLeg.toNat) :
    (if (oi == 0 || raw == 0) = true then SolanaM.pure 0
     else if (oi == raw) = true then SolanaM.pure (if rLeg < oi then rLeg else oi)
     else do
       let q ← LeanSVM.Math.mulDiv64 rLeg oi raw
       SolanaM.pure (if q < oi then q else oi)) s = .ok rLeg s := by
  have hle := UInt64.le_iff_toNat_le.mp hMkt
  have h1 : oi ≠ 0 := fun e => by
    rw [e] at hle
    simp at hle
    omega
  have hOiPos : (oi == 0 || raw == 0) = false := by simp [h1, hNoAdl ▸ h1]
  have hCap : (if rLeg < oi then rLeg else oi) = rLeg := by
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) hMkt
  simp [hOiPos, beq_iff_eq.mpr hNoAdl, hCap]
  rfl

/-- Exact `legCloseCapU64` when no ADL is active (`oiSide = rawSide`), the leg at `slot < 8`
    is found by `findLegLoop` on `targetSide` (`SIDE_LONG` or `SIDE_SHORT`), and `0 < L.rawBasis ≤ oiSide`. -/
theorem legCloseCapU64_noAdl_ok {d m p : Ptr} {slot : UInt64} (hi : slot.toNat < 8)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p slot) D M H L)
    (targetSide : UInt8) (hTarget : targetSide = SIDE_LONG ∨ targetSide = SIDE_SHORT)
    (hFind : findLegLoop p M.marketId 0 s = .ok slot s)
    (hSide : L.side = targetSide) (hRawPos : 0 < L.rawBasis.toNat)
    (hNoAdl : (if targetSide = SIDE_LONG then M.oiLong else M.oiShort) =
      (if targetSide = SIDE_LONG then M.rawBasisLong else M.rawBasisShort))
    (hMkt : L.rawBasis ≤ (if targetSide = SIDE_LONG then M.oiLong else M.oiShort)) :
    legCloseCapU64 m p M.marketId targetSide s = .ok L.rawBasis s := by
  have hNotMax : ¬ (slot ≥ MAX_LEGS) := fun h => by
    have hLe := UInt64.le_iff_toNat_le.mp h
    have h8 : MAX_LEGS.toNat = 8 := c_max
    omega
  have hR0 : (L.rawBasis == 0) = false := beq_eq_false_iff_ne.mpr fun e => by
    rw [e] at hRawPos
    simp at hRawPos
  unfold legCloseCapU64
  refine bind_step hFind ?_
  simp only [hNotMax, ↓reduceIte]
  refine bind_step (fieldRun Leg.side c.rl) ?_
  simp only [show (L.side != targetSide) = false from by simp [hSide], Bool.false_eq_true, ↓reduceIte]
  refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
  simp only [hR0, Bool.false_eq_true, ↓reduceIte]
  rcases hTarget with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte] at hNoAdl hMkt ⊢
    exact bind_step (fieldRun Market.oiLong c.rm) (bind_step (fieldRun Market.rawBasisLong c.rm)
      (legCloseCapU64_side_ok hNoAdl hMkt hRawPos))
  · have hNeEq : ¬ (SIDE_SHORT = SIDE_LONG) := by decide
    simp only [hNeEq, ↓reduceIte] at hNoAdl hMkt
    simp only [show (SIDE_SHORT == SIDE_LONG) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact bind_step (fieldRun Market.oiShort c.rm) (bind_step (fieldRun Market.rawBasisShort c.rm)
      (legCloseCapU64_side_ok hNoAdl hMkt hRawPos))

theorem below_writeU64_at {s : SvmState} {a c v : UInt64} {b : Nat} (hc : c.toNat + 8 ≤ 40)
    (hb : a.toNat + 40 ≤ b) (hNw : a.toNat + 40 ≤ 2 ^ 64) :
    HandlerAuto.MemBelowBoundOr b s (s.writeU64 (a + c) v) (fun _ => False) := by
  intro x hx
  have hAdd : (a + c).toNat = a.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact mem_writeU64_outside_span s (a + c) x v (by omega) fun hIn => hx (Or.inl (by
    have := hIn.2
    omega))

theorem below_writeU8_at {s : SvmState} {a c : UInt64} {v : UInt8} {b : Nat} (hc : c.toNat < 40)
    (hb : a.toNat + 40 ≤ b) (hNw : a.toNat + 40 ≤ 2 ^ 64) :
    HandlerAuto.MemBelowBoundOr b s (s.writeU8 (a + c) v) (fun _ => False) := by
  intro x hx
  have hAdd : (a + c).toNat = a.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  exact mem_writeU8_ne s (a + c) x v fun e => hx (Or.inl (by
    rw [e, hAdd]
    omega))

private theorem stack_writeU64_memStackOr {s : SvmState} {addr v : UInt64}
    (hNw : addr.toNat + 8 ≤ 2 ^ 64) (hHi : addr.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    MemStackOr s (s.writeU64 addr v) (fun _ => False) := by
  intro x hx
  have hgt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
  exact mem_writeU64_outside_span s addr x v hNw fun hIn => Nat.not_le_of_lt (Nat.lt_of_lt_of_le hIn.2 hHi) hgt

private theorem stack_writeU8_memStackOr {s : SvmState} {addr : UInt64} {v : UInt8}
    (hHi : addr.toNat < STACK_MEM_HI.toNat) :
    MemStackOr s (s.writeU8 addr v) (fun _ => False) := by
  intro x hx
  have hgt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
  exact mem_writeU8_ne s addr x v fun e => Nat.not_le_of_lt hHi (e ▸ hgt)

theorem write_subArgs_ok (s1 : SvmState) (subArgs mktKey qty execPrice freshCtx : UInt64)
    (allowWide : UInt8) (b : Nat) (hb : subArgs.toNat + 40 ≤ b)
    (hNw : subArgs.toNat + 40 ≤ 2 ^ 64) (hHi : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat) :
    ∃ t2 t3 t4 t5 t6 t7 : SvmState,
      TradeArgs.set_mktKey subArgs mktKey s1 = .ok () t2 ∧
      TradeArgs.set_execPrice subArgs execPrice t2 = .ok () t3 ∧
      TradeArgs.set_freshCtx subArgs freshCtx t3 = .ok () t4 ∧
      TradeArgs.set_mode subArgs 1 t4 = .ok () t5 ∧
      TradeArgs.set_allowWideClose subArgs allowWide t5 = .ok () t6 ∧
      TradeArgs.set_qty subArgs qty t6 = .ok () t7 ∧
      MemStackOr s1 t7 (fun _ => False) ∧
      HandlerAuto.MemBelowBoundOr b s1 t7 (fun _ => False) ∧
      t7.stackSp = s1.stackSp ∧ t7.slot = s1.slot ∧
      t7.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey ∧
      t7.readU8 (subArgs + TradeArgs.modeOff) = 1 ∧
      t7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = allowWide ∧
      t7.readU64 (subArgs + TradeArgs.qtyOff) = qty ∧
      t7.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice ∧
      t7.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx := by
  let s2 := s1.writeU64 (subArgs + 0) mktKey
  let s3 := s2.writeU64 (subArgs + 24) execPrice
  let s4 := s3.writeU64 (subArgs + 32) freshCtx
  let s5 := s4.writeU8 (subArgs + 8) 1
  let s6 := s5.writeU8 (subArgs + 9) allowWide
  let s7 := s6.writeU64 (subArgs + 16) qty
  have w64 (c : UInt64) (hc : c.toNat + 8 ≤ 40) {st : SvmState} (v : UInt64) :
      MemStackOr st (st.writeU64 (subArgs + c) v) (fun _ => False) := by
    have ha : (subArgs + c).toNat = subArgs.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact stack_writeU64_memStackOr (by
      rw [ha]
      omega) (by
      rw [ha]
      omega)
  have w8 (c : UInt64) (hc : c.toNat < 40) {st : SvmState} (v : UInt8) :
      MemStackOr st (st.writeU8 (subArgs + c) v) (fun _ => False) := by
    have ha : (subArgs + c).toNat = subArgs.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact stack_writeU8_memStackOr (by
      rw [ha]
      omega)
  have b64 (c : UInt64) (hc : c.toNat + 8 ≤ 40) {st : SvmState} (v : UInt64) :=
    below_writeU64_at (s := st) (a := subArgs) (c := c) (v := v) (b := b) hc hb hNw
  have b8 (c : UInt64) (hc : c.toNat < 40) {st : SvmState} (v : UInt8) :=
    below_writeU8_at (s := st) (a := subArgs) (c := c) (v := v) (b := b) hc hb hNw
  refine ⟨s2, s3, s4, s5, s6, s7, rfl, rfl, rfl, rfl, rfl, rfl,
    (((((w64 0 (by decide) mktKey).trans_same (w64 24 (by decide) execPrice)).trans_same
      (w64 32 (by decide) freshCtx)).trans_same (w8 8 (by decide) 1)).trans_same
      (w8 9 (by decide) allowWide)).trans_same (w64 16 (by decide) qty),
    (((((b64 0 (by decide) mktKey).trans_same (b64 24 (by decide) execPrice)).trans_same
      (b64 32 (by decide) freshCtx)).trans_same (b8 8 (by decide) 1)).trans_same
      (b8 9 (by decide) allowWide)).trans_same (b64 16 (by decide) qty),
    rfl, rfl, by svm_raw_read, by svm_raw_read, by svm_raw_read,
    by svm_raw_read, by svm_raw_read, by svm_raw_read⟩

/-- Generic `tradeNettedCore` (`mode = 4`) reducing-only forward existence delegating to any
    `tradeCore` (`mode = 1`) existence theorem on the stack-allocated `subArgs`. -/
theorem tradeNettedCore_reducing_of_mode1 {needRoom : Nat} (hNeed : 40 ≤ needRoom)
    {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pSeller pBuyer) {s : SvmState}
    {D : Dex} {M : Market} {HL HS : PortfolioHeader} {LL LS : Leg}
    {slotL slotS mktKey qty execPrice freshCtx : UInt64} {allowWide : UInt8}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8)
    (room : MathSpecs.StackRoom s needRoom) (align : s.stackSp.toNat % 8 = 0)
    (argsRead : s.readU64 (args + TradeArgs.mktKeyOff) = mktKey ∧
      s.readU8 (args + TradeArgs.allowWideCloseOff) = allowWide ∧
      s.readU64 (args + TradeArgs.qtyOff) = qty ∧
      s.readU64 (args + TradeArgs.execPriceOff) = execPrice ∧
      s.readU64 (args + TradeArgs.freshCtxOff) = freshCtx)
    (cL : Ctx s s d m pSeller (legPtrAt pSeller slotL) D M HL LL)
    (cS : Ctx s s d m pBuyer (legPtrAt pBuyer slotS) D M HS LS)
    (findL : findLegLoop pSeller M.marketId 0 s = .ok slotL s)
    (findS : findLegLoop pBuyer M.marketId 0 s = .ok slotS s)
    (mktKeyValid : SpanValid mktKey 32)
    (sideL : LL.side = SIDE_LONG) (sideS : LS.side = SIDE_SHORT)
    (noAdlL : M.oiLong = M.rawBasisLong) (noAdlS : M.oiShort = M.rawBasisShort)
    (qtyPos : 0 < qty.toNat) (leL : qty ≤ LL.rawBasis) (leS : qty ≤ LS.rawBasis)
    (mktL : LL.rawBasis ≤ M.oiLong) (mktS : LS.rawBasis ≤ M.oiShort)
    (hCore : ∀ (subArgs : Ptr) (s7 : SvmState),
      MathSpecs.StackRoom s7 (needRoom - 40) → s7.stackSp.toNat % 8 = 0 →
      s7.slot = s.slot → s7.stackSp.toNat ≤ s.stackSp.toNat →
      MemStackOr s s7 (fun _ => False) →
      HandlerAuto.MemBelowSpOr s s7 (QuadWall d m pSeller pBuyer) →
      s7.readU8 (subArgs + TradeArgs.modeOff) = 1 →
      (s7.readU64 (subArgs + TradeArgs.mktKeyOff) = mktKey ∧
        s7.readU8 (subArgs + TradeArgs.allowWideCloseOff) = allowWide ∧
        s7.readU64 (subArgs + TradeArgs.qtyOff) = qty ∧
        s7.readU64 (subArgs + TradeArgs.execPriceOff) = execPrice ∧
        s7.readU64 (subArgs + TradeArgs.freshCtxOff) = freshCtx) →
      Ctx s7 s7 d m pSeller (legPtrAt pSeller slotL) D M HL LL →
      Ctx s7 s7 d m pBuyer (legPtrAt pBuyer slotS) D M HS LS →
      findLegLoop pSeller M.marketId 0 s7 = .ok slotL s7 →
      findLegLoop pBuyer M.marketId 0 s7 = .ok slotS s7 →
      readPubkey s7 mktKey = readPubkey s mktKey →
      ∃ sPost, tradeCore d m pSeller pBuyer subArgs s7 = .ok () sPost ∧
        MemStackOr s7 sPost (QuadWall d m pSeller pBuyer) ∧
        Market.read sPost m = reducedMkt M LL LS qty ∧
        (qty = LL.rawBasis → Leg.read sPost (legPtrAt pSeller slotL) = zeroLeg) ∧
        (qty < LL.rawBasis → (Leg.read sPost (legPtrAt pSeller slotL)).rawBasis = LL.rawBasis - qty) ∧
        (qty = LS.rawBasis → Leg.read sPost (legPtrAt pBuyer slotS) = zeroLeg) ∧
        (qty < LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer slotS)).rawBasis = LS.rawBasis - qty)) :
    ∃ sPost, tradeNettedCore d m pBuyer pSeller args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSeller pBuyer) ∧
      Market.read sPost m = reducedMkt M LL LS qty ∧
      (qty = LL.rawBasis → Leg.read sPost (legPtrAt pSeller slotL) = zeroLeg) ∧
      (qty < LL.rawBasis → (Leg.read sPost (legPtrAt pSeller slotL)).rawBasis = LL.rawBasis - qty) ∧
      (qty = LS.rawBasis → Leg.read sPost (legPtrAt pBuyer slotS) = zeroLeg) ∧
      (qty < LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer slotS)).rawBasis = LS.rawBasis - qty) := by
  have fL := qf.pfL.leg hiL
  have fS := qf.pfS.leg hiS
  obtain ⟨hMk, hAw, hQy, hPx, hFc⟩ := argsRead
  have hQpos : decide (qty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr qtyPos)
  have hCapB : legCloseCapU64 m pBuyer M.marketId SIDE_SHORT s = .ok LS.rawBasis s :=
    legCloseCapU64_noAdl_ok hiS cS SIDE_SHORT (Or.inr rfl) findS sideS
      (Nat.lt_of_lt_of_le qtyPos (UInt64.le_iff_toNat_le.mp leS))
      (by simpa [show ¬ SIDE_SHORT = SIDE_LONG by decide] using noAdlS)
      (by simpa [show ¬ SIDE_SHORT = SIDE_LONG by decide] using mktS)
  have hCapS : legCloseCapU64 m pSeller M.marketId SIDE_LONG s = .ok LL.rawBasis s :=
    legCloseCapU64_noAdl_ok hiL cL SIDE_LONG (Or.inl rfl) findL sideL
      (Nat.lt_of_lt_of_le qtyPos (UInt64.le_iff_toNat_le.mp leL))
      (by simpa using noAdlL) (by simpa using mktL)
  have hMin : qty ≤ (if LS.rawBasis < LL.rawBasis then LS.rawBasis else LL.rawBasis) := by
    by_cases h : LS.rawBasis < LL.rawBasis
    · simpa [h] using leS
    · simpa [h] using leL
  have hCBoth : (if qty < (if LS.rawBasis < LL.rawBasis then LS.rawBasis else LL.rawBasis)
      then qty else (if LS.rawBasis < LL.rawBasis then LS.rawBasis else LL.rawBasis)) = qty := by
    by_cases h : qty < (if LS.rawBasis < LL.rawBasis then LS.rawBasis else LL.rawBasis)
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact UInt64.le_antisymm (UInt64.not_lt.mp h) hMin
  have h40_al : ((TradeArgs.size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hAllocExec := fwd_stackAlloc TradeArgs.size s (by
    rw [h40_al, h40n]
    exact room.mono (by omega))
  rw [h40_al] at hAllocExec
  let subArgs := s.stackSp - 40
  let s1 := { s with stackSp := subArgs }
  have hSpNat : subArgs.toNat = s.stackSp.toNat - 40 := by
    rw [← h40n]
    exact MathAuto.toNat_sub_eq (by
      rw [h40n]
      have := room.1
      omega)
  have hRoom1 := room.1
  have hRoom2 := room.2
  have hHiBound : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨s2, s3, s4, s5, s6, s7, hStep1, hStep2, hStep3, hStep4, hStep5, hStep6,
      hMem17, hBel17, hSp7, hSlot7, hRdMk, hRdMd, hRdAw, hRdQy, hRdPx, hRdFc⟩ :=
    write_subArgs_ok s1 subArgs mktKey qty execPrice freshCtx allowWide s.stackSp.toNat
      (by omega) (by omega) (by omega)
  have hMem01 : MemStackOr s s1 (fun _ => False) := fun _ _ => rfl
  have hMem07 : MemStackOr s s7 (fun _ => False) := hMem01.trans_same hMem17
  have hBel01 : HandlerAuto.MemBelowBoundOr s.stackSp.toNat s s1 (fun _ => False) := fun _ _ => rfl
  have hMemB07 : HandlerAuto.MemBelowSpOr s s7 (QuadWall d m pSeller pBuyer) :=
    (HandlerAuto.MemBelowBoundOr.weaken (fun _ h => h.elim) hBel01).trans_same
      (hBel17.weaken (fun _ h => h.elim))
  have cL7_0 := cL.stackOnly fL hMem07
  have cS7_0 := cS.stackOnly fS hMem07
  have hMk7 : readPubkey s7 mktKey = readPubkey s mktKey := by
    have eq := hMem07.readPubkey_outside mktKeyValid (off := 0) (by decide) fun _ _ h => h
    rwa [u64_add_0] at eq
  obtain ⟨sPost, hCoreRun, hWallPost, hPostM, hPostL0, hPostL1, hPostS0, hPostS1⟩ :=
    hCore subArgs s7 ⟨by
        rw [hSp7]
        change needRoom - 40 ≤ subArgs.toNat
        omega,
      by
        rw [hSp7]
        change subArgs.toNat ≤ STACK_MEM_HI.toNat
        omega⟩
      (by
        rw [hSp7]
        change subArgs.toNat % 8 = 0
        omega)
      hSlot7 (by
        rw [hSp7]
        change subArgs.toNat ≤ s.stackSp.toNat
        omega)
      hMem07 hMemB07 hRdMd ⟨hRdMk, hRdAw, hRdQy, hRdPx, hRdFc⟩
      ⟨cL7_0.rd, cL7_0.rm, cL7_0.rh, cL7_0.rl, MemStackOr.refl _ _⟩
      ⟨cS7_0.rd, cS7_0.rm, cS7_0.rh, cS7_0.rl, MemStackOr.refl _ _⟩
      (findLegLoop_stackOnly qf.pfL M.marketId 0 hMem07 findL)
      (findLegLoop_stackOnly qf.pfS M.marketId 0 hMem07 findS) hMk7
  have hGt0 : qty > 0 := UInt64.lt_iff_toNat_lt.mpr qtyPos
  have hRemZero : ¬ (qty - qty > 0) := by
    rw [UInt64.sub_self]
    decide
  have hRunNetted : tradeNettedCore d m pBuyer pSeller args s = .ok () sPost := by
    unfold tradeNettedCore
    refine bind_step (show TradeArgs.get_mktKey args s = .ok mktKey s from by
      simpa [TradeArgs.get_mktKey, loadU64, rawLoadU64, TradeArgs.mktKeyOff, u64_add_0] using hMk)
      (bind_step (show TradeArgs.get_allowWideClose args s = .ok allowWide s from by
        simpa [TradeArgs.get_allowWideClose, loadU8, rawLoadU8] using hAw)
      (bind_step (show TradeArgs.get_qty args s = .ok qty s from by
        simpa [TradeArgs.get_qty, loadU64, rawLoadU64] using hQy)
      (bind_step (show TradeArgs.get_execPrice args s = .ok execPrice s from by
        simpa [TradeArgs.get_execPrice, loadU64, rawLoadU64] using hPx)
      (bind_step (show TradeArgs.get_freshCtx args s = .ok freshCtx s from by
        simpa [TradeArgs.get_freshCtx, loadU64, rawLoadU64] using hFc)
      (bind_step (guard hQpos) (bind_step (fieldRun Market.marketId cL.rm)
      (bind_step hCapB (bind_step hCapS ?_))))))))
    rw [hCBoth]
    refine bind_step hAllocExec.run (bind_step hStep1 (bind_step hStep2 (bind_step hStep3 ?_)))
    simp only [hGt0, ↓reduceIte]
    refine bind_step hStep4 (bind_step hStep5 (bind_step hStep6 (bind_step hCoreRun ?_)))
    simp only [hRemZero, ↓reduceIte]
    rfl
  exact ⟨sPost, hRunNetted, (MemStackOr.weaken (fun _ h => h.elim) hMem07).trans_same hWallPost,
    hPostM, hPostL0, hPostL1, hPostS0, hPostS1⟩

/-- Constructive forward existence on compiled `Core.Kernels.tradeNettedCore` (`mode = 4`)
    when the trade is purely risk-reducing (`0 < qty ≤ min LL.rawBasis LS.rawBasis`,
    `pSeller` holds Long `LL` and `pBuyer` holds Short `LS`) at ANY off-mark `execPrice`. -/
theorem tradeNettedCore_reducing_offMark_exists {d m pBuyer pSeller args : Ptr}
    (qf : QuadFrame d m pSeller pBuyer) {s : SvmState}
    (H : NettedOffMarkHyps d m pBuyer pSeller args s) :
    ∃ sPost, tradeNettedCore d m pBuyer pSeller args s = .ok () sPost ∧
      MemStackOr s sPost (QuadWall d m pSeller pBuyer) ∧
      Market.read sPost m = reducedMkt H.M H.LL H.LS H.qty ∧
      (H.qty = H.LL.rawBasis → Leg.read sPost (legPtrAt pSeller H.slotL) = zeroLeg) ∧
      (H.qty < H.LL.rawBasis → (Leg.read sPost (legPtrAt pSeller H.slotL)).rawBasis = H.LL.rawBasis - H.qty) ∧
      (H.qty = H.LS.rawBasis → Leg.read sPost (legPtrAt pBuyer H.slotS) = zeroLeg) ∧
      (H.qty < H.LS.rawBasis → (Leg.read sPost (legPtrAt pBuyer H.slotS)).rawBasis = H.LS.rawBasis - H.qty) :=
  tradeNettedCore_reducing_of_mode1 (by decide) qf H.hiL H.hiS H.room H.align H.argsRead H.cL H.cS
    H.findL H.findS H.mktKeyValid H.sideL H.sideS H.noAdlL H.noAdlS H.qtyPos H.leL H.leS H.mktL H.mktS
    (fun subArgs s7 hRoom7 hAlign7 hSlot7 hSp7le hMem07 hMemB07 hRdMd hArgs7 cL7 cS7 hFL7 hFS7 hMk7 =>
      tradeCore_mode1_offMark_exists qf
        { D := H.D, M := H.M, HL := H.HL, HS := H.HS, LL := H.LL, LS := H.LS
          slotL := H.slotL, slotS := H.slotS, mktKey := H.mktKey, qty := H.qty
          execPrice := H.execPrice, freshCtx := H.freshCtx, allowWide := H.allowWide
          hiL := H.hiL, hiS := H.hiS, room := hRoom7, align := hAlign7
          modeRead := fun _ => hRdMd, argsRead := hArgs7, cL := cL7, cS := cS7
          statusOk := H.statusOk, findL := hFL7, findS := hFS7
          mktKeyL := hMk7.symm ▸ H.mktKeyL, mktKeyS := hMk7.symm ▸ H.mktKeyS
          mktKeyValid := H.mktKeyValid, mktKeyNotStack := H.mktKeyNotStack
          actL := H.actL, actS := H.actS, sideL := H.sideL, sideS := H.sideS
          entryL := H.entryL, entryS := H.entryS, pnlL := H.pnlL, pnlS := H.pnlS
          noAdlL := H.noAdlL, noAdlS := H.noAdlS, qtyPos := H.qtyPos, leL := H.leL, leS := H.leS
          mktL := H.mktL, mktS := H.mktS, cntL := H.cntL, cntS := H.cntS
          fitsSettleL := H.fitsSettleL, fitsSettleS := H.fitsSettleS
          fullMmL := hSlot7 ▸ H.fullMmL, fullImL := hSlot7 ▸ H.fullImL
          fullMmS := hSlot7 ▸ H.fullMmS, fullImS := hSlot7 ▸ H.fullImS
          fitsRedL := hSlot7 ▸ H.fitsRedL, fitsRedS := hSlot7 ▸ H.fitsRedS
          clampOk := H.clampOk, sprBound := H.sprBound
          payS := hSlot7 ▸ H.payS, recvL := hSlot7 ▸ H.recvL
          payL := hSlot7 ▸ H.payL, recvS := hSlot7 ▸ H.recvS
          otherFlatL := fun h0 hLt j hj hNe =>
            (Leg.read_eq_of_memStackOr (qf.pfL.leg hj).vl hMem07 fun _ _ h => h).symm ▸
              H.otherFlatL h0 hLt j hj hNe
          otherFlatS := fun h0 hGt j hj hNe =>
            (Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl hMem07 fun _ _ h => h).symm ▸
              H.otherFlatS h0 hGt j hj hNe
          freshNz := H.freshNz, singleImL := H.singleImL, singleImS := H.singleImS
          fitCapFullL := hSlot7 ▸ H.fitCapFullL, fitCapFullS := hSlot7 ▸ H.fitCapFullS
          partialGateL := fun h0 hLt hQty =>
            let ⟨hM1, hCap1, hIm1, hSup1⟩ := hSlot7 ▸ H.partialGateL h0 hLt hQty
            ⟨hM1, hCap1, hIm1, fun t hMemT hPt hLt' hMt =>
              hSlot7 ▸ hSup1 t (hMemB07.trans_same hMemT hSp7le) hPt hLt' hMt⟩
          partialGateS := fun h0 hGt hQty =>
            let ⟨hM1, hCap1, hIm1, hSup1⟩ := hSlot7 ▸ H.partialGateS h0 hGt hQty
            ⟨hM1, hCap1, hIm1, fun t hMemT hPt hLt' hMt =>
              hSlot7 ▸ hSup1 t (hMemB07.trans_same hMemT hSp7le) hPt hLt' hMt⟩ })

/-! ### Part 3: End-to-End Composition with Compiled `OracleAmmMatcher` and Core Validation -/

/-- Compiled `Core.TradeAndLiqOps.validateMatcherHeader` succeeds on the quote buffer written by
    compiled `OracleAmmMatcher.oracleAmmQuoteBody`. -/
theorem validateMatcherHeader_of_oracleAmm {d : Ptr} {reqSeq : UInt64} {t : SvmState}
    (hMag : t.readU32 (d + AmmOff.magic) = MAGIC_MRET)
    (hSt : t.readU32 (d + AmmOff.status) = 0)
    (hSeq : t.readU64 (d + AmmOff.seq) = reqSeq) :
    Core.TradeAndLiqOps.validateMatcherHeader d reqSeq t = .ok () t := by
  unfold Core.TradeAndLiqOps.validateMatcherHeader MatcherRetHeader.get_magic
    MatcherRetHeader.get_status MatcherRetHeader.get_seq loadU32 loadU64 rawLoadU32 rawLoadU64
  have h1 : MatcherRetHeader.magicOff = AmmOff.magic := rfl
  have h2 : MatcherRetHeader.statusOff = AmmOff.status := rfl
  have h3 : MatcherRetHeader.seqOff = AmmOff.seq := rfl
  simp only [Bind.bind, SolanaM.bind, h1, h2, h3, hMag, hSt, hSeq, beq_self_eq_true, Bool.and_self]
  exact (require_ok_iff ..).mpr ⟨rfl, rfl⟩

/-- Compiled `Core.TradeAndLiqOps.validateMatcherLeg` succeeds on the `(execPrice, fillQty)` slot
    written by compiled `OracleAmmMatcher.oracleAmmQuoteBody` when `limitPrice = 0` (Core
    divergence-guard clamping active) or when `execPrice` respects `limitPrice`. -/
theorem validateMatcherLeg_of_oracleAmm {d maxQty limitPrice : UInt64} {takerIsBuying : UInt8}
    {t : SvmState}
    (hPx : 0 < (t.readU64 (d + AmmOff.quotesBase)).toNat ∧
      (t.readU64 (d + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat)
    (hFill : 0 < (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat ≤ maxQty.toNat)
    (hLim : limitPrice ≠ 0 →
      (takerIsBuying ≠ 0 → t.readU64 (d + AmmOff.quotesBase) ≤ limitPrice) ∧
      (takerIsBuying = 0 → limitPrice ≤ t.readU64 (d + AmmOff.quotesBase))) :
    Core.TradeAndLiqOps.validateMatcherLeg (d + AmmOff.quotesBase) maxQty limitPrice takerIsBuying t =
      .ok (t.readU64 (d + AmmOff.quotesBase), t.readU64 (d + (AmmOff.quotesBase + 8))) t := by
  let px := t.readU64 (d + AmmOff.quotesBase)
  let fq := t.readU64 (d + (AmmOff.quotesBase + 8))
  have hReq : decide (px > 0) && decide (px ≤ MAX_PRICE) && decide (fq > 0) && decide (fq ≤ maxQty) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    exact ⟨⟨⟨hPx.1, hPx.2⟩, hFill.1⟩, hFill.2⟩
  unfold Core.TradeAndLiqOps.validateMatcherLeg
  refine bind_step (show loadU64 (d + AmmOff.quotesBase) 0 t = .ok px t from by
    unfold loadU64 rawLoadU64
    rw [u64_add_0]) ?_
  refine bind_step (show loadU64 (d + AmmOff.quotesBase) 8 t = .ok fq t from by
    unfold loadU64 rawLoadU64
    rw [u64_add_assoc]) ?_
  refine bind_step (guard hReq) ?_
  by_cases hL0 : (limitPrice != 0) = true
  · have hNe : limitPrice ≠ 0 := bne_iff_ne.mp hL0
    simp only [hL0, ↓reduceIte]
    by_cases hB : (takerIsBuying != 0) = true
    · simp only [hB, ↓reduceIte]
      exact bind_step (guard (decide_eq_true ((hLim hNe).1 (bne_iff_ne.mp hB)))) rfl
    · have hB0 : takerIsBuying = 0 := by simpa using hB
      simp only [hB, Bool.false_eq_true, ↓reduceIte]
      exact bind_step (guard (decide_eq_true ((hLim hNe).2 hB0))) rfl
  · simp only [hL0, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Entry-state transport for the paying-side IM gate. A `SuppliedLiveLeg` at the ENTRY state `s`
    (whose market account is `m`) plus the pure post-reduce margin facts about `(LL', M', HL')` give
    the gate's last clause (`∃ sup` at `t`, `cachedIm = newMarginNat ..`) at every `t` in the
    `MemBelowSpOr s t (QuadWall ..)` domain: the context, one-market array, key, owner and size bytes
    are pinned by the frame and the changed leg/header/market come from the three read equalities. -/
theorem payingGate_final_clause_of_entry {d m pL pS p lp ctx slot arr : Ptr} {s t : SvmState}
    {HL' : PortfolioHeader} {LL' : Leg} {M' : Market}
    (h : SuppliedLiveLeg p lp ctx slot s) (hm : AccountView.dataPtr h.market = m)
    (frame : HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS))
    (rh : PortfolioHeader.read t p = HL') (rl : Leg.read t lp = LL') (rm : Market.read t m = M')
    (count : s.readU64 (ctx + 16) = 1) (array : s.readU64 (ctx + 8) = arr)
    (head : s.readU64 arr = h.market)
    (hKey : readPubkey s (AccountView.keyPtr h.market) = LL'.market)
    (safe : ∀ a n, (a, n) ∈ [(ctx, 8), (ctx + 8, 8), (ctx + 16, 8), (arr, 8),
      (AccountView.keyPtr h.market, 32), (AccountView.ownerPtr h.market, 32), (s.readU64 ctx, 32),
      (h.market + ABI.accDataLenOffset, 8)] →
      a.toNat + n.toNat ≤ 2 ^ 64 ∧ s.stackSp.toNat ≤ a.toNat ∧ ∀ x, inSpan a n x → ¬ QuadWall d m pL pS x)
    (hMagic : M'.magic = MAGIC_MARKET) (hOpen : LL'.side ≠ SIDE_FLAT) (hPos : 0 < LL'.rawBasis.toNat)
    (hBk : LL'.bankruptMark = 0) (hEntry : LL'.entryK = kSideOf LL' M')
    (hFresh : (if slot ≥ M'.lastOracleSlot then slot - M'.lastOracleSlot else 0) ≤ M'.maxStaleness)
    (hPost : (M'.lastOracleSlot != slot || LL'.postOracle == 1) = true)
    (hMm : LL'.cachedMm.toNat = newMarginNat LL' M' M'.mmBps) (hFits : SyncFits LL' M' HL')
    (hIm : LL'.cachedIm.toNat = newMarginNat LL' M' M'.imBps) :
    ∃ sup : SuppliedLiveLeg p lp ctx slot t,
      LL'.cachedIm.toNat = newMarginNat LL' (Market.read t (AccountView.dataPtr sup.market))
        (Market.read t (AccountView.dataPtr sup.market)).imBps := by
  have mem a n (ha : (a, n) ∈ [(ctx, 8), (ctx + 8, 8), (ctx + 16, 8), (arr, 8),
      (AccountView.keyPtr h.market, 32), (AccountView.ownerPtr h.market, 32), (s.readU64 ctx, 32),
      (h.market + ABI.accDataLenOffset, 8)]) :=
    frame.read_eq_of_disj (safe a n ha).2.1 (safe a n ha).2.2
  have word a (ha : (a, 8) ∈ [(ctx, 8), (ctx + 8, 8), (ctx + 16, 8), (arr, 8),
      (AccountView.keyPtr h.market, 32), (AccountView.ownerPtr h.market, 32), (s.readU64 ctx, 32),
      (h.market + ABI.accDataLenOffset, 8)]) :=
    frame.readU64_eq_of_disj (safe a 8 ha).2.1 (safe a 8 ha).1 (safe a 8 ha).2.2
  have pid := word ctx (by simp)
  have rarr := (word (ctx + 8) (by simp)).trans array
  have rcnt := (word (ctx + 16) (by simp)).trans count
  have rhead := (word arr (by simp)).trans head
  have size := word (h.market + ABI.accDataLenOffset) (by simp)
  have owner := (readPubkey_eq_of_memEqRange (safe (AccountView.ownerPtr h.market) 32 (by simp)).1
    (mem (AccountView.ownerPtr h.market) 32 (by simp))).symm
  have prog := (readPubkey_eq_of_memEqRange (safe (s.readU64 ctx) 32 (by simp)).1
    (mem (s.readU64 ctx) 32 (by simp))).symm
  have keyT := (readPubkey_eq_of_memEqRange (safe (AccountView.keyPtr h.market) 32 (by simp)).1
    (mem (AccountView.keyPtr h.market) 32 (by simp))).symm
  have legKey : readPubkey t (lp + Leg.marketOff) = LL'.market := by
    rw [← rl]
    rfl
  have key : readPubkey t (AccountView.keyPtr h.market) = readPubkey t (lp + Leg.marketOff) :=
    keyT.trans (hKey.trans legKey.symm)
  rcases h.facts with ⟨vl, own, sz, -, -, -, -, -, -, -, -, -⟩
  refine ⟨⟨h.market, h.market, ?_, Or.inl ⟨h.nonzero, rfl⟩, h.nonzero, ?_⟩, ?_⟩
  · rw [rcnt, rarr, ite_eq_left (by decide), findMktInArrLoop]
    simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
    refine bind_step (a := h.market) (t := t) ?_ ?_
    · simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using
        congrArg (fun x => SvmStep.ok x t) rhead
    · exact bind_step (fwd_pubkeyEq_true _ _ t key).run rfl
  · rw [pid]
    refine ⟨vl, owner.trans (own.trans prog.symm), size.trans sz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [rl, hm, rm, rh]
    all_goals first | assumption | exact hFresh | exact hPost
  · rw [hm, rm]
    exact hIm


/-- Entry stack bytes survive the strengthened gate domain: any `t` with
    `MemBelowSpOr s t (QuadWall ..)` agrees with `s` on every 40-byte stack-backed `freshCtx`
    that sits above the entry stack pointer (the literal `∀ x, inSpan freshCtx 40 x → t.mem x = s.mem x`). -/
theorem gateDomain_preserves_freshCtx {d m pL pS freshCtx : Ptr} {s t : SvmState}
    (frame : HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS))
    (hAbove : s.stackSp.toNat ≤ freshCtx.toNat) (hHi : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (qf : QuadFrame d m pL pS) :
    ∀ x, inSpan freshCtx 40 x → t.mem x = s.mem x := by
  intro x hx
  have h40 : (40 : UInt64).toNat = 40 := rfl
  refine frame x fun hor => hor.elim (fun hl => ?_) (fun hw => ?_)
  · have := hx.1
    omega
  · have := hx.2
    rw [h40] at this
    exact Percolator.Verify.TypedLiqMode1Exists.stack_not_wall qf (by omega) hw

/-- A stack-backed span above the entry stack pointer is untouched and off the wall. -/
theorem stackSpan_safe {d m pL pS a : Ptr} {n : UInt64} {s : SvmState} (qf : QuadFrame d m pL pS)
    (hAbove : s.stackSp.toNat ≤ a.toNat) (hHi : a.toNat + n.toNat ≤ STACK_MEM_HI.toNat) :
    a.toNat + n.toNat ≤ 2 ^ 64 ∧ s.stackSp.toNat ≤ a.toNat ∧ ∀ x, inSpan a n x → ¬ QuadWall d m pL pS x := by
  have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  refine ⟨by omega, hAbove, fun x hx => Percolator.Verify.TypedLiqMode1Exists.stack_not_wall qf (by
    have := hx.2
    omega)⟩


/-- **Non-vacuity of the paying-side IM gate for a stack-backed `freshCtx`.** For a 40-byte
    `freshCtx` and its 8-byte one-market array both living on the stack above the entry stack pointer
    (as `stackAlloc 40` / `stackAlloc 8` in `TradeAndLiqOps` produce), a `SuppliedLiveLeg` at the ENTRY
    state `s` plus the pure post-reduce margin facts about `(LL', M', HL')` yield the gate's last
    clause at EVERY `t` in the strengthened `MemBelowSpOr` domain. No hypothesis mentions `t` beyond
    the three header/leg/market read equalities the gate already provides. -/
theorem payingGate_final_clause_stack_backed {d m pL pS p lp ctx slot arr : Ptr} {s t : SvmState}
    {HL' : PortfolioHeader} {LL' : Leg} {M' : Market} (qf : QuadFrame d m pL pS)
    (h : SuppliedLiveLeg p lp ctx slot s) (hm : AccountView.dataPtr h.market = m)
    (frame : HandlerAuto.MemBelowSpOr s t (QuadWall d m pL pS))
    (rh : PortfolioHeader.read t p = HL') (rl : Leg.read t lp = LL') (rm : Market.read t m = M')
    (count : s.readU64 (ctx + 16) = 1) (array : s.readU64 (ctx + 8) = arr)
    (head : s.readU64 arr = h.market) (hKey : readPubkey s (AccountView.keyPtr h.market) = LL'.market)
    (hCtxLo : s.stackSp.toNat ≤ ctx.toNat) (hCtxHi : ctx.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hArrLo : s.stackSp.toNat ≤ arr.toNat) (hArrHi : arr.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (hOff : ∀ a n, (a, n) ∈ [(AccountView.keyPtr h.market, 32), (AccountView.ownerPtr h.market, 32),
      (s.readU64 ctx, 32), (h.market + ABI.accDataLenOffset, 8)] →
      a.toNat + n.toNat ≤ 2 ^ 64 ∧ s.stackSp.toNat ≤ a.toNat ∧ ∀ x, inSpan a n x → ¬ QuadWall d m pL pS x)
    (hMagic : M'.magic = MAGIC_MARKET) (hOpen : LL'.side ≠ SIDE_FLAT) (hPos : 0 < LL'.rawBasis.toNat)
    (hBk : LL'.bankruptMark = 0) (hEntry : LL'.entryK = TypedGeneralLiveness.kSideOf LL' M')
    (hFresh : (if slot ≥ M'.lastOracleSlot then slot - M'.lastOracleSlot else 0) ≤ M'.maxStaleness)
    (hPost : (M'.lastOracleSlot != slot || LL'.postOracle == 1) = true)
    (hMm : LL'.cachedMm.toNat = newMarginNat LL' M' M'.mmBps) (hFits : SyncFits LL' M' HL')
    (hIm : LL'.cachedIm.toNat = newMarginNat LL' M' M'.imBps) :
    ∃ sup : SuppliedLiveLeg p lp ctx slot t,
      LL'.cachedIm.toNat = newMarginNat LL' (Market.read t (AccountView.dataPtr sup.market))
        (Market.read t (AccountView.dataPtr sup.market)).imBps := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ctxOff (c : UInt64) (hc : c.toNat + 8 ≤ 40) :
      (ctx + c).toNat + (8 : UInt64).toNat ≤ 2 ^ 64 ∧ s.stackSp.toNat ≤ (ctx + c).toNat ∧
      ∀ x, inSpan (ctx + c) 8 x → ¬ QuadWall d m pL pS x := by
    have hc' : (ctx + c).toNat = ctx.toNat + c.toNat := by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      exact u64_add_toNat_noWrap (by omega)
    exact stackSpan_safe (a := ctx + c) (n := 8) qf (by
      rw [hc']
      omega) (by
      rw [hc', h8]
      omega)
  refine payingGate_final_clause_of_entry h hm frame rh rl rm count array head hKey ?_ hMagic hOpen hPos hBk
    hEntry hFresh hPost hMm hFits hIm
  intro a n hmem
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [u64_add_0] using ctxOff 0 (by decide)
  · exact ctxOff 8 (by decide)
  · exact ctxOff 16 (by decide)
  · exact stackSpan_safe qf hArrLo (by
      rw [h8]
      omega)
  all_goals exact hOff _ _ (by simp)

/-- Agreement with the actual post-quote matcher state `tM`: shared Market data, AMM
    Portfolio data and account key, and every byte of the 32-byte response copied to `dCtxCore`.
    The Portfolio account header starts at `fData - ABI.accDataOffset`. -/
def MatcherCoreAgree (dCtx dCtxCore fData mCore : Ptr) (tM sC : SvmState) : Prop :=
  (∀ x, inSpan fData PflOff.size x → sC.mem x = tM.mem x) ∧
  (∀ x, inSpan mCore MktOff.size x → sC.mem x = tM.mem x) ∧
  (∀ x, inSpan (AccountView.keyPtr (fData - ABI.accDataOffset)) 32 x → sC.mem x = tM.mem x) ∧
  (∀ off : UInt64, off.toNat < 32 → sC.readU8 (dCtxCore + off) = tM.readU8 (dCtx + off))

/-- Full response agreement transports each contained 32-bit field, including magic and status. -/
theorem MatcherCoreAgree.response_readU32 {dCtx dCtxCore fData mCore : Ptr} {tM sC : SvmState}
    (h : MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) (off : UInt64)
    (hOff : off.toNat + 4 ≤ 32) :
    sC.readU32 (dCtxCore + off) = tM.readU32 (dCtx + off) := by
  have byte (i : UInt64) (hi : i.toNat < 4) :
      sC.mem (dCtxCore + off + i) = tM.mem (dCtx + off + i) := by
    have hSum : (off + i).toNat < 32 := by
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    simpa only [SvmState.readU8, u64_add_assoc] using h.2.2.2 (off + i) hSum
  have hZero := byte 0 (by decide)
  simp only [u64_add_0] at hZero
  simp only [SvmState.readU32, hZero, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

/-- Full response agreement transports each contained 64-bit field, including sequence and quotes. -/
theorem MatcherCoreAgree.response_readU64 {dCtx dCtxCore fData mCore : Ptr} {tM sC : SvmState}
    (h : MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) (off : UInt64)
    (hOff : off.toNat + 8 ≤ 32) :
    sC.readU64 (dCtxCore + off) = tM.readU64 (dCtx + off) := by
  have hHi : (off + 4).toNat + 4 ≤ 32 := by
    rw [u64_add_toNat_noWrap (a := off) (b := 4) (by
      change off.toNat + 4 < 2 ^ 64
      omega)]
    change off.toNat + 4 + 4 ≤ 32
    omega
  simp only [SvmState.readU64, u64_add_assoc, h.response_readU32 off (by omega),
    h.response_readU32 (off + 4) hHi]

private theorem matcher_fill_bounds {dCtx sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64}
    {mode takerIsLong isRamping : UInt8} {sM st : SvmState} {k feedP feedC fq : UInt64}
    (HM : QuoteHyps dCtx sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping sM st k feedP feedC)
    (hFillEq : fq.toNat = execQty maxQty.toNat (sM.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat
      (ammInvOf sM fData k)) :
    0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧ fq.toNat ≤ ammInvOf sM fData k := by
  have hFacts := amm_reducing_facts sM fData k mode takerIsLong HM.hk HM.hRed
  refine ⟨?_, ?_, ?_⟩
  · rw [hFillEq]
    simp only [execQty, ammInvOf, HM.hk, ↓reduceIte]
    exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨HM.hq, HM.hmf⟩, hFacts.2⟩
  · rw [hFillEq]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  · rw [hFillEq]
    exact Nat.min_le_right _ _

private theorem reducedMkt_oi (M : Market) (LL LS : Leg) (qty : UInt64) :
    (reducedMkt M LL LS qty).oiLong = M.oiLong - qty ∧
    (reducedMkt M LL LS qty).oiShort = M.oiShort - qty := by
  have p1 := debitedMkt_preserves (baseRedMkt M qty) LL qty
  have p2 := debitedMkt_preserves (debitedMkt (baseRedMkt M qty) LL qty) LS qty
  exact ⟨p2.2.2.2.2.2.1.trans p1.2.2.2.2.2.1, p2.2.2.2.2.2.2.1.trans p1.2.2.2.2.2.2.1⟩

/-- **End-to-End Compiled Matcher + Compiled Core Off-Mark Reducing Close (`mode = 1`):**
    For a risk-reducing request (`mode = 1`), compiled `OracleAmmMatcher.oracleAmmQuoteBody` succeeds
    against available AMM inventory `ammInv`, producing positive `fillQty ≤ maxQty` and off-mark
    `execPrice` strictly within Core's divergence guard `coreMaxSlipNat markP imBps mmBps`.
    Compiled Core `validateMatcherHeader` and `validateMatcherLeg` accept the quote, and compiled
    `Core.Kernels.tradeCore` executes the reducing close (`allowWideClose = 0` or `1`) at that
    exact `(execPrice, fillQty)` — updating market OI/rawBasis by `fillQty` and closing/reducing the
    trader's leg even when pre-trade under-IM or below `minMm`! -/
theorem oracleAmm_and_tradeCore_reducing_offMark_exists
    {dCtx sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP imBps mmBps mSlot nAllowed limitPrice : UInt64}
    {takerIsLong isRamping : UInt8} {sM st : SvmState} {k feedP feedC : UInt64}
    (hImMm : mmBps ≤ imBps)
    (hMdLt : coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat < markP.toNat)
    (HM : QuoteHyps dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed
      1 takerIsLong isRamping sM st k feedP feedC)
    (hMode1 : let buying := isBuyingB 1 takerIsLong
      let pad := UInt64.ofNat (confPadNat feedC (sM.readU64 (dCtx + AmmOff.confMultBps)))
      let ammInv := sM.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)
      let maxInv := sM.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let maxSkew := sM.readU64 (dCtx + AmmOff.maxSkewBps)
      let redSp := sM.readU64 (dCtx + AmmOff.reduceSpreadBps)
      let effInv := if ammInv < maxInv then ammInv else maxInv
      let rs := UInt64.ofNat (floorMulDiv effInv.toNat maxSkew.toNat maxInv.toNat)
      let refP := redRef buying markP feedP pad
      let skew := redSkew isRamping rs maxSkew
      absDiffNat (reducingRawValue buying refP skew redSp).toNat markP.toNat ≤
        coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat)
    (dCtxCore dCore mCore pL pS argsCore : Ptr) (qf : QuadFrame dCore mCore pL pS) {sC : SvmState}
    (hLink : ∀ (tM : SvmState),
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 1 takerIsLong isRamping sM = .ok () tM →
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      fq.toNat = execQty maxQty.toNat (sM.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf sM fData k) →
      0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat →
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat →
      (limitPrice ≠ 0 →
        ((if takerIsLong == 0 then (1 : UInt8) else 0) ≠ 0 → px ≤ limitPrice) ∧
        ((if takerIsLong == 0 then (1 : UInt8) else 0) = 0 → limitPrice ≤ px)) ∧
      ∃ HC : Mode1OffMarkHyps dCore mCore pL pS argsCore sC,
        HC.qty = fq ∧ HC.execPrice = px ∧ HC.M.markPrice = markP ∧ HC.M.imBps = imBps ∧
        HC.M.mmBps = mmBps ∧ HC.M.marketId = mid ∧
        HC.allowWide = (if limitPrice != 0 then 1 else 0) ∧
        (takerIsLong ≠ 0 → fData = pS ∧ HC.slotS = k) ∧
        (takerIsLong = 0 → fData = pL ∧ HC.slotL = k) ∧
        MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) :
    ∃ tM sPost,
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 1 takerIsLong isRamping sM = .ok () tM ∧
      MemStackOr sM tM (inSpan dCtx AmmOff.size) ∧
      MatcherCoreAgree dCtx dCtxCore fData mCore tM sC ∧
      Core.TradeAndLiqOps.validateMatcherHeader dCtxCore reqSeq sC = .ok () sC ∧
      Core.TradeAndLiqOps.validateMatcherLeg (dCtxCore + AmmOff.quotesBase) maxQty limitPrice
        (if takerIsLong == 0 then 1 else 0) sC = .ok (px, fq) sC ∧
      0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧ fq.toNat ≤ ammInvOf sM fData k ∧
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat ∧
      tradeCore dCore mCore pL pS argsCore sC = .ok () sPost ∧
      MemStackOr sC sPost (QuadWall dCore mCore pL pS) ∧
      (Market.read sPost mCore).oiLong = (Market.read sC mCore).oiLong - fq ∧
      (Market.read sPost mCore).oiShort = (Market.read sC mCore).oiShort - fq := by
  obtain ⟨tM, hQuote, hMemM, hFillEq, hPosP, hMaxP, hDiv, hMag, hSt, hSeq⟩ :=
    oracleAmmQuoteBody_reducing_within_core_guard hImMm HM hMdLt (fun _ => hMode1)
  obtain ⟨hFillPos, hFillMax, hFillInv⟩ := matcher_fill_bounds HM hFillEq
  obtain ⟨hLim, HC, hEqQ, hEqP, _, _, _, _, _, _, _, hAgree⟩ := hLink tM hQuote hFillEq ⟨hPosP, hMaxP⟩ hDiv
  have hPx := hAgree.response_readU64 AmmOff.quotesBase (by decide)
  have hFq := hAgree.response_readU64 (AmmOff.quotesBase + 8) (by decide)
  have hHdr := validateMatcherHeader_of_oracleAmm
    ((hAgree.response_readU32 AmmOff.magic (by decide)).trans hMag)
    ((hAgree.response_readU32 AmmOff.status (by decide)).trans hSt)
    ((hAgree.response_readU64 AmmOff.seq (by decide)).trans hSeq)
  have hLeg := validateMatcherLeg_of_oracleAmm (d := dCtxCore) (t := sC) (maxQty := maxQty)
    (limitPrice := limitPrice) (takerIsBuying := if takerIsLong == 0 then 1 else 0)
  rw [hPx, hFq] at hLeg
  have hLeg := hLeg ⟨hPosP, hMaxP⟩ ⟨hFillPos, hFillMax⟩ hLim
  obtain ⟨sPost, hCore, hWall, hPostM, _⟩ := tradeCore_mode1_offMark_exists qf HC
  have hOi := reducedMkt_oi HC.M HC.LL HC.LS HC.qty
  have hOiL : (Market.read sPost mCore).oiLong =
      (Market.read sC mCore).oiLong - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    simpa only [hPostM, ← HC.cL.rm, ← hEqQ] using hOi.1
  have hOiS : (Market.read sPost mCore).oiShort =
      (Market.read sC mCore).oiShort - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    simpa only [hPostM, ← HC.cL.rm, ← hEqQ] using hOi.2
  exact ⟨tM, sPost, hQuote, hMemM, hAgree, hHdr, hLeg, hFillPos, hFillMax, hFillInv, hDiv,
    hCore, hWall, hOiL, hOiS⟩

/-- **End-to-End Compiled Matcher + Compiled Core Auto-Netted Reducing Close (`mode = 4`):**
    In `mode = 4` with `limitPrice = 0` (Core `allowWideClose = 0`), compiled `OracleAmmMatcher`
    unconditionally clamps `execPrice` to `markP ± (imBps - mmBps)` (no external feed/skew/spread
    bound required!), satisfies Core's `PErr.execPriceClamp` divergence guard, passes Core
    `validateMatcherHeader` and `validateMatcherLeg`, and succeeds end-to-end on compiled
    `Core.Kernels.tradeNettedCore`! -/
theorem oracleAmm_and_tradeNettedCore_reducing_offMark_exists
    {dCtx sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP imBps mmBps mSlot nAllowed : UInt64}
    {takerIsLong isRamping : UInt8} {sM st : SvmState} {k feedP feedC : UInt64}
    (hImMm : mmBps ≤ imBps)
    (hMdLt : coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat < markP.toNat)
    (HM : QuoteHyps dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed
      4 takerIsLong isRamping sM st k feedP feedC)
    (dCtxCore dCore mCore pBuyer pSeller argsCore : Ptr)
    (qf : QuadFrame dCore mCore pSeller pBuyer) {sC : SvmState}
    (hLink : ∀ (tM : SvmState),
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 4 takerIsLong isRamping sM = .ok () tM →
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      fq.toNat = execQty maxQty.toNat (sM.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf sM fData k) →
      0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat →
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat →
      ∃ HC : NettedOffMarkHyps dCore mCore pBuyer pSeller argsCore sC,
        HC.qty = fq ∧ HC.execPrice = px ∧ HC.allowWide = 0 ∧ HC.M.markPrice = markP ∧
        HC.M.imBps = imBps ∧ HC.M.mmBps = mmBps ∧ HC.M.marketId = mid ∧
        (takerIsLong ≠ 0 → fData = pSeller ∧ HC.slotL = k) ∧
        (takerIsLong = 0 → fData = pBuyer ∧ HC.slotS = k) ∧
        MatcherCoreAgree dCtx dCtxCore fData mCore tM sC) :
    ∃ tM sPost,
      let px := tM.readU64 (dCtx + AmmOff.quotesBase)
      let fq := tM.readU64 (dCtx + (AmmOff.quotesBase + 8))
      oracleAmmQuoteBody dCtx sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot
        nAllowed 4 takerIsLong isRamping sM = .ok () tM ∧
      MemStackOr sM tM (inSpan dCtx AmmOff.size) ∧
      MatcherCoreAgree dCtx dCtxCore fData mCore tM sC ∧
      Core.TradeAndLiqOps.validateMatcherHeader dCtxCore reqSeq sC = .ok () sC ∧
      Core.TradeAndLiqOps.validateMatcherLeg (dCtxCore + AmmOff.quotesBase) maxQty 0
        (if takerIsLong != 0 then 1 else 0) sC = .ok (px, fq) sC ∧
      0 < fq.toNat ∧ fq.toNat ≤ maxQty.toNat ∧ fq.toNat ≤ ammInvOf sM fData k ∧
      absDiffNat px.toNat markP.toNat ≤ coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat ∧
      tradeNettedCore dCore mCore pBuyer pSeller argsCore sC = .ok () sPost ∧
      MemStackOr sC sPost (QuadWall dCore mCore pSeller pBuyer) ∧
      (Market.read sPost mCore).oiLong = (Market.read sC mCore).oiLong - fq ∧
      (Market.read sPost mCore).oiShort = (Market.read sC mCore).oiShort - fq := by
  obtain ⟨tM, hQuote, hMemM, hFillEq, hPosP, hMaxP, hDiv, hMag, hSt, hSeq⟩ :=
    oracleAmmQuoteBody_reducing_within_core_guard hImMm HM hMdLt (fun h => absurd h (by decide))
  obtain ⟨hFillPos, hFillMax, hFillInv⟩ := matcher_fill_bounds HM hFillEq
  obtain ⟨HC, hEqQ, hEqP, _, _, _, _, _, _, _, hAgree⟩ := hLink tM hQuote hFillEq ⟨hPosP, hMaxP⟩ hDiv
  have hPx := hAgree.response_readU64 AmmOff.quotesBase (by decide)
  have hFq := hAgree.response_readU64 (AmmOff.quotesBase + 8) (by decide)
  have hHdr := validateMatcherHeader_of_oracleAmm
    ((hAgree.response_readU32 AmmOff.magic (by decide)).trans hMag)
    ((hAgree.response_readU32 AmmOff.status (by decide)).trans hSt)
    ((hAgree.response_readU64 AmmOff.seq (by decide)).trans hSeq)
  have hLeg := validateMatcherLeg_of_oracleAmm (d := dCtxCore) (t := sC) (maxQty := maxQty)
    (limitPrice := 0) (takerIsBuying := if takerIsLong != 0 then 1 else 0)
  rw [hPx, hFq] at hLeg
  have hLeg := hLeg ⟨hPosP, hMaxP⟩ ⟨hFillPos, hFillMax⟩ (fun h => absurd rfl h)
  obtain ⟨sPost, hCore, hWall, hPostM, _⟩ := tradeNettedCore_reducing_offMark_exists qf HC
  have hOi := reducedMkt_oi HC.M HC.LL HC.LS HC.qty
  have hOiL : (Market.read sPost mCore).oiLong =
      (Market.read sC mCore).oiLong - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    simpa only [hPostM, ← HC.cL.rm, ← hEqQ] using hOi.1
  have hOiS : (Market.read sPost mCore).oiShort =
      (Market.read sC mCore).oiShort - tM.readU64 (dCtx + (AmmOff.quotesBase + 8)) := by
    simpa only [hPostM, ← HC.cL.rm, ← hEqQ] using hOi.2
  exact ⟨tM, sPost, hQuote, hMemM, hAgree, hHdr, hLeg, hFillPos, hFillMax, hFillInv, hDiv,
    hCore, hWall, hOiL, hOiS⟩

end Percolator.Verify.TypedReduceOnlyOffMark

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedReduceOnlyOffMark."
