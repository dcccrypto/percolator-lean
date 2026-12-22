import Percolator.Matchers.Proofs.OracleAmmMatcherNVKit

/-!
# Percolator.Matchers.Proofs.OracleAmmQuoteNV

Substantive kernel-checked non-vacuity witnesses for `OracleAmmQuote` (A2):
1. Increasing (flat-book) AMM quote with `MatcherReturnOk` post-state and positive fill.
2. Reducing / non-flat AMM quote (`SIDE_LONG` leg with `rawBasis = 50_000 < maxQty = 100_000`,
   `paused = 1`, `mode = 1`) proving `MatcherReturnOk` post-state and exact inventory-capped
   fill (`fillQ = leg.rawBasis = 50_000`).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify
open Percolator Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit Percolator.Matchers.Abi

private def aQuoteIncAccts : List ChainAcct :=
  [mkInitAmmCtx 0 50 0 0, mkAmmFeedAcct 1_000_000 0 10, mkAmmPflAcct 10_000_000]

private def aQuoteIncChain : Chain := WitnessAuto.mkChain 10 aQuoteIncAccts

private def aQuoteIncIx : ByteArray := quoteAmmIx1 99 0 1 0 1 100_000 0 1_000_000 500

private def aQuoteRedAccts : List ChainAcct :=
  [mkInitAmmCtx 1 50 0 0, mkAmmFeedAcct 1_000_000 0 10,
   mkAmmPflAcctWithLeg 10_000_000 SIDE_LONG 1 50_000 10]

private def aQuoteRedChain : Chain := WitnessAuto.mkChain 10 aQuoteRedAccts

private def aQuoteRedIx : ByteArray := quoteAmmIx1 100 1 0 0 1 100_000 0 1_000_000 500

private theorem aQuoteIncB : AgaveTxBounds aQuoteIncChain aQuoteMetas [] aQuoteIncIx := by
  refine mkABounds (by decide) ?_ (by decide +kernel)
  intro m hm
  simp only [aQuoteMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem aQuoteRedB : AgaveTxBounds aQuoteRedChain aQuoteMetas [] aQuoteRedIx := by
  refine mkABounds (by decide) ?_ (by decide +kernel)
  intro m hm
  simp only [aQuoteMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem aQuoteIncOk :
    oracleAmmOk aQuoteIncChain aPid aQuoteMetas [] aQuoteIncIx = true := by
  decide +kernel

private theorem aQuoteRedOk :
    oracleAmmOk aQuoteRedChain aPid aQuoteMetas [] aQuoteRedIx = true := by
  decide +kernel

private theorem aQuoteIncAllow1 :
    (readAmmCtx (aQuoteIncChain.acctOrEmpty aCtxKey).data).allowedCount.toNat = 1 := by
  decide +kernel

private theorem aQuoteRedAllow1 :
    (readAmmCtx (aQuoteRedChain.acctOrEmpty aCtxKey).data).allowedCount.toNat = 1 := by
  decide +kernel

private theorem aQuoteIncFillFormulaPos :
    let ctxData := (aQuoteIncChain.acctOrEmpty aCtxKey).data
    let lpData := (aQuoteIncChain.acctOrEmpty aPflKey).data
    let s0 := readAmmSlot ctxData 0
    let ammSlot := findPflLegIdx lpData (byteArrayReadU64 aQuoteIncIx 40)
    let leg := readPflLeg lpData ammSlot
    let ammSide := if ammSlot < MAX_LEGS.toNat then leg.side else SIDE_FLAT
    let ammInv := if ammSlot < MAX_LEGS.toNat then leg.rawBasis else 0
    let mode := byteArrayRead aQuoteIncIx 32
    let takerIsLong := byteArrayRead aQuoteIncIx 33
    let isBuying := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
    let isReducing :=
      (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
      (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
    let maxQty := byteArrayReadU64 aQuoteIncIx 48
    let rawFill := if maxQty < s0.maxFillQty then maxQty else s0.maxFillQty
    0 < (if isReducing && rawFill > ammInv then ammInv else rawFill) := by
  decide +kernel

private theorem aQuoteRedLegFacts :
    let legIdx := findPflLegIdx (aQuoteRedChain.acctOrEmpty aPflKey).data
      (byteArrayReadU64 aQuoteRedIx 40)
    let leg := readPflLeg (aQuoteRedChain.acctOrEmpty aPflKey).data legIdx
    legIdx < MAX_LEGS.toNat ∧ leg.side = SIDE_LONG ∧
    0 < leg.rawBasis ∧ leg.rawBasis < byteArrayReadU64 aQuoteRedIx 48 ∧
    (readAmmCtx (aQuoteRedChain.acctOrEmpty aCtxKey).data).paused = 1 := by
  decide +kernel

private theorem aQuoteRedFillFormulaEq :
    let ctxData := (aQuoteRedChain.acctOrEmpty aCtxKey).data
    let lpData := (aQuoteRedChain.acctOrEmpty aPflKey).data
    let s0 := readAmmSlot ctxData 0
    let ammSlot := findPflLegIdx lpData (byteArrayReadU64 aQuoteRedIx 40)
    let leg := readPflLeg lpData ammSlot
    let ammSide := if ammSlot < MAX_LEGS.toNat then leg.side else SIDE_FLAT
    let ammInv := if ammSlot < MAX_LEGS.toNat then leg.rawBasis else 0
    let mode := byteArrayRead aQuoteRedIx 32
    let takerIsLong := byteArrayRead aQuoteRedIx 33
    let isBuying := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
    let isReducing :=
      (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
      (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
    let maxQty := byteArrayReadU64 aQuoteRedIx 48
    let rawFill := if maxQty < s0.maxFillQty then maxQty else s0.maxFillQty
    (if isReducing && rawFill > ammInv then ammInv else rawFill) = leg.rawBasis := by
  decide +kernel

theorem oracleAmmQuoteAuthRiskReturnAndFrameNV_of_a2
    (hA2 : OracleAmmQuoteAuthRiskReturnAndFrame) :
    OracleAmmQuoteAuthRiskReturnAndFrameNV := by
  have hB := aQuoteIncB
  have hL : Live aQuoteIncChain aQuoteMetas := by
    refine live_of_lamports_pos ?_
    intro a ha
    simp only [aQuoteIncAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · decide
    · decide
    · decide
  have hPos : 0 < aQuoteIncIx.size := by decide
  have hOp : byteArrayRead aQuoteIncIx 0 = 2 := by decide
  have hOk := aQuoteIncOk
  obtain ⟨ctx, feedAcc, lpPfl, rest, ctx', mSlot, hMs, _, _, _, h80, hK1Eq, _, _, _, _, _,
    hSlotLt, _, _, _, _, _, _, _, _, _, hLook, _, hRet, hPPos, hPLe, hFLe, _, hContent,
    _, _, _, _, _, _, _, _, _, _, hFrame⟩ :=
    hA2 aQuoteIncChain aPid aQuoteMetas [] aQuoteIncIx hB hL hPos hOp hOk
  have hCtxEq : ctx = ⟨aCtxKey, true⟩ := by
    cases hMs
    rfl
  have hLpEq : lpPfl = ⟨aPflKey, false⟩ := by
    cases hMs
    rfl
  have hSlot0 : mSlot = 0 := by
    have hAllow1 : (readAmmCtx (aQuoteIncChain.acctOrEmpty ctx.key).data).allowedCount.toNat = 1 := by
      rw [hCtxEq]
      exact aQuoteIncAllow1
    omega
  have hK1 : (byteArrayRead aQuoteIncIx 1).toNat = 1 := by
    rw [hK1Eq]
    rfl
  have hSeq : byteArrayReadU64 aQuoteIncIx 24 = (98 : UInt64) + 1 := by decide
  have hRetOk : MatcherReturnOk aQuoteIncChain
      (runOracleAmm aQuoteIncChain aPid aQuoteMetas [] aQuoteIncIx) ctx.key aQuoteIncIx 98 := by
    refine ⟨ctx', hLook, by omega, by
      have : MAX_LEGS.toNat = 8 := rfl
      omega, by omega, ?_, ?_, hFrame⟩
    · rw [← hSeq]
      exact hRet
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨hPPos, hPLe, hFLe⟩
  have hQtyPos : 0 < readQuoteQty
      ((runOracleAmm aQuoteIncChain aPid aQuoteMetas [] aQuoteIncIx).acctOrEmpty ctx.key).data 0 := by
    have hAcEq : ((runOracleAmm aQuoteIncChain aPid aQuoteMetas [] aQuoteIncIx).acctOrEmpty
        ctx.key).data = ctx'.data := by
      simp [Chain.acctOrEmpty, hLook]
    rw [hAcEq]
    unfold OracleAmmQuoteContent at hContent
    obtain ⟨_, _, _, _, _, _, _, _, hFillEq, _⟩ := hContent
    rw [hFillEq, hSlot0, hCtxEq, hLpEq]
    exact aQuoteIncFillFormulaPos
  -- Concrete reducing / non-flat AMM quote witness
  have hBR := aQuoteRedB
  have hLR : Live aQuoteRedChain aQuoteMetas := by
    refine live_of_lamports_pos ?_
    intro a ha
    simp only [aQuoteRedAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · decide
    · decide
    · decide
  have hPosR : 0 < aQuoteRedIx.size := by decide
  have hOpR : byteArrayRead aQuoteRedIx 0 = 2 := by decide
  have hOkR := aQuoteRedOk
  obtain ⟨ctxR, feedAccR, lpPflR, restR, ctx'R, mSlotR, hMsR, _, _, _, h80R, hK1EqR, _, _, _, _, _,
    hSlotLtR, _, _, _, _, _, _, _, _, _, hLookR, _, hRetR, hPPosR, hPLeR, hFLeR, _, hContentR,
    _, _, _, _, _, _, _, _, _, _, hFrameR⟩ :=
    hA2 aQuoteRedChain aPid aQuoteMetas [] aQuoteRedIx hBR hLR hPosR hOpR hOkR
  have hEqMetas : ctxR = ctx ∧ lpPflR = lpPfl := by
    cases hMs
    cases hMsR
    exact ⟨rfl, rfl⟩
  rw [hEqMetas.1] at hSlotLtR hLookR hContentR hFrameR
  rw [hEqMetas.2] at hContentR
  have hSlot0R : mSlotR = 0 := by
    have hAllow1 : (readAmmCtx (aQuoteRedChain.acctOrEmpty ctx.key).data).allowedCount.toNat = 1 := by
      rw [hCtxEq]
      exact aQuoteRedAllow1
    omega
  have hK1R : (byteArrayRead aQuoteRedIx 1).toNat = 1 := by
    rw [hK1EqR]
    rfl
  have hSeqR : byteArrayReadU64 aQuoteRedIx 24 = (99 : UInt64) + 1 := by decide
  have hRetOkR : MatcherReturnOk aQuoteRedChain
      (runOracleAmm aQuoteRedChain aPid aQuoteMetas [] aQuoteRedIx) ctx.key aQuoteRedIx 99 := by
    refine ⟨ctx'R, hLookR, by omega, by
      have : MAX_LEGS.toNat = 8 := rfl
      omega, by omega, ?_, ?_, hFrameR⟩
    · rw [← hSeqR]
      exact hRetR
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨hPPosR, hPLeR, hFLeR⟩
  have hLegFacts :
      let legIdx := findPflLegIdx (aQuoteRedChain.acctOrEmpty lpPfl.key).data
        (byteArrayReadU64 aQuoteRedIx 40)
      let leg := readPflLeg (aQuoteRedChain.acctOrEmpty lpPfl.key).data legIdx
      legIdx < MAX_LEGS.toNat ∧ leg.side = SIDE_LONG ∧
      0 < leg.rawBasis ∧ leg.rawBasis < byteArrayReadU64 aQuoteRedIx 48 ∧
      (readAmmCtx (aQuoteRedChain.acctOrEmpty ctx.key).data).paused = 1 := by
    rw [hCtxEq, hLpEq]
    exact aQuoteRedLegFacts
  have hFillRedEq :
      readQuoteQty ((runOracleAmm aQuoteRedChain aPid aQuoteMetas [] aQuoteRedIx).acctOrEmpty
          ctx.key).data 0 =
        (readPflLeg (aQuoteRedChain.acctOrEmpty lpPfl.key).data
          (findPflLegIdx (aQuoteRedChain.acctOrEmpty lpPfl.key).data
            (byteArrayReadU64 aQuoteRedIx 40))).rawBasis := by
    have hAcEq : ((runOracleAmm aQuoteRedChain aPid aQuoteMetas [] aQuoteRedIx).acctOrEmpty
        ctx.key).data = ctx'R.data := by
      simp [Chain.acctOrEmpty, hLookR]
    rw [hAcEq]
    unfold OracleAmmQuoteContent at hContentR
    obtain ⟨_, _, _, _, _, _, _, _, hFillEqR, _⟩ := hContentR
    rw [hFillEqR, hSlot0R, hCtxEq, hLpEq]
    exact aQuoteRedFillFormulaEq
  exact ⟨aQuoteIncChain, aQuoteRedChain, aPid, aQuoteMetas, [], aQuoteIncIx, aQuoteRedIx,
    ctx, feedAcc, lpPfl, rest, 98, 99, hMs,
    hB, hL, hPos, hOp, hOk, hRetOk, hQtyPos,
    hBR, hLR, hPosR, hOpR, hOkR,
    hLegFacts.1, hLegFacts.2.1, hLegFacts.2.2.1, hLegFacts.2.2.2.1, hLegFacts.2.2.2.2,
    hRetOkR, hFillRedEq⟩

end Percolator.Matchers.Proofs
