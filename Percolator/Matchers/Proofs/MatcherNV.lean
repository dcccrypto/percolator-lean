import Percolator.Matchers.Proofs.Common
import Percolator.Matchers.Abi.Matcher

/-!
# Percolator.Matchers.Proofs.MatcherNV

Concrete outer-existential (`∃`) non-vacuity witnesses (`*NV`) paired 1-to-1 with all 4
universal security promises for `Percolator.Matcher` (`PropAMM`).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Matcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit Percolator.Matchers.Abi

private theorem mkBounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (h1 : ms.length ≤ 255)
    (h2 : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (h3 : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size + 32 < 2 ^ 64) :
    AgaveTxBounds c ms sg ix :=
  ⟨h1, h2, h3⟩

theorem matcherInitPinsAuthorityAndFrameNV_proved : MatcherInitPinsAuthorityAndFrameNV := by
  let c := WitnessAuto.mkChain 10 [mkFreshPropCtx, mkOtherAcct]
  let ix := initPropIx 0 50 20 500 7
  refine ⟨c, mPid, mInitMetas, [mCtxKey, mOwnerKey], ix, ?_, ?_, by decide, by decide, ?_⟩
  · refine mkBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [mInitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · decide +kernel
    · decide +kernel
  · refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · decide
    · decide
  · decide +kernel

theorem matcherUpdateAuthAndImmutableAllowlistNV_proved :
    MatcherUpdateAuthAndImmutableAllowlistNV := by
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 20 500 7]
  let ix := updatePropIx 1 80 10 250
  refine ⟨c, mPid, mInitMetas, [mOwnerKey], ix, ?_, ?_, by decide, by decide, ?_⟩
  · refine mkBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [mInitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · decide +kernel
    · decide +kernel
  · refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    decide
  · decide +kernel

theorem matcherQuoteBoundsReturnAndFrameNV_of_m3
    (hM3 : MatcherQuoteBoundsReturnAndFrame) : MatcherQuoteBoundsReturnAndFrameNV := by
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 0 500 7]
  let ix := quotePropIx1 42 0 1 0 7 300 0 1_000_000 500
  have hB : AgaveTxBounds c mQuoteMetas [] ix := by
    refine mkBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [mQuoteMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    decide +kernel
  have hL : Live c mQuoteMetas := by
    refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    decide
  have hPos : 0 < ix.size := by decide
  have hOp : byteArrayRead ix 0 = 2 := by decide
  have hOk : matcherOk c mPid mQuoteMetas [] ix = true := by decide +kernel
  obtain ⟨ctx, rest, ctx', hMs, _, _, _, _, hK1, hK8, hFits, _, _, hLook, _, hRet, hLegs, _, _, _, _, _, _,
    _, hFrame⟩ := hM3 c mPid mQuoteMetas [] ix hB hL hPos hOp hOk
  have hCtxEq : ctx = ⟨mCtxKey, true⟩ := by
    cases hMs
    rfl
  have hSeq : byteArrayReadU64 ix 24 = (41 : UInt64) + 1 := by decide
  have hRetOk : MatcherReturnOk c (runMatcher c mPid mQuoteMetas [] ix) ctx.key ix 41 := by
    refine ⟨ctx', hLook, hK1, hK8, hFits, ?_, ?_, hFrame⟩
    · rw [← hSeq]
      exact hRet
    · intro j hj
      have hj0 : j = 0 := by
        have hK : (byteArrayRead ix 1).toNat = 1 := by decide
        omega
      subst hj0
      have hL0 := hLegs 0 hj
      unfold PropQuoteLegBound at hL0
      obtain ⟨_, _, _, _, _, hPPos, _, _, hFLe, _, _, hPMax⟩ := hL0
      refine ⟨hPPos, hPMax (Or.inr (by decide)), hFLe⟩
  have hQtyPos : 0 < readQuoteQty ((runMatcher c mPid mQuoteMetas [] ix).acctOrEmpty ctx.key).data 0 := by
    have hL0 := hLegs 0 (by decide)
    unfold PropQuoteLegBound at hL0
    have hFillEq := hL0.2.2.2.2.2.2.2.1
    have hAcEq : ((runMatcher c mPid mQuoteMetas [] ix).acctOrEmpty ctx.key).data = ctx'.data := by
      simp [Chain.acctOrEmpty, hLook]
    rw [hAcEq, hFillEq, hCtxEq]
    decide +kernel
  exact ⟨c, mPid, mQuoteMetas, [], ix, ctx, rest, 41, hMs, hB, hL, hPos, hOp, hOk, hRetOk, hQtyPos⟩

theorem matcherRejectsBadAuthOrPausedOrUnknownNV_of_reject
    (hRej : MatcherRejectsBadAuthOrPausedOrUnknown) :
    MatcherRejectsBadAuthOrPausedOrUnknownNV := by
  let c := WitnessAuto.mkChain 10 [mkInitPropCtx 0 50 20 500 7]
  let ix := updatePropIx 1 80 10 250
  have hBGood : AgaveTxBounds c mInitMetas [mOwnerKey] ix := by
    refine mkBounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [mInitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · decide +kernel
    · decide +kernel
  have hBBad : AgaveTxBounds c mInitMetas [] ix := ⟨hBGood.1, hBGood.2.1, by decide +kernel⟩
  have hBad := hRej c mPid mInitMetas [] ix hBBad (by decide)
    (Or.inr (Or.inl ⟨by decide, fun ctx owner rest hEq => by
      cases hEq
      exact Or.inl (by simp)⟩))
  exact ⟨c, mPid, ⟨mCtxKey, true⟩, ⟨mOwnerKey, false⟩, [], [mOwnerKey], ix, ix,
    hBGood, hBBad, by decide, by decide, by decide, by decide, by decide +kernel, hBad.1, hBad.2⟩

end Percolator.Matchers.Proofs
