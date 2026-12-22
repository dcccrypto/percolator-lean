import Percolator.Reward.Proofs.RewardStartFundedExec

/-!
# Percolator.Reward.Proofs.RewardStartTailSpec

Core-free helper lemmas for `startEpochTail` (`epEpochId`, `epEndSlot`, `rewActiveEpochId`) and
`SlotReadback` pubkey readback. ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem mulDiv64Ceil_state_eq {a b d q : UInt64} {s s' : SvmState}
    (h : Math.mulDiv64Ceil a b d s = .ok q s') : s' = s := by
  unfold Math.mulDiv64Ceil at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s0, hReq, h⟩
  rw [((require_ok_iff ..).mp hReq).2] at h
  split at h
  · cases h
    rfl
  · rcases (bind_ok_iff ..).mp h with ⟨q0, s1, hMd, h⟩
    obtain ⟨_, _, hEq1⟩ := (Math.mulDiv64_ok_iff ..).mp hMd
    rw [hEq1] at h
    split at h
    · split at h
      · cases h
        rfl
      · exact ((checkedAdd64_ok_iff ..).mp h).2.2.2
    · split at h
      · cases h
        rfl
      · exact ((checkedAdd64_ok_iff ..).mp h).2.2.2

theorem startEpochTail_id_end (cfg ep : AccountView) (pulled : UInt64) {s0 s' : SvmState}
    (hSp : StackRoom s0 64)
    (hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (hE : (dataPtr ep).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr ep) 112)
    (h : startEpochTail cfg ep false pulled s0 = .ok () s') :
    s'.readU64 (dataPtr ep + EpochOff.epochId) = s0.readU64 (dataPtr cfg + RewOff.activeEpochId) + 1 ∧
    s'.readU64 (dataPtr ep + EpochOff.endSlot) = s0.slot + s0.readU64 (dataPtr cfg + RewOff.epochSlots) ∧
    s'.readU64 (dataPtr cfg + RewOff.activeEpochId) = s0.readU64 (dataPtr cfg + RewOff.activeEpochId) + 1 := by
  unfold startEpochTail at h
  rcases (bind_ok_iff ..).mp h with ⟨roll, _, hLd1, h⟩
  cases hLd1
  rcases (bind_ok_iff ..).mp h with ⟨tot, _, hAddP, h⟩
  obtain ⟨_, hTpEq, _, hS2⟩ := (checkedAdd64_ok_iff ..).mp hAddP
  rw [hTpEq, hS2] at h
  rcases (bind_ok_iff ..).mp h with ⟨minB, _, hLd3, h⟩
  cases hLd3
  rcases (bind_ok_iff ..).mp h with ⟨rate, _, hLd4, h⟩
  cases hLd4
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hReqF, h⟩
  obtain ⟨_, hS5⟩ := (require_ok_iff ..).mp hReqF
  rw [hS5] at h
  rcases (bind_ok_iff ..).mp h with ⟨maxPot, sMax, hMp, h⟩
  have hSmax : sMax = s0 := by
    unfold maxEpochPotU64 at hMp
    split at hMp
    · cases hMp
      rfl
    · dsimp only at hMp
      split at hMp
      · cases hMp
        rfl
      · obtain ⟨f, sA, hmd, hadd⟩ := (bind_ok_iff ..).mp hMp
        obtain ⟨_, _, hEqA⟩ := (Math.mulDiv64_ok_iff ..).mp hmd
        obtain ⟨-, -, -, hSAdd⟩ := (checkedAdd64_ok_iff ..).mp hadd
        exact hSAdd.trans hEqA
  rw [hSmax] at h
  rcases (bind_ok_iff ..).mp h with ⟨vb, sVb, hVb, h⟩
  have hSvb : sVb = s0 := by
    simp only [Bool.false_and] at hVb
    unfold computeVirtBidsU64 at hVb
    split at hVb
    · rcases (bind_ok_iff ..).mp hVb with ⟨_, s1, hReq, hVb⟩
      rw [((require_ok_iff ..).mp hReq).2] at hVb
      rcases (bind_ok_iff ..).mp hVb with ⟨v, s2, hCeil, hVb⟩
      rw [mulDiv64Ceil_state_eq hCeil] at hVb
      rcases (bind_ok_iff ..).mp hVb with ⟨_, s3, hReq2, hPure⟩
      rw [((require_ok_iff ..).mp hReq2).2] at hPure
      cases hPure
      rfl
    · rcases (bind_ok_iff ..).mp hVb with ⟨v, s2, hCeil, hVb⟩
      rw [mulDiv64Ceil_state_eq hCeil] at hVb
      rcases (bind_ok_iff ..).mp hVb with ⟨_, s3, hReq2, hPure⟩
      rw [((require_ok_iff ..).mp hReq2).2] at hPure
      cases hPure
      rfl
  rw [hSvb] at h
  rcases (bind_ok_iff ..).mp h with ⟨epSlots, _, hLdS, h⟩
  cases hLdS
  rcases (bind_ok_iff ..).mp h with ⟨curSlot, sSl, hSl, h⟩
  have hSl' : getClockSlot s0 = .ok curSlot sSl := by
    unfold getSlot at hSl
    unfold getClockSlot getClock
    rcases (bind_ok_iff ..).mp hSl with ⟨buf, sA, hSA, hSl⟩
    rcases (bind_ok_iff ..).mp hSl with ⟨rc, sB, hSB, hSl⟩
    rcases (bind_ok_iff ..).mp hSl with ⟨_, sC, hReq, hLd⟩
    obtain ⟨hRc, hSC⟩ := (require_ok_iff ..).mp hReq
    rw [bind_ok hSA, bind_ok hSB, bind_ok (require_succeeds _ _ _ hRc), ← hSC]
    simpa only [loadU64, UInt64.add_zero] using hLd
  have ⟨hCurEq, _, _, _, hSlAcc⟩ := do_getSlot_ok (by
    have := hSp.1
    omega) hSp.2 hSl'
  subst hCurEq
  rcases (bind_ok_iff ..).mp h with ⟨endSlot, _, hAddE, h⟩
  obtain ⟨_, hEndEq, _, hSEnd⟩ := (checkedAdd64_ok_iff ..).mp hAddE
  rw [hEndEq, hSEnd] at h
  rcases (bind_ok_iff ..).mp h with ⟨oldId, _, hLdId, h⟩
  cases hLdId
  rcases (bind_ok_iff ..).mp h with ⟨newId, _, hAddId, h⟩
  obtain ⟨_, hIdEq, _, hSId⟩ := (checkedAdd64_ok_iff ..).mp hAddId
  rw [hIdEq, hSId] at h
  have hOldIdEq : sSl.readU64 (dataPtr cfg + RewOff.activeEpochId) =
      s0.readU64 (dataPtr cfg + RewOff.activeEpochId) := by
    have hO := u64_add_toNat_noWrap (a := dataPtr cfg) (b := RewOff.activeEpochId) (by
      have : RewOff.activeEpochId.toNat = 352 := rfl
      omega)
    exact readU64_eq_of_memEqRange (by
      have : RewOff.activeEpochId.toNat = 352 := rfl
      omega) fun x hx => hSlAcc x (by
      unfold inSpan at hx
      omega)
  rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, sEId, hStEId, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, sQp, hStQp, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, sVbW, hStVbW, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, sSt, hStSt, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, sEnd, hStEnd, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, sPk, hStPk, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, sCId, hStCId, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, sAq, hStAq, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, sRq, hStRq, hLog⟩
  have hLogM : s'.mem = sRq.mem := by
    unfold log64 at hLog
    cases hLog
    rfl
  have hEId0 := storeU64_ok_elim hStEId
  have hQp0 := storeU64_ok_elim hStQp
  have hVb0 := storeU64_ok_elim hStVbW
  have hSt0 := storeU64_ok_elim hStSt
  have hEnd0 := storeU64_ok_elim hStEnd
  have hCId0 := storeU64_ok_elim hStCId
  have hAq0 := storeU64_ok_elim hStAq
  have hRq0 := storeU64_ok_elim hStRq
  have hEO (o : UInt64) (ho : o.toNat + 8 ≤ 112) : (dataPtr ep + o).toNat = (dataPtr ep).toNat + o.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hCO (o : UInt64) (ho : o.toNat + 8 ≤ 408) : (dataPtr cfg + o).toNat = (dataPtr cfg).toNat + o.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hPkDisjE (o : UInt64) (ho : o.toNat + 8 ≤ 112) :
      sPk.readU64 (dataPtr ep + o) = sEnd.readU64 (dataPtr ep + o) := by
    have hO := hEO o ho
    have h296 : RewOff.activeEpochAcc.toNat = 296 := rfl
    have hCA := u64_add_toNat_noWrap (a := dataPtr cfg) (b := RewOff.activeEpochAcc) (by omega)
    unfold pubkeyCopy at hStPk
    rcases (bind_ok_iff ..).mp hStPk with ⟨w0, _, h0, hStPk⟩
    cases h0
    rcases (bind_ok_iff ..).mp hStPk with ⟨_, s1, h1, hStPk⟩
    rcases (bind_ok_iff ..).mp hStPk with ⟨w1, _, h2, hStPk⟩
    cases h2
    rcases (bind_ok_iff ..).mp hStPk with ⟨_, s2, h3, hStPk⟩
    rcases (bind_ok_iff ..).mp hStPk with ⟨w2, _, h4, hStPk⟩
    cases h4
    rcases (bind_ok_iff ..).mp hStPk with ⟨_, s3, h5, hStPk⟩
    rcases (bind_ok_iff ..).mp hStPk with ⟨w3, _, h6, h7⟩
    cases h6
    have e1 := storeU64_ok_elim h1
    have e3 := storeU64_ok_elim h3
    have e5 := storeU64_ok_elim h5
    have e7 := storeU64_ok_elim h7
    have hW (k : UInt64) (hk : k.toNat ≤ 24) (sX : SvmState) (v : UInt64) :
        (sX.writeU64 (dataPtr cfg + RewOff.activeEpochAcc + k) v).readU64 (dataPtr ep + o) =
          sX.readU64 (dataPtr ep + o) := by
      have hK := u64_add_toNat_noWrap (a := dataPtr cfg + RewOff.activeEpochAcc) (b := k) (by omega)
      exact readU64_writeU64_disjoint_span sX _ _ v (by omega) (by omega) (by
        unfold spansDisjoint at hDisj ⊢
        have : (408 : UInt64).toNat = 408 := rfl
        have : (112 : UInt64).toNat = 112 := rfl
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
    rw [e7, hW 24 (by decide), e5, hW 16 (by decide), e3, hW 8 (by decide), e1]
    simpa only [UInt64.add_zero] using hW 0 (by decide) sEnd (sEnd.readU64 (keyPtr ep))
  have hCfgDisjE (sA sB : SvmState) (oc oe : UInt64) (hoc : oc.toNat + 8 ≤ 408) (hoe : oe.toNat + 8 ≤ 112)
      (v : UInt64) (hW : sB = sA.writeU64 (dataPtr cfg + oc) v) :
      sB.readU64 (dataPtr ep + oe) = sA.readU64 (dataPtr ep + oe) := by
    rw [hW]
    have h1 := hCO oc hoc
    have h2 := hEO oe hoe
    exact readU64_writeU64_disjoint_span sA _ _ v (by omega) (by omega) (by
      unfold spansDisjoint at hDisj ⊢
      have : (408 : UInt64).toNat = 408 := rfl
      have : (112 : UInt64).toNat = 112 := rfl
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
  have hRdF (p : Ptr) : s'.readU64 p = sRq.readU64 p := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hLogM]
  have hBaseDisj (base : Ptr) (sz : Nat) (hFit : base.toNat + sz < 2 ^ 64)
      (sA sB : SvmState) (ow or_ : UInt64) (how : ow.toNat + 8 ≤ sz) (hor : or_.toNat + 8 ≤ sz)
      (hSep : ow.toNat + 8 ≤ or_.toNat ∨ or_.toNat + 8 ≤ ow.toNat)
      (v : UInt64) (hW : sB = sA.writeU64 (base + ow) v) :
      sB.readU64 (base + or_) = sA.readU64 (base + or_) := by
    rw [hW]
    have h1 := u64_add_toNat_noWrap (a := base) (b := ow) (by omega)
    have h2 := u64_add_toNat_noWrap (a := base) (b := or_) (by omega)
    exact readU64_writeU64_disjoint_span sA _ _ v (by omega) (by omega) (by
      unfold spansDisjoint
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hRdF, hCfgDisjE _ _ RewOff.rolloverQuote EpochOff.epochId (by decide) (by decide) _ hRq0,
      hCfgDisjE _ _ RewOff.activeQuote EpochOff.epochId (by decide) (by decide) _ hAq0,
      hCfgDisjE _ _ RewOff.activeEpochId EpochOff.epochId (by decide) (by decide) _ hCId0,
      hPkDisjE EpochOff.epochId (by decide),
      hBaseDisj (dataPtr ep) 112 hE _ _ EpochOff.endSlot EpochOff.epochId (by decide) (by decide) (by decide) _ hEnd0,
      hBaseDisj (dataPtr ep) 112 hE _ _ EpochOff.startSlot EpochOff.epochId (by decide) (by decide) (by decide) _ hSt0,
      hBaseDisj (dataPtr ep) 112 hE _ _ EpochOff.virtBids EpochOff.epochId (by decide) (by decide) (by decide) _ hVb0,
      hBaseDisj (dataPtr ep) 112 hE _ _ EpochOff.quotePot EpochOff.epochId (by decide) (by decide) (by decide) _ hQp0,
      hEId0, readU64_writeU64_same', hOldIdEq]
  · rw [hRdF, hCfgDisjE _ _ RewOff.rolloverQuote EpochOff.endSlot (by decide) (by decide) _ hRq0,
      hCfgDisjE _ _ RewOff.activeQuote EpochOff.endSlot (by decide) (by decide) _ hAq0,
      hCfgDisjE _ _ RewOff.activeEpochId EpochOff.endSlot (by decide) (by decide) _ hCId0,
      hPkDisjE EpochOff.endSlot (by decide), hEnd0, readU64_writeU64_same']
  · rw [hRdF,
      hBaseDisj (dataPtr cfg) 408 hC _ _ RewOff.rolloverQuote RewOff.activeEpochId
        (by decide) (by decide) (by decide) _ hRq0,
      hBaseDisj (dataPtr cfg) 408 hC _ _ RewOff.activeQuote RewOff.activeEpochId
        (by decide) (by decide) (by decide) _ hAq0,
      hCId0, readU64_writeU64_same', hOldIdEq]

end Percolator.Reward.Proofs
