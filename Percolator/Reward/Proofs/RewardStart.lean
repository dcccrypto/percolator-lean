import Percolator.Reward.Audit.Reward
import Percolator.Reward.Abi.Reward
import Percolator.Verify.TypedRewardModuleSpecs
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.TypedCpi
import Percolator.Reward.Proofs.RewardHelpers

namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi
open Percolator.Verify.TypedRewardModuleSpecs

/-! ### 1. Op 1 (`StartEpoch`) Proofs & Non-Vacuity Witnesses -/

private theorem defaultCpi_rejects_claimReward (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hOp : mem inv.dataPtr = IxOp.claimReward) :
    (defaultCpiHandler mem inv).1 ≠ 0 := by
  have hNe : ∀ k : UInt32, k.toUInt8 ≠ IxOp.claimReward → memReadU32 mem inv.dataPtr ≠ k := by
    intro k hk hEq
    exact hk (by rw [← hEq, memReadU32_toUInt8, hOp])
  have hOne : ((1 : UInt64), mem).1 ≠ 0 := show (1 : UInt64) ≠ 0 by decide
  unfold defaultCpiHandler
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none => exact hOne
  | some resolved =>
    dsimp only
    by_cases hSys : (memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
        memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24) == 0) = true
    · rw [ite_eq_left hSys]
      by_cases hLen : inv.dataLen < 4
      · rw [ite_eq_left hLen]
        exact hOne
      · rw [ite_eq_right hLen,
          ite_eq_right (fun h => hNe 2 (by decide) (beq_iff_eq.mp h)),
          ite_eq_right (fun h => hNe 8 (by decide) (beq_iff_eq.mp h)),
          ite_eq_right (fun h => hNe 1 (by decide) (beq_iff_eq.mp h))]
        exact hOne
    · rw [ite_eq_right hSys]
      by_cases hSpl : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
          memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
          memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true
      · rw [ite_eq_left hSpl]
        by_cases hLen : inv.dataLen < 1
        · rw [ite_eq_left hLen]
          exact hOne
        · rw [ite_eq_right hLen]
          rw [hOp]
          have h3 : ¬((IxOp.claimReward == 3) = true) := by decide
          have h12 : ¬((IxOp.claimReward == 12) = true) := by decide
          have h7 : ¬((IxOp.claimReward == 7) = true) := by decide
          have h8 : ¬((IxOp.claimReward == 8) = true) := by decide
          have h6 : ¬((IxOp.claimReward == 6) = true) := by decide
          have h18 : ¬((IxOp.claimReward == 18) = true) := by decide
          rw [ite_eq_right h3, ite_eq_right h12, ite_eq_right h7, ite_eq_right h8,
            ite_eq_right h6, ite_eq_right h18]
          exact hOne
      · rw [ite_eq_right hSpl]
        exact hOne

private theorem cpiClaimReward_fails_default (percProg : AccountView) (accs7Ptr : Ptr)
    (claimAmt : UInt64) (cfgKeyPtr : Ptr) (bump : UInt8) (s : SvmState)
    (hDef : s.cpiHandler = defaultCpiHandler)
    (hSp : 632 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∀ s', cpiClaimReward percProg accs7Ptr claimAmt cfgKeyPtr bump s ≠ .ok () s' := by
  intro s' hOk
  unfold cpiClaimReward at hOk
  iterate 7
    obtain ⟨_, _, hLd, hOk⟩ := (bind_ok_iff ..).mp hOk
    cases hLd
  obtain ⟨buf, s1, hAlloc, hOk⟩ := (bind_ok_iff ..).mp hOk
  have hBufEq : buf = s.stackSp - 632 ∧ s1 = { s with stackSp := s.stackSp - 632 } := by
    unfold stackAlloc rawStackAlloc at hAlloc
    cases hAlloc
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hBufEq
  have hBufHi : (s.stackSp - 632).toNat + 632 ≤ STACK_MEM_HI.toNat := by
    rw [u64_sub_toNat_noWrap (b := 632) hSp]
    change s.stackSp.toNat - 632 + 632 ≤ STACK_MEM_HI.toNat
    omega
  have hStackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨_, s2, hU8, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s3, hU64, hOk⟩ := (bind_ok_iff ..).mp hOk
  have hAdd (k : Nat) (hk : k ≤ 632) :
      (s.stackSp - 632 + UInt64.ofNat k).toNat = (s.stackSp - 632).toNat + k :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have h544 : (s.stackSp - 632 + 544).toNat = (s.stackSp - 632).toNat + 544 := hAdd 544 (by decide)
  have h560 : (s.stackSp - 632 + 560).toNat = (s.stackSp - 632).toNat + 560 := hAdd 560 (by decide)
  have h40 : (s.stackSp - 632 + 40).toNat = (s.stackSp - 632).toNat + 40 := hAdd 40 (by decide)
  have h152 : (s.stackSp - 632 + 152).toNat = (s.stackSp - 632).toNat + 152 := hAdd 152 (by decide)
  have h24 : (s.stackSp - 632 + 24).toNat = (s.stackSp - 632).toNat + 24 := hAdd 24 (by decide)
  have hOp3 : s3.mem (s.stackSp - 632 + 544) = IxOp.claimReward := by
    cases hU8
    cases hU64
    have hD1 : (s.stackSp - 632 + 544 + 1).toNat = (s.stackSp - 632).toNat + 545 := by
      rw [u64_add_toNat_noWrap (a := s.stackSp - 632 + 544) (b := 1) (by
            change _ + 1 < _
            omega), h544]
      rfl
    have hOut : (({ s with stackSp := s.stackSp - 632 }.writeU8 (s.stackSp - 632 + 544 + 0) IxOp.claimReward).writeU64
        (s.stackSp - 632 + 544 + 1) claimAmt).mem (s.stackSp - 632 + 544) =
        ({ s with stackSp := s.stackSp - 632 }.writeU8 (s.stackSp - 632 + 544 + 0) IxOp.claimReward).mem
          (s.stackSp - 632 + 544) :=
      mem_writeU64_outside_span _ _ _ _ (by omega) (by
            unfold inSpan
            omega)
    rw [hOut, u64_add_0]
    exact readU8_writeU8_same _ _ _
  have hH3 : s3.cpiHandler = defaultCpiHandler := by
    cases hU8
    cases hU64
    exact hDef
  have hSp3 : s3.stackSp = s.stackSp - 632 := by
    cases hU8
    cases hU64
    rfl
  have stepMeta {p : Ptr} {a : AccountView} {w sg : UInt8} {u v : SvmState}
      (hp : p.toNat + 16 ≤ (s.stackSp - 632).toNat + 544)
      (hm : CPI.writeMeta p a w sg u = .ok () v)
      (hOp : u.mem (s.stackSp - 632 + 544) = IxOp.claimReward)
      (hH : u.cpiHandler = defaultCpiHandler)
      (hS : u.stackSp = s.stackSp - 632) :
      v.mem (s.stackSp - 632 + 544) = IxOp.claimReward ∧ v.cpiHandler = defaultCpiHandler ∧
        v.stackSp = s.stackSp - 632 := by
    have hs := writeMeta_ok_spec p a w sg u v (by omega) hm
    refine ⟨(hs.2.2.2.2.2.2.2 _ (by
          unfold inSpanNat
          omega)).trans hOp, hs.2.1.trans hH, hs.1.trans hS⟩
  have stepInfo {p : Ptr} {a : AccountView} {u v : SvmState}
      (hp : p.toNat + 56 ≤ (s.stackSp - 632).toNat + 544)
      (hm : CPI.writeAccountInfo p a u = .ok () v)
      (hOp : u.mem (s.stackSp - 632 + 544) = IxOp.claimReward)
      (hH : u.cpiHandler = defaultCpiHandler)
      (hS : u.stackSp = s.stackSp - 632) :
      v.mem (s.stackSp - 632 + 544) = IxOp.claimReward ∧ v.cpiHandler = defaultCpiHandler ∧
        v.stackSp = s.stackSp - 632 := by
    have hs := writeAccountInfo_ok_spec p a u v (by omega) hm
    refine ⟨(hs.2.2.2.2.2.2.2.2.2.2.2 _ (by
          unfold inSpanNat
          omega)).trans hOp, hs.2.1.trans hH, hs.1.trans hS⟩
  obtain ⟨_, s4, hM0, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s5, hM1, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s6, hM2, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s7, hM3, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s8, hM4, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s9, hM5, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s10, hM6, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s11, hI0, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s12, hI1, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s13, hI2, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s14, hI3, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s15, hI4, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s16, hI5, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s17, hI6, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, s18, hIx, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨seedsArr, s19, hSd, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨rc, s20, hInv, hReq⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨hRc0, -⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  have hMOff (k : Nat) (hk : 40 + k + 16 ≤ 544) :
      (s.stackSp - 632 + 40 + UInt64.ofNat k).toNat + 16 ≤ (s.stackSp - 632).toNat + 544 := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), h40]
    omega
  have hIOff (k : Nat) (hk : 152 + k + 56 ≤ 544) :
      (s.stackSp - 632 + 152 + UInt64.ofNat k).toNat + 56 ≤ (s.stackSp - 632).toNat + 544 := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), h152]
    omega
  have ⟨hOp4, hH4, hS4⟩ := stepMeta (by omega) hM0 hOp3 hH3 hSp3
  have ⟨hOp5, hH5, hS5⟩ := stepMeta (hMOff 16 (by decide)) hM1 hOp4 hH4 hS4
  have ⟨hOp6, hH6, hS6⟩ := stepMeta (hMOff 32 (by decide)) hM2 hOp5 hH5 hS5
  have ⟨hOp7, hH7, hS7⟩ := stepMeta (hMOff 48 (by decide)) hM3 hOp6 hH6 hS6
  have ⟨hOp8, hH8, hS8⟩ := stepMeta (hMOff 64 (by decide)) hM4 hOp7 hH7 hS7
  have ⟨hOp9, hH9, hS9⟩ := stepMeta (hMOff 80 (by decide)) hM5 hOp8 hH8 hS8
  have ⟨hOp10, hH10, hS10⟩ := stepMeta (hMOff 96 (by decide)) hM6 hOp9 hH9 hS9
  have ⟨hOp11, hH11, hS11⟩ := stepInfo (by omega) hI0 hOp10 hH10 hS10
  have ⟨hOp12, hH12, hS12⟩ := stepInfo (hIOff 56 (by decide)) hI1 hOp11 hH11 hS11
  have ⟨hOp13, hH13, hS13⟩ := stepInfo (hIOff 112 (by decide)) hI2 hOp12 hH12 hS12
  have ⟨hOp14, hH14, hS14⟩ := stepInfo (hIOff 168 (by decide)) hI3 hOp13 hH13 hS13
  have ⟨hOp15, hH15, hS15⟩ := stepInfo (hIOff 224 (by decide)) hI4 hOp14 hH14 hS14
  have ⟨hOp16, hH16, hS16⟩ := stepInfo (hIOff 280 (by decide)) hI5 hOp15 hH15 hS15
  have ⟨hOp17, hH17, hS17⟩ := stepInfo (hIOff 336 (by decide)) hI6 hOp16 hH16 hS16
  have hIxSpec := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hOp18 : s18.mem (s.stackSp - 632 + 544) = IxOp.claimReward :=
    (hIxSpec.2.2.2.2.2.2.2.2.2 _ (by
          unfold inSpanNat
          omega)).trans hOp17
  have hH18 : s18.cpiHandler = defaultCpiHandler := hIxSpec.2.1.trans hH17
  have hS18 : s18.stackSp = s.stackSp - 632 := hIxSpec.1.trans hS17
  have hSdSpec := writeRewPdaSeeds_preserves _ _ _ hSd (by omega)
  have hOp19 : s19.mem (s.stackSp - 632 + 544) = IxOp.claimReward :=
    (hSdSpec.2 _ (by
          rw [hS18]
          omega) (by
          unfold inSpanNat
          omega)).trans hOp18
  have hDp19 : s19.readU64 (s.stackSp - 632 + 24) = s.stackSp - 632 + 544 := by
    have hEq := readU64_eq_of_mem_agree (s1 := s19) (s2 := s18) (p := s.stackSp - 632 + 24) (by omega)
      (fun x hx => hSdSpec.2 x (by
            rw [hS18]
            unfold inSpanNat at hx
            omega)
        (by
              unfold inSpanNat at hx ⊢
              omega))
    exact hEq.trans hIxSpec.2.2.2.2.2.2.2.1
  have hH19 : s19.cpiHandler = defaultCpiHandler := hSdSpec.1.trans hH18
  obtain ⟨_, _, _, proposedMem, hCall, -⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInv
  rw [hH19] at hCall
  have hDataPtr : (decodeCpiInvocation s19.mem (s.stackSp - 632) (s.stackSp - 632 + 152) 7
      seedsArr 1 s19.callerProgramId s19.txDataAllocated s19.callerSlotPrivileges
      s19.slot s19.epochStartTimestamp s19.epoch s19.leaderScheduleEpoch
      s19.unixTimestamp s19.rent s19.callerSlotOrigDataLens).dataPtr = s.stackSp - 632 + 544 := by
    unfold decodeCpiInvocation
    dsimp only
    rw [memReadU64_eq_readU64, hDp19]
  have hNe := defaultCpi_rejects_claimReward s19.mem _ (hDataPtr ▸ hOp19)
  rw [hCall] at hNe
  exact hNe rfl


theorem startEpochTail_memStackOr (cfg ep : AccountView) (mktTerminal : Bool)
    (pulled : UInt64) {s0 s' : SvmState}
    (hSp : StackRoom s0 64)
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (hE : (dataPtr ep).toNat + 112 < 2 ^ 64)
    (h : startEpochTail cfg ep mktTerminal pulled s0 = .ok () s') :
    MemStackOr s0 s' (fun x => inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x) := by
  have hMaxPot : ∀ r u v mv, StackRoom u 64 → maxEpochPotU64 r u = .ok mv v →
      MemStackOr u v (fun _ => False) ∧ StackRoom v 56 := by
    intro r u v mv hRu hm
    unfold maxEpochPotU64 at hm
    split at hm
    · cases hm
      exact ⟨MemStackOr.refl _ _, hRu.mono (by decide)⟩
    · dsimp only at hm
      split at hm
      · cases hm
        exact ⟨MemStackOr.refl _ _, hRu.mono (by decide)⟩
      · obtain ⟨f, s1, hmd, hadd⟩ := (bind_ok_iff ..).mp hm
        obtain ⟨-, -, -, rfl⟩ := (checkedAdd64_ok_iff ..).mp hadd
        exact mulDiv64_memStackOr (k := 56) hRu hmd
  have hVirt : ∀ p r u v vb, StackRoom u 56 → computeVirtBidsU64 p r u = .ok vb v →
      MemStackOr u v (fun _ => False) ∧ StackRoom v 40 := by
    intro p r u v vb hRu hv
    have hTail : ∀ w, StackRoom w 56 → (do
        let v0 ← Math.mulDiv64Ceil p r POS_SCALE
        SolanaM.require (v0 ≤ MAX_VIRT_BIDS) PErr.invalidParams
        pure v0) w = .ok vb v → MemStackOr w v (fun _ => False) ∧ StackRoom v 40 := by
      intro w hRw ht
      obtain ⟨v0, s1, hmd, hrest⟩ := (bind_ok_iff ..).mp ht
      obtain ⟨_, s2, hreq, hpure⟩ := (bind_ok_iff ..).mp hrest
      obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp hreq
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hpure
      exact mulDiv64Ceil_memStackOr (k := 40) hRw hmd
    unfold computeVirtBidsU64 at hv
    split at hv
    · obtain ⟨_, s1, hreq, hv1⟩ := (bind_ok_iff ..).mp hv
      obtain ⟨-, hEqS⟩ := (require_ok_iff ..).mp hreq
      subst hEqS
      exact hTail s1 hRu hv1
    · exact hTail u hRu hv
  unfold startEpochTail at h
  svm_symexec h
  obtain ⟨maxPot, sMax, hMp, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hF1, hSpMax⟩ := hMaxPot _ _ _ _ hSp hMp
  rcases (do_ite_ok_iff ..).mp h1 with ⟨_, h2⟩ | ⟨_, h2⟩
  all_goals
    obtain ⟨vb, sVb, hVb, h3⟩ := (bind_ok_iff ..).mp h2
    have ⟨hF2, hSpVb⟩ : MemStackOr sMax sVb (fun _ => False) ∧ StackRoom sVb 40 := by
      first
      | exact ⟨(by cases hVb
                   exact MemStackOr.refl _ _), (by cases hVb
                                                   exact hSpMax.mono (by decide))⟩
      | exact hVirt _ _ _ _ _ hSpMax hVb
    obtain ⟨_, sLd, hLd, h4⟩ := (bind_ok_iff ..).mp h3
    cases hLd
    obtain ⟨curSlot, sSl, hSl, h5⟩ := (bind_ok_iff ..).mp h4
    have hF3 := getSlot_memStackOr hSpVb hSl
    obtain ⟨endSlot, sEs, hEs, h6⟩ := (bind_ok_iff ..).mp h5
    obtain ⟨-, -, -, hEsEq⟩ := (checkedAdd64_ok_iff ..).mp hEs
    subst hEsEq
    obtain ⟨_, sId0, hId0, h7⟩ := (bind_ok_iff ..).mp h6
    cases hId0
    obtain ⟨newId, sId, hId, h8⟩ := (bind_ok_iff ..).mp h7
    obtain ⟨-, -, -, hIdEq⟩ := (checkedAdd64_ok_iff ..).mp hId
    subst hIdEq
    have hPre : MemStackOr s0 sId (fun _ => False) :=
      (hF1.trans_same hF2).trans_same hF3
    have hBody : MemStackOr sId s' (fun x => inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x) := by
      obtain ⟨_, sZ, hzero, hRestRun⟩ := (bind_ok_iff ..).mp h8
      have hz := (CPI.zeroWords_exact (dataPtr ep) 0 (EpochOff.size >>> 3) _ _
        (show (dataPtr ep).toNat + (0 : UInt64).toNat + (EpochOff.size >>> 3).toNat * 8 < 2 ^ 64 by
          change (dataPtr ep).toNat + 0 + 14 * 8 < 2 ^ 64
          omega) hzero).2.2
      have hZ : MemStackOr sId sZ (fun x => inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x) := by
        intro x hx
        apply hz x
        rcases Nat.lt_or_ge x.toNat (dataPtr ep).toNat with hLt | hGe
        · left
          change x.toNat < (dataPtr ep).toNat + 0
          omega
        · rcases Nat.lt_or_ge x.toNat ((dataPtr ep).toNat + 112) with hIn | hOut
          · exfalso
            apply hx
            right
            right
            unfold inSpan
            change (dataPtr ep).toNat ≤ x.toNat ∧ x.toNat < (dataPtr ep).toNat + 112
            omega
          · right
            change (dataPtr ep).toNat + 0 + 14 * 8 ≤ x.toNat
            omega
      svm_symexec hRestRun
      have hRest : MemStackOr sZ s' (fun x => inSpan (dataPtr cfg) 408 x ∨ inSpan (dataPtr ep) 112 x) := by
        svm_frame_close
      exact hZ.trans_same hRest
    exact (hPre.weaken fun _ hf => False.elim hf).trans_same hBody

theorem startEpochTail_nat_sum (cfg ep : AccountView) (mktTerminal : Bool)
    (pulled : UInt64) {s0 s' : SvmState}
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (h : startEpochTail cfg ep mktTerminal pulled s0 = .ok () s') :
    (s'.readU64 (dataPtr cfg + RewOff.activeQuote)).toNat +
      (s'.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat =
      (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled).toNat := by
  unfold startEpochTail at h
  rcases (bind_ok_iff ..).mp h with ⟨roll, _, hLdRoll, h⟩
  cases hLdRoll
  rcases (bind_ok_iff ..).mp h with ⟨totalPot, _, hAddTot, h⟩
  obtain ⟨_, hTotEq, -, hSTot⟩ := (checkedAdd64_ok_iff ..).mp hAddTot
  subst hTotEq
  rw [hSTot] at h
  rcases (bind_ok_iff ..).mp h with ⟨minBatch, _, hLdMin, h⟩
  cases hLdMin
  rcases (bind_ok_iff ..).mp h with ⟨resRate, _, hLdRate, h⟩
  cases hLdRate
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hReqMin, h⟩
  rw [(require_ok_elim hReqMin).2] at h
  rcases (bind_ok_iff ..).mp h with ⟨maxPot, sMax, _, h⟩
  let potExpr :=
    if (mktTerminal && (decide (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled <
        s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)) ||
      (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled == 1))) ||
      decide (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled ≤ maxPot) then
      s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled else maxPot
  have hAfterVb : ∀ (virtBids : UInt64) (sVb : SvmState),
      (do
        let epSlots ← loadU64 (dataPtr cfg) RewOff.epochSlots
        let curSlot ← getSlot
        let endSlot ← LeanSVM.checkedAdd64 curSlot epSlots
        let newId ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr cfg) RewOff.activeEpochId) 1
        let eData := dataPtr ep
        CPI.zeroWords eData 0 (EpochOff.size >>> 3)
        storeU32 eData EpochOff.magic MAGIC_EPOCH
        storeU8 eData EpochOff.settled 0
        pubkeyCopy (eData + EpochOff.cfg) (keyPtr cfg)
        storeU64 eData EpochOff.epochId newId
        storeU64 eData EpochOff.quotePot potExpr
        storeU64 eData EpochOff.virtBids virtBids
        storeU64 eData EpochOff.startSlot curSlot
        storeU64 eData EpochOff.endSlot endSlot
        pubkeyCopy (dataPtr cfg + RewOff.activeEpochAcc) (keyPtr ep)
        storeU64 (dataPtr cfg) RewOff.activeEpochId newId
        storeU64 (dataPtr cfg) RewOff.activeQuote potExpr
        storeU64 (dataPtr cfg) RewOff.rolloverQuote
          ((s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled) - potExpr)
        log64 EVT_EPOCH_START newId potExpr virtBids endSlot) sVb = .ok () s' →
      (s'.readU64 (dataPtr cfg + RewOff.activeQuote)).toNat +
        (s'.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat =
        (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled).toNat := by
    intro virtBids sVb h
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, _, _, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, sAq, hStAq, h⟩
    rcases (bind_ok_iff ..).mp h with ⟨_, sRq, hStRq, hLog⟩
    have hAqEq := storeU64_ok_elim hStAq
    have hRqEq := storeU64_ok_elim hStRq
    have hLogEq : s'.mem = sRq.mem := by
      unfold log64 at hLog
      cases hLog
      rfl
    have hRdEq (p : Ptr) : s'.readU64 p = sRq.readU64 p := by
      rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hLogEq]
    have hC360 : (dataPtr cfg + RewOff.activeQuote).toNat = (dataPtr cfg).toNat + 360 :=
      u64_add_toNat_noWrap (by
        change (dataPtr cfg).toNat + 360 < 2 ^ 64
        omega)
    have hC368 : (dataPtr cfg + RewOff.rolloverQuote).toNat = (dataPtr cfg).toNat + 368 :=
      u64_add_toNat_noWrap (by
        change (dataPtr cfg).toNat + 368 < 2 ^ 64
        omega)
    have hOut : ∀ x, inSpan (dataPtr cfg + RewOff.activeQuote) 8 x →
        ¬ inSpan (dataPtr cfg + RewOff.rolloverQuote) 8 x := by
      intro x hx hIn
      unfold inSpan at hx hIn
      change (dataPtr cfg + RewOff.activeQuote).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr cfg + RewOff.activeQuote).toNat + 8 at hx
      change (dataPtr cfg + RewOff.rolloverQuote).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr cfg + RewOff.rolloverQuote).toNat + 8 at hIn
      omega
    have hRdAq : s'.readU64 (dataPtr cfg + RewOff.activeQuote) = potExpr := by
      rw [hRdEq, hRqEq, readU64_eq_of_memEqRange (by omega)
        (fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (hOut x hx)),
        hAqEq, readU64_writeU64_same']
    have hRdRq : s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) =
        (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled) - potExpr := by
      rw [hRdEq, hRqEq, readU64_writeU64_same']
    have hPotLe : potExpr.toNat ≤ (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled).toNat := by
      dsimp only [potExpr]
      by_cases hc : ((mktTerminal && (decide (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled <
            s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)) ||
          (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled == 1))) ||
          decide (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled ≤ maxPot)) = true
      · rw [ite_eq_left hc]
        exact Nat.le_refl _
      · rw [ite_eq_right hc]
        have hNotLe : ¬ (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled ≤ maxPot) := by
          intro hle
          exact hc (Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hle)))
        exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hNotLe))
    rw [hRdAq, hRdRq, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPotLe)]
    exact Nat.add_sub_of_le hPotLe
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h1⟩ | ⟨_, h1⟩
  · rcases (bind_ok_iff ..).mp h1 with ⟨vb, sVb, _, h2⟩
    exact hAfterVb vb sVb h2
  · rcases (bind_ok_iff ..).mp h1 with ⟨vb, sVb, _, h2⟩
    exact hAfterVb vb sVb h2

private theorem startEpoch_availMkt_zero {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {n : UInt64} {cfg ep dex mkt auth qMint dVault qVault qTok perc : AccountView}
    {ixS : LeanSVM.ByteSlice} {progId : Ptr} {sPost : SvmState}
    (hAcc : StartEpochAccounts ACC_MEM_LO S.slots.sPre n cfg ep dex mkt auth qMint dVault qVault qTok perc ixS progId)
    (hRun : handleStartEpoch ACC_MEM_LO S.slots.sPre = .ok () sPost) :
    let mktIsLive := (decide (readPubkey S.slots.sPre (ownerPtr mkt) = readPubkey S.slots.sPre (keyPtr perc)) &&
        S.slots.sPre.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size) &&
      (S.slots.sPre.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
        decide (readPubkey S.slots.sPre (dataPtr mkt + MktOff.dex) = readPubkey S.slots.sPre (keyPtr dex)) &&
        S.slots.sPre.readU64 (dataPtr mkt + MktOff.marketId) == S.slots.sPre.readU64 (dataPtr cfg + RewOff.marketId) &&
        decide (readPubkey S.slots.sPre (dataPtr mkt + MktOff.rewardRecipient) = readPubkey S.slots.sPre (keyPtr auth)))
    (if mktIsLive then S.slots.sPre.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0) = 0 := by
  have hPull : startEpochPullAndTail cfg ep dex mkt auth qMint dVault qVault qTok perc S.slots.sPre = .ok () sPost := by
    unfold handleStartEpoch checkRewardCfg at hRun
    simp only [bind_assoc] at hRun
    svm_symexec hRun
    obtain ⟨n', cfg', ix', progId'⟩ := v
    cases hparse.symm.trans hAcc.1
    cases hcursor.symm.trans hAcc.2.2.1
    cases hcursor_1.symm.trans hAcc.2.2.2.1
    cases hcursor_2.symm.trans hAcc.2.2.2.2.1
    cases hcursor_3.symm.trans hAcc.2.2.2.2.2.1
    cases hcursor_4.symm.trans hAcc.2.2.2.2.2.2.1
    cases hcursor_5.symm.trans hAcc.2.2.2.2.2.2.2.1
    cases hcursor_6.symm.trans hAcc.2.2.2.2.2.2.2.2.1
    cases hcursor_7.symm.trans hAcc.2.2.2.2.2.2.2.2.2.1
    cases hcursor_8.symm.trans hAcc.2.2.2.2.2.2.2.2.2.2.1
    exact hRun
  dsimp only
  unfold startEpochPullAndTail at hPull
  svm_symexec hPull
  rcases (do_ite_ok_iff ..).mp hPull with ⟨hc1, h1⟩ | ⟨hc1, _⟩
  · svm_symexec h1
    rcases (do_ite_ok_iff ..).mp h1 with ⟨hc2, h2⟩ | ⟨hc2, _⟩
    · svm_symexec h2
      rw [ite_eq_left (by simp only [hc1, hc2, Bool.and_self])]
      exact Classical.byContradiction fun hNz => by
        have hGt : S.slots.sPre.readU64 (dataPtr mkt + MktOff.rewardAccrued) > 0 :=
          UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => hNz (UInt64.toNat_inj.mp hz))
        rcases (do_ite_ok_iff ..).mp h2 with ⟨_, hCpiBranch⟩ | ⟨hNot, _⟩
        · obtain ⟨_, sPreQ, hLdPre, hCpiBranch1⟩ := (bind_ok_iff ..).mp hCpiBranch
          cases hLdPre
          obtain ⟨accs7, sAlloc, hAlloc, hCpiBranch2⟩ := (bind_ok_iff ..).mp hCpiBranch1
          unfold stackAlloc rawStackAlloc at hAlloc
          cases hAlloc
          obtain ⟨_, _, hSt0, hCpiBranch3⟩ := (bind_ok_iff ..).mp hCpiBranch2
          cases hSt0
          obtain ⟨_, _, hSt1, hCpiBranch4⟩ := (bind_ok_iff ..).mp hCpiBranch3
          cases hSt1
          obtain ⟨_, _, hSt2, hCpiBranch5⟩ := (bind_ok_iff ..).mp hCpiBranch4
          cases hSt2
          obtain ⟨_, _, hSt3, hCpiBranch6⟩ := (bind_ok_iff ..).mp hCpiBranch5
          cases hSt3
          obtain ⟨_, _, hSt4, hCpiBranch7⟩ := (bind_ok_iff ..).mp hCpiBranch6
          cases hSt4
          obtain ⟨_, _, hSt5, hCpiBranch8⟩ := (bind_ok_iff ..).mp hCpiBranch7
          cases hSt5
          obtain ⟨_, _, hSt6, hCpiBranch9⟩ := (bind_ok_iff ..).mp hCpiBranch8
          cases hSt6
          obtain ⟨_, _, hLdB, hCpiBranch10⟩ := (bind_ok_iff ..).mp hCpiBranch9
          cases hLdB
          obtain ⟨_, sAfter, hClaim, _⟩ := (bind_ok_iff ..).mp hCpiBranch10
          have hSpOk : 632 ≤ (S.slots.sPre.stackSp - 56).toNat ∧
              (S.slots.sPre.stackSp - 56).toNat ≤ STACK_MEM_HI.toNat := by
            change 632 ≤ (STACK_MEM_HI - 56).toNat ∧ (STACK_MEM_HI - 56).toNat ≤ STACK_MEM_HI.toNat
            decide
          exact cpiClaimReward_fails_default perc (S.slots.sPre.stackSp - 56) _ (keyPtr cfg) _ _
            rfl hSpOk.1 hSpOk.2 sAfter hClaim
        · exact hNot hGt
    · rw [ite_eq_right (fun hT => hc2 (Bool.and_eq_true .. |>.mp hT).2)]
  · rw [ite_eq_right (fun hT => hc1 (Bool.and_eq_true .. |>.mp hT).1)]

theorem slot_hdr_unchanged_of_two_data {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {sPost : SvmState} {i a b : Fin ms.length} {wa wb : UInt64}
    (hFr : MemStackOr S.slots.sPre sPost
      (fun x => inSpan (S.slots.dataPtr a.val) wa x ∨ inSpan (S.slots.dataPtr b.val) wb x))
    (hwa : wa.toNat ≤ (S.slots.acct a).data.size) (hwb : wb.toNat ≤ (S.slots.acct b).data.size) :
    AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr i.val) 88 := by
  have hOne : ∀ {j : Fin ms.length} {wj : UInt64} {x : Ptr},
      wj.toNat ≤ (S.slots.acct j).data.size →
      inSpan (S.slots.slotPtr i.val) 88 x → ¬ inSpan (S.slots.dataPtr j.val) wj x := by
    intro j wj x hwj hx hIn
    have hjInfo := S.slots.slot_info (S.nonDup j)
    have hjBound : (S.slots.slotPtr j.val).toNat + 88 < 2 ^ 64 := by
      have := hjInfo.2.1
      omega
    have hPj : (S.slots.dataPtr j.val).toNat = (S.slots.slotPtr j.val).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap hjBound
    unfold inSpan at hx hIn
    by_cases hEq : i = j
    · subst hEq
      change (S.slots.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr i.val).toNat + 88 at hx
      omega
    · have hDisj := S.slotDisjoint hEq
      unfold SlotDisjoint at hDisj
      change (S.slots.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr i.val).toNat + 88 at hx
      omega
  intro x hx
  exact (hFr x (fun hBad => by
    rcases hBad with hSt | hA | hB
    · have hiInfo := S.slots.slot_info (S.nonDup i)
      have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      unfold inSpan at hx
      omega
    · exact hOne hwa hx hA
    · exact hOne hwb hx hB)).symm

private theorem list_ge10 {α : Type} {l : List α} (h : 10 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 r, l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: r := by
  match l with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: r =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, r, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _] =>
    simp at h

private theorem startEpoch_mktTerm_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid)
    (hMs : ms = m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: rest)
    (hSz0 : (c.acctOrEmpty m0.key).data.size = 408) :
    let s := S.slots.sPre
    let cfg := S.slots.slotPtr 0
    let dex := S.slots.slotPtr 2
    let mkt := S.slots.slotPtr 3
    let auth := S.slots.slotPtr 4
    let perc := S.slots.slotPtr 9
    let mktLiveMem := (decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr perc)) &&
        s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size) &&
      (s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
        decide (readPubkey s (dataPtr mkt + MktOff.dex) = readPubkey s (keyPtr dex)) &&
        s.readU64 (dataPtr mkt + MktOff.marketId) == s.readU64 (dataPtr cfg + RewOff.marketId) &&
        decide (readPubkey s (dataPtr mkt + MktOff.rewardRecipient) = readPubkey s (keyPtr auth)))
    let m0b := (c.acctOrEmpty m3.key).data
    let c0b := (c.acctOrEmpty m0.key).data
    let mktLiveChain := (c.acctOrEmpty m3.key).owner == m9.key && m0b.size == MktOff.size.toNat &&
      byteArrayReadU32 m0b MktOff.magic.toNat == MAGIC_MARKET &&
      byteArrayReadPubkey m0b MktOff.dex.toNat == m2.key &&
      byteArrayReadU64 m0b MktOff.marketId.toNat == rewMarketId c0b &&
      byteArrayReadPubkey m0b MktOff.rewardRecipient.toNat == m4.key
    ((!mktLiveMem || (if mktLiveMem then s.readU8 (dataPtr mkt + MktOff.status) else 0) == STATUS_RESOLVED) =
      (!mktLiveChain || byteArrayRead m0b MktOff.status.toNat == STATUS_RESOLVED)) ∧
    ((if mktLiveMem then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0) =
      (if mktLiveChain then byteArrayReadU64 m0b MktOff.rewardAccrued.toNat else 0)) := by
  dsimp only
  have hLen : 10 ≤ ms.length := by
    rw [hMs]
    simp
  have f0 := S.facts 0 (by omega)
  have f2 := S.facts 2 (by omega)
  have f3 := S.facts 3 (by omega)
  have f4 := S.facts 4 (by omega)
  have f9 := S.facts 9 (by omega)
  have hK0 : S.slots.key ⟨0, by omega⟩ = m0.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK2 : S.slots.key ⟨2, by omega⟩ = m2.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK3 : S.slots.key ⟨3, by omega⟩ = m3.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK4 : S.slots.key ⟨4, by omega⟩ = m4.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK9 : S.slots.key ⟨9, by omega⟩ = m9.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hAc0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty m0.key := by simp [TxSlotBundle.acct, hK0]
  have hAc3 : S.slots.acct ⟨3, by omega⟩ = c.acctOrEmpty m3.key := by simp [TxSlotBundle.acct, hK3]
  have hLt3 : (c.acctOrEmpty m3.key).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 m3 (by
          rw [hMs]
          simp))
  have h400 : (400 : UInt64).toNat + 8 ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by
    rw [hAc0]
    change 400 + 8 ≤ (c.acctOrEmpty m0.key).data.size
    omega
  have h464 : MktOff.size.toNat = 464 := rfl
  have f3o : readPubkey S.slots.sPre (ownerPtr (S.slots.slotPtr 3)) = (c.acctOrEmpty m3.key).owner :=
    f3.owner.trans (congrArg ChainAcct.owner hAc3)
  have f9k : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 9)) = m9.key := f9.key.trans hK9
  have f2k : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 2)) = m2.key := f2.key.trans hK2
  have f4k : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) = m4.key := f4.key.trans hK4
  have f0id : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.marketId) =
      rewMarketId (c.acctOrEmpty m0.key).data :=
    (f0.readU64 400 h400).trans (by
          rw [hAc0]
          rfl)
  have hBeqPk (a b : Pubkey) : decide (a = b) = (a == b) := by
    cases h : (a == b)
    · exact decide_eq_false (fun he => by
        rw [beq_iff_eq.mpr he] at h
        cases h)
    · exact decide_eq_true (beq_iff_eq.mp h)
  have hLiveEq : ((decide (readPubkey S.slots.sPre (ownerPtr (S.slots.slotPtr 3)) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 9))) &&
      S.slots.sPre.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) == MktOff.size) &&
    (S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 3) + MktOff.magic) == MAGIC_MARKET &&
      decide (readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 3) + MktOff.dex) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 2))) &&
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 3) + MktOff.marketId) ==
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.marketId) &&
      decide (readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 3) + MktOff.rewardRecipient) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4))))) =
    ((c.acctOrEmpty m3.key).owner == m9.key && (c.acctOrEmpty m3.key).data.size == MktOff.size.toNat &&
      byteArrayReadU32 (c.acctOrEmpty m3.key).data MktOff.magic.toNat == MAGIC_MARKET &&
      byteArrayReadPubkey (c.acctOrEmpty m3.key).data MktOff.dex.toNat == m2.key &&
      byteArrayReadU64 (c.acctOrEmpty m3.key).data MktOff.marketId.toNat == rewMarketId (c.acctOrEmpty m0.key).data &&
      byteArrayReadPubkey (c.acctOrEmpty m3.key).data MktOff.rewardRecipient.toNat == m4.key) := by
    rw [f3o, f9k, f3.dataLen, hAc3, f2k, f4k, f0id]
    by_cases hSzM : (c.acctOrEmpty m3.key).data.size = MktOff.size.toNat
    · have hEq1 : (UInt64.ofNat (c.acctOrEmpty m3.key).data.size == MktOff.size) = true := by
        rw [hSzM]
        decide
      have hEq2 : ((c.acctOrEmpty m3.key).data.size == MktOff.size.toNat) = true := beq_iff_eq.mpr hSzM
      have hM0 : (0 : UInt64).toNat + 4 ≤ (S.slots.acct ⟨3, by omega⟩).data.size := by
        rw [hAc3]
        change 4 ≤ (c.acctOrEmpty m3.key).data.size
        omega
      have hM8 : (8 : UInt64).toNat + 8 ≤ (S.slots.acct ⟨3, by omega⟩).data.size := by
        rw [hAc3]
        change 16 ≤ (c.acctOrEmpty m3.key).data.size
        omega
      have hM16 : (16 : UInt64).toNat + 32 ≤ (S.slots.acct ⟨3, by omega⟩).data.size := by
        rw [hAc3]
        change 48 ≤ (c.acctOrEmpty m3.key).data.size
        omega
      have hM312 : (312 : UInt64).toNat + 32 ≤ (S.slots.acct ⟨3, by omega⟩).data.size := by
        rw [hAc3]
        change 344 ≤ (c.acctOrEmpty m3.key).data.size
        omega
      rw [hEq1, hEq2, f3.readU32 0 hM0, f3.readPubkey 16 hM16, f3.readU64 8 hM8, f3.readPubkey 312 hM312, hAc3,
        hBeqPk, hBeqPk, hBeqPk]
      simp only [Bool.and_assoc, Bool.and_true]
    · have hNe1 : (UInt64.ofNat (c.acctOrEmpty m3.key).data.size == MktOff.size) = false :=
        beq_false_of_ne fun hEq => hSzM (by
          have hN := congrArg UInt64.toNat hEq
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt3] at hN
          exact hN)
      have hNe2 : ((c.acctOrEmpty m3.key).data.size == MktOff.size.toNat) = false := beq_false_of_ne hSzM
      rw [hNe1, hNe2]
      simp
  rw [hLiveEq]
  cases hL : ((c.acctOrEmpty m3.key).owner == m9.key && (c.acctOrEmpty m3.key).data.size == MktOff.size.toNat &&
      byteArrayReadU32 (c.acctOrEmpty m3.key).data MktOff.magic.toNat == MAGIC_MARKET &&
      byteArrayReadPubkey (c.acctOrEmpty m3.key).data MktOff.dex.toNat == m2.key &&
      byteArrayReadU64 (c.acctOrEmpty m3.key).data MktOff.marketId.toNat == rewMarketId (c.acctOrEmpty m0.key).data &&
      byteArrayReadPubkey (c.acctOrEmpty m3.key).data MktOff.rewardRecipient.toNat == m4.key)
  · exact ⟨by simp, by simp⟩
  · have hSzM : (c.acctOrEmpty m3.key).data.size = MktOff.size.toNat := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hL
      exact hL.1.1.1.1.2
    have hM4 : (4 : UInt64).toNat < (S.slots.acct ⟨3, by omega⟩).data.size := by
      rw [hAc3]
      change 4 < (c.acctOrEmpty m3.key).data.size
      omega
    have hM304 : (304 : UInt64).toNat + 8 ≤ (S.slots.acct ⟨3, by omega⟩).data.size := by
      rw [hAc3]
      change 312 ≤ (c.acctOrEmpty m3.key).data.size
      omega
    refine ⟨?_, ?_⟩
    · rw [f3.readU8 4 hM4, hAc3]
      rfl
    · rw [f3.readU64 304 hM304, hAc3]

theorem startEpoch_extract_slots {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) {sPost : SvmState}
    (hRun : handleStartEpoch ACC_MEM_LO S.slots.sPre = .ok () sPost) :
    10 ≤ ms.length ∧
    S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 ∧
    S.slots.sPre.readU8 (S.slots.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 ∧
    S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = RewOff.size ∧
    S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) = MAGIC_REWARD ∧
    S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = EpochOff.size ∧
    S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 1) + 0) = 0 ∧
    S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) = 0 ∧
    StartEpochBinds (S.slots.slotPtr 0) (S.slots.slotPtr 9) (S.slots.slotPtr 2)
      (S.slots.slotPtr 3) (S.slots.slotPtr 5) (S.slots.slotPtr 7) S.slots.sPre ∧
    165 ≤ S.slots.sPre.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) ∧
    readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 7) + 32) =
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) ∧
    let s := S.slots.sPre
    let cfg := S.slots.slotPtr 0
    let ep := S.slots.slotPtr 1
    let dex := S.slots.slotPtr 2
    let mkt := S.slots.slotPtr 3
    let auth := S.slots.slotPtr 4
    let perc := S.slots.slotPtr 9
    let mktIsLive := (decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr perc)) &&
        s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size) &&
      (s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
        decide (readPubkey s (dataPtr mkt + MktOff.dex) = readPubkey s (keyPtr dex)) &&
        s.readU64 (dataPtr mkt + MktOff.marketId) == s.readU64 (dataPtr cfg + RewOff.marketId) &&
        decide (readPubkey s (dataPtr mkt + MktOff.rewardRecipient) = readPubkey s (keyPtr auth)))
    let mktTerminal :=
      !mktIsLive || (if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0) == STATUS_RESOLVED
    let totalPot := s.readU64 (dataPtr cfg + RewOff.rolloverQuote) + 0
    let minBatch := s.readU64 (dataPtr cfg + RewOff.minBatchQuote)
    (if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0) = 0 ∧
    startEpochTail cfg ep mktTerminal 0 s = .ok () sPost ∧
    (StackRoom s 57 → ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat →
      ACC_MEM_LO.toNat ≤ (dataPtr ep).toNat → (dataPtr cfg).toNat + 408 < 2 ^ 64 →
      (dataPtr ep).toNat + 112 < 2 ^ 64 → spansDisjoint (dataPtr cfg) 408 (dataPtr ep) 112 →
      (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
      (totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot) ∧
      sPost.readU64 (dataPtr ep + EpochOff.quotePot) = sPost.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
      sPost.readU64 (dataPtr cfg + RewOff.activeQuote) + sPost.readU64 (dataPtr cfg + RewOff.rolloverQuote) = totalPot ∧
      (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) →
        0 < totalPot ∧ sPost.readU64 (dataPtr ep + EpochOff.quotePot) = totalPot ∧
        sPost.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
        sPost.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
        sPost.readU64 (dataPtr ep + EpochOff.virtBids) = 0 ∧
        ∀ B : Nat, 0 < B → epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧
          epochRolloverNat totalPot.toNat B 0 = 0)) := by
  obtain ⟨n, cfgV, epV, dexV, mktV, authV, qMintV, dVaultV, qVaultV, qTokV, percV, ixS, progId,
    hAcc, hBind, hLen, hOwner⟩ :=
    rewardModule_startEpoch_requires_vault_owner ACC_MEM_LO S.slots.sPre sPost hRun
  have hParseS := (TxForward.fwd_parseIxOnly S.slots).run
  cases hAcc.1.symm.trans hParseS
  have hLenMs : 10 ≤ ms.length := by
    have hNA := hAcc.2.1
    rw [UInt64.toNat_ofNat'] at hNA
    exact Nat.le_trans hNA (Nat.mod_le _ _)
  have hE1 : epV = S.slots.slotPtr 1 := slotPtr_of_nextCursor S (by omega) hAcc.2.2.1
  subst hE1
  have hE2 : dexV = S.slots.slotPtr 2 := slotPtr_of_nextCursor S (by omega) hAcc.2.2.2.1
  subst hE2
  have hE3 : mktV = S.slots.slotPtr 3 := slotPtr_of_nextCursor S (by omega) hAcc.2.2.2.2.1
  subst hE3
  have hE4 : authV = S.slots.slotPtr 4 := slotPtr_of_nextCursor S (by omega) hAcc.2.2.2.2.2.1
  subst hE4
  have hE5 : qMintV = S.slots.slotPtr 5 := slotPtr_of_nextCursor S (by omega) hAcc.2.2.2.2.2.2.1
  subst hE5
  have hE6 : dVaultV = S.slots.slotPtr 6 := slotPtr_of_nextCursor S (by omega) hAcc.2.2.2.2.2.2.2.1
  subst hE6
  have hE7 : qVaultV = S.slots.slotPtr 7 := slotPtr_of_nextCursor S (by omega) hAcc.2.2.2.2.2.2.2.2.1
  subst hE7
  have hE8 : qTokV = S.slots.slotPtr 8 := slotPtr_of_nextCursor S (by omega) hAcc.2.2.2.2.2.2.2.2.2.1
  subst hE8
  have hE9 : percV = S.slots.slotPtr 9 := slotPtr_of_nextCursor S (by omega) hAcc.2.2.2.2.2.2.2.2.2.2.1
  subst hE9
  obtain ⟨n', cfg', ep', dex', mkt', auth', qMint', dVault', qVault', qTok', perc', ixS', progId',
    stTail, pulled, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9, hAvail0, _, hTailRun, hPotSpec⟩ :=
    rewardModule_startEpoch_resolved_submin_clears ACC_MEM_LO S.slots.sPre sPost hRun
  cases hR0.symm.trans hParseS
  have hEqE1 : ep' = S.slots.slotPtr 1 := slotPtr_of_nextCursor S (by omega) hR1
  subst hEqE1
  have hEqE2 : dex' = S.slots.slotPtr 2 := slotPtr_of_nextCursor S (by omega) hR2
  subst hEqE2
  have hEqE3 : mkt' = S.slots.slotPtr 3 := slotPtr_of_nextCursor S (by omega) hR3
  subst hEqE3
  have hEqE4 : auth' = S.slots.slotPtr 4 := slotPtr_of_nextCursor S (by omega) hR4
  subst hEqE4
  have hEqE5 : qMint' = S.slots.slotPtr 5 := slotPtr_of_nextCursor S (by omega) hR5
  subst hEqE5
  have hEqE6 : dVault' = S.slots.slotPtr 6 := slotPtr_of_nextCursor S (by omega) hR6
  subst hEqE6
  have hEqE7 : qVault' = S.slots.slotPtr 7 := slotPtr_of_nextCursor S (by omega) hR7
  subst hEqE7
  have hEqE8 : qTok' = S.slots.slotPtr 8 := slotPtr_of_nextCursor S (by omega) hR8
  subst hEqE8
  have hEqE9 : perc' = S.slots.slotPtr 9 := slotPtr_of_nextCursor S (by omega) hR9
  subst hEqE9
  have hAv0 := startEpoch_availMkt_zero S hAcc hRun
  obtain ⟨rfl, rfl⟩ := hAvail0 hAv0
  have hT := hAcc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hLenMs, hT.1, hT.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.2.1,
    hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.1, hBind, hLen, hOwner, hAv0, hTailRun, hPotSpec⟩

theorem startEpochConservesPotAndClearsTerminal_proved : StartEpochConservesPotAndClearsTerminal := by
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨sPost, hDisp⟩ := rewardOk_iff_ok.mp hOk
  have hRun : handleStartEpoch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
    have hD := dispatch_eq_handler S hPos
    rw [hOp] at hD
    change Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost at hDisp
    rw [hD] at hDisp
    exact hDisp
  obtain ⟨hLenMs, hWr0A, hWr1A, hLen0A, hMag0A, hLen1A, hMag1A, hAct0A,
    hBind, hLen, hOwner, hAv0, hTailRun, hPotSpec⟩ := startEpoch_extract_slots S hRun
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, hMs⟩ := list_ge10 hLenMs
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f2 := S.facts 2 (by omega)
  have f3 := S.facts 3 (by omega)
  have f4 := S.facts 4 (by omega)
  have f5 := S.facts 5 (by omega)
  have f7 := S.facts 7 (by omega)
  have f9 := S.facts 9 (by omega)
  have hK0 : S.slots.key ⟨0, by omega⟩ = m0.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK1 : S.slots.key ⟨1, by omega⟩ = m1.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK2 : S.slots.key ⟨2, by omega⟩ = m2.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK3 : S.slots.key ⟨3, by omega⟩ = m3.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK4 : S.slots.key ⟨4, by omega⟩ = m4.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK5 : S.slots.key ⟨5, by omega⟩ = m5.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK7 : S.slots.key ⟨7, by omega⟩ = m7.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK9 : S.slots.key ⟨9, by omega⟩ = m9.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hAc0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty m0.key := by simp [TxSlotBundle.acct, hK0]
  have hAc1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty m1.key := by simp [TxSlotBundle.acct, hK1]
  have hAc7 : S.slots.acct ⟨7, by omega⟩ = c.acctOrEmpty m7.key := by simp [TxSlotBundle.acct, hK7]
  have hLt64 : ∀ j : Fin ms.length, (S.slots.acct j).data.size < 2 ^ 64 := fun j =>
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem j.isLt))
  have hSz0 : (c.acctOrEmpty m0.key).data.size = 408 := by
    have h := f0.dataLen.symm.trans hLen0A
    have hN := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hLt64 ⟨0, by omega⟩), hAc0] at hN
    exact hN
  have hSz1 : (c.acctOrEmpty m1.key).data.size = 112 := by
    have h := f1.dataLen.symm.trans hLen1A
    have hN := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hLt64 ⟨1, by omega⟩), hAc1] at hN
    exact hN
  have hSz7 : 165 ≤ (c.acctOrEmpty m7.key).data.size := by
    have h := UInt64.le_iff_toNat_le.mp (f7.dataLen ▸ hLen)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hLt64 ⟨7, by omega⟩), hAc7] at h
    exact h
  have hSpC := f0.spanValid (w := 408) (by
        rw [hAc0]
        change 408 ≤ _
        omega)
  have hSpE := f1.spanValid (w := 112) (by
        rw [hAc1]
        change 112 ≤ _
        omega)
  have hDisj : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (dataPtr (S.slots.slotPtr 1)) 112 := by
    have hd := S.dataDisjoint (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (fun h => by cases h)
      (oi := 0) (wi := 408) (oj := 0) (wj := 112)
      (by
        rw [hAc0]
        change 0 + 408 ≤ _ + 10240
        omega)
      (by
        rw [hAc1]
        change 0 + 112 ≤ _ + 10240
        omega)
    simpa only [UInt64.add_zero] using hd
  have hAccC : ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr 0)).toNat := by
    have hi := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
    dsimp only at hi
    have hP : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hAccE : ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr 1)).toNat := by
    have hi := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
    dsimp only at hi
    have hP : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hPots := hPotSpec (S.room (by decide)) hAccC hAccE hSpC.2 hSpE.2 hDisj
  have hFr := startEpochTail_memStackOr _ _ _ 0 (S.room (by decide)) hSpC.2 hSpE.2 hTailRun
  have hNatSum := startEpochTail_nat_sum _ _ _ 0 hSpC.2 hTailRun
  have hWr0 : metaIsWritable ms (S.slots.key ⟨0, by omega⟩) = true := f0.writable.mp hWr0A
  have hWr1 : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true := f1.writable.mp hWr1A
  have hHdr0 := slot_hdr_unchanged_of_two_data S (i := ⟨0, by omega⟩) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    hFr (by
          rw [hAc0]
          change 408 ≤ _
          omega) (by
          rw [hAc1]
          change 112 ≤ _
          omega)
  have hHdr1 := slot_hdr_unchanged_of_two_data S (i := ⟨1, by omega⟩) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    hFr (by
          rw [hAc0]
          change 408 ≤ _
          omega) (by
          rw [hAc1]
          change 112 ≤ _
          omega)
  have rb0 := (readback_of_header (b := S.slots) (i := ⟨0, by omega⟩) ⟨S.nonDup ⟨0, by omega⟩, hWr0⟩
    (live_of_size_ne_zero hLive hWr0 (by
          rw [hK0]
          omega)) hHdr0).1
  have rb1 := (readback_of_header (b := S.slots) (i := ⟨1, by omega⟩) ⟨S.nonDup ⟨1, by omega⟩, hWr1⟩
    (live_of_size_ne_zero hLive hWr1 (by
          rw [hK1]
          omega)) hHdr1).1
  have hCommitEq := runReward_of_ok hDisp
  have ⟨hTermEq, hAvailEq⟩ := startEpoch_mktTerm_eq S hMs hSz0
  have hFitC (off : UInt64) (ho : off.toNat + 8 ≤ 408) : off.toNat + 8 ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by
    rw [hAc0]
    omega
  have hFitE (off : UInt64) (ho : off.toNat + 8 ≤ 112) : off.toNat + 8 ≤ (S.slots.acct ⟨1, by omega⟩).data.size := by
    rw [hAc1]
    omega
  have hRoll : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) =
      rewRolloverQuote (c.acctOrEmpty m0.key).data :=
    (f0.readU64 368 (hFitC 368 (by decide))).trans (by
          rw [hAc0]
          rfl)
  have hMin : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.minBatchQuote) =
      rewMinBatch (c.acctOrEmpty m0.key).data :=
    (f0.readU64 336 (hFitC 336 (by decide))).trans (by
          rw [hAc0]
          rfl)
  have hRbQp : epQuotePot ((commitTx c ms sg sPost).acctOrEmpty m1.key).data =
      sPost.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot) := by
    rw [← hK1]
    exact slot_readU64_of_readback rb1 (hFitE EpochOff.quotePot (by decide))
  have hRbVb : epVirtBids ((commitTx c ms sg sPost).acctOrEmpty m1.key).data =
      sPost.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) := by
    rw [← hK1]
    exact slot_readU64_of_readback rb1 (hFitE EpochOff.virtBids (by decide))
  have hRbAq : rewActiveQuote ((commitTx c ms sg sPost).acctOrEmpty m0.key).data =
      sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) := by
    rw [← hK0]
    exact slot_readU64_of_readback rb0 (hFitC RewOff.activeQuote (by decide))
  have hRbRq : rewRolloverQuote ((commitTx c ms sg sPost).acctOrEmpty m0.key).data =
      sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) := by
    rw [← hK0]
    exact slot_readU64_of_readback rb0 (hFitC RewOff.rolloverQuote (by decide))
  have hLk0 : (commitTx c ms sg sPost).accts m0.key = some ((commitTx c ms sg sPost).acctOrEmpty m0.key) := by
    rw [← hK0]
    exact rb0.lookup
  have hLk1 : (commitTx c ms sg sPost).accts m1.key = some ((commitTx c ms sg sPost).acctOrEmpty m1.key) := by
    rw [← hK1]
    exact rb1.lookup
  have hMag0C : rewMagic (c.acctOrEmpty m0.key).data = MAGIC_REWARD := by
    have h := (f0.readU32 0 (by
          rw [hAc0]
          change 4 ≤ _
          omega)).symm.trans hMag0A
    rw [hAc0] at h
    exact h
  have hMag1C : epMagic (c.acctOrEmpty m1.key).data = 0 := by
    have h := (f1.readU32 0 (by
          rw [hAc1]
          change 4 ≤ _
          omega)).symm.trans hMag1A
    rw [hAc1] at h
    exact h
  have hAct0C : rewActiveQuote (c.acctOrEmpty m0.key).data = 0 := by
    have h := (f0.readU64 360 (hFitC 360 (by decide))).symm.trans hAct0A
    rw [hAc0] at h
    exact h
  have hPk0 (off : UInt64) (ho : off.toNat + 32 ≤ 408) :
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + off) =
        byteArrayReadPubkey (c.acctOrEmpty m0.key).data off.toNat := by
    have h := f0.readPubkey off (by
          rw [hAc0]
          omega)
    rw [hAc0] at h
    exact h
  have hBind9 : m9.key = rewPercProg (c.acctOrEmpty m0.key).data :=
    hK9.symm.trans (f9.key.symm.trans (hBind.1.trans (hPk0 8 (by decide))))
  have hBind2 : m2.key = rewDex (c.acctOrEmpty m0.key).data :=
    hK2.symm.trans (f2.key.symm.trans (hBind.2.1.trans (hPk0 40 (by decide))))
  have hBind3 : m3.key = rewMarket (c.acctOrEmpty m0.key).data :=
    hK3.symm.trans (f3.key.symm.trans (hBind.2.2.1.trans (hPk0 72 (by decide))))
  have hBind5 : m5.key = rewQuoteMint (c.acctOrEmpty m0.key).data :=
    hK5.symm.trans (f5.key.symm.trans (hBind.2.2.2.1.trans (hPk0 104 (by decide))))
  have hBind7 : m7.key = rewQuoteVault (c.acctOrEmpty m0.key).data :=
    hK7.symm.trans (f7.key.symm.trans (hBind.2.2.2.2.trans (hPk0 136 (by decide))))
  have hVaultOwn : (c.acctOrEmpty m7.key).splOwner = m4.key := by
    have h := (f7.readPubkey 32 (by
          rw [hAc7]
          change 64 ≤ _
          omega)).symm.trans (hOwner.trans (f4.key.trans hK4))
    rw [hAc7] at h
    exact h
  refine ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest,
    (commitTx c ms sg sPost).acctOrEmpty m0.key, (commitTx c ms sg sPost).acctOrEmpty m1.key,
    hMs, hMag0C, hMag1C, hAct0C, hBind9, hBind2, hBind3, hBind5, hBind7, hVaultOwn,
    hAvailEq.symm.trans hAv0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hP1 := hPots.1
    rw [hRoll, UInt64.add_zero, hMin, hTermEq] at hP1
    exact hP1
  · rw [hCommitEq]
    exact hLk0
  · rw [hCommitEq]
    exact hLk1
  · rw [hRbQp, hRbAq]
    exact hPots.2.2.1
  · rw [hRbAq, hRbRq]
    have hP2 := hPots.2.2.2.1
    rw [hRoll, UInt64.add_zero] at hP2
    exact hP2
  · rw [hRbAq, hRbRq, hNatSum, hRoll, UInt64.add_zero]
  · rintro ⟨hT, hD⟩
    have hT' := hTermEq.trans hT
    have hD' : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) + 0 <
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.minBatchQuote) ∨
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) + 0 = 1 := by
      rw [hRoll, UInt64.add_zero, hMin]
      exact hD
    obtain ⟨hPosP, hQp, hAq, hRq, hVb, -⟩ := hPots.2.2.2.2 ⟨hT', hD'⟩
    rw [hRoll, UInt64.add_zero] at hPosP hQp hAq
    rw [hRbVb, hRbQp, hRbAq, hRbRq]
    exact ⟨hPosP, hVb, hQp, hAq, hRq⟩

theorem startEpochRejectsActiveEpoch_proved : StartEpochRejectsActiveEpoch := by
  intro c pid cfg rest sg ix ms S hPos hOp hNe
  apply reward_fail_of_not_ok
  intro sPost hDisp
  have hRun : handleStartEpoch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
    have hD := dispatch_eq_handler S hPos
    rw [hOp] at hD
    change Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost at hDisp
    rw [hD] at hDisp
    exact hDisp
  obtain ⟨_, cfgV, _, _, _, _, _, _, _, _, _, _, _, hAcc, -⟩ :=
    rewardModule_startEpoch_requires_vault_owner ACC_MEM_LO S.slots.sPre sPost hRun
  have hParseS := (TxForward.fwd_parseIxOnly S.slots).run
  have hP0 := hAcc.1.symm.trans hParseS
  cases hP0
  have f0 := S.facts 0 (by simp [ms])
  have hLt0 : (S.slots.acct ⟨0, by simp [ms]⟩).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by simp [ms])))
  have hSz0 : (c.acctOrEmpty cfg.key).data.size = 408 := by
    have h := f0.dataLen.symm.trans hAcc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hN := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt0] at hN
    exact hN
  have h360 : (360 : UInt64).toNat + 8 ≤ (S.slots.acct ⟨0, by simp [ms]⟩).data.size := by
    change 360 + 8 ≤ (c.acctOrEmpty cfg.key).data.size
    omega
  exact hNe ((f0.readU64 360 h360).symm.trans
    hAcc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private abbrev dustCfg0 : ChainAcct := mkRewardCfgAcct 0 0 500 0 1_000 1_000_000 7
private abbrev dustCfg100 : ChainAcct := mkRewardCfgAcct 0 100 500 0 1_000 1_000_000 7
private abbrev dustMkt : ChainAcct := mkMktForReward 99 STATUS_RESOLVED 0
private abbrev dustQMint : ChainAcct := mkSplMintAcct rewQuoteMintKey 6
private abbrev dustQVault : ChainAcct := mkSplTokAcct rewQuoteVaultKey rewQuoteMintKey rewAuthKey 500
private abbrev dustChain0 : Chain := WitnessAuto.mkChain 50 (startEpochDustAccts 0)
private abbrev dustChain100 : Chain := WitnessAuto.mkChain 50 (startEpochDustAccts 100)

private theorem dust_props :
    dustCfg0.data.size = 408 ∧ dustCfg100.data.size = 408 ∧
    mkFreshEpochAcct.data.size = 112 ∧ dustMkt.data.size = 464 ∧
    dustQMint.data.size = 82 ∧ dustQVault.data.size = 165 ∧
    rewMagic dustCfg0.data = MAGIC_REWARD ∧ epMagic mkFreshEpochAcct.data = 0 ∧
    rewActiveQuote dustCfg0.data = 0 ∧ rewActiveQuote dustCfg100.data ≠ 0 ∧
    rewRolloverQuote dustCfg0.data = 500 ∧ rewMinBatch dustCfg0.data = 1_000 ∧
    rewReserveRate dustCfg0.data = 1_000_000 ∧ rewActiveEpochId dustCfg0.data = 0 ∧
    byteArrayReadU64 dustCfg0.data RewOff.epochSlots.toNat = 100 ∧
    rewPercProg dustCfg0.data = rewPercProgKey ∧ rewDex dustCfg0.data = rewDexKey ∧
    rewMarket dustCfg0.data = rewMktKey ∧ rewQuoteMint dustCfg0.data = rewQuoteMintKey ∧
    rewQuoteVault dustCfg0.data = rewQuoteVaultKey ∧
    byteArrayReadPubkey dustQVault.data 32 = rewAuthKey ∧
    byteArrayReadU64 dustMkt.data 8 ≠ rewMarketId dustCfg0.data := by
  decide +kernel


private theorem startEpochDust0_setup :
    LocalTxSetup dustChain0 startEpochMetasAbi [] startEpochIx rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [dustChain0, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [startEpochDustAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl
  · rw [dust_props.1]
    decide
  · rw [dust_props.2.2.1]
    decide
  · rw [dust_props.2.2.2.1]
    decide
  · rw [dust_props.2.2.2.2.1]
    decide
  · rw [dust_props.2.2.2.2.2.1]
    decide

private theorem startEpochDust100_setup :
    LocalTxSetup dustChain100 startEpochMetasAbi [] startEpochIx rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [dustChain100, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [startEpochDustAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl
  · rw [dust_props.2.1]
    decide
  · rw [dust_props.2.2.1]
    decide
  · rw [dust_props.2.2.2.1]
    decide
  · rw [dust_props.2.2.2.2.1]
    decide
  · rw [dust_props.2.2.2.2.2.1]
    decide

private theorem startEpochDust0_live :
    RewardLive dustChain0 startEpochMetasAbi := by
  apply rewardLive_of_mkChain
  intro a ha
  simp only [startEpochDustAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem dust0_lookups :
    dustChain0.accts rewCfgKey = some dustCfg0 ∧
    dustChain0.accts rewEpochKey = some mkFreshEpochAcct ∧
    dustChain0.accts rewMktKey = some dustMkt ∧
    dustChain0.accts rewQuoteMintKey = some dustQMint ∧
    dustChain0.accts rewQuoteVaultKey = some dustQVault := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem startEpochDust_ok :
    rewardOk dustChain0 rewPid startEpochMetasAbi [] startEpochIx = true := by
  have S := startEpochDust0_setup
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f3 := S.facts 3 (by decide)
  have f4 := S.facts 4 (by decide)
  have f5 := S.facts 5 (by decide)
  have f7 := S.facts 7 (by decide)
  have f8 := S.facts 8 (by decide)
  have f9 := S.facts 9 (by decide)
  have hAc0 : S.slots.acct ⟨0, by decide⟩ = dustCfg0 := acctOrEmpty_of_lookup dust0_lookups.1
  have hAc1 : S.slots.acct ⟨1, by decide⟩ = mkFreshEpochAcct := acctOrEmpty_of_lookup dust0_lookups.2.1
  have hAc3 : S.slots.acct ⟨3, by decide⟩ = dustMkt := acctOrEmpty_of_lookup dust0_lookups.2.2.1
  have hAc5 : S.slots.acct ⟨5, by decide⟩ = dustQMint := acctOrEmpty_of_lookup dust0_lookups.2.2.2.1
  have hAc7 : S.slots.acct ⟨7, by decide⟩ = dustQVault := acctOrEmpty_of_lookup dust0_lookups.2.2.2.2
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = 408 := by
    rw [hAc0]
    exact dust_props.1
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = 112 := by
    rw [hAc1]
    exact dust_props.2.2.1
  have hSz3 : (S.slots.acct ⟨3, by decide⟩).data.size = 464 := by
    rw [hAc3]
    exact dust_props.2.2.2.1
  have hSz7 : (S.slots.acct ⟨7, by decide⟩).data.size = 165 := by
    rw [hAc7]
    exact dust_props.2.2.2.2.2.1
  have hK2 : S.slots.key ⟨2, by decide⟩ = rewDexKey := rfl
  have hK3 : S.slots.key ⟨3, by decide⟩ = rewMktKey := rfl
  have hK4 : S.slots.key ⟨4, by decide⟩ = rewAuthKey := rfl
  have hK5 : S.slots.key ⟨5, by decide⟩ = rewQuoteMintKey := rfl
  have hK7 : S.slots.key ⟨7, by decide⟩ = rewQuoteVaultKey := rfl
  have hK8 : S.slots.key ⟨8, by decide⟩ = splTokenProgId := rfl
  have hK9 : S.slots.key ⟨9, by decide⟩ = rewPercProgKey := rfl
  have hAcc : StartEpochAccounts ACC_MEM_LO S.slots.sPre (UInt64.ofNat startEpochMetasAbi.length)
      (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2) (S.slots.slotPtr 3)
      (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 7)
      (S.slots.slotPtr 8) (S.slots.slotPtr 9) (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr := by
    refine ⟨(TxForward.fwd_parseIxOnly S.slots).run, by decide,
      (TxForward.fwd_nextCursor S.slots (i := 0) (by decide)).run,
      (TxForward.fwd_nextCursor S.slots (i := 1) (by decide)).run,
      (TxForward.fwd_nextCursor S.slots (i := 2) (by decide)).run,
      (TxForward.fwd_nextCursor S.slots (i := 3) (by decide)).run,
      (TxForward.fwd_nextCursor S.slots (i := 4) (by decide)).run,
      (TxForward.fwd_nextCursor S.slots (i := 5) (by decide)).run,
      (TxForward.fwd_nextCursor S.slots (i := 6) (by decide)).run,
      (TxForward.fwd_nextCursor S.slots (i := 7) (by decide)).run,
      (TxForward.fwd_nextCursor S.slots (i := 8) (by decide)).run,
      f0.marker, f1.marker, f2.marker, f3.marker, f4.marker,
      f5.marker, (S.facts 6 (by decide)).marker, f7.marker, f8.marker, f9.marker,
      f0.writable_ne (by
        change metaIsWritable startEpochMetasAbi rewCfgKey = true
        decide),
      f1.writable_ne (by
        change metaIsWritable startEpochMetasAbi rewEpochKey = true
        decide),
      f0.owned (by
        rw [hAc0]
        rfl),
      by
        rw [f0.dataLen, hSz0]
        rfl,
      by
        rw [f0.readU32 RewOff.magic (by
          rw [hSz0]
          decide), hAc0]
        exact dust_props.2.2.2.2.2.2.1,
      f1.owned (by
        rw [hAc1]
        rfl),
      by
        rw [f1.dataLen, hSz1]
        rfl,
      by
        rw [f1.readU32 0 (by
          rw [hSz1]
          decide), hAc1]
        exact dust_props.2.2.2.2.2.2.2.1,
      by
        rw [f0.readU64 RewOff.activeQuote (by
          rw [hSz0]
          decide), hAc0]
        exact dust_props.2.2.2.2.2.2.2.2.1,
      Or.inl (f8.key.trans hK8),
      (f5.owner.trans (congrArg ChainAcct.owner hAc5)).trans (f8.key.trans hK8).symm,
      (f7.owner.trans (congrArg ChainAcct.owner hAc7)).trans (f8.key.trans hK8).symm⟩
  have hBind : StartEpochBinds (S.slots.slotPtr 0) (S.slots.slotPtr 9) (S.slots.slotPtr 2)
      (S.slots.slotPtr 3) (S.slots.slotPtr 5) (S.slots.slotPtr 7) S.slots.sPre := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (f9.key.trans hK9).trans ((f0.readPubkey RewOff.percProg (by
        rw [hSz0]
        decide)).trans (by
          rw [hAc0]
          exact dust_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)).symm
    · exact (f2.key.trans hK2).trans ((f0.readPubkey RewOff.dex (by
        rw [hSz0]
        decide)).trans (by
          rw [hAc0]
          exact dust_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)).symm
    · exact (f3.key.trans hK3).trans ((f0.readPubkey RewOff.market (by
        rw [hSz0]
        decide)).trans (by
          rw [hAc0]
          exact dust_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)).symm
    · exact (f5.key.trans hK5).trans ((f0.readPubkey RewOff.quoteMint (by
        rw [hSz0]
        decide)).trans (by
          rw [hAc0]
          exact dust_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)).symm
    · exact (f7.key.trans hK7).trans ((f0.readPubkey RewOff.quoteVault (by
        rw [hSz0]
        decide)).trans (by
          rw [hAc0]
          exact dust_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)).symm
  have hLen7 : 165 ≤ S.slots.sPre.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) := by
    rw [f7.dataLen, hSz7]
    decide
  have hOwn7 : readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 7) + 32) =
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) := by
    refine (f7.readPubkey 32 (by
      rw [hSz7]
      decide)).trans ?_
    rw [hAc7]
    exact dust_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (f4.key.trans hK4).symm
  have hMis : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 3) + MktOff.marketId) ≠
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.marketId) ∨
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 3) + MktOff.dex) ≠
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 2)) ∨
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 3) + MktOff.rewardRecipient) ≠
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) := by
    left
    rw [f3.readU64 MktOff.marketId (by
          rw [hSz3]
          decide), hAc3,
      f0.readU64 RewOff.marketId (by
            rw [hSz0]
            decide), hAc0]
    exact dust_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hAccC : ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr 0)).toNat := by
    have hi := S.slots.slot_info (S.nonDup ⟨0, by decide⟩)
    dsimp only at hi
    have hP : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hAccE : ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr 1)).toNat := by
    have hi := S.slots.slot_info (S.nonDup ⟨1, by decide⟩)
    dsimp only at hi
    have hP : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hDisj01 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (dataPtr (S.slots.slotPtr 1)) 112 := by
    simpa only [UInt64.add_zero] using
      S.dataDisjoint (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
        (oi := 0) (wi := 408) (oj := 0) (wj := 112)
        (by
              rw [hSz0]
              decide) (by
              rw [hSz1]
              decide)
  have hKDC : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (keyPtr (S.slots.slotPtr 1)) 32 := by
    have hD := FrameAuto.slots_disjoint (b := S.slots) (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩)
      (FrameAuto.slot_data_subspan (i := ⟨0, by decide⟩) (off := 0) (w := 408) rfl (by
        rw [hSz0]
        decide))
      (FrameAuto.slot_subspan (i := ⟨1, by decide⟩) (off := 8) (w := 32) rfl (by
        unfold FrameAuto.slotSize
        rw [hSz1]
        decide)) (by decide) rfl rfl
    simpa only [UInt64.add_zero, TxSlotBundle.dataPtr, keyPtr] using hD
  have hKDE : spansDisjoint (dataPtr (S.slots.slotPtr 1)) 112 (keyPtr (S.slots.slotPtr 0)) 32 := by
    have hD := FrameAuto.slots_disjoint (b := S.slots) (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩)
      (FrameAuto.slot_data_subspan (i := ⟨1, by decide⟩) (off := 0) (w := 112) rfl (by
        rw [hSz1]
        decide))
      (FrameAuto.slot_subspan (i := ⟨0, by decide⟩) (off := 8) (w := 32) rfl (by
        unfold FrameAuto.slotSize
        rw [hSz0]
        decide)) (by decide) rfl rfl
    simpa only [UInt64.add_zero, TxSlotBundle.dataPtr, keyPtr] using hD
  have hF : StartEpochFrame (S.slots.slotPtr 0) (S.slots.slotPtr 1) S.slots.sPre :=
    { hSp := S.room (by decide)
      hAlign := by
        change STACK_MEM_HI.toNat % 8 = 0
        decide
      hAccC := hAccC
      hAccE := hAccE
      hC := (f0.spanValid (w := 408) (by
            rw [hSz0]
            decide)).2
      hE := (f1.spanValid (w := 112) (by
            rw [hSz1]
            decide)).2
      hKC := Nat.le_of_lt f0.keySpan.2
      hKE := Nat.le_of_lt f1.keySpan.2
      hDisj := hDisj01
      hKDC := hKDC
      hKDE := hKDE
      hEpNW := by
        rw [f0.readU64 RewOff.activeEpochId (by
              rw [hSz0]
              decide), hAc0]
        change (rewActiveEpochId dustCfg0.data).toNat + 1 < 2 ^ 64
        rw [dust_props.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        decide
      hSlotNW := by
        rw [f0.readU64 RewOff.epochSlots (by
              rw [hSz0]
              decide), hAc0,
          dust_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        change (50 : UInt64).toNat + (100 : UInt64).toNat < 2 ^ 64
        decide }
  have hPosR : 0 < S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) := by
    rw [f0.readU64 RewOff.rolloverQuote (by
          rw [hSz0]
          decide), hAc0]
    change 0 < rewRolloverQuote dustCfg0.data
    rw [dust_props.2.2.2.2.2.2.2.2.2.2.1]
    decide
  have hRate : (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.minBatchQuote) ≤
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) ∧
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) ≠ 1) →
      1 ≤ (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.reserveRateE6)).toNat ∧
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.reserveRateE6) ≤ MAX_RATE_E6 := by
    intro _
    rw [f0.readU64 RewOff.reserveRateE6 (by
          rw [hSz0]
          decide), hAc0]
    change 1 ≤ (rewReserveRate dustCfg0.data).toNat ∧ rewReserveRate dustCfg0.data ≤ MAX_RATE_E6
    rw [dust_props.2.2.2.2.2.2.2.2.2.2.2.2.1]
    decide
  obtain ⟨sPost, _, hDisp, -⟩ := rewardModule_startEpoch_recreated_clears ACC_MEM_LO S.slots.sPre
    (UInt64.ofNat startEpochMetasAbi.length) (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2)
    (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
    (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9)
    (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr
    hAcc hBind hLen7 hOwn7 hMis hF hPosR hRate
  have hIx0 : S.slots.sPre.readU8 (TxBuilderAuto.ixSlice S.slots).ptr = 1 := by
    have h := S.ixByte 0 (by decide)
    rw [UInt64.add_zero] at h
    exact h
  have hIxLen : 1 ≤ (TxBuilderAuto.ixSlice S.slots).len.toNat := by
    rw [S.ixLen]
    decide
  exact rewardOk_iff_ok.mpr ⟨sPost, (hDisp hIxLen hIx0).1⟩

theorem startEpochConservesPotAndClearsTerminalNV_proved :
    StartEpochConservesPotAndClearsTerminalNV := by
  have hS := startEpochDust0_setup
  have hL := startEpochDust0_live
  have hOk := startEpochDust_ok
  obtain ⟨cfgM, epM, dexM, mktM, authM, qMintM, dVaultM, qVaultM, qTokM, percM, rest,
    cfg', ep', hMs, _, _, _, _, _, _, _, _, _, _, _,
    hLkCfg, hLkEp, _, _, _, hTerm⟩ :=
    startEpochConservesPotAndClearsTerminal_proved dustChain0 rewPid startEpochMetasAbi [] startEpochIx
      hS hL (by decide) rfl hOk
  simp only [startEpochMetasAbi, startEpochMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  have hC0 := dust0_lookups.1
  have hE0 := dust0_lookups.2.1
  have hM0 := dust0_lookups.2.2.1
  have hNotLive :
      ((dustChain0.acctOrEmpty rewMktKey).owner == rewPercProgKey &&
        (dustChain0.acctOrEmpty rewMktKey).data.size == MktOff.size.toNat &&
        byteArrayReadU32 (dustChain0.acctOrEmpty rewMktKey).data MktOff.magic.toNat == MAGIC_MARKET &&
        byteArrayReadPubkey (dustChain0.acctOrEmpty rewMktKey).data MktOff.dex.toNat == rewDexKey &&
        byteArrayReadU64 (dustChain0.acctOrEmpty rewMktKey).data MktOff.marketId.toNat ==
          rewMarketId (dustChain0.acctOrEmpty rewCfgKey).data &&
        byteArrayReadPubkey (dustChain0.acctOrEmpty rewMktKey).data MktOff.rewardRecipient.toNat ==
          rewAuthKey) = false := by
    rw [acctOrEmpty_of_lookup hM0, acctOrEmpty_of_lookup hC0]
    have hNe : (byteArrayReadU64 dustMkt.data MktOff.marketId.toNat == rewMarketId dustCfg0.data) = false :=
      beq_false_of_ne dust_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hNe]
    simp
  have hTermC : (0 < rewRolloverQuote (dustChain0.acctOrEmpty rewCfgKey).data ∧
      epVirtBids ep'.data = 0 ∧
      epQuotePot ep'.data = rewRolloverQuote (dustChain0.acctOrEmpty rewCfgKey).data ∧
      rewActiveQuote cfg'.data = rewRolloverQuote (dustChain0.acctOrEmpty rewCfgKey).data ∧
      rewRolloverQuote cfg'.data = 0) := by
    apply hTerm
    refine ⟨?_, Or.inl ?_⟩
    · rw [hNotLive]
      rfl
    · rw [acctOrEmpty_of_lookup hC0, dust_props.2.2.2.2.2.2.2.2.2.2.1,
        dust_props.2.2.2.2.2.2.2.2.2.2.2.1]
      decide
  have hRollEq : rewRolloverQuote (dustChain0.acctOrEmpty rewCfgKey).data =
      rewRolloverQuote dustCfg0.data := by
    rw [acctOrEmpty_of_lookup hC0]
  exact ⟨dustChain0, rewPid, rewCfgKey, rewEpochKey, rewDexKey, rewMktKey, rewAuthKey,
    rewQuoteMintKey, rewDexVaultKey, rewQuoteVaultKey, splTokenProgId, rewPercProgKey,
    dustCfg0, mkFreshEpochAcct, cfg', ep',
    hS, hL, by decide, rfl, hC0, hE0,
    dust_props.2.2.2.2.2.2.2.2.1,
    (by
      rw [dust_props.2.2.2.2.2.2.2.2.2.2.1]
      decide),
    (by
      rw [dust_props.2.2.2.2.2.2.2.2.2.2.1, dust_props.2.2.2.2.2.2.2.2.2.2.2.1]
      decide),
    hOk, hLkCfg, hLkEp, hTermC.2.1,
    hTermC.2.2.1.trans hRollEq, hTermC.2.2.2.1.trans hRollEq, hTermC.2.2.2.2⟩

theorem startEpochRejectsActiveEpochNV_proved : StartEpochRejectsActiveEpochNV := by
  have hSBad := startEpochDust100_setup
  have hSGood := startEpochDust0_setup
  have hBad0 : dustChain100.accts rewCfgKey = some dustCfg100 := rfl
  have hGood0 := dust0_lookups.1
  have hNe : rewActiveQuote (dustChain100.acctOrEmpty rewCfgKey).data ≠ 0 := by
    rw [acctOrEmpty_of_lookup hBad0]
    exact dust_props.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hFail, hKeep⟩ := startEpochRejectsActiveEpoch_proved dustChain100 rewPid ⟨rewCfgKey, true⟩
    startEpochMetasAbi.tail [] startEpochIx hSBad (by decide) rfl hNe
  exact ⟨dustChain100, dustChain0, rewPid, rewCfgKey, rewEpochKey, rewDexKey, rewMktKey, rewAuthKey,
    rewQuoteMintKey, rewDexVaultKey, rewQuoteVaultKey, splTokenProgId, rewPercProgKey,
    dustCfg100, dustCfg0, hSBad, hSGood, by decide, rfl, hBad0,
    dust_props.2.2.2.2.2.2.2.2.2.1, hGood0, dust_props.2.2.2.2.2.2.2.2.1,
    hFail, hKeep, startEpochDust_ok⟩


end Percolator.Reward.Proofs
