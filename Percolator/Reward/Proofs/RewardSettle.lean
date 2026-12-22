import Percolator.Reward.Audit.Reward
import Percolator.Reward.Abi.Reward
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.TypedCpi
import Percolator.Reward.Proofs.RewardHelpers
import Percolator.Reward.Proofs.RewardCpiHelpers
import Percolator.Reward.Proofs.RewardSettleCore

namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

private theorem settle_hdr_unchanged {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {sMid sPost : SvmState} {dirty : List Nat} {i : Fin ms.length}
    (hLen : 2 ≤ ms.length) (hNotI : i.val ∉ dirty)
    (hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408)
    (hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112)
    (hFrPreMid : MemStackOr S.slots.sPre sMid (S.slots.inDirtySlots dirty))
    (hFrMidPost : MemStackOr sMid sPost
      (fun x => inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨ inSpan (dataPtr (S.slots.slotPtr 1)) 112 x)) :
    AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr i.val) 88 := by
  have hInfoI := S.slots.slot_info (S.nonDup i)
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  dsimp only at hInfoI hInfo0 hInfo1
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  intro x hx
  unfold inSpan at hx
  change (S.slots.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (S.slots.slotPtr i.val).toNat + 88 at hx
  have hInI : inSlotFull (S.slots.slotPtr i.val) (S.slots.acct i).data.size x := by
    unfold inSlotFull inSpanNat
    omega
  have hMidH : sMid.mem x = S.slots.sPre.mem x := by
    apply hFrPreMid x
    rintro (hLt | ⟨slot, hMemD, hNd, hIn⟩)
    · omega
    · have hNe : slot.val ≠ i.val := fun he => hNotI (he ▸ hMemD)
      exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds
        slot.isLt i.isLt hNe (S.slots.hNonDup slot hNd) (S.slots.hNonDup i (S.nonDup i)) hInI hIn
  have hPostH : sPost.mem x = sMid.mem x := by
    apply hFrMidPost x
    rintro (hLt | hD0x | hD1x)
    · omega
    · unfold inSpan at hD0x
      change (dataPtr (S.slots.slotPtr 0)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 0)).toNat + 408 at hD0x
      by_cases h0 : i.val = 0
      · rw [h0] at hx
        omega
      · have hIn0 : inSlotFull (S.slots.slotPtr 0) (S.slots.acct ⟨0, by omega⟩).data.size x := by
          unfold inSlotFull inSpanNat
          omega
        exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds
          i.isLt (by omega) h0 (S.slots.hNonDup i (S.nonDup i))
          (S.slots.hNonDup ⟨0, by omega⟩ (S.nonDup ⟨0, by omega⟩)) hIn0 hInI
    · unfold inSpan at hD1x
      change (dataPtr (S.slots.slotPtr 1)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 1)).toNat + 112 at hD1x
      by_cases h1 : i.val = 1
      · rw [h1] at hx
        omega
      · have hIn1 : inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x := by
          unfold inSlotFull inSpanNat
          omega
        exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds
          i.isLt (by omega) h1 (S.slots.hNonDup i (S.nonDup i))
          (S.slots.hNonDup ⟨1, by omega⟩ (S.nonDup ⟨1, by omega⟩)) hIn1 hInI
  exact (hPostH.trans hMidH).symm

theorem settleEpochClearingAndConservation_proved : SettleEpochClearingAndConservation := by
  refine ⟨?_, ?_, ?_⟩
  · intro c pid ms sg ix S hLive hNe2022 hPos hOp hOk
    obtain ⟨sPost, hDisp⟩ := rewardOk_iff_ok.mp hOk
    have hRun : handleSettleEpoch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
      have hD := dispatch_eq_handler S hPos
      rw [hOp] at hD
      change Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost at hDisp
      rw [hD] at hDisp
      exact hDisp
    have hCommitEq : runReward c pid ms sg ix = commitTx c ms sg sPost := by
      unfold runReward executeChainTxn
      dsimp only
      rw [hDisp]
    obtain ⟨hLen6, hW0, hW1, hDL0, hDL1, hActPos, hEpKeyEq, hSet0, hEndLe, hEscEq, hMintEq, hTokEq,
      sMid, qp, hSpMid, hQpNat, hTot0, hFrPreMid, hTail⟩ :=
      settleEpoch_prefix_extract S hRun
    have hNot0 : (0 : Nat) ∉ [2, 3, 4, 6] := by decide
    have hNot1 : (1 : Nat) ∉ [2, 3, 4, 6] := by decide
    obtain ⟨m0, m1, m2, m3, m4, m5, rest, hMs⟩ := list_ge6 hLen6
    have f0 := S.facts 0 (by omega)
    have f1 := S.facts 1 (by omega)
    have f3 := S.facts 3 (by omega)
    have f4 := S.facts 4 (by omega)
    have f5 := S.facts 5 (by omega)
    have hK0 : S.slots.key ⟨0, by omega⟩ = m0.key := by
      simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
    have hK1 : S.slots.key ⟨1, by omega⟩ = m1.key := by
      simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
    have hK3 : S.slots.key ⟨3, by omega⟩ = m3.key := by
      simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
    have hK4 : S.slots.key ⟨4, by omega⟩ = m4.key := by
      simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
    have hK5 : S.slots.key ⟨5, by omega⟩ = m5.key := by
      simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
    have hLt0 : (S.slots.acct ⟨0, by omega⟩).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hLt1 : (S.slots.acct ⟨1, by omega⟩).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408 := by
      have h := f0.dataLen.symm.trans hDL0
      have hN := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt0] at hN
      exact hN
    have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112 := by
      have h := f1.dataLen.symm.trans hDL1
      have hN := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt1] at hN
      exact hN
    have hAc0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty m0.key := by
      simp [TxSlotBundle.acct, hK0]
    have hAc1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty m1.key := by
      simp [TxSlotBundle.acct, hK1]
    have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
    have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
    dsimp only at hInfo0 hInfo1
    have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hDisj01 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (dataPtr (S.slots.slotPtr 1)) 112 := by
      have h := S.dataDisjoint (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by
            intro h
            cases h)
        (oi := 0) (wi := 408) (oj := 0) (wj := 112) (by
              change 0 + 408 ≤ _
              omega) (by
              change 0 + 112 ≤ _
              omega)
      simpa only [UInt64.add_zero] using h
    have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hMidEq0 : ∀ x, inSpan (dataPtr (S.slots.slotPtr 0)) 408 x → sMid.mem x = S.slots.sPre.mem x := by
      intro x hx
      apply hFrPreMid x
      rintro (hLt | ⟨slot, hMemD, hNd, hIn⟩)
      · unfold inSpan at hx
        omega
      · have hNe : slot.val ≠ 0 := fun he => hNot0 (he ▸ hMemD)
        have hIn0 : inSlotFull (S.slots.slotPtr 0) (S.slots.acct ⟨0, by omega⟩).data.size x := by
          unfold inSlotFull inSpanNat
          unfold inSpan at hx
          change (dataPtr (S.slots.slotPtr 0)).toNat ≤ x.toNat ∧
            x.toNat < (dataPtr (S.slots.slotPtr 0)).toNat + 408 at hx
          omega
        exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds
          slot.isLt (by omega) hNe (S.slots.hNonDup slot hNd) (S.slots.hNonDup ⟨0, by omega⟩ (S.nonDup ⟨0, by omega⟩))
          hIn0 hIn
    have hMidEq1 : ∀ x, inSpan (dataPtr (S.slots.slotPtr 1)) 112 x → sMid.mem x = S.slots.sPre.mem x := by
      intro x hx
      apply hFrPreMid x
      rintro (hLt | ⟨slot, hMemD, hNd, hIn⟩)
      · unfold inSpan at hx
        omega
      · have hNe : slot.val ≠ 1 := fun he => hNot1 (he ▸ hMemD)
        have hIn1 : inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x := by
          unfold inSlotFull inSpanNat
          unfold inSpan at hx
          change (dataPtr (S.slots.slotPtr 1)).toNat ≤ x.toNat ∧
            x.toNat < (dataPtr (S.slots.slotPtr 1)).toNat + 112 at hx
          omega
        exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds
          slot.isLt (by omega) hNe (S.slots.hNonDup slot hNd) (S.slots.hNonDup ⟨1, by omega⟩ (S.nonDup ⟨1, by omega⟩))
          hIn1 hIn
    have hRd0Mid (off : UInt64) (ho : off.toNat + 8 ≤ 408) :
        sMid.readU64 (dataPtr (S.slots.slotPtr 0) + off) =
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + off) := by
      have hA : (dataPtr (S.slots.slotPtr 0) + off).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => hMidEq0 x (by
        unfold inSpan at hx ⊢
        change (dataPtr (S.slots.slotPtr 0)).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 0)).toNat + 408
        change (dataPtr (S.slots.slotPtr 0) + off).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 0) + off).toNat + 8 at hx
        omega))
    have hRd1Mid (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
        sMid.readU64 (dataPtr (S.slots.slotPtr 1) + off) =
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + off) := by
      have hA : (dataPtr (S.slots.slotPtr 1) + off).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => hMidEq1 x (by
        unfold inSpan at hx ⊢
        change (dataPtr (S.slots.slotPtr 1)).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 1)).toNat + 112
        change (dataPtr (S.slots.slotPtr 1) + off).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 1) + off).toNat + 8 at hx
        omega))
    have hCLo : ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr 0)).toNat := by omega
    have hCHi : (dataPtr (S.slots.slotPtr 0)).toNat + 408 < 2 ^ 64 := by omega
    have hELo : ACC_MEM_LO.toNat ≤ (dataPtr (S.slots.slotPtr 1)).toNat := by omega
    have hEHi : (dataPtr (S.slots.slotPtr 1)).toNat + 112 < 2 ^ 64 := by omega
    obtain ⟨hQpLe, hFrMidPost, hPostSet, hPostQp, hPostAct, hPostRoll, hRollNW, hPostPend, hPendNW, hPostRate⟩ :=
      settleEpoch_tail_spec (S.slots.slotPtr 0) (S.slots.slotPtr 1)
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot))
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids))
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids))
        (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId))
        qp hSpMid hCLo hELo hCHi hEHi hDisj01 hTail
    have hW0S : WritableSlot S.slots ⟨0, by omega⟩ := ⟨S.nonDup ⟨0, by omega⟩, f0.writable.mp hW0⟩
    have hW1S : WritableSlot S.slots ⟨1, by omega⟩ := ⟨S.nonDup ⟨1, by omega⟩, f1.writable.mp hW1⟩
    have hLive0 : (S.slots.acct ⟨0, by omega⟩).lamports ≠ 0 := by
      rw [hAc0]
      exact live_of_size_ne_zero hLive.1 (hK0 ▸ hW0S.2) (by
            rw [← hAc0, hSz0]
            decide)
    have hLive1 : (S.slots.acct ⟨1, by omega⟩).lamports ≠ 0 := by
      rw [hAc1]
      exact live_of_size_ne_zero hLive.1 (hK1 ▸ hW1S.2) (by
            rw [← hAc1, hSz1]
            decide)
    have hHdr0 := settle_hdr_unchanged S (i := ⟨0, by omega⟩) (by omega) hNot0 hSz0 hSz1 hFrPreMid hFrMidPost
    have hHdr1 := settle_hdr_unchanged S (i := ⟨1, by omega⟩) (by omega) hNot1 hSz0 hSz1 hFrPreMid hFrMidPost
    have rb0 := (readback_of_header hW0S hLive0 hHdr0).1
    have rb1 := (readback_of_header hW1S hLive1 hHdr1).1
    have hFit0 (off : UInt64) (ho : off.toNat + 8 ≤ 408) :
        off.toNat + 8 ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by omega
    have hFit1 (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
        off.toNat + 8 ≤ (S.slots.acct ⟨1, by omega⟩).data.size := by omega
    have hC0U64 (off : UInt64) (ho : off.toNat + 8 ≤ 408) :
        byteArrayReadU64 (c.acctOrEmpty m0.key).data off.toNat =
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + off) := by
      have h := (f0.readU64 off (hFit0 off ho)).symm
      rw [hAc0] at h
      exact h
    have hE0U64 (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
        byteArrayReadU64 (c.acctOrEmpty m1.key).data off.toNat =
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + off) := by
      have h := (f1.readU64 off (hFit1 off ho)).symm
      rw [hAc1] at h
      exact h
    have hE0Set : epSettled (c.acctOrEmpty m1.key).data = 0 := by
      have h := (f1.readU8 EpochOff.settled (by
            rw [hSz1]
            decide)).symm.trans hSet0
      rw [hAc1] at h
      exact h
    have hPk0 (off : UInt64) (ho : off.toNat + 32 ≤ 408) :
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + off) =
          byteArrayReadPubkey (c.acctOrEmpty m0.key).data off.toNat := by
      have h := f0.readPubkey off (by omega)
      rw [hAc0] at h
      exact h
    have hRbSet : epSettled ((commitTx c ms sg sPost).acctOrEmpty m1.key).data = 1 := by
      rw [← hK1]
      exact (slot_readU8_of_readback rb1 (off := EpochOff.settled) (by
            rw [hSz1]
            decide)).trans hPostSet
    have hRbQp : epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data = qp := by
      rw [← hK1]
      exact (slot_readU64_of_readback rb1 (hFit1 EpochOff.quotePaid (by decide))).trans hPostQp
    have hRbAct : rewActiveQuote ((commitTx c ms sg sPost).acctOrEmpty m0.key).data = 0 := by
      rw [← hK0]
      exact (slot_readU64_of_readback rb0 (hFit0 RewOff.activeQuote (by decide))).trans hPostAct
    have hRbRoll : rewRolloverQuote ((commitTx c ms sg sPost).acctOrEmpty m0.key).data =
        rewRolloverQuote (c.acctOrEmpty m0.key).data +
          (epQuotePot (c.acctOrEmpty m1.key).data -
            epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data) := by
      rw [hRbQp]
      unfold rewRolloverQuote epQuotePot
      have h := (slot_readU64_of_readback rb0 (hFit0 RewOff.rolloverQuote (by decide))).trans hPostRoll
      rw [hK0, hRd0Mid RewOff.rolloverQuote (by decide), ← hC0U64 RewOff.rolloverQuote (by decide),
        ← hE0U64 EpochOff.quotePot (by decide)] at h
      exact h
    have hRbPend : rewPendingClaims ((commitTx c ms sg sPost).acctOrEmpty m0.key).data =
        rewPendingClaims (c.acctOrEmpty m0.key).data +
          epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data := by
      rw [hRbQp]
      unfold rewPendingClaims
      have h := (slot_readU64_of_readback rb0 (hFit0 RewOff.pendingClaims (by decide))).trans hPostPend
      rw [hK0, hRd0Mid RewOff.pendingClaims (by decide), ← hC0U64 RewOff.pendingClaims (by decide)] at h
      exact h
    have hRbRate : MIN_RATE_E6 ≤ rewReserveRate (c.acctOrEmpty m0.key).data →
        rewReserveRate (c.acctOrEmpty m0.key).data ≤ MAX_RATE_E6 →
        MIN_RATE_E6 ≤ rewReserveRate ((commitTx c ms sg sPost).acctOrEmpty m0.key).data ∧
        rewReserveRate ((commitTx c ms sg sPost).acctOrEmpty m0.key).data ≤ MAX_RATE_E6 := by
      intro hLo hHi
      rw [← hK0]
      unfold rewReserveRate at hLo hHi ⊢
      rw [slot_readU64_of_readback rb0 (hFit0 RewOff.reserveRateE6 (by decide))]
      apply hPostRate
      · rw [hRd0Mid RewOff.reserveRateE6 (by decide), ← hC0U64 RewOff.reserveRateE6 (by decide)]
        exact hLo
      · rw [hRd0Mid RewOff.reserveRateE6 (by decide), ← hC0U64 RewOff.reserveRateE6 (by decide)]
        exact hHi
    have hRbRollNW : (rewRolloverQuote (c.acctOrEmpty m0.key).data).toNat +
        (epQuotePot (c.acctOrEmpty m1.key).data -
          epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data).toNat < 2 ^ 64 := by
      rw [hRbQp]
      unfold rewRolloverQuote epQuotePot
      rw [hC0U64 RewOff.rolloverQuote (by decide), ← hRd0Mid RewOff.rolloverQuote (by decide),
        hE0U64 EpochOff.quotePot (by decide)]
      exact hRollNW
    have hRbPendNW : (rewPendingClaims (c.acctOrEmpty m0.key).data).toNat +
        (epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data).toNat < 2 ^ 64 := by
      rw [hRbQp]
      unfold rewPendingClaims
      rw [hC0U64 RewOff.pendingClaims (by decide), ← hRd0Mid RewOff.pendingClaims (by decide)]
      exact hPendNW
    have hRbCons3 : rewActiveQuote (c.acctOrEmpty m0.key).data = epQuotePot (c.acctOrEmpty m1.key).data →
        (rewActiveQuote ((commitTx c ms sg sPost).acctOrEmpty m0.key).data).toNat +
          (rewRolloverQuote ((commitTx c ms sg sPost).acctOrEmpty m0.key).data).toNat +
          (rewPendingClaims ((commitTx c ms sg sPost).acctOrEmpty m0.key).data).toNat =
        (rewActiveQuote (c.acctOrEmpty m0.key).data).toNat +
          (rewRolloverQuote (c.acctOrEmpty m0.key).data).toNat +
          (rewPendingClaims (c.acctOrEmpty m0.key).data).toNat := by
      intro hActEq
      have hLeC : epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data ≤
          epQuotePot (c.acctOrEmpty m1.key).data := by
        unfold epQuotePot
        rw [hRbQp, hE0U64 EpochOff.quotePot (by decide)]
        exact hQpLe
      rw [hRbAct, hRbRoll, hRbPend, hActEq]
      have hAdd1 : (rewRolloverQuote (c.acctOrEmpty m0.key).data +
          (epQuotePot (c.acctOrEmpty m1.key).data -
            epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data)).toNat =
          (rewRolloverQuote (c.acctOrEmpty m0.key).data).toNat +
            (epQuotePot (c.acctOrEmpty m1.key).data -
              epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data).toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hRbRollNW]
      have hAdd2 : (rewPendingClaims (c.acctOrEmpty m0.key).data +
          epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data).toNat =
          (rewPendingClaims (c.acctOrEmpty m0.key).data).toNat +
            (epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data).toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hRbPendNW]
      have hSub : (epQuotePot (c.acctOrEmpty m1.key).data -
          epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data).toNat =
          (epQuotePot (c.acctOrEmpty m1.key).data).toNat -
            (epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data).toNat :=
        UInt64.toNat_sub_of_le _ _ hLeC
      have hLeN := UInt64.le_iff_toNat_le.mp hLeC
      rw [hAdd1, hAdd2, hSub, UInt64.toNat_zero]
      omega
    refine ⟨m0, m1, m2, m3, m4, m5, rest,
      (commitTx c ms sg sPost).acctOrEmpty m0.key, (commitTx c ms sg sPost).acctOrEmpty m1.key,
      hMs, ?_, ?_, hE0Set, ?_, ?_, ?_, ?_, ?_, ?_, hRbSet, ?_, ?_, hRbAct, hRbRoll, hRbRollNW,
      hRbPend, hRbPendNW, hRbCons3, hRbRate, ?_⟩
    · unfold rewActiveQuote
      rw [hC0U64 RewOff.activeQuote (by decide)]
      exact hActPos
    · exact hK1.symm.trans (f1.key.symm.trans (hEpKeyEq.trans (hPk0 RewOff.activeEpochAcc (by decide))))
    · unfold epEndSlot
      rw [hE0U64 EpochOff.endSlot (by decide)]
      exact hEndLe
    · exact hK3.symm.trans (f3.key.symm.trans (hEscEq.trans (hPk0 RewOff.targetEscrow (by decide))))
    · exact hK4.symm.trans (f4.key.symm.trans (hMintEq.trans (hPk0 RewOff.targetMint (by decide))))
    · exact hK5.symm.trans (f5.key.symm.trans (hTokEq.trans (hPk0 RewOff.targetTokProg (by decide))))
    · rw [hCommitEq, ← hK0]
      exact rb0.lookup
    · rw [hCommitEq, ← hK1]
      exact rb1.lookup
    · unfold epQuotePot epTotalBids epVirtBids
      rw [hRbQp, hE0U64 EpochOff.quotePot (by decide), hE0U64 EpochOff.totalBids (by decide),
        hE0U64 EpochOff.virtBids (by decide)]
      exact hQpNat
    · unfold epQuotePot
      rw [hRbQp, hE0U64 EpochOff.quotePot (by decide)]
      exact UInt64.le_iff_toNat_le.mp hQpLe
    · intro hB0
      have hB0S : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) = 0 := by
        rw [← hE0U64 EpochOff.totalBids (by decide)]
        exact hB0
      obtain ⟨hQp0, hFrZero⟩ := hTot0 hB0S
      have hQpPost0 : epQuotePaid ((commitTx c ms sg sPost).acctOrEmpty m1.key).data = 0 := by
        rw [hRbQp, hQp0]
      refine ⟨hQpPost0, ?_, ?_, ?_⟩
      · rw [hRbRoll, hQpPost0, UInt64.sub_zero]
      · rw [hRbPend, hQpPost0, UInt64.add_zero]
      · intro k hk0 hk1
        rw [hCommitEq]
        have hMemDirty : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots [0, 1]) := by
          intro x hx
          have hPostMid : sPost.mem x = sMid.mem x := by
            apply hFrMidPost x
            rintro (hLt | hIn0 | hIn1)
            · exact hx (Or.inl hLt)
            · apply hx (Or.inr ⟨⟨0, by omega⟩, by simp, S.nonDup ⟨0, by omega⟩, ?_⟩)
              dsimp only
              unfold inSlotFull inSpanNat
              unfold inSpan at hIn0
              change (dataPtr (S.slots.slotPtr 0)).toNat ≤ x.toNat ∧
                x.toNat < (dataPtr (S.slots.slotPtr 0)).toNat + 408 at hIn0
              omega
            · apply hx (Or.inr ⟨⟨1, by omega⟩, by simp, S.nonDup ⟨1, by omega⟩, ?_⟩)
              dsimp only
              unfold inSlotFull inSpanNat
              unfold inSpan at hIn1
              change (dataPtr (S.slots.slotPtr 1)).toNat ≤ x.toNat ∧
                x.toNat < (dataPtr (S.slots.slotPtr 1)).toNat + 112 at hIn1
              omega
          have hMidPre : sMid.mem x = S.slots.sPre.mem x :=
            hFrZero x (fun h => by
              rcases h with hLt | hF
              · exact hx (Or.inl hLt)
              · exact hF.elim)
          exact hPostMid.trans hMidPre
        apply accts_unchanged_of_memStackOr_dirty S hLive.1 hMemDirty
        intro d hd hdl
        rcases List.mem_cons.mp hd with rfl | hd1
        · exact hK0.symm ▸ hk0.symm
        · rcases List.mem_cons.mp hd1 with rfl | hd2
          · exact hK1.symm ▸ hk1.symm
          · cases hd2
  · exact RewardModule.batch_solvency_all_bidders_claimable
  · exact RewardModule.xy_k_invariant_preserved

theorem settleEpochRejectsEarlyOrSettled_proved : SettleEpochRejectsEarlyOrSettled := by
  intro c pid cfg ep rest sg ix ms S hPos hOp hBad
  apply reward_fail_of_not_ok
  intro sPost hDisp
  have hRun : handleSettleEpoch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
    have hD := dispatch_eq_handler S hPos
    rw [hOp] at hD
    change Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost at hDisp
    rw [hD] at hDisp
    exact hDisp
  obtain ⟨hLen6, _, _, hDL0, hDL1, hActPos, _, hSet0, hEndLe, -⟩ :=
    settleEpoch_prefix_extract S hRun
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have hK0 : S.slots.key ⟨0, by omega⟩ = cfg.key := by
    simp [TxSlotBundle.key, TxSlotBundle.accMeta, ms]
  have hK1 : S.slots.key ⟨1, by omega⟩ = ep.key := by
    simp [TxSlotBundle.key, TxSlotBundle.accMeta, ms]
  have hAc0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty cfg.key := by
    show c.acctOrEmpty (S.slots.key ⟨0, by omega⟩) = c.acctOrEmpty cfg.key
    rw [hK0]
  have hAc1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty ep.key := by
    show c.acctOrEmpty (S.slots.key ⟨1, by omega⟩) = c.acctOrEmpty ep.key
    rw [hK1]
  have hLt0 : (S.slots.acct ⟨0, by omega⟩).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
  have hLt1 : (S.slots.acct ⟨1, by omega⟩).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
  have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408 := by
    have h := f0.dataLen.symm.trans hDL0
    have hN := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt0] at hN
    exact hN
  have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112 := by
    have h := f1.dataLen.symm.trans hDL1
    have hN := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt1] at hN
    exact hN
  rcases hBad with hAct0 | hSetNe | hSlotLt
  · have hEq := (f0.readU64 RewOff.activeQuote (by
        change 360 + 8 ≤ _
        omega)).symm
    rw [hAc0] at hEq
    change rewActiveQuote (c.acctOrEmpty cfg.key).data =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) at hEq
    rw [← hEq, hAct0] at hActPos
    exact absurd hActPos (by decide)
  · have hEq := (f1.readU8 EpochOff.settled (by
        change 4 < _
        omega)).symm.trans hSet0
    rw [hAc1] at hEq
    exact hSetNe hEq
  · have hEq := (f1.readU64 EpochOff.endSlot (by
        rw [hSz1]
        decide)).symm
    rw [hAc1] at hEq
    change epEndSlot (c.acctOrEmpty ep.key).data =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) at hEq
    rw [← hEq] at hEndLe
    have h1 := UInt64.le_iff_toNat_le.mp hEndLe
    have h2 := UInt64.lt_iff_toNat_lt.mp hSlotLt
    omega

private abbrev settleCfg0 : ChainAcct := mkRewardCfgAcct 1 500 200 0 1_000 1_000_000 7
private abbrev settleEp0 : ChainAcct := mkEpochAcct 0 1 500 500 0 0 50 150 0 0
private abbrev settleChain150 : Chain := WitnessAuto.mkChain 150 (settleEmptyAccts 0)
private abbrev settleChain149 : Chain := WitnessAuto.mkChain 149 (settleEmptyAccts 0)

private theorem settle_props_cfg :
    settleCfg0.data.size = 408 ∧ settleCfg0.owner = rewPid ∧
    rewMagic settleCfg0.data = MAGIC_REWARD ∧
    rewActiveQuote settleCfg0.data = 500 ∧
    rewActiveEpochAcc settleCfg0.data = rewEpochKey ∧
    rewTargetEscrow settleCfg0.data = rewTargetEscrowKey ∧
    rewTargetMint settleCfg0.data = rewTargetMintKey ∧
    rewTargetTokProg settleCfg0.data = splTokenProgId ∧
    rewRolloverQuote settleCfg0.data = 200 ∧
    rewPendingClaims settleCfg0.data = 0 ∧
    rewReserveRate settleCfg0.data = 1_000_000 := by
  decide +kernel

private theorem settle_props_ep :
    settleEp0.data.size = 112 ∧ settleEp0.owner = rewPid ∧
    epMagic settleEp0.data = MAGIC_EPOCH ∧
    epCfg settleEp0.data = rewCfgKey ∧
    epSettled settleEp0.data = 0 ∧
    epEndSlot settleEp0.data = 150 ∧
    epQuotePot settleEp0.data = 500 ∧
    epVirtBids settleEp0.data = 500 ∧
    epTotalBids settleEp0.data = 0 ∧
    epEpochId settleEp0.data = 1 := by
  decide +kernel

private theorem settleEmpty150_setup :
    LocalTxSetup settleChain150 settleEpochMetasAbi [] settleEpochIx rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [settleChain150, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [settleEmptyAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · rw [settle_props_cfg.1]
    decide
  · rw [settle_props_ep.1]
    decide

private theorem settleEmpty149_setup :
    LocalTxSetup settleChain149 settleEpochMetasAbi [] settleEpochIx rewPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  simp only [settleChain149, WitnessAuto.mkChain] at ha
  have hMem := List.mem_of_find?_eq_some ha
  simp only [settleEmptyAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · rw [settle_props_cfg.1]
    decide
  · rw [settle_props_ep.1]
    decide

private theorem settleEmpty150_live : RewardSplLive settleChain150 settleEpochMetasAbi := by
  apply rewardSplLive_of_mkChain
  · intro a ha
    simp only [settleEmptyAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    all_goals decide
  · intro a ha hOwn
    simp only [settleEmptyAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exfalso
      rw [settle_props_cfg.2.1] at hOwn
      exact absurd hOwn (by decide)
    · exfalso
      rw [settle_props_ep.2.1] at hOwn
      exact absurd hOwn (by decide)

private theorem settle150_lookups :
    settleChain150.accts rewCfgKey = some settleCfg0 ∧
    settleChain150.accts rewEpochKey = some settleEp0 :=
  ⟨rfl, rfl⟩


private theorem settleEmpty150_ok :
    rewardOk settleChain150 rewPid settleEpochMetasAbi [] settleEpochIx = true := by
  have S := settleEmpty150_setup
  have hD := dispatch_eq_handler S (by decide)
  have hOp : byteArrayRead settleEpochIx 0 = 3 := by decide
  rw [hOp] at hD
  have hDispEq : Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre =
      handleSettleEpoch ACC_MEM_LO S.slots.sPre := by
    have h0 : ¬ ((3 : UInt8) == 0) = true := by decide
    have h1 : ¬ ((3 : UInt8) == 1) = true := by decide
    have h2 : ¬ ((3 : UInt8) == 2) = true := by decide
    have h3 : ((3 : UInt8) == 3) = true := by decide
    dsimp only at hD
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hD
    exact hD
  apply rewardOk_iff_ok.mpr
  change ∃ sPost, Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost
  rw [hDispEq]
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f3 := S.facts 3 (by decide)
  have f4 := S.facts 4 (by decide)
  have f5 := S.facts 5 (by decide)
  have hAc0 : S.slots.acct ⟨0, by decide⟩ = settleCfg0 := acctOrEmpty_of_lookup settle150_lookups.1
  have hAc1 : S.slots.acct ⟨1, by decide⟩ = settleEp0 := acctOrEmpty_of_lookup settle150_lookups.2
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = 408 := by
    rw [hAc0]
    exact settle_props_cfg.1
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = 112 := by
    rw [hAc1]
    exact settle_props_ep.1
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by decide⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by decide⟩)
  dsimp only at hInfo0 hInfo1
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hDisj01 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (dataPtr (S.slots.slotPtr 1)) 112 := by
    have h := S.dataDisjoint (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
      (oi := 0) (wi := 408) (oj := 0) (wj := 112) (by
            change 0 + 408 ≤ _
            omega) (by
            change 0 + 112 ≤ _
            omega)
    simpa only [UInt64.add_zero] using h
  have hP := (fwd_parseIxOnly S.slots).run
  have hN1 := (fwd_nextCursor S.slots (i := 0) (by decide)).run
  have hN2 := (fwd_nextCursor S.slots (i := 1) (by decide)).run
  have hN3 := (fwd_nextCursor S.slots (i := 2) (by decide)).run
  have hN4 := (fwd_nextCursor S.slots (i := 3) (by decide)).run
  have hN5 := (fwd_nextCursor S.slots (i := 4) (by decide)).run
  have hOwn0 : pubkeyEq (ownerPtr (S.slots.slotPtr 0)) (S.slots.progIdPtr) S.slots.sPre =
      .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (ownerPtr (S.slots.slotPtr 0)) (S.slots.progIdPtr)).run
    have heq := f0.owned (by
          rw [hAc0]
          exact settle_props_cfg.2.1)
    simpa [heq] using h
  have hOwn1 : pubkeyEq (ownerPtr (S.slots.slotPtr 1)) (S.slots.progIdPtr) S.slots.sPre =
      .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (ownerPtr (S.slots.slotPtr 1)) (S.slots.progIdPtr)).run
    have heq := f1.owned (by
          rw [hAc1]
          exact settle_props_ep.2.1)
    simpa [heq] using h
  have hEpCfg : pubkeyEq (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg)
      (keyPtr (S.slots.slotPtr 0)) S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg)
      (keyPtr (S.slots.slotPtr 0))).run
    have heq : readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) := by
      change readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) =
        accKey S.slots.sPre (S.slots.slotPtr 0)
      rw [f1.readPubkey EpochOff.cfg (by
            rw [hSz1]
            decide), f0.key, hAc1]
      change epCfg settleEp0.data = rewCfgKey
      exact settle_props_ep.2.2.2.1
    simpa [heq] using h
  have hEpAcc : pubkeyEq (keyPtr (S.slots.slotPtr 1))
      (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochAcc) S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (keyPtr (S.slots.slotPtr 1))
      (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochAcc)).run
    have heq : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 1)) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochAcc) := by
      change accKey S.slots.sPre (S.slots.slotPtr 1) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.activeEpochAcc)
      rw [f1.key, f0.readPubkey RewOff.activeEpochAcc (by
            rw [hSz0]
            decide), hAc0]
      change rewEpochKey = rewActiveEpochAcc settleCfg0.data
      exact settle_props_cfg.2.2.2.2.1.symm
    simpa [heq] using h
  have hEsc : pubkeyEq (keyPtr (S.slots.slotPtr 3))
      (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow) S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (keyPtr (S.slots.slotPtr 3))
      (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow)).run
    have heq : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 3)) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow) := by
      change accKey S.slots.sPre (S.slots.slotPtr 3) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow)
      rw [f3.key, f0.readPubkey RewOff.targetEscrow (by
            rw [hSz0]
            decide), hAc0]
      change rewTargetEscrowKey = rewTargetEscrow settleCfg0.data
      exact settle_props_cfg.2.2.2.2.2.1.symm
    simpa [heq] using h
  have hMint : pubkeyEq (keyPtr (S.slots.slotPtr 4))
      (dataPtr (S.slots.slotPtr 0) + RewOff.targetMint) S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (keyPtr (S.slots.slotPtr 4))
      (dataPtr (S.slots.slotPtr 0) + RewOff.targetMint)).run
    have heq : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetMint) := by
      change accKey S.slots.sPre (S.slots.slotPtr 4) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetMint)
      rw [f4.key, f0.readPubkey RewOff.targetMint (by
            rw [hSz0]
            decide), hAc0]
      change rewTargetMintKey = rewTargetMint settleCfg0.data
      exact settle_props_cfg.2.2.2.2.2.2.1.symm
    simpa [heq] using h
  have hTok : pubkeyEq (keyPtr (S.slots.slotPtr 5))
      (dataPtr (S.slots.slotPtr 0) + RewOff.targetTokProg) S.slots.sPre = .ok true S.slots.sPre := by
    have h := (fwd_pubkeyEq (s := S.slots.sPre) (keyPtr (S.slots.slotPtr 5))
      (dataPtr (S.slots.slotPtr 0) + RewOff.targetTokProg)).run
    have heq : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetTokProg) := by
      change accKey S.slots.sPre (S.slots.slotPtr 5) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetTokProg)
      rw [f5.key, f0.readPubkey RewOff.targetTokProg (by
            rw [hSz0]
            decide), hAc0]
      change splTokenProgId = rewTargetTokProg settleCfg0.data
      exact settle_props_cfg.2.2.2.2.2.2.2.1.symm
    simpa [heq] using h
  have hMag0 : S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) = MAGIC_REWARD := by
    rw [f0.readU32 RewOff.magic (by
          rw [hSz0]
          decide), hAc0]
    exact settle_props_cfg.2.2.1
  have hMag1 : S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) = MAGIC_EPOCH := by
    rw [f1.readU32 EpochOff.magic (by
          rw [hSz1]
          decide), hAc1]
    exact settle_props_ep.2.2.1
  have hAct0 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) = 500 := by
    rw [f0.readU64 RewOff.activeQuote (by
          rw [hSz0]
          decide), hAc0]
    exact settle_props_cfg.2.2.2.1
  have hSet0 : S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) = 0 := by
    rw [f1.readU8 EpochOff.settled (by
          rw [hSz1]
          decide), hAc1]
    exact settle_props_ep.2.2.2.2.1
  have hEnd0 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) = 150 := by
    rw [f1.readU64 EpochOff.endSlot (by
          rw [hSz1]
          decide), hAc1]
    exact settle_props_ep.2.2.2.2.2.1
  have hQp0 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot) = 500 := by
    rw [f1.readU64 EpochOff.quotePot (by
          rw [hSz1]
          decide), hAc1]
    exact settle_props_ep.2.2.2.2.2.2.1
  have hVb0 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) = 500 := by
    rw [f1.readU64 EpochOff.virtBids (by
          rw [hSz1]
          decide), hAc1]
    exact settle_props_ep.2.2.2.2.2.2.2.1
  have hTb0 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) = 0 := by
    rw [f1.readU64 EpochOff.totalBids (by
          rw [hSz1]
          decide), hAc1]
    exact settle_props_ep.2.2.2.2.2.2.2.2.1
  have hSlotOk : ∃ sSlot, getSlot S.slots.sPre = .ok 150 sSlot ∧
      MemStackOr S.slots.sPre sSlot (fun _ => False) :=
    fwd_getSlot_ok (s := S.slots.sPre) rfl
  obtain ⟨sSlot, hSlotRun, hFrSlot⟩ := hSlotOk
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hRd0Slot (off : UInt64) (ho : off.toNat + 8 ≤ 408) :
      sSlot.readU64 (dataPtr (S.slots.slotPtr 0) + off) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + off) := by
    have hA : (dataPtr (S.slots.slotPtr 0) + off).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hFrSlot x (fun h => by
      unfold inSpan at hx
      rcases h with hLt | hF
      · omega
      · exact hF.elim))
  have hRollS : sSlot.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) = 200 := by
    rw [hRd0Slot RewOff.rolloverQuote (by decide),
      f0.readU64 RewOff.rolloverQuote (by
            change 368 + 8 ≤ _
            omega), hAc0]
    exact settle_props_cfg.2.2.2.2.2.2.2.2.1
  have hPendS : sSlot.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) = 0 := by
    rw [hRd0Slot RewOff.pendingClaims (by decide),
      f0.readU64 RewOff.pendingClaims (by
            change 376 + 8 ≤ _
            omega), hAc0]
    exact settle_props_cfg.2.2.2.2.2.2.2.2.2.1
  have hRateS : sSlot.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.reserveRateE6) = 1_000_000 := by
    rw [hRd0Slot RewOff.reserveRateE6 (by decide),
      f0.readU64 RewOff.reserveRateE6 (by
            change 344 + 8 ≤ _
            omega), hAc0]
    exact settle_props_cfg.2.2.2.2.2.2.2.2.2.2
  have hCAdd (off : UInt64) (ho : off.toNat + 8 ≤ 408) :
      (dataPtr (S.slots.slotPtr 0) + off).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hEAdd (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
      (dataPtr (S.slots.slotPtr 1) + off).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hC360 : (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 360 :=
    hCAdd RewOff.activeQuote (by decide)
  have hC368 : (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 368 :=
    hCAdd RewOff.rolloverQuote (by decide)
  have hC376 : (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 376 :=
    hCAdd RewOff.pendingClaims (by decide)
  have hC384 : (dataPtr (S.slots.slotPtr 0) + RewOff.totalQuoteSpent).toNat =
      (dataPtr (S.slots.slotPtr 0)).toNat + 384 :=
    hCAdd RewOff.totalQuoteSpent (by decide)
  have hC392 : (dataPtr (S.slots.slotPtr 0) + RewOff.totalTargetBurned).toNat =
      (dataPtr (S.slots.slotPtr 0)).toNat + 392 :=
    hCAdd RewOff.totalTargetBurned (by decide)
  have hC344 : (dataPtr (S.slots.slotPtr 0) + RewOff.reserveRateE6).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 344 :=
    hCAdd RewOff.reserveRateE6 (by decide)
  have hE4 : (dataPtr (S.slots.slotPtr 1) + EpochOff.settled).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 4 :=
    hEAdd EpochOff.settled (by decide)
  have hE72 : (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 72 :=
    hEAdd EpochOff.quotePaid (by decide)
  have hWU64Out (st : SvmState) (p q val : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
      (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
      (st.writeU64 p val).readU64 q = st.readU64 q :=
    readU64_eq_of_memEqRange hq (fun x hx =>
      mem_writeU64_outside_span st p x val hp (fun hin => by
        unfold inSpan at hx hin
        change q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 8 at hx
        change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 at hin
        omega))
  have hWU8Out (st : SvmState) (p q : UInt64) (val : UInt8)
      (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 1 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
      (st.writeU8 p val).readU64 q = st.readU64 q :=
    readU64_eq_of_memEqRange hq (fun x hx =>
      mem_writeU8_ne st p x val (fun he => by
        subst he
        unfold inSpan at hx
        change q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 8 at hx
        omega))
  have hW0Ne : S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 :=
    f0.writable_ne (show metaIsWritable settleEpochMetasAbi rewCfgKey = true by decide)
  have hW1Ne : S.slots.sPre.readU8 (S.slots.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0 :=
    f1.writable_ne (show metaIsWritable settleEpochMetasAbi rewEpochKey = true by decide)
  have hDL0E : S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = RewOff.size := by
    rw [f0.dataLen, hSz0]
    rfl
  have hDL1E : S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = EpochOff.size := by
    rw [f1.dataLen, hSz1]
    rfl
  unfold handleSettleEpoch
  rw [bind_ok hP]
  dsimp only
  have hGe6 : decide (UInt64.ofNat settleEpochMetasAbi.length >= 6) = true := by decide
  rw [bind_ok (require_succeeds _ _ _ hGe6)]
  rw [bind_ok hN1, bind_ok hN2, bind_ok hN3, bind_ok hN4, bind_ok hN5]
  have hNd (i : Fin 6) : RewardModule.requireNonDup (S.slots.slotPtr i.val) S.slots.sPre =
      .ok () S.slots.sPre := by
    unfold RewardModule.requireNonDup AccountView.requireNonDup rawLoadU8
    have hM := (S.facts i.val i.isLt).marker
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, SvmState.readU8, hM]
    rfl
  rw [bind_ok (hNd ⟨0, by decide⟩), bind_ok (hNd ⟨1, by decide⟩), bind_ok (hNd ⟨2, by decide⟩),
    bind_ok (hNd ⟨3, by decide⟩), bind_ok (hNd ⟨4, by decide⟩), bind_ok (hNd ⟨5, by decide⟩)]
  have hIsW0 : AccountView.isWritable (S.slots.slotPtr 0) S.slots.sPre = .ok true S.slots.sPre := by
    unfold AccountView.isWritable rawLoadU8
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, bne_iff_ne.mpr hW0Ne]
  have hIsW1 : AccountView.isWritable (S.slots.slotPtr 1) S.slots.sPre = .ok true S.slots.sPre := by
    unfold AccountView.isWritable rawLoadU8
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, bne_iff_ne.mpr hW1Ne]
  rw [bind_ok hIsW0, bind_ok (require_succeeds _ _ _ rfl), bind_ok hIsW1, bind_ok (require_succeeds _ _ _ rfl)]
  have hChkCfg : checkRewardCfg (S.slots.slotPtr 0) S.slots.progIdPtr S.slots.sPre = .ok () S.slots.sPre := by
    unfold checkRewardCfg
    refine (bind_ok hOwn0).trans ((bind_ok (require_succeeds _ _ _ rfl)).trans ?_)
    refine (bind_ok (fwd_dataLen _ _).run).trans ((bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hDL0E))).trans ?_)
    refine (bind_ok (fwd_loadU32 _ _ _).run).trans ?_
    exact require_succeeds _ _ _ (beq_iff_eq.mpr hMag0)
  have hChkEp : checkEpochAcc (S.slots.slotPtr 1) (S.slots.slotPtr 0) S.slots.progIdPtr S.slots.sPre =
      .ok () S.slots.sPre := by
    unfold checkEpochAcc
    refine (bind_ok hOwn1).trans ((bind_ok (require_succeeds _ _ _ rfl)).trans ?_)
    refine (bind_ok (fwd_dataLen _ _).run).trans ((bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hDL1E))).trans ?_)
    refine (bind_ok (fwd_loadU32 _ _ _).run).trans ((bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hMag1))).trans ?_)
    refine (bind_ok hEpCfg).trans ?_
    exact require_succeeds _ _ _ rfl
  rw [bind_ok hChkCfg, bind_ok hChkEp]
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.activeQuote S.slots.sPre).run, hAct0]
  rw [bind_ok (require_succeeds _ _ _ (by decide : decide ((500 : UInt64) > 0) = true))]
  rw [bind_ok hEpAcc, bind_ok (require_succeeds _ _ _ rfl)]
  rw [bind_ok (fwd_loadU8 (dataPtr (S.slots.slotPtr 1)) EpochOff.settled S.slots.sPre).run, hSet0]
  rw [bind_ok (require_succeeds _ _ _ (by decide : ((0 : UInt8) == 0) = true))]
  rw [bind_ok hSlotRun]
  have hRd1Slot (off : UInt64) (ho : off.toNat + 8 ≤ 112) :
      sSlot.readU64 (dataPtr (S.slots.slotPtr 1) + off) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + off) := by
    have hA : (dataPtr (S.slots.slotPtr 1) + off).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hFrSlot x (fun h => by
      unfold inSpan at hx
      rcases h with hLt | hF
      · omega
      · exact hF.elim))
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.endSlot sSlot).run,
    hRd1Slot EpochOff.endSlot (by decide), hEnd0]
  rw [bind_ok (require_succeeds _ _ _ (by decide : decide ((150 : UInt64) >= 150) = true))]
  have hPkSlot (p q : Ptr) (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hq : ACC_MEM_LO.toNat ≤ q.toNat)
      (hpNW : p.toNat + 32 ≤ 2 ^ 64) (hqNW : q.toNat + 32 ≤ 2 ^ 64)
      (hPre : pubkeyEq p q S.slots.sPre = .ok true S.slots.sPre) :
      pubkeyEq p q sSlot = .ok true sSlot := by
    have hEqP : readPubkey sSlot p = readPubkey S.slots.sPre p := by
      have hW (off : UInt64) (ho : off.toNat + 8 ≤ 32) : sSlot.readU64 (p + off) = S.slots.sPre.readU64 (p + off) := by
        have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        exact readU64_eq_of_memEqRange (by omega) (fun x hx => hFrSlot x (fun h => by
          unfold inSpan at hx
          rcases h with hLt | hF
          · omega
          · exact hF.elim))
      unfold readPubkey
      have h0 := hW 0 (by decide)
      rw [UInt64.add_zero] at h0
      rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
    have hEqQ : readPubkey sSlot q = readPubkey S.slots.sPre q := by
      have hW (off : UInt64) (ho : off.toNat + 8 ≤ 32) : sSlot.readU64 (q + off) = S.slots.sPre.readU64 (q + off) := by
        have hA : (q + off).toNat = q.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        exact readU64_eq_of_memEqRange (by omega) (fun x hx => hFrSlot x (fun h => by
          unfold inSpan at hx
          rcases h with hLt | hF
          · omega
          · exact hF.elim))
      unfold readPubkey
      have h0 := hW 0 (by decide)
      rw [UInt64.add_zero] at h0
      rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
    have hPreEq := (pubkeyEq_ok_iff p q true S.slots.sPre S.slots.sPre).mp hPre
    have hT := (fwd_pubkeyEq (s := sSlot) p q).run
    rw [hEqP, hEqQ, of_decide_eq_true hPreEq.1.symm] at hT
    simpa using hT
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by decide⟩)
  have hInfo4 := S.slots.slot_info (S.nonDup ⟨4, by decide⟩)
  have hInfo5 := S.slots.slot_info (S.nonDup ⟨5, by decide⟩)
  dsimp only at hInfo3 hInfo4 hInfo5
  have hEscS : pubkeyEq (keyPtr (S.slots.slotPtr 3)) (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow) sSlot =
      .ok true sSlot := by
    have hK3 : (keyPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hOff := hCAdd RewOff.targetEscrow (by decide)
    have hBound : RewOff.targetEscrow.toNat + 32 ≤ 408 := by decide
    exact hPkSlot _ _ (by omega) (by omega) (by omega) (by omega) hEsc
  have hMintS : pubkeyEq (keyPtr (S.slots.slotPtr 4)) (dataPtr (S.slots.slotPtr 0) + RewOff.targetMint) sSlot =
      .ok true sSlot := by
    have hK4 : (keyPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hOff := hCAdd RewOff.targetMint (by decide)
    have hBound : RewOff.targetMint.toNat + 32 ≤ 408 := by decide
    exact hPkSlot _ _ (by omega) (by omega) (by omega) (by omega) hMint
  have hTokS : pubkeyEq (keyPtr (S.slots.slotPtr 5)) (dataPtr (S.slots.slotPtr 0) + RewOff.targetTokProg) sSlot =
      .ok true sSlot := by
    have hK5 : (keyPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hOff := hCAdd RewOff.targetTokProg (by decide)
    have hBound : RewOff.targetTokProg.toNat + 32 ≤ 408 := by decide
    exact hPkSlot _ _ (by omega) (by omega) (by omega) (by omega) hTok
  rw [bind_ok hEscS, bind_ok (require_succeeds _ _ _ rfl), bind_ok hMintS, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hTokS, bind_ok (require_succeeds _ _ _ rfl)]
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePot sSlot).run,
    hRd1Slot EpochOff.quotePot (by decide), hQp0]
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.virtBids sSlot).run,
    hRd1Slot EpochOff.virtBids (by decide), hVb0]
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids sSlot).run,
    hRd1Slot EpochOff.totalBids (by decide), hTb0]
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.epochId sSlot).run]
  rw [bind_ok (fwd_loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump sSlot).run]
  rw [bind_ok (fwd_loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.burnMode sSlot).run]
  have hNotPos0 : ¬ ((0 : UInt64) > 0) := by decide
  rw [ite_eq_right hNotPos0]
  have hSub500 : LeanSVM.checkedSub64 500 0 Err.arithmeticOverflow sSlot = .ok 500 sSlot := by
    unfold LeanSVM.checkedSub64
    rfl
  rw [bind_ok hSub500]
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.reserveRateE6 sSlot).run, hRateS]
  have hNextRate : nextReserveRateU64 1_000_000 500 0 500 sSlot = .ok 500_000 sSlot := by
    unfold nextReserveRateU64
    rfl
  rw [bind_ok hNextRate]
  have hSt8 (p o : Ptr) (v : UInt8) (st : SvmState) :
      storeU8 p o v st = .ok () (st.writeU8 (p + o) v) := rfl
  have hSt64 (p o v : UInt64) (st : SvmState) :
      storeU64 p o v st = .ok () (st.writeU64 (p + o) v) := rfl
  rw [bind_ok (hSt8 _ _ _ _)]
  rw [bind_ok (hSt64 _ _ _ _)]
  rw [bind_ok (hSt64 _ _ _ _)]
  unfold spansDisjoint at hDisj01
  change (dataPtr (S.slots.slotPtr 0)).toNat + 408 ≤ (dataPtr (S.slots.slotPtr 1)).toNat ∨
    (dataPtr (S.slots.slotPtr 1)).toNat + 112 ≤ (dataPtr (S.slots.slotPtr 0)).toNat at hDisj01
  let st3 : SvmState := ((sSlot.writeU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) 1).writeU64
    (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) 0).writeU64
    (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) 0
  have hSt3 : ((sSlot.writeU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) 1).writeU64
      (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePaid) 0).writeU64
      (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) 0 = st3 := rfl
  rw [hSt3]
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote st3).run]
  have hRollNow : st3.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) = 200 := by
    rw [← hSt3, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
      hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
      hWU8Out _ _ _ _ (by omega) (by omega), hRollS]
  rw [hRollNow]
  have hAddRoll : LeanSVM.checkedAdd64 200 500 st3 = .ok 700 st3 := by
    unfold LeanSVM.checkedAdd64
    rfl
  rw [bind_ok hAddRoll]
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims st3).run]
  have hPendNow : st3.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) = 0 := by
    rw [← hSt3, hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
      hWU64Out _ _ _ _ (by omega) (by omega) (by omega),
      hWU8Out _ _ _ _ (by omega) (by omega), hPendS]
  rw [hPendNow]
  have hAddPend : LeanSVM.checkedAdd64 0 0 st3 = .ok 0 st3 := by
    unfold LeanSVM.checkedAdd64
    rfl
  rw [bind_ok hAddPend]
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalQuoteSpent st3).run]
  rw [bind_ok (fwd_loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalTargetBurned st3).run]
  rw [bind_ok (hSt64 _ _ _ _)]
  rw [bind_ok (hSt64 _ _ _ _)]
  rw [bind_ok (hSt64 _ _ _ _)]
  rw [bind_ok (hSt64 _ _ _ _)]
  rw [bind_ok (hSt64 _ _ _ _)]
  exact ⟨_, (fwd_log64 _ _ _ _ _ _).run⟩

theorem settleEpochClearingAndConservationNV_proved : SettleEpochClearingAndConservationNV := by
  have hOk := settleEmpty150_ok
  obtain ⟨cfg, ep, auth, tEscrow, tMint, tTok, rest, cfg', ep', hMs,
    _, _, _, _, _, _, _, hLk0, hLk1, hSet1, _, _, hAct0, _, _, _, _, _, _, hTot0⟩ :=
    settleEpochClearingAndConservation_proved.1 settleChain150 rewPid settleEpochMetasAbi [] settleEpochIx
      settleEmpty150_setup settleEmpty150_live (by decide) (by decide) (by decide) hOk
  simp only [settleEpochMetasAbi, settleEpochMetas, List.cons.injEq] at hMs
  rcases hMs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hCfg0 : settleChain150.accts rewCfgKey = some settleCfg0 := rfl
  have hEp0 : settleChain150.accts rewEpochKey = some settleEp0 := rfl
  have hB0 : epTotalBids (settleChain150.acctOrEmpty rewEpochKey).data = 0 := by
    change epTotalBids settleEp0.data = 0
    exact settle_props_ep.2.2.2.2.2.2.2.2.1
  obtain ⟨_, hRoll, -⟩ := hTot0 hB0
  refine ⟨settleChain150, rewPid, rewCfgKey, rewEpochKey, rewAuthKey, rewTargetEscrowKey,
    rewTargetMintKey, splTokenProgId, settleCfg0, settleEp0, cfg', ep',
    settleEmpty150_setup, settleEmpty150_live, by decide, by decide, by decide,
    hCfg0, hEp0, settle_props_ep.2.2.2.2.1, ?_, hOk, hLk0, hLk1, hSet1, hAct0, ?_⟩
  · rw [settle_props_cfg.2.2.2.1]
    decide
  · simpa [Chain.acctOrEmpty, hCfg0, hEp0] using hRoll

theorem settleEpochRejectsEarlyOrSettledNV_proved : SettleEpochRejectsEarlyOrSettledNV := by
  have hEp0 : settleChain149.accts rewEpochKey = some settleEp0 := rfl
  have hLt : settleChain149.slot < epEndSlot settleEp0.data := by
    change (149 : UInt64) < epEndSlot settleEp0.data
    rw [settle_props_ep.2.2.2.2.2.1]
    decide
  have hGe : epEndSlot settleEp0.data ≤ settleChain150.slot := by
    change epEndSlot settleEp0.data ≤ (150 : UInt64)
    rw [settle_props_ep.2.2.2.2.2.1]
    decide
  obtain ⟨hFail, hKeep⟩ := settleEpochRejectsEarlyOrSettled_proved settleChain149 rewPid
    ⟨rewCfgKey, true⟩ ⟨rewEpochKey, true⟩
    [⟨rewAuthKey, false⟩, ⟨rewTargetEscrowKey, true⟩, ⟨rewTargetMintKey, true⟩, ⟨splTokenProgId, false⟩]
    [] settleEpochIx settleEmpty149_setup (by decide) (by decide) (Or.inr (Or.inr (by
      simpa [Chain.acctOrEmpty, hEp0] using hLt)))
  exact ⟨settleChain149, settleChain150, rewPid, rewCfgKey, rewEpochKey, rewAuthKey,
    rewTargetEscrowKey, rewTargetMintKey, splTokenProgId, settleEp0,
    settleEmpty149_setup, settleEmpty150_setup, by decide, by decide, rfl, hEp0,
    hLt, hGe, hFail, hKeep, settleEmpty150_ok⟩


end Percolator.Reward.Proofs
