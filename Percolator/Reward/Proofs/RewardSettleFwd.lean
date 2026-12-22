import Percolator.Reward.Audit.RewardLiveness
import LeanSVM.Verify.ConstructivePdaTransferAuto
import Percolator.Reward.Proofs.RewardHelpers
import Percolator.Reward.Proofs.RewardBurnFwd
import Percolator.Reward.Proofs.RewardFwdUtil
import Percolator.Reward.Proofs.RewardSettleTail

/-!
# Percolator.Reward.Proofs.RewardSettleFwd

Universal forward liveness proof for `SettleEpoch` (Promise 11, `SettleEpochForwardLiveness`)
over REAL `Percolator.RewardModule.dispatch` and `defaultCpiHandler`, covering BOTH:
- `burnMode = 0` (SPL Token v1 `Burn`, op 8 via `RewardBurnFwd.pdaBurn_ok`)
- `burnMode = 1` (SPL Token v1 `TransferChecked` to `burnSinkTok` via `pdaTransfer_ok`)
as well as both `totBids = 0` (no CPI) and `totBids > 0` (exact SPL debit / supply or sink delta).
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem settle_burn_fwd :
    ∀ c pid cfg ep auth tEscrow tMint cfg0 ep0 esc0 mint0,
      let ms := settleEpochMetas cfg ep auth tEscrow tMint splTokenProgId
      LocalTxSetup c ms [] settleEpochIx pid → RewardLive c ms →
      SettlePreReady c pid cfg ep tEscrow tMint cfg0 ep0 →
      rewBurnMode cfg0.data = 0 →
      (0 < epTotalBids ep0.data →
        c.accts tEscrow = some esc0 ∧ c.accts tMint = some mint0 ∧
        RewPdaReady cfg auth pid (rewPdaBump cfg0.data) ∧
        RewSplSrcReady esc0 tMint auth ∧
        RewSplMintReady mint0 (rewTargetDecimals cfg0.data) ∧
        epTotalBids ep0.data ≤ esc0.splAmount ∧
        epTotalBids ep0.data ≤ splMintSupply mint0.data) →
      let c' := runReward c pid ms [] settleEpochIx
      let totBids := epTotalBids ep0.data
      rewardOk c pid ms [] settleEpochIx = true ∧
      SettlePostBook c' cfg ep cfg0 ep0 ∧
      (0 < totBids →
        ∃ esc' mint',
          c'.accts tEscrow = some esc' ∧ c'.accts tMint = some mint' ∧
          esc'.splAmount = esc0.splAmount - totBids ∧
          splMintSupply mint'.data = splMintSupply mint0.data - totBids ∧
          (∀ k, k ≠ cfg → k ≠ ep → k ≠ tEscrow → k ≠ tMint → c'.accts k = c.accts k)) ∧
      (totBids = 0 → ∀ k, k ≠ cfg → k ≠ ep → c'.accts k = c.accts k) := by
  intro c pid cfg ep auth tEscrow tMint cfg0 ep0 esc0 mint0 ms S hLive hPre hBm hPosHyp
  dsimp only
  have hLen : 6 ≤ ms.length := Nat.le_refl 6
  have hK0 : S.slots.key ⟨0, by omega⟩ = cfg := rfl
  have hK1 : S.slots.key ⟨1, by omega⟩ = ep := rfl
  have hK2 : S.slots.key ⟨2, by omega⟩ = auth := rfl
  have hK3 : S.slots.key ⟨3, by omega⟩ = tEscrow := rfl
  have hK4 : S.slots.key ⟨4, by omega⟩ = tMint := rfl
  have hK5 : S.slots.key ⟨5, by omega⟩ = splTokenProgId := rfl
  have hWr0 : metaIsWritable ms cfg = true := by
    simp [ms, settleEpochMetas, metaIsWritable]
  have hWr1 : metaIsWritable ms ep = true := by
    simp [ms, settleEpochMetas, metaIsWritable]
  have hWr3 : metaIsWritable ms tEscrow = true := by
    simp [ms, settleEpochMetas, metaIsWritable]
  have hWr4 : metaIsWritable ms tMint = true := by
    simp [ms, settleEpochMetas, metaIsWritable]
  have hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by
    unfold TxSlotBundle.acct
    rw [hK0, Chain.acctOrEmpty, hPre.1]
  have hA1 : S.slots.acct ⟨1, by omega⟩ = ep0 := by
    unfold TxSlotBundle.acct
    rw [hK1, Chain.acctOrEmpty, hPre.2.1]
  have hCfgSz : cfg0.data.size = RewOff.size.toNat := hPre.2.2.2.1
  have hCfgLam : cfg0.lamports ≠ 0 := hPre.2.2.2.2.1
  have hEpSz : ep0.data.size = EpochOff.size.toNat := hPre.2.2.2.2.2.2.1
  have hEpLam : ep0.lamports ≠ 0 := hPre.2.2.2.2.2.2.2.1
  obtain ⟨s1, hPl1, hMem1, hSp1, hDispEq⟩ :=
    settle_prefix_fwd S hLen hK0 hK1 hK2 hK3 hK4 hK5 hWr0 hWr1 hPre
  let qPot := epQuotePot ep0.data
  let virtBids := epVirtBids ep0.data
  let totBids := epTotalBids ep0.data
  let qp := UInt64.ofNat (epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat)
  have hRollOv0 : (rewRolloverQuote cfg0.data).toNat + (qPot.toNat - qp.toNat) < 2 ^ 64 :=
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPendOv0 : (rewPendingClaims cfg0.data).toNat + qp.toNat < 2 ^ 64 :=
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSumOv : totBids.toNat + virtBids.toNat < 2 ^ 64 :=
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  by_cases hPos : 0 < totBids
  · obtain ⟨hEscAc, hMintAc, hPda, hEscR, hMintR, hEscLe, hMintLe⟩ := hPosHyp hPos
    have hA3 : S.slots.acct ⟨3, by omega⟩ = esc0 := by
      unfold TxSlotBundle.acct
      rw [hK3, Chain.acctOrEmpty, hEscAc]
    have hA4 : S.slots.acct ⟨4, by omega⟩ = mint0 := by
      unfold TxSlotBundle.acct
      rw [hK4, Chain.acctOrEmpty, hMintAc]
    have hRoom1 : StackRoom s1 8 := ⟨by omega, by omega⟩
    obtain ⟨hQpRun, hQpNat, hQpLe⟩ := settle_qp_step qPot totBids virtBids s1 hPos hSumOv hRoom1
    have hRoomBurn : StackRoom s1 345 := ⟨by omega, by omega⟩
    have hMintR' : RewSplMintReady (S.slots.acct ⟨4, by omega⟩)
        (splMintDecimals (S.slots.acct ⟨4, by omega⟩).data) := by
      rw [hA4]
      exact ⟨hMintR.1, hMintR.2.1, hMintR.2.2.1, hMintR.2.2.2.1, hMintR.2.2.2.2.1, rfl⟩
    obtain ⟨sCpi, hBurnRun, hEscPost, hMintPost, hMemCpi, _, hSpCpi, _⟩ :=
      pdaBurn_ok S (iTok := ⟨5, by omega⟩) (iEsc := ⟨3, by omega⟩) (iMint := ⟨4, by omega⟩)
        (iAuth := ⟨2, by omega⟩) (iCfg := ⟨0, by omega⟩) (amt := totBids) (bump := rewPdaBump cfg0.data)
        (Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 4))
        (Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 2))
        (Fin.ne_of_val_ne (by decide : (4 : Nat) ≠ 2))
        hK5 (hK3.symm ▸ hWr3) (hK4.symm ▸ hWr4)
        (by
          rw [hA3, hK4, hK2]
          exact hEscR)
        hMintR'
        (by
          rw [hA3]
          exact hEscLe)
        (by
          rw [hA4]
          exact hMintLe)
        (by
          rw [hK0, hK2]
          exact hPda)
        hPl1 hMem1 hRoomBurn
    have hDisj01 (j : Fin 2) :
        ∀ x, inSlotFull (S.slots.slotPtr j.val) (S.slots.acct ⟨j.val, by omega⟩).data.size x →
          ¬ burnWrites (S.slots.slotPtr 3) (S.slots.slotPtr 4) x := fun x hx hBw => by
      have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
      have hI4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
      dsimp only at hI3 hI4
      rw [hA3, hEscR.2.1] at hI3
      rw [hA4, hMintR.2.1] at hI4
      have hE3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 := by
        change (S.slots.slotPtr 3 + 88).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      have hE64 : (dataPtr (S.slots.slotPtr 3) + 64).toNat = (dataPtr (S.slots.slotPtr 3)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      have hM4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 := by
        change (S.slots.slotPtr 4 + 88).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      have hM36 : (dataPtr (S.slots.slotPtr 4) + 36).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 36 :=
        u64_add_ofNat_toNat_noWrap (k := 36) (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hBw with hE | hM
      · unfold inSpan at hE
        exact slot_inSlotFull_disjoint S (i := j.val) (j := 3) (by omega) (by omega) (by omega) hx
          (by
            unfold inSlotFull inSpanNat
            rw [hA3, hEscR.2.1]
            omega)
      · unfold inSpan at hM
        exact slot_inSlotFull_disjoint S (i := j.val) (j := 4) (by omega) (by omega) (by omega) hx
          (by
            unfold inSlotFull inSpanNat
            rw [hA4, hMintR.2.1]
            omega)
    have hRoomCpi : StackRoom sCpi 8 := ⟨by omega, by omega⟩
    have hSubNat : (qPot - qp).toNat = qPot.toNat - qp.toNat := UInt64.toNat_sub_of_le _ _ hQpLe
    obtain ⟨sPost, hTailRun, hEpSet, hEpQp, hCfgAct, hCfgRoll, hCfgPend, hTailOut, hHdr0, hHdr1, hFrame⟩ :=
      settle_tail_fwd S hLen (hA0.symm ▸ hCfgSz) (hA1.symm ▸ hEpSz) hMemCpi
        (hDisj01 0) (hDisj01 1) hRoomCpi (epId := epEpochId ep0.data) hQpLe
        (by
          rw [hA0, hSubNat]
          exact hRollOv0)
        (by
          rw [hA0]
          exact hPendOv0)
    have hDispOk : Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
      rw [hDispEq]
      have hBm0 : (rewBurnMode cfg0.data == 0) = true := by
        rw [hBm]
        rfl
      simp only [show epTotalBids ep0.data > 0 from hPos, ↓reduceIte, hBm0]
      have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) s,
          (m >>= fun x => f x >>= g) s = ((m >>= f) >>= g) s := by
        intro α β γ m f g s
        cases hm : m s
        · simp [Bind.bind, SolanaM.bind, hm]
        · simp [Bind.bind, SolanaM.bind, hm]
      rw [hAssoc, bind_ok hQpRun, bind_ok hBurnRun]
      exact hTailRun
    have hOk : rewardOk c pid ms [] settleEpochIx = true := rewardOk_iff_ok.mpr ⟨sPost, hDispOk⟩
    have hRunC : runReward c pid ms [] settleEpochIx = commitTx c ms [] sPost := runReward_of_ok hDispOk
    have hBook := settle_read_post_book S hLen hK0 hK1 hA0 hA1 hWr0 hWr1 hCfgSz hCfgLam hEpSz hEpLam
      hQpNat hHdr0 hHdr1 hEpSet hEpQp hCfgAct
      (by
        rw [hA0] at hCfgRoll
        exact hCfgRoll)
      (by
        rw [hA0] at hCfgPend
        exact hCfgPend)
    have hHdr3 := header88_untouched_of_tail S hMemCpi hTailOut ⟨3, by omega⟩
      (fun x hx => header88_not_in_burnWrites S (hA3.symm ▸ hEscR.2.1) (hA4.symm ▸ hMintR.2.1) hx)
      (by decide : (3 : Nat) ≠ 0) (by decide : (3 : Nat) ≠ 1)
    have hHdr4 := header88_untouched_of_tail S hMemCpi hTailOut ⟨4, by omega⟩
      (fun x hx => header88_not_in_burnWrites S (hA3.symm ▸ hEscR.2.1) (hA4.symm ▸ hMintR.2.1) hx)
      (by decide : (4 : Nat) ≠ 0) (by decide : (4 : Nat) ≠ 1)
    obtain ⟨esc', hEscC, hEscEqC, hRb3⟩ :=
      slot_readback_of_header S (i := ⟨3, by omega⟩) (hK3.symm ▸ hWr3) (hA3.symm ▸ hEscR.2.2.1) hHdr3
    obtain ⟨mint', hMintC, hMintEqC, hRb4⟩ :=
      slot_readback_of_header S (i := ⟨4, by omega⟩) (hK4.symm ▸ hWr4) (hA4.symm ▸ hMintR.2.2.1) hHdr4
    rw [hK3] at hEscC hEscEqC
    rw [hK4] at hMintC hMintEqC
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hEscBal : esc'.splAmount = esc0.splAmount - totBids := by
      have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
      dsimp only at hI3
      rw [hA3, hEscR.2.1] at hI3
      have hD3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 := by
        change (S.slots.slotPtr 3 + 88).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      have h64 : (dataPtr (S.slots.slotPtr 3) + 64).toNat = (dataPtr (S.slots.slotPtr 3)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      have hEq : sPost.readU64 (dataPtr (S.slots.slotPtr 3) + 64) =
          sCpi.readU64 (dataPtr (S.slots.slotPtr 3) + 64) :=
        readU64_eq_of_memEqRange (by omega) fun x hx =>
          hTailOut x (by
            rintro ⟨d, hd, _, hInD⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            unfold inSpan at hx
            rcases hd with h0 | h1
            · exact slot_inSlotFull_disjoint S (i := 3) (j := d.val) (by omega) d.isLt (by omega)
                (by
                  unfold inSlotFull inSpanNat
                  rw [hA3, hEscR.2.1]
                  omega) hInD
            · exact slot_inSlotFull_disjoint S (i := 3) (j := d.val) (by omega) d.isLt (by omega)
                (by
                  unfold inSlotFull inSpanNat
                  rw [hA3, hEscR.2.1]
                  omega) hInD)
      rw [hEscEqC]
      change byteArrayReadU64 ((commitTx c ms [] sPost).acctOrEmpty (S.slots.key ⟨3, by omega⟩)).data
        (64 : UInt64).toNat = _
      rw [slot_readU64_of_readback hRb3 (off := 64) (by
        rw [hA3, hEscR.2.1]
        decide)]
      change sPost.readU64 (dataPtr (S.slots.slotPtr 3) + 64) = _
      rw [hEq, hEscPost, hA3]
    have hMintBal : splMintSupply mint'.data = splMintSupply mint0.data - totBids := by
      have hI4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
      dsimp only at hI4
      rw [hA4, hMintR.2.1] at hI4
      have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 := by
        change (S.slots.slotPtr 4 + 88).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      have h36 : (dataPtr (S.slots.slotPtr 4) + 36).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 36 :=
        u64_add_ofNat_toNat_noWrap (k := 36) (by omega)
      have hEq : sPost.readU64 (dataPtr (S.slots.slotPtr 4) + 36) =
          sCpi.readU64 (dataPtr (S.slots.slotPtr 4) + 36) :=
        readU64_eq_of_memEqRange (by omega) fun x hx =>
          hTailOut x (by
            rintro ⟨d, hd, _, hInD⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            unfold inSpan at hx
            rcases hd with h0 | h1
            · exact slot_inSlotFull_disjoint S (i := 4) (j := d.val) (by omega) d.isLt (by omega)
                (by
                  unfold inSlotFull inSpanNat
                  rw [hA4, hMintR.2.1]
                  omega) hInD
            · exact slot_inSlotFull_disjoint S (i := 4) (j := d.val) (by omega) d.isLt (by omega)
                (by
                  unfold inSlotFull inSpanNat
                  rw [hA4, hMintR.2.1]
                  omega) hInD)
      rw [hMintEqC]
      change byteArrayReadU64 ((commitTx c ms [] sPost).acctOrEmpty (S.slots.key ⟨4, by omega⟩)).data
        (36 : UInt64).toNat = _
      rw [slot_readU64_of_readback hRb4 (off := 36) (by
        rw [hA4, hMintR.2.1]
        decide)]
      change sPost.readU64 (dataPtr (S.slots.slotPtr 4) + 36) = _
      rw [hEq, hMintPost, hA4]
    have hDirty : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots [0, 1, 3, 4]) :=
      hFrame.weaken fun x hx => by
        rcases hx with (hE | hM) | ⟨d, hd, hnd, hInD⟩
        · have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
          dsimp only at hI3
          rw [hA3, hEscR.2.1] at hI3
          have hD3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 := by
            change (S.slots.slotPtr 3 + 88).toNat = _
            exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          have h64 : (dataPtr (S.slots.slotPtr 3) + 64).toNat = (dataPtr (S.slots.slotPtr 3)).toNat + 64 :=
            u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
          dsimp only at hE
          unfold inSpan at hE
          exact ⟨⟨3, by omega⟩, by simp, S.nonDup ⟨3, by omega⟩, by
            dsimp only
            unfold inSlotFull inSpanNat
            rw [hA3, hEscR.2.1]
            omega⟩
        · have hI4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
          dsimp only at hI4
          rw [hA4, hMintR.2.1] at hI4
          have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 := by
            change (S.slots.slotPtr 4 + 88).toNat = _
            exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          have h36 : (dataPtr (S.slots.slotPtr 4) + 36).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 36 :=
            u64_add_ofNat_toNat_noWrap (k := 36) (by omega)
          dsimp only at hM
          unfold inSpan at hM
          exact ⟨⟨4, by omega⟩, by simp, S.nonDup ⟨4, by omega⟩, by
            dsimp only
            unfold inSlotFull inSpanNat
            rw [hA4, hMintR.2.1]
            omega⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h0 | h1
          · exact ⟨d, by simp [h0], hnd, hInD⟩
          · exact ⟨d, by simp [h1], hnd, hInD⟩
    rw [hRunC]
    refine ⟨hOk, hBook, fun _ => ⟨esc', mint', hEscC, hMintC, hEscBal, hMintBal, fun k h0 h1 h3 h4 => ?_⟩,
      fun hZ => absurd (by
        have hP0 : (0 : UInt64) < totBids := hPos
        rw [show totBids = 0 from hZ] at hP0
        exact hP0) (by decide)⟩
    exact accts_unchanged_of_memStackOr_dirty S hLive hDirty fun d hd hdl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact h0.symm
      · exact h1.symm
      · exact h3.symm
      · exact h4.symm
  · have hZero : totBids = 0 := by
      apply UInt64.toNat_inj.mp
      have hN : ¬ (0 : UInt64).toNat < totBids.toNat := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      simp only [UInt64.toNat_zero] at hN ⊢
      omega
    have hQp0 : qp = 0 := by
      change UInt64.ofNat (epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat) = 0
      rw [hZero]
      simp [epochQuotePaidNat, batchPayoutNat]
    have hQpNat : qp.toNat = epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat := by
      rw [hQp0, hZero]
      simp [epochQuotePaidNat, batchPayoutNat]
    have hRoom1 : StackRoom s1 8 := ⟨by omega, by omega⟩
    have hQpLe0 : qp ≤ qPot := by
      rw [hQp0]
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
    have hSubNat : (qPot - qp).toNat = qPot.toNat - qp.toNat := UInt64.toNat_sub_of_le _ _ hQpLe0
    obtain ⟨sPost, hTailRun, hEpSet, hEpQp, hCfgAct, hCfgRoll, hCfgPend, _, hHdr0, hHdr1, hFrame⟩ :=
      settle_tail_fwd S hLen (hA0.symm ▸ hCfgSz) (hA1.symm ▸ hEpSz) hMem1
        (fun _ _ hF => hF) (fun _ _ hF => hF) hRoom1 (epId := epEpochId ep0.data) hQpLe0
        (by
          rw [hA0, hSubNat]
          exact hRollOv0)
        (by
          rw [hA0]
          exact hPendOv0)
    have hDispOk : Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
      rw [hDispEq]
      simp only [show ¬ (epTotalBids ep0.data > 0) from hPos, ↓reduceIte]
      rw [hQp0] at hTailRun
      exact hTailRun
    have hOk : rewardOk c pid ms [] settleEpochIx = true := rewardOk_iff_ok.mpr ⟨sPost, hDispOk⟩
    have hRunC : runReward c pid ms [] settleEpochIx = commitTx c ms [] sPost := runReward_of_ok hDispOk
    have hBook := settle_read_post_book S hLen hK0 hK1 hA0 hA1 hWr0 hWr1 hCfgSz hCfgLam hEpSz hEpLam
      hQpNat hHdr0 hHdr1 hEpSet hEpQp hCfgAct
      (by
        rw [hA0] at hCfgRoll
        exact hCfgRoll)
      (by
        rw [hA0] at hCfgPend
        exact hCfgPend)
    have hDirty : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots [0, 1]) :=
      hFrame.weaken fun _ hx => hx.elim False.elim id
    rw [hRunC]
    refine ⟨hOk, hBook, fun hP => absurd hP hPos, fun _ k h0 h1 => ?_⟩
    exact accts_unchanged_of_memStackOr_dirty S hLive hDirty fun d hd hdl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact h0.symm
      · exact h1.symm

private theorem settle_sink_fwd :
    ∀ c pid cfg ep auth tEscrow tMint sink cfg0 ep0 esc0 mint0 sink0,
      let ms := settleEpochSinkMetas cfg ep auth tEscrow tMint splTokenProgId sink
      LocalTxSetup c ms [] settleEpochIx pid → RewardLive c ms →
      SettlePreReady c pid cfg ep tEscrow tMint cfg0 ep0 →
      rewBurnMode cfg0.data = 1 →
      sink = rewBurnSinkTok cfg0.data →
      (0 < epTotalBids ep0.data →
        c.accts tEscrow = some esc0 ∧ c.accts tMint = some mint0 ∧ c.accts sink = some sink0 ∧
        RewPdaReady cfg auth pid (rewPdaBump cfg0.data) ∧
        RewSplSrcReady esc0 tMint auth ∧
        RewSplMintReady mint0 (rewTargetDecimals cfg0.data) ∧
        RewSplDstReady sink0 tMint ∧
        epTotalBids ep0.data ≤ esc0.splAmount ∧
        sink0.splAmount.toNat + (epTotalBids ep0.data).toNat < 2 ^ 64) →
      let c' := runReward c pid ms [] settleEpochIx
      let totBids := epTotalBids ep0.data
      rewardOk c pid ms [] settleEpochIx = true ∧
      SettlePostBook c' cfg ep cfg0 ep0 ∧
      (0 < totBids →
        ∃ esc' sink',
          c'.accts tEscrow = some esc' ∧ c'.accts sink = some sink' ∧
          esc'.splAmount = esc0.splAmount - totBids ∧
          sink'.splAmount = sink0.splAmount + totBids ∧
          (∀ k, k ≠ cfg → k ≠ ep → k ≠ tEscrow → k ≠ sink → c'.accts k = c.accts k)) ∧
      (totBids = 0 → ∀ k, k ≠ cfg → k ≠ ep → c'.accts k = c.accts k) := by
  intro c pid cfg ep auth tEscrow tMint sink cfg0 ep0 esc0 mint0 sink0 ms S hLive hPre hBm hSinkEq hPosHyp
  dsimp only
  have hLen7 : 7 ≤ ms.length := Nat.le_refl 7
  have hLen6 : 6 ≤ ms.length := Nat.le_succ 6
  have hK0 : S.slots.key ⟨0, by omega⟩ = cfg := rfl
  have hK1 : S.slots.key ⟨1, by omega⟩ = ep := rfl
  have hK2 : S.slots.key ⟨2, by omega⟩ = auth := rfl
  have hK3 : S.slots.key ⟨3, by omega⟩ = tEscrow := rfl
  have hK4 : S.slots.key ⟨4, by omega⟩ = tMint := rfl
  have hK5 : S.slots.key ⟨5, by omega⟩ = splTokenProgId := rfl
  have hK6 : S.slots.key ⟨6, by omega⟩ = sink := rfl
  have hWr0 : metaIsWritable ms cfg = true := by
    simp [ms, settleEpochSinkMetas, metaIsWritable]
  have hWr1 : metaIsWritable ms ep = true := by
    simp [ms, settleEpochSinkMetas, metaIsWritable]
  have hWr3 : metaIsWritable ms tEscrow = true := by
    simp [ms, settleEpochSinkMetas, metaIsWritable]
  have hWr6 : metaIsWritable ms sink = true := by
    simp [ms, settleEpochSinkMetas, metaIsWritable]
  have hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by
    unfold TxSlotBundle.acct
    rw [hK0, Chain.acctOrEmpty, hPre.1]
  have hA1 : S.slots.acct ⟨1, by omega⟩ = ep0 := by
    unfold TxSlotBundle.acct
    rw [hK1, Chain.acctOrEmpty, hPre.2.1]
  have hCfgSz : cfg0.data.size = RewOff.size.toNat := hPre.2.2.2.1
  have hCfgLam : cfg0.lamports ≠ 0 := hPre.2.2.2.2.1
  have hEpSz : ep0.data.size = EpochOff.size.toNat := hPre.2.2.2.2.2.2.1
  have hEpLam : ep0.lamports ≠ 0 := hPre.2.2.2.2.2.2.2.1
  obtain ⟨s1, hPl1, hMem1, hSp1, hDispEq⟩ :=
    settle_prefix_fwd S hLen6 hK0 hK1 hK2 hK3 hK4 hK5 hWr0 hWr1 hPre
  let qPot := epQuotePot ep0.data
  let virtBids := epVirtBids ep0.data
  let totBids := epTotalBids ep0.data
  let qp := UInt64.ofNat (epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat)
  have hRollOv0 : (rewRolloverQuote cfg0.data).toNat + (qPot.toNat - qp.toNat) < 2 ^ 64 :=
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPendOv0 : (rewPendingClaims cfg0.data).toNat + qp.toNat < 2 ^ 64 :=
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSumOv : totBids.toNat + virtBids.toNat < 2 ^ 64 :=
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  by_cases hPos : 0 < totBids
  · obtain ⟨hEscAc, hMintAc, hSinkAc, hPda, hEscR, hMintR, hSinkR, hEscLe, hSinkOv⟩ := hPosHyp hPos
    have hA3 : S.slots.acct ⟨3, by omega⟩ = esc0 := by
      unfold TxSlotBundle.acct
      rw [hK3, Chain.acctOrEmpty, hEscAc]
    have hA4 : S.slots.acct ⟨4, by omega⟩ = mint0 := by
      unfold TxSlotBundle.acct
      rw [hK4, Chain.acctOrEmpty, hMintAc]
    have hA6 : S.slots.acct ⟨6, by omega⟩ = sink0 := by
      unfold TxSlotBundle.acct
      rw [hK6, Chain.acctOrEmpty, hSinkAc]
    have hRoom1 : StackRoom s1 8 := ⟨by omega, by omega⟩
    obtain ⟨hQpRun, hQpNat, hQpLe⟩ := settle_qp_step qPot totBids virtBids s1 hPos hSumOv hRoom1
    have hRoomXfer : StackRoom s1 449 := ⟨by omega, by omega⟩
    have hGe7 : (UInt64.ofNat ms.length ≥ 7) := by
      change (UInt64.ofNat 7 ≥ 7)
      decide
    have hNc5 : AccountView.nextCursor (S.slots.slotPtr 5) s1 = .ok (S.slots.slotPtr 6) s1 := by
      have hNc := (TxForward.fwd_nextCursor S.slots (i := 5) (by omega)).run
      have hI5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
      dsimp only at hI5
      have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have hStLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by omega
      have hNd : s1.mem (S.slots.slotPtr 5) = S.slots.sPre.mem (S.slots.slotPtr 5) :=
        hMem1 _ (by
          rintro (hLt | hF)
          · omega
          · exact hF)
      have hDlN : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hDl : s1.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx =>
          hMem1 x (by
            unfold inSpan at hx
            rintro (hLt | hF)
            · omega
            · exact hF)
      have hNonDup5 : (S.slots.sPre.readU8 (S.slots.slotPtr 5) == ABI.nonDupMarker) = true := by
        unfold SvmState.readU8
        rw [hI5.2.2.1]
        rfl
      unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hNc ⊢
      simp only [Bind.bind, SolanaM.bind, Pure.pure] at hNc ⊢
      rw [show s1.readU8 (S.slots.slotPtr 5) = S.slots.sPre.readU8 (S.slots.slotPtr 5) from hNd]
      simp only [hNonDup5, ↓reduceIte, SolanaM.bind, SolanaM.pure] at hNc ⊢
      rw [hDl]
      exact congrArg (SvmStep.ok · s1) (SvmStep.ok.inj hNc).1
    have hNd6 : RewardModule.requireNonDup (S.slots.slotPtr 6) s1 = .ok () s1 := by
      have hI6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
      dsimp only at hI6
      have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have hStLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by omega
      apply (AccountView.requireNonDup_ok_iff ..).mpr
      refine ⟨?_, rfl⟩
      rw [hMem1 _ (by
        rintro (hLt | hF)
        · omega
        · exact hF)]
      exact hI6.2.2.1
    have hEqSink : pubkeyEq (keyPtr (S.slots.slotPtr 6)) (dataPtr (S.slots.slotPtr 0) + RewOff.burnSinkTok)
        s1 = .ok true s1 :=
      pubkeyEq_fwd (by
        rw [stackOnly_readPubkey_key S hMem1 ⟨6, by omega⟩, hK6,
          stackOnly_readPubkey_data S hMem1 ⟨0, by omega⟩ RewOff.burnSinkTok (by
            rw [hA0, hCfgSz]
            decide), hA0]
        exact hSinkEq)
    have hNeES : pubkeyEq (keyPtr (S.slots.slotPtr 3)) (keyPtr (S.slots.slotPtr 6)) s1 = .ok false s1 :=
      pubkeyEq_fwd_false (by
        rw [stackOnly_readPubkey_key S hMem1 ⟨3, by omega⟩, stackOnly_readPubkey_key S hMem1 ⟨6, by omega⟩]
        exact S.key_ne (i := ⟨3, by omega⟩) (j := ⟨6, by omega⟩) (Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 6)))
    have hLdDec : loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.targetDecimals s1 =
        .ok (rewTargetDecimals cfg0.data) s1 := by
      unfold loadU8 rawLoadU8 rewTargetDecimals
      rw [stackOnly_readU8_data S hMem1 ⟨0, by omega⟩ RewOff.targetDecimals (by
        rw [hA0, hCfgSz]
        decide), hA0]
    have hFacts : SplTransferFacts (S.slots.acct ⟨3, by omega⟩) (S.slots.acct ⟨4, by omega⟩)
        (S.slots.acct ⟨6, by omega⟩) (S.slots.key ⟨4, by omega⟩) (S.slots.key ⟨2, by omega⟩)
        totBids (rewTargetDecimals cfg0.data) := by
      rw [hA3, hA4, hA6, hK4, hK2]
      exact {
        srcOwner := hEscR.1
        mintOwner := hMintR.1
        dstOwner := hSinkR.1
        srcSize := hEscR.2.1
        mintSize := hMintR.2.1
        dstSize := hSinkR.2.1
        mintInit := hMintR.2.2.2.2.1
        mintDecimals := hMintR.2.2.2.2.2
        srcInit := hEscR.2.2.2.2.1
        dstInit := hSinkR.2.2.2.2.1
        srcMint := hEscR.2.2.2.2.2.1
        dstMint := hSinkR.2.2.2.2.2.1
        srcNative := hEscR.2.2.2.2.2.2.1
        dstNative := hSinkR.2.2.2.2.2.2
        srcAuthority := hEscR.2.2.2.2.2.2.2.1
        noMatchingDelegate := hEscR.2.2.2.2.2.2.2.2
        debit := UInt64.le_iff_toNat_le.mp hEscLe
        credit := hSinkOv
        srcNonExec := hEscR.2.2.2.1
        dstNonExec := hSinkR.2.2.2.1 }
    have hDist346 : [(⟨3, by omega⟩ : Fin ms.length), ⟨4, by omega⟩, ⟨6, by omega⟩].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 4),
        Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 6)⟩,
        Fin.ne_of_val_ne (by decide : (4 : Nat) ≠ 6)⟩
    have hTI := pdaTransferInputs S (tok := ⟨5, by omega⟩) (src := ⟨3, by omega⟩) (mint := ⟨4, by omega⟩)
      (dst := ⟨6, by omega⟩) (auth := ⟨2, by omega⟩) hDist346 (hK3.symm ▸ hWr3) (hK6.symm ▸ hWr6) hFacts hK5
    have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
    dsimp only at hI0
    have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hK0N : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 := by
      change (S.slots.slotPtr 0 + 8).toNat = _
      exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hDer : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)))
        (rewPdaBump cfg0.data)) (pubkeyToBytes pid) = pubkeyToBytes (S.slots.key ⟨2, by omega⟩) := by
      have hK0R : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) = S.slots.key ⟨0, by omega⟩ :=
        (S.facts 0 (by omega)).key
      rw [hK0R, hK0, hK2, hPda.1]
      unfold pdaDerive pda3SeedsBytes expectedRewAuthPda
      rw [pubkeyToBytes_bytesToPubkey _ (Sha256.hash_length _)]
    obtain ⟨sCpi, hXferRun, hEscPost, hSinkPost, hMemCpi, _, _, _⟩ :=
      pdaTransfer_ok S hTI hPl1 hMem1 hRoomXfer ⟨by omega, by omega⟩ hDer (hK2.symm ▸ hPda.2)
    have hSpCpi := tokenTransferCheckedSigned_stackSp hRoomXfer.1 hRoomXfer.2 hXferRun
    have hRoomCpi : StackRoom sCpi 8 := ⟨by omega, by omega⟩
    have hDisj01 (j : Fin 2) :
        ∀ x, inSlotFull (S.slots.slotPtr j.val) (S.slots.acct ⟨j.val, by omega⟩).data.size x →
          ¬ transferBalanceWrites (S.slots.slotPtr 3) (S.slots.slotPtr 6) x := fun x hx hTw => by
      have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
      have hI6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
      dsimp only at hI3 hI6
      rw [hA3, hEscR.2.1] at hI3
      rw [hA6, hSinkR.2.1] at hI6
      have hE3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 := by
        change (S.slots.slotPtr 3 + 88).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      have hE64 : (dataPtr (S.slots.slotPtr 3) + 64).toNat = (dataPtr (S.slots.slotPtr 3)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      have hS6 : (dataPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 88 := by
        change (S.slots.slotPtr 6 + 88).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      have hS64 : (dataPtr (S.slots.slotPtr 6) + 64).toNat = (dataPtr (S.slots.slotPtr 6)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hTw with hE | hS
      · unfold inSpan at hE
        exact slot_inSlotFull_disjoint S (i := j.val) (j := 3) (by omega) (by omega) (by omega) hx
          (by
            unfold inSlotFull inSpanNat
            rw [hA3, hEscR.2.1]
            omega)
      · unfold inSpan at hS
        exact slot_inSlotFull_disjoint S (i := j.val) (j := 6) (by omega) (by omega) (by omega) hx
          (by
            unfold inSlotFull inSpanNat
            rw [hA6, hSinkR.2.1]
            omega)
    have hSubNat : (qPot - qp).toNat = qPot.toNat - qp.toNat := UInt64.toNat_sub_of_le _ _ hQpLe
    obtain ⟨sPost, hTailRun, hEpSet, hEpQp, hCfgAct, hCfgRoll, hCfgPend, hTailOut, hHdr0, hHdr1, hFrame⟩ :=
      settle_tail_fwd S hLen6 (hA0.symm ▸ hCfgSz) (hA1.symm ▸ hEpSz) hMemCpi
        (hDisj01 0) (hDisj01 1) hRoomCpi (epId := epEpochId ep0.data) hQpLe
        (by
          rw [hA0, hSubNat]
          exact hRollOv0)
        (by
          rw [hA0]
          exact hPendOv0)
    have hDispOk : Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
      rw [hDispEq]
      have hBm1 : (rewBurnMode cfg0.data == 0) = false := by
        rw [hBm]
        rfl
      simp only [show epTotalBids ep0.data > 0 from hPos, ↓reduceIte, hBm1, Bool.false_eq_true]
      have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) s,
          (m >>= fun x => f x >>= g) s = ((m >>= f) >>= g) s := by
        intro α β γ m f g s
        cases hm : m s
        · simp [Bind.bind, SolanaM.bind, hm]
        · simp [Bind.bind, SolanaM.bind, hm]
      rw [hAssoc, bind_ok hQpRun, bind_ok (require_succeeds _ _ _ (decide_eq_true hGe7)),
        bind_ok hNc5, bind_ok hNd6, bind_ok hEqSink, bind_ok (require_succeeds _ _ _ rfl),
        bind_ok hNeES, bind_ok (require_succeeds (!false) _ _ rfl), bind_ok hLdDec, bind_ok hXferRun]
      exact hTailRun
    have hOk : rewardOk c pid ms [] settleEpochIx = true := rewardOk_iff_ok.mpr ⟨sPost, hDispOk⟩
    have hRunC : runReward c pid ms [] settleEpochIx = commitTx c ms [] sPost := runReward_of_ok hDispOk
    have hBook := settle_read_post_book S hLen6 hK0 hK1 hA0 hA1 hWr0 hWr1 hCfgSz hCfgLam hEpSz hEpLam
      hQpNat hHdr0 hHdr1 hEpSet hEpQp hCfgAct
      (by
        rw [hA0] at hCfgRoll
        exact hCfgRoll)
      (by
        rw [hA0] at hCfgPend
        exact hCfgPend)
    have hHdr3 := header88_untouched_of_tail S hMemCpi hTailOut ⟨3, by omega⟩
      (fun x hx => header88_not_in_transferWrites S (hA3.symm ▸ hEscR.2.1) (hA6.symm ▸ hSinkR.2.1) hx)
      (by decide : (3 : Nat) ≠ 0) (by decide : (3 : Nat) ≠ 1)
    have hHdr6 := header88_untouched_of_tail S hMemCpi hTailOut ⟨6, by omega⟩
      (fun x hx => header88_not_in_transferWrites S (hA3.symm ▸ hEscR.2.1) (hA6.symm ▸ hSinkR.2.1) hx)
      (by decide : (6 : Nat) ≠ 0) (by decide : (6 : Nat) ≠ 1)
    obtain ⟨esc', hEscC, hEscEqC, hRb3⟩ :=
      slot_readback_of_header S (i := ⟨3, by omega⟩) (hK3.symm ▸ hWr3) (hA3.symm ▸ hEscR.2.2.1) hHdr3
    obtain ⟨sink', hSinkC, hSinkEqC, hRb6⟩ :=
      slot_readback_of_header S (i := ⟨6, by omega⟩) (hK6.symm ▸ hWr6) (hA6.symm ▸ hSinkR.2.2.1) hHdr6
    rw [hK3] at hEscC hEscEqC
    rw [hK6] at hSinkC hSinkEqC
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hEscBal : esc'.splAmount = esc0.splAmount - totBids := by
      have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
      dsimp only at hI3
      rw [hA3, hEscR.2.1] at hI3
      have hD3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 := by
        change (S.slots.slotPtr 3 + 88).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      have h64 : (dataPtr (S.slots.slotPtr 3) + 64).toNat = (dataPtr (S.slots.slotPtr 3)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      have hEq : sPost.readU64 (dataPtr (S.slots.slotPtr 3) + 64) =
          sCpi.readU64 (dataPtr (S.slots.slotPtr 3) + 64) :=
        readU64_eq_of_memEqRange (by omega) fun x hx =>
          hTailOut x (by
            rintro ⟨d, hd, _, hInD⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            unfold inSpan at hx
            rcases hd with h0 | h1
            · exact slot_inSlotFull_disjoint S (i := 3) (j := d.val) (by omega) d.isLt (by omega)
                (by
                  unfold inSlotFull inSpanNat
                  rw [hA3, hEscR.2.1]
                  omega) hInD
            · exact slot_inSlotFull_disjoint S (i := 3) (j := d.val) (by omega) d.isLt (by omega)
                (by
                  unfold inSlotFull inSpanNat
                  rw [hA3, hEscR.2.1]
                  omega) hInD)
      have hPreBal : splBalance S.slots.sPre (S.slots.slotPtr 3) = esc0.splAmount := by
        unfold splBalance
        rw [(S.facts 3 (by omega)).readU64 64 (by
          rw [hA3, hEscR.2.1]
          decide), hA3]
        rfl
      rw [hEscEqC]
      change byteArrayReadU64 ((commitTx c ms [] sPost).acctOrEmpty (S.slots.key ⟨3, by omega⟩)).data
        (64 : UInt64).toNat = _
      rw [slot_readU64_of_readback hRb3 (off := 64) (by
        rw [hA3, hEscR.2.1]
        decide)]
      change sPost.readU64 (dataPtr (S.slots.slotPtr 3) + 64) = _
      rw [hEq]
      exact hEscPost.trans (congrArg (· - totBids) hPreBal)
    have hSinkBal : sink'.splAmount = sink0.splAmount + totBids := by
      have hI6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
      dsimp only at hI6
      rw [hA6, hSinkR.2.1] at hI6
      have hD6 : (dataPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 88 := by
        change (S.slots.slotPtr 6 + 88).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      have h64 : (dataPtr (S.slots.slotPtr 6) + 64).toNat = (dataPtr (S.slots.slotPtr 6)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      have hEq : sPost.readU64 (dataPtr (S.slots.slotPtr 6) + 64) =
          sCpi.readU64 (dataPtr (S.slots.slotPtr 6) + 64) :=
        readU64_eq_of_memEqRange (by omega) fun x hx =>
          hTailOut x (by
            rintro ⟨d, hd, _, hInD⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            unfold inSpan at hx
            rcases hd with h0 | h1
            · exact slot_inSlotFull_disjoint S (i := 6) (j := d.val) (by omega) d.isLt (by omega)
                (by
                  unfold inSlotFull inSpanNat
                  rw [hA6, hSinkR.2.1]
                  omega) hInD
            · exact slot_inSlotFull_disjoint S (i := 6) (j := d.val) (by omega) d.isLt (by omega)
                (by
                  unfold inSlotFull inSpanNat
                  rw [hA6, hSinkR.2.1]
                  omega) hInD)
      have hPreBal : splBalance S.slots.sPre (S.slots.slotPtr 6) = sink0.splAmount := by
        unfold splBalance
        rw [(S.facts 6 (by omega)).readU64 64 (by
          rw [hA6, hSinkR.2.1]
          decide), hA6]
        rfl
      rw [hSinkEqC]
      change byteArrayReadU64 ((commitTx c ms [] sPost).acctOrEmpty (S.slots.key ⟨6, by omega⟩)).data
        (64 : UInt64).toNat = _
      rw [slot_readU64_of_readback hRb6 (off := 64) (by
        rw [hA6, hSinkR.2.1]
        decide)]
      change sPost.readU64 (dataPtr (S.slots.slotPtr 6) + 64) = _
      rw [hEq]
      exact hSinkPost.trans (congrArg (· + totBids) hPreBal)
    have hDirty : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots [0, 1, 3, 6]) :=
      hFrame.weaken fun x hx => by
        rcases hx with (hE | hS) | ⟨d, hd, hnd, hInD⟩
        · have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
          dsimp only at hI3
          rw [hA3, hEscR.2.1] at hI3
          have hD3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 := by
            change (S.slots.slotPtr 3 + 88).toNat = _
            exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          have h64 : (dataPtr (S.slots.slotPtr 3) + 64).toNat = (dataPtr (S.slots.slotPtr 3)).toNat + 64 :=
            u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
          dsimp only at hE
          unfold inSpan at hE
          exact ⟨⟨3, by omega⟩, by simp, S.nonDup ⟨3, by omega⟩, by
            dsimp only
            unfold inSlotFull inSpanNat
            rw [hA3, hEscR.2.1]
            omega⟩
        · have hI6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
          dsimp only at hI6
          rw [hA6, hSinkR.2.1] at hI6
          have hD6 : (dataPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 88 := by
            change (S.slots.slotPtr 6 + 88).toNat = _
            exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          have h64 : (dataPtr (S.slots.slotPtr 6) + 64).toNat = (dataPtr (S.slots.slotPtr 6)).toNat + 64 :=
            u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
          dsimp only at hS
          unfold inSpan at hS
          exact ⟨⟨6, by omega⟩, by simp, S.nonDup ⟨6, by omega⟩, by
            dsimp only
            unfold inSlotFull inSpanNat
            rw [hA6, hSinkR.2.1]
            omega⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h0 | h1
          · exact ⟨d, by simp [h0], hnd, hInD⟩
          · exact ⟨d, by simp [h1], hnd, hInD⟩
    rw [hRunC]
    refine ⟨hOk, hBook, fun _ => ⟨esc', sink', hEscC, hSinkC, hEscBal, hSinkBal, fun k h0 h1 h3 h6 => ?_⟩,
      fun hZ => absurd (by
        have hP0 : (0 : UInt64) < totBids := hPos
        rw [show totBids = 0 from hZ] at hP0
        exact hP0) (by decide)⟩
    exact accts_unchanged_of_memStackOr_dirty S hLive hDirty fun d hd hdl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact h0.symm
      · exact h1.symm
      · exact h3.symm
      · exact h6.symm
  · have hZero : totBids = 0 := by
      apply UInt64.toNat_inj.mp
      have hN : ¬ (0 : UInt64).toNat < totBids.toNat := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      simp only [UInt64.toNat_zero] at hN ⊢
      omega
    have hQp0 : qp = 0 := by
      change UInt64.ofNat (epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat) = 0
      rw [hZero]
      simp [epochQuotePaidNat, batchPayoutNat]
    have hQpNat : qp.toNat = epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat := by
      rw [hQp0, hZero]
      simp [epochQuotePaidNat, batchPayoutNat]
    have hRoom1 : StackRoom s1 8 := ⟨by omega, by omega⟩
    have hQpLe0 : qp ≤ qPot := by
      rw [hQp0]
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
    have hSubNat : (qPot - qp).toNat = qPot.toNat - qp.toNat := UInt64.toNat_sub_of_le _ _ hQpLe0
    obtain ⟨sPost, hTailRun, hEpSet, hEpQp, hCfgAct, hCfgRoll, hCfgPend, _, hHdr0, hHdr1, hFrame⟩ :=
      settle_tail_fwd S hLen6 (hA0.symm ▸ hCfgSz) (hA1.symm ▸ hEpSz) hMem1
        (fun _ _ hF => hF) (fun _ _ hF => hF) hRoom1 (epId := epEpochId ep0.data) hQpLe0
        (by
          rw [hA0, hSubNat]
          exact hRollOv0)
        (by
          rw [hA0]
          exact hPendOv0)
    have hDispOk : Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
      rw [hDispEq]
      simp only [show ¬ (epTotalBids ep0.data > 0) from hPos, ↓reduceIte]
      rw [hQp0] at hTailRun
      exact hTailRun
    have hOk : rewardOk c pid ms [] settleEpochIx = true := rewardOk_iff_ok.mpr ⟨sPost, hDispOk⟩
    have hRunC : runReward c pid ms [] settleEpochIx = commitTx c ms [] sPost := runReward_of_ok hDispOk
    have hBook := settle_read_post_book S hLen6 hK0 hK1 hA0 hA1 hWr0 hWr1 hCfgSz hCfgLam hEpSz hEpLam
      hQpNat hHdr0 hHdr1 hEpSet hEpQp hCfgAct
      (by
        rw [hA0] at hCfgRoll
        exact hCfgRoll)
      (by
        rw [hA0] at hCfgPend
        exact hCfgPend)
    have hDirty : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots [0, 1]) :=
      hFrame.weaken fun _ hx => hx.elim False.elim id
    rw [hRunC]
    refine ⟨hOk, hBook, fun hP => absurd hP hPos, fun _ k h0 h1 => ?_⟩
    exact accts_unchanged_of_memStackOr_dirty S hLive hDirty fun d hd hdl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact h0.symm
      · exact h1.symm

/-- Promise 11 (`SettleEpochForwardLiveness`) proved over real `RewardModule.dispatch`. -/
theorem settleEpochForwardLiveness_proved : SettleEpochForwardLiveness :=
  ⟨settle_burn_fwd, settle_sink_fwd⟩

end Percolator.Reward.Proofs
