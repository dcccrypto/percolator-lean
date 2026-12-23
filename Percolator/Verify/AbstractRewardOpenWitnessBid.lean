import Percolator.Verify.AbstractRewardOpenWitnessBidInst

/-!
Instantiates `BidFreshPre` on `wBidTx` (`wDb2`), preparing `bid_dispatch_fresh_exists`
for Step 3 (`SubmitBid`, `amount = 510`).
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessBid

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenWitnessData Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTrade Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessStart
open Percolator.Verify.AbstractRewardOpenWitnessBidPre Percolator.Verify.AbstractRewardOpenWitnessBidTx
open Percolator.Verify.AbstractRewardOpenWitnessBidInst

theorem wBid_pre :
    BidFreshPre wBidS0 (wBidSlot 0) (wBidSlot 1) (wBidSlot 2) (wBidSlot 3)
      (wBidSlot 4) (wBidSlot 5) (wBidSlot 6) (wBidSlot 7) wBidIxSlice wBidProgPtr 510 := by
  have hv := txValid (L := wLayout2) wBid_bounds
  have hLen8 : (txAccSpecs wDb2 wBidTx.metas wBidTx.signers).length = 8 :=
    txAccSpecs_length wDb2 wBidTx.metas wBidTx.signers
  have hNext (j : Nat) (hj : j < 7) :
      AccountView.nextCursor (wBidSlot j) wBidS0 = .ok (wBidSlot (j + 1)) wBidS0 :=
    hv.nextCursor_at (hLen8.symm ▸ (by omega))
  have hI0 := txSlot_info (L := wLayout2) wBid_bounds (j := 0) (by decide) (wBid_nd (by decide))
  have hI1 := txSlot_info (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
  have hI2 := txSlot_info (L := wLayout2) wBid_bounds (j := 2) (by decide) (wBid_nd (by decide))
  have hI3 := txSlot_info (L := wLayout2) wBid_bounds (j := 3) (by decide) (wBid_nd (by decide))
  have hI4 := txSlot_info (L := wLayout2) wBid_bounds (j := 4) (by decide) (wBid_nd (by decide))
  have hI5 := txSlot_info (L := wLayout2) wBid_bounds (j := 5) (by decide) (wBid_nd (by decide))
  have hI6 := txSlot_info (L := wLayout2) wBid_bounds (j := 6) (by decide) (wBid_nd (by decide))
  have hI7 := txSlot_info (L := wLayout2) wBid_bounds (j := 7) (by decide) (wBid_nd (by decide))
  have hS0 := wBid_S0
  have hS1 := wBid_S1
  have hS2 := wBid_S2
  have hS4 := wBid_S4
  have hS5 := wBid_S5
  have hS6 := wBid_S6
  have hPid : readPubkey wBidS0 wBidProgPtr = wProgId := by
    dsimp only [wBidS0, wBidProgPtr]
    rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
    exact serializeTx_progId_eq wDb2 wBidTx.metas wBidTx.signers wBidTx.ix wProgId wBid_bounds
  have hFit0 {k : Nat} (hk : k ≤ 400) : k ≤ (wDb2.acctOrEmpty (wBidTx.metas[0]'(by decide)).key).data.size :=
    hS0.symm ▸ hk
  have hFit1 {k : Nat} (hk : k ≤ 112) : k ≤ (wDb2.acctOrEmpty (wBidTx.metas[1]'(by decide)).key).data.size :=
    hS1.symm ▸ hk
  have hFit2 {k : Nat} (hk : k ≤ 120) : k ≤ (wDb2.acctOrEmpty (wBidTx.metas[2]'(by decide)).key).data.size :=
    hS2.symm ▸ hk
  have hFit5 {k : Nat} (hk : k ≤ 165) : k ≤ (wDb2.acctOrEmpty (wBidTx.metas[5]'(by decide)).key).data.size :=
    hS5.symm ▸ hk
  have hTot0 : wBidS0.readU64 ((wBidSlot 1).dataPtr + EpochOff.totalBids) = 0 :=
    (txSlot_u64 (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
      EpochOff.totalBids (hFit1 (by decide))).trans wDb2_ep_totalBids
  have hVirt510 : wBidS0.readU64 ((wBidSlot 1).dataPtr + EpochOff.virtBids) = 510 :=
    (txSlot_u64 (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
      EpochOff.virtBids (hFit1 (by decide))).trans wDb2_ep_virtBids
  have hEnd21 : wBidS0.readU64 ((wBidSlot 1).dataPtr + EpochOff.endSlot) = 21 :=
    (txSlot_u64 (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
      EpochOff.endSlot (hFit1 (by decide))).trans wDb2_ep_endSlot
  have hAct510 : wBidS0.readU64 ((wBidSlot 0).dataPtr + RewOff.activeQuote) = 510 :=
    (txSlot_u64 (L := wLayout2) wBid_bounds (j := 0) (by decide) (wBid_nd (by decide))
      RewOff.activeQuote (hFit0 (by decide))).trans wDb2_cfg_activeQuote
  have hD5 : dbData wDb2 wTargetEscrow = wSplAcctData wTargetMint wRewAuth 0 := by
    unfold dbData
    rw [wDb2_esc]
    rfl
  have hBal5 : splBalance wBidS0 (wBidSlot 5) = 0 := by
    unfold splBalance
    rw [txSlot_u64 (L := wLayout2) wBid_bounds (j := 5) (by decide) (wBid_nd (by decide))
      SPL_TOKEN_AMOUNT_OFF (hFit5 (by decide))]
    exact wDb_word_eq hD5 SPL_TOKEN_AMOUNT_OFF (by decide) 0 (by decide)
  have hLowWord (data : ByteArray) : (byteArrayReadU64 data 0).toUInt32 = byteArrayReadU32 data 0 := by
    change ((byteArrayReadU32 data 0).toUInt64 ||| ((byteArrayReadU32 data 4).toUInt64 <<< 32)).toUInt32 = _
    rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64]
    have hSh (v : UInt64) : (v <<< 32).toUInt32 = 0 :=
      UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32])
    rw [hSh, UInt32.or_zero]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h120 : (120 : UInt64).toNat = 120 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have h170 : (170 : UInt64).toNat = 170 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h400 : (400 : UInt64).toNat = 400 := rfl
  refine
    { parse := by
        have h := hv.parseIxOnly_valid
        rw [hLen8] at h
        exact h
      ixLen := rfl
      ixOp := by
        dsimp only [wBidS0, wBidIxSlice]
        rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
        exact serializeTx_ix_byte wDb2 wBidTx.metas wBidTx.signers wBidTx.ix wProgId
          wBid_bounds.2.2 (i := 0) (by decide)
      ixAmt := by
        dsimp only [wBidS0, wBidIxSlice]
        rw [RewardDbTxn.serialize, serializeTxWithCpi_default]
        have h := serializeTx_ix_readU64 (progId := wProgId) wBid_bounds
          (s := serializeTx wDb2 wBidTx.metas wBidTx.signers wBidTx.ix wProgId)
          (fun _ _ => rfl) (off := 1) (by decide)
        exact h.trans (by decide)
      amtPos := by decide
      c1 := hNext 0 (by decide)
      c2 := hNext 1 (by decide)
      c3 := hNext 2 (by decide)
      c4 := hNext 3 (by decide)
      c5 := hNext 4 (by decide)
      c6 := hNext 5 (by decide)
      c7 := hNext 6 (by decide)
      ndAll := fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hI0.2.2.1
        · exact hI1.2.2.1
        · exact hI2.2.2.1
        · exact hI3.2.2.1
        · exact hI4.2.2.1
        · exact hI5.2.2.1
        · exact hI6.2.2.1
        · exact hI7.2.2.1
      sBd := hI3.2.2.2.2.2.2.2.1.mpr (by decide)
      sRc := hI2.2.2.2.2.2.2.2.1.mpr (by decide)
      wEp := hI1.2.2.2.2.2.2.2.2.1.mpr (by decide)
      wRc := hI2.2.2.2.2.2.2.2.2.1.mpr (by decide)
      cfgOwn := hI0.2.2.2.2.1.trans (wDb2_cfg_owner.trans hPid.symm)
      cfgLen := hI0.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hS0)
      cfgMagic := by
        dsimp only [wBidS0, wBidSlot]
        rw [txSlot_u32 (L := wLayout2) wBid_bounds (j := 0) (by decide) (wBid_nd (by decide))
          RewOff.magic (hFit0 (by decide))]
        change byteArrayReadU32 (dbData wDb2 wCfgKey) 0 = MAGIC_REWARD
        have hEq : byteArrayReadU32 (dbData wDb2 wCfgKey) 0 = byteArrayReadU32 wCfgData 0 := by
          unfold byteArrayReadU32
          rw [wDb2_cfg_byte (Or.inl (by decide)), wDb2_cfg_byte (Or.inl (by decide)),
            wDb2_cfg_byte (Or.inl (by decide)), wDb2_cfg_byte (Or.inl (by decide))]
        rw [hEq, show wCfgData = baOfFn 400 wCfgFn from rfl, baOfFn_readU32 400 wCfgFn 0 (by decide)]
        decide
      epOwn := hI1.2.2.2.2.1.trans (wDb2_ep_owner.trans hPid.symm)
      epLen := hI1.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hS1)
      epMagic := by
        dsimp only [wBidS0, wBidSlot]
        rw [txSlot_u32 (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
          EpochOff.magic (hFit1 (by decide))]
        change byteArrayReadU32 (dbData wDb2 wEpKey) 0 = MAGIC_EPOCH
        rw [← hLowWord]
        exact wDb2_ep_magic
      epCfg := by
        dsimp only [wBidS0, wBidSlot]
        rw [txSlot_pk (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
          EpochOff.cfg (hFit1 (by decide)), hI0.2.2.2.1]
        exact wDb2_ep_cfg
      rcOwn := hI2.2.2.2.2.1.trans (by
        change (wDb2.acctOrEmpty wBidRec).owner = _
        rw [wDb2_bidRec, hPid]
        rfl)
      rcLen := hI2.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hS2)
      rcFunded := by
        refine fun h => absurd (hI2.2.2.2.2.2.1.symm.trans h) ?_
        change (wDb2.acctOrEmpty wBidRec).lamports ≠ 0
        rw [wDb2_bidRec]
        decide
      rcMagic0 := by
        dsimp only [wBidS0, wBidSlot]
        rw [txSlot_u32 (L := wLayout2) wBid_bounds (j := 2) (by decide) (wBid_nd (by decide))
          BidOff.magic (hFit2 (by decide))]
        change byteArrayReadU32 (wDb2.acctOrEmpty wBidRec).data 0 = 0
        rw [wDb2_bidRec]
        dsimp only [mkAcctLam]
        unfold wBidRecData
        rw [baOfFn_readU32 120 _ 0 (by decide)]
        decide
      actPos := hAct510.symm ▸ by decide
      epAct := by
        dsimp only [wBidS0, wBidSlot]
        rw [hI1.2.2.2.1, txSlot_pk (L := wLayout2) wBid_bounds (j := 0) (by decide)
          (wBid_nd (by decide)) RewOff.activeEpochAcc (hFit0 (by decide))]
        exact wDb2_cfg_activeEpochAcc.symm
      epUnset := (txSlot_u8 (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
        EpochOff.settled (hFit1 (by decide))).trans wDb2_ep_settled
      slotLt := by
        rw [hEnd21]
        change (wDb2.slot).toNat < (21 : UInt64).toNat
        rw [wDb2_slot]
        decide
      cfgEsc := hI5.2.2.2.1.trans (wBid_cfg_pk RewOff.targetEscrow (by decide) wTargetEscrow (by decide)).symm
      cfgTm := hI6.2.2.2.1.trans (wBid_cfg_pk RewOff.targetMint (by decide) wTargetMint (by decide)).symm
      cfgTp := hI7.2.2.2.1.trans (wBid_cfg_pk RewOff.targetTokProg (by decide) splTokenProgId (by decide)).symm
      tokNeEsc := by
        rw [hI4.2.2.2.1, hI5.2.2.2.1]
        decide
      sumOk := by
        rw [hTot0, hVirt510]
        decide
      balOk := by
        rw [hBal5]
        decide
      spTop := rfl
      baseNone := rfl
      callerSig := (SplTokenSpecs.accCallerSigner_iff_mem_signers wDb2 wBidTx.metas wBidTx.signers
        wBidTx.ix wProgId wBid_bounds rfl (j := 3) (by decide) (wBid_nd (by decide))).mpr (by decide)
      xfer := wBid_xfer
      ixV := wBid_ix_prog_valid.1
      progV := wBid_ix_prog_valid.2
      rcMem := txSlot_slotInAcc (L := wLayout2) wBid_bounds (j := 2) (by decide) (wBid_nd (by decide)) (by omega)
      bTokMem := txSlot_slotInAcc (L := wLayout2) wBid_bounds (j := 4) (by decide) (wBid_nd (by decide)) (by omega)
      escMem := txSlot_slotInAcc (L := wLayout2) wBid_bounds (j := 5) (by decide) (wBid_nd (by decide)) (by omega)
      tmMem := txSlot_slotInAcc (L := wLayout2) wBid_bounds (j := 6) (by decide) (wBid_nd (by decide)) (by omega)
      tpMem := txSlot_slotInAcc (L := wLayout2) wBid_bounds (j := 7) (by decide) (wBid_nd (by decide)) (by omega)
      cfgV := txSlot_dataSpan (L := wLayout2) wBid_bounds (j := 0) (by decide) (wBid_nd (by decide)) (by omega)
      epV := txSlot_dataSpan (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide)) (by omega)
      rcV := txSlot_dataSpan (L := wLayout2) wBid_bounds (j := 2) (by decide) (wBid_nd (by decide)) (by omega)
      bTokV := txSlot_dataSpan (L := wLayout2) wBid_bounds (j := 4) (by decide) (wBid_nd (by decide)) (by omega)
      escV := txSlot_dataSpan (L := wLayout2) wBid_bounds (j := 5) (by decide) (wBid_nd (by decide)) (by omega)
      cfgKV := wBid_kv 0 (by decide)
      epKV := wBid_kv 1 (by decide)
      bdKV := wBid_kv 3 (by decide)
      rcDisjCfg := by
        dsimp only [wBidSlot]
        have hD0 : (V wBidTx wDb2 0).dataPtr.toNat = (V wBidTx wDb2 0).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        exact wBid_rcDisjSlot 0 (by decide) (by decide) ⟨by omega, by omega⟩
      rcDisjEp := by
        dsimp only [wBidSlot]
        have hD1 : (V wBidTx wDb2 1).dataPtr.toNat = (V wBidTx wDb2 1).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        exact wBid_rcDisjSlot 1 (by decide) (by decide) ⟨by omega, by omega⟩
      rcDisjCfgK := wBid_rcDisjK 0 (by decide) (by decide)
      rcDisjEpK := wBid_rcDisjK 1 (by decide) (by decide)
      rcDisjBdK := wBid_rcDisjK 3 (by decide) (by decide)
      rcDisjXfer := fun x hx => by
        rcases hx with h | h | h | h | h
        · exact wBid_rcNotSlot 7 (by decide) (by decide) (by decide) h
        · exact wBid_rcNotSlot 4 (by decide) (by decide) (by omega) h
        · exact wBid_rcNotSlot 6 (by decide) (by decide) (by omega) h
        · exact wBid_rcNotSlot 5 (by decide) (by decide) (by omega) h
        · exact wBid_rcNotSlot 3 (by decide) (by decide) (by decide) h
      epDisjBal := fun x hx => hx.elim
        (wBid_epDisjSlot 4 (by decide) (by decide) (by omega))
        (wBid_epDisjSlot 5 (by decide) (by decide) (by omega))
      rcDisjBal := fun x hx => by
        have hRcBal (j : Nat) (hj : j < 8) (hne : 2 ≠ j)
            (hSz : 160 ≤ 88 + (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size)
            (h : inSpan ((wBidSlot j).dataPtr + 64) 8 x) : ¬ inSpan (wBidSlot 2).dataPtr 120 x := by
          dsimp only [wBidSlot] at h ⊢
          have hI := txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)
          have hDj : (V wBidTx wDb2 j).dataPtr.toNat = (V wBidTx wDb2 j).toNat + 88 :=
            u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          have hAj : ((V wBidTx wDb2 j).dataPtr + 64).toNat = (V wBidTx wDb2 j).dataPtr.toNat + 64 :=
            u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
          exact not_inSpan_of_spansDisjoint (wBid_rcDisjSlot j hj hne ⟨by omega, by omega⟩) h
        exact hx.elim (hRcBal 4 (by decide) (by decide) (by omega))
          (hRcBal 5 (by decide) (by decide) (by omega)) }

end Percolator.Verify.AbstractRewardOpenWitnessBid

#print axioms Percolator.Verify.AbstractRewardOpenWitnessBid.wBid_pre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessBid."
