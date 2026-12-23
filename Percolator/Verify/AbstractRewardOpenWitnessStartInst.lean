import Percolator.Verify.AbstractRewardOpenWitnessStartClaim

/-!
Slot geometry and `StartLinkedPre` instantiation for the real-funding `StartEpoch` witness
transaction `wStartTx` on `wDb1` (`pulled = 500 > 0`).
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessStartInst

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardOpenWitnessData
open Percolator.Verify.AbstractRewardOpenWitnessTrade
open Percolator.Verify.AbstractRewardOpenWitnessStartPre
open Percolator.Verify.AbstractRewardOpenWitnessStartTx
open Percolator.Verify.AbstractRewardOpenWitnessStartClaim

private theorem wSlot_span_disj {i j : Nat} (hi : i < 10) (hj : j < 10) (hne : i ≠ j)
    {p : Ptr} {w : UInt64} (hInI : ∀ x, inSpan p w x →
      (wSlot i).toNat ≤ x.toNat ∧
        x.toNat < (wSlot i).toNat + 88 + (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat) :
    ∀ x, inSpan p w x →
      ¬ inSpanNat (wSlot j) (88 + (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat) x := by
  intro x hx hJ
  have hD := wSlot_disj hi hj hne
  have hI := hInI x hx
  unfold inSpanNat at hJ
  omega

noncomputable abbrev wIx : LeanSVM.ByteSlice :=
  { ptr := afterAccsPtr ACC_MEM_LO wSpecs + 8, len := UInt64.ofNat wStartTx.ix.size }
noncomputable abbrev wProgIdPtr : Ptr :=
  afterAccsPtr ACC_MEM_LO wSpecs + 8 + UInt64.ofNat wStartTx.ix.size

theorem wStart_pre :
    StartLinkedPre wS0 (wSlot 0) (wSlot 1) (wSlot 2) (wSlot 3) (wSlot 4)
      (wSlot 5) (wSlot 6) (wSlot 7) (wSlot 8) (wSlot 9) wIx wProgIdPtr := by
  have hD0 : (wDb1.acctOrEmpty (wStartTx.metas[0]'(by decide)).key).data = wCfgData := by
    change (wDb1.acctOrEmpty wCfgKey).data = _
    rw [wDb1_cfg]
    rfl
  have hD1 : (wDb1.acctOrEmpty (wStartTx.metas[1]'(by decide)).key).data = wEpData := by
    change (wDb1.acctOrEmpty wEpKey).data = _
    rw [wDb1_ep]
    rfl
  obtain ⟨m', hm', -, sm', rM'⟩ := wDb1_mkt_ex
  have hA3 : wDb1.acctOrEmpty (wStartTx.metas[3]'(by decide)).key = m' := by
    change wDb1.acctOrEmpty wMktKey = m'
    unfold Chain.acctOrEmpty
    rw [hm']
  have hD6 : (wDb1.acctOrEmpty (wStartTx.metas[6]'(by decide)).key).data =
      wSplAcctData wQuoteMint wDexVault 1000 := by
    change (wDb1.acctOrEmpty wDexVault).data = _
    rw [wDb1_dv]
    rfl
  have hD7 : (wDb1.acctOrEmpty (wStartTx.metas[7]'(by decide)).key).data =
      wSplAcctData wQuoteMint wRewAuth 10 := by
    change (wDb1.acctOrEmpty wQuoteVault).data = _
    rw [wDb1_qv]
    rfl
  have hLen0 : wS0.readU64 (wSlot 0 + ABI.accDataLenOffset) = 400 := by
    rw [wSlot_len (j := 0) (by decide), hD0]
    unfold wCfgData
    rw [baOfFn_size]
    rfl
  have hLen1 : wS0.readU64 (wSlot 1 + ABI.accDataLenOffset) = 112 := by
    rw [wSlot_len (j := 1) (by decide), hD1]
    unfold wEpData
    rw [baOfFn_size]
    rfl
  have hProgEq : readPubkey wS0 wProgIdPtr = wProgId := by
    rw [wS0_readPk]
    exact serializeTx_progId_eq wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId wStart_bounds
  have hNotCE (j : Nat) (hj : j < 10) (h0 : j ≠ 0) (h1 : j ≠ 1) {p : Ptr} {w : UInt64}
      (hInJ : ∀ x, inSpan p w x →
        (wSlot j).toNat ≤ x.toNat ∧
          x.toNat < (wSlot j).toNat + 88 + (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat) :
      ∀ x, inSpan p w x → ¬ inSpan (wSlot 0).dataPtr 400 x ∧ ¬ inSpan (wSlot 1).dataPtr 112 x := fun x hx =>
    ⟨fun hC => wSlot_span_disj hj (by decide) h0 hInJ x hx
        ⟨(wSlot_data_in (i := 0) (by decide) hLen0 x hC).1, by
          have := (wSlot_data_in (i := 0) (by decide) hLen0 x hC).2
          omega⟩,
      fun hE => wSlot_span_disj hj (by decide) h1 hInJ x hx
        ⟨(wSlot_data_in (i := 1) (by decide) hLen1 x hE).1, by
          have := (wSlot_data_in (i := 1) (by decide) hLen1 x hE).2
          omega⟩⟩
  have hAll10 : ∀ x ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat), x < 10 := by decide
  have hAll7 : ∀ x ∈ ([2, 3, 4, 5, 6, 7, 8] : List Nat), x < 10 ∧ x ≠ 0 ∧ x ≠ 1 := by decide
  have hFit3 : (64 : UInt64).toNat + 8 ≤ (wS0.readU64 (wSlot 3 + ABI.accDataLenOffset)).toNat := by
    rw [wStart_claimPre.mktLen]
    decide
  have hFit3R : MktOff.rewardAccrued.toNat + 8 ≤ (wS0.readU64 (wSlot 3 + ABI.accDataLenOffset)).toNat := by
    rw [wStart_claimPre.mktLen]
    decide
  have hFit6 : (64 : UInt64).toNat + 8 ≤ (wS0.readU64 (wSlot 6 + ABI.accDataLenOffset)).toNat := by
    rw [wStart_claimPre.vaultSz]
    decide
  have hFit7 : (64 : UInt64).toNat + 8 ≤ (wS0.readU64 (wSlot 7 + ABI.accDataLenOffset)).toNat := by
    rw [wStart_claimPre.destSz]
    decide
  have hIxOp : wS0.mem (wIx.ptr + 0) = 1 := by
    have hSer : wSPre = serializeTx wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId := by
      unfold wSPre RewardDbTxn.serialize
      exact serializeTxWithCpi_default wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId
    have h := serializeTx_ix_byte wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId
      wStart_bounds.2.2 (i := 0) (by decide)
    rw [← hSer] at h
    exact (congrFun wS0_mem (wIx.ptr + 0)).trans h
  exact
    { parse := by
        have h := wValid.parseIxOnly_valid
        have hL : wSpecs.length = 10 := txAccSpecs_length wDb1 wStartTx.metas wStartTx.signers
        rw [hL] at h
        exact h
      ixLen := rfl
      ixOp := hIxOp
      c1 := wSlot_next (k := 0) (by decide), c2 := wSlot_next (k := 1) (by decide)
      c3 := wSlot_next (k := 2) (by decide), c4 := wSlot_next (k := 3) (by decide)
      c5 := wSlot_next (k := 4) (by decide), c6 := wSlot_next (k := 5) (by decide)
      c7 := wSlot_next (k := 6) (by decide), c8 := wSlot_next (k := 7) (by decide)
      c9 := wSlot_next (k := 8) (by decide)
      ndAll := fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map wSlot from ha)
        exact (congrFun wS0_mem _).trans (wSlot_info (hAll10 i hi)).2.2.1
      wCfg := by
        rw [wS0_mem]
        exact (wSlot_info (j := 0) (by decide)).2.2.2.2.2.2.2.2.1.mpr (by decide)
      wEp := by
        rw [wS0_mem]
        exact (wSlot_info (j := 1) (by decide)).2.2.2.2.2.2.2.2.1.mpr (by decide)
      cfgMem := wSlot_inAccMem (j := 0) (by decide)
      epMem := wSlot_inAccMem (j := 1) (by decide)
      progMem := wSlot_inAccMem (j := 9) (by decide)
      cfgValid := wSlot_spanValid (i := 0) (by decide) hLen0
      epValid := wSlot_spanValid (i := 1) (by decide) hLen1
      cfgEpDisj := by
        have hD := wSlot_disj (i := 0) (j := 1) (by decide) (by decide) (by decide)
        rw [hLen0, hLen1] at hD
        have h20 := (wSlot_info (j := 0) (by decide)).2.1
        have h21 := (wSlot_info (j := 1) (by decide)).2.1
        have hD0 : (wSlot 0).dataPtr.toNat = (wSlot 0).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        have hD1 : (wSlot 1).dataPtr.toNat = (wSlot 1).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        unfold spansDisjoint
        have h400 : (400 : UInt64).toNat = 400 := rfl
        have h112 : (112 : UInt64).toNat = 112 := rfl
        omega
      cfgDisj7 := fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show a ∈ [2, 3, 4, 5, 6, 7, 8].map wSlot from ha)
        exact wSlot_span_disj (by decide) (hAll7 i hi).1 (Ne.symm (hAll7 i hi).2.1)
          (wSlot_data_in (i := 0) (by decide) hLen0)
      epDisj7 := fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show a ∈ [2, 3, 4, 5, 6, 7, 8].map wSlot from ha)
        exact wSlot_span_disj (by decide) (hAll7 i hi).1 (Ne.symm (hAll7 i hi).2.2)
          (wSlot_data_in (i := 1) (by decide) hLen1)
      hdrDisj7 := fun b hb a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show a ∈ [2, 3, 4, 5, 6, 7, 8].map wSlot from ha)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact wSlot_span_disj (by decide) (hAll7 i hi).1 (Ne.symm (hAll7 i hi).2.1)
            (wSlot_hdr_in (i := 0) (by decide))
        · exact wSlot_span_disj (by decide) (hAll7 i hi).1 (Ne.symm (hAll7 i hi).2.2)
            (wSlot_hdr_in (i := 1) (by decide))
      tailDisj := fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨hNotCE 3 (by decide) (by decide) (by decide) (wSlot_hdr_in (i := 3) (by decide)),
            hNotCE 3 (by decide) (by decide) (by decide) (wSlot_field_in (i := 3) (by decide) hFit3)⟩
        · exact ⟨hNotCE 6 (by decide) (by decide) (by decide) (wSlot_hdr_in (i := 6) (by decide)),
            hNotCE 6 (by decide) (by decide) (by decide) (wSlot_field_in (i := 6) (by decide) hFit6)⟩
        · exact ⟨hNotCE 7 (by decide) (by decide) (by decide) (wSlot_hdr_in (i := 7) (by decide)),
            hNotCE 7 (by decide) (by decide) (by decide) (wSlot_field_in (i := 7) (by decide) hFit7)⟩
      mktRewDisj := hNotCE 3 (by decide) (by decide) (by decide) (wSlot_field_in (i := 3) (by decide) hFit3R)
      cfgHdrDisj := fun b hb x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨fun hC => wSlot_hdr_not_own_data (i := 0) (by decide) hx hC, fun hE =>
            wSlot_span_disj (i := 0) (j := 1) (by decide) (by decide) (by decide)
              (wSlot_hdr_in (i := 0) (by decide)) x hx
              ⟨(wSlot_data_in (i := 1) (by decide) hLen1 x hE).1, by
                have := (wSlot_data_in (i := 1) (by decide) hLen1 x hE).2
                omega⟩⟩
        · exact ⟨fun hC => wSlot_span_disj (i := 1) (j := 0) (by decide) (by decide) (by decide)
              (wSlot_hdr_in (i := 1) (by decide)) x hx ⟨(wSlot_data_in (i := 0) (by decide) hLen0 x hC).1, by
                have := (wSlot_data_in (i := 0) (by decide) hLen0 x hC).2
                omega⟩,
            fun hE => wSlot_hdr_not_own_data (i := 1) (by decide) hx hE⟩
      cfgOwn := by
        rw [wSlot_own (j := 0) (by decide), hProgEq]
        change (wDb1.acctOrEmpty wCfgKey).owner = wProgId
        rw [wDb1_cfg]
        rfl
      cfgLen := hLen0
      cfgMagic := wSlot_fU32 (j := 0) (by decide) hD0 RewOff.magic (by decide) MAGIC_REWARD (by decide)
      epOwn := by
        rw [wSlot_own (j := 1) (by decide), hProgEq]
        change (wDb1.acctOrEmpty wEpKey).owner = wProgId
        rw [wDb1_ep]
        rfl
      epLen := hLen1
      epFunded := by
        rw [wS0_readU64, (wSlot_info (j := 1) (by decide)).2.2.2.2.2.1]
        change (wDb1.acctOrEmpty wEpKey).lamports ≠ 0
        rw [wDb1_ep]
        decide
      epMagic0 := wSlot_fU32 (j := 1) (by decide) hD1 0 (by decide) 0 (by decide)
      cfgAct0 := wSlot_fU64 (j := 0) (by decide) hD0 RewOff.activeQuote (by decide) 0 (by decide)
      cfgProg := (wSlot_key (j := 9) (by decide)).trans
        (wSlot_fPk (j := 0) (by decide) hD0 RewOff.percProg (by decide) wCoreProg (by decide)).symm
      cfgDex := (wSlot_key (j := 2) (by decide)).trans
        (wSlot_fPk (j := 0) (by decide) hD0 RewOff.dex (by decide) wDexKey (by decide)).symm
      cfgMkt := (wSlot_key (j := 3) (by decide)).trans
        (wSlot_fPk (j := 0) (by decide) hD0 RewOff.market (by decide) wMktKey (by decide)).symm
      cfgMint := (wSlot_key (j := 5) (by decide)).trans
        (wSlot_fPk (j := 0) (by decide) hD0 RewOff.quoteMint (by decide) wQuoteMint (by decide)).symm
      cfgQV := (wSlot_key (j := 7) (by decide)).trans
        (wSlot_fPk (j := 0) (by decide) hD0 RewOff.quoteVault (by decide) wQuoteVault (by decide)).symm
      cfgBump := wSlot_fU8 (j := 0) (by decide) hD0 RewOff.pdaBump (by decide) 0 (by decide)
      cfgRoll := wSlot_fU64 (j := 0) (by decide) hD0 RewOff.rolloverQuote (by decide) 10 (by decide)
      cfgMin := wSlot_fU64 (j := 0) (by decide) hD0 RewOff.minBatchQuote (by decide) 100 (by decide)
      cfgRate := wSlot_fU64 (j := 0) (by decide) hD0 RewOff.reserveRateE6 (by decide) 1000000 (by decide)
      cfgEpSl := wSlot_fU64 (j := 0) (by decide) hD0 RewOff.epochSlots (by decide) 11 (by decide)
      cfgActId := wSlot_fU64 (j := 0) (by decide) hD0 RewOff.activeEpochId (by decide) 0 (by decide)
      mktRew := by
        have hS : (wDb1.acctOrEmpty (wStartTx.metas[3]'(by decide)).key).data.size = 464 := hA3 ▸ sm'
        have hFit : MktOff.rewardAccrued.toNat + 8 ≤
            (wDb1.acctOrEmpty (wStartTx.metas[3]'(by decide)).key).data.size := by
          rw [hS]
          decide
        have h := wSlot_u64 (j := 3) (by decide) MktOff.rewardAccrued hFit
        unfold dbWord dbData at h
        rw [hA3] at h
        exact h.trans (congrArg Market.rewardAccrued rM')
      mktStatus := by
        have hS : (wDb1.acctOrEmpty (wStartTx.metas[3]'(by decide)).key).data.size = 464 := hA3 ▸ sm'
        have hFit : MktOff.status.toNat < (wDb1.acctOrEmpty (wStartTx.metas[3]'(by decide)).key).data.size := by
          rw [hS]
          decide
        have h := wSlot_u8 (j := 3) (by decide) MktOff.status hFit
        unfold dbByte dbData at h
        rw [hA3] at h
        exact h.trans (congrArg Market.status rM')
      preQ := wSlot_fU64 (j := 7) (by decide) hD7 64 (by decide) 10 (by decide)
      preV := wSlot_fU64 (j := 6) (by decide) hD6 64 (by decide) 1000 (by decide)
      «sp» := rfl, slot := rfl, baseNone := rfl
      callerL := by
        change (pubkeyToBytes wProgId).length = 32
        decide
      linked := by
        rw [wSlot_key (j := 9) (by decide)]
        rfl
      handler := by
        rw [wSlot_key (j := 9) (by decide)]
        rfl
      cw0 := wSlot_cw (j := 2) (by decide) (by decide), cw1 := wSlot_cw (j := 3) (by decide) (by decide)
      cw4 := wSlot_cw (j := 6) (by decide) (by decide), cw5 := wSlot_cw (j := 7) (by decide) (by decide)
      slots7 := fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show a ∈ [2, 3, 4, 5, 6, 7, 8].map wSlot from ha)
        exact wSlot_callerAccount (hAll7 i hi).1
      rewPda := by
        rw [wSlot_key (j := 0) (by decide), wSlot_key (j := 4) (by decide)]
        exact wRewAuthPda
      rewOff := by
        rw [wSlot_key (j := 4) (by decide)]
        exact wRewAuthOffCurve
      claimPre := wStart_claimPre }

end Percolator.Verify.AbstractRewardOpenWitnessStartInst

#print axioms Percolator.Verify.AbstractRewardOpenWitnessStartInst.wStart_pre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessStartInst."
