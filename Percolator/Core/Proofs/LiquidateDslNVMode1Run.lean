import Percolator.Core.Proofs.LiquidateDslNVMode1Arms
import Percolator.Core.Proofs.LiquidateDslNVMode0
import Percolator.Core.Proofs.LiquidateDslMode1

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Proofs.LiqHelpers

/-! ## Mode 1 H2 Commit Readback Helpers (`cF`, `cCap`, `cEq`) -/

private theorem runCore_eq_commit {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost) :
    runCore c pid ms sg ix = commitTx c ms sg sPost := by
  unfold runCore executeChainTxn
  dsimp only
  rw [hRun]

theorem liq1F_run_fwd
    (S : LocalTxSetup liq1ChainF liq1MetasF [liqTakOwnK] (liquidateIx 1 0) liqPid) :
    ∃ d' p' lp' v' lt',
      coreOk liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0) = true ∧
      (runCore liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0)).accts liqDexK = some d' ∧
      (runCore liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0)).accts liqPflK = some p' ∧
      (runCore liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0)).accts liqTakPflK = some lp' ∧
      (runCore liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0)).accts liqVaultK = some v' ∧
      (runCore liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0)).accts liqDestK = some lt' ∧
      (Dex.readBytes d'.data).vaultBalance = 5_700_000 ∧
      v'.splAmount = liq1VaultAcct.splAmount -
        ((Dex.readBytes liq1DexAcct.data).vaultBalance - (Dex.readBytes d'.data).vaultBalance) ∧
      lt'.splAmount = liq0DestAcct.splAmount +
        ((Dex.readBytes liq1DexAcct.data).vaultBalance - (Dex.readBytes d'.data).vaultBalance) ∧
      (legAt p'.data 0).rawBasis = 0 ∧
      legAt p'.data 1 = legAt liq1Pfl2LegAcct.data 1 ∧
      (legAt lp'.data 0).rawBasis = 2_000_000 := by
  let b := S.slots
  obtain ⟨hSzD, _, _, hSzL, _⟩ := liq1_data_props
  obtain ⟨hSzP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hA2, hA3, hA4, hA5, hA6, hA7⟩ := liq1F_props
  obtain ⟨sPost, hRun, hMso, hVb, hVic, hTak⟩ := liq1F_exec S
  have hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtyDataSlots [0, 1, 2, 7] x → ¬ b.inDirtySlots [5, 3] x → sPost.mem x = b.sPre.mem x :=
    fun x hLo hN1 hN2 => hMso x fun hW => hW.elim
      (fun hSt => by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega)
      (fun hDir => hDir.elim hN1 hN2)
  obtain ⟨d', hD'Acc, _, _, _, _, hD'8, _⟩ :=
    commit_slot_readback b (j := ⟨0, by decide⟩) rfl (by decide) (S.metaWritable ⟨0, by decide⟩ rfl)
      liq1F_vaultLive.1 (by change 0 < liq1DexAcct.data.size
                            rw [hSzD]
                            decide) hFr
  obtain ⟨p', hP'Acc, _, _, _, _, hP'8, _⟩ :=
    commit_slot_readback b (j := ⟨2, by decide⟩) rfl (by decide) (S.metaWritable ⟨2, by decide⟩ rfl)
      liq1F_vaultLive.1 (by change 0 < liq1Pfl2LegAcct.data.size
                            rw [hSzP]
                            decide) hFr
  obtain ⟨lp', hLP'Acc, _, _, _, _, hLP'8, _⟩ :=
    commit_slot_readback b (j := ⟨7, by decide⟩) rfl (by decide) (S.metaWritable ⟨7, by decide⟩ rfl)
      liq1F_vaultLive.1 (by change 0 < liqTakPflAcct.data.size
                            rw [hSzL]
                            decide) hFr
  have hOk : coreOk liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0) = true :=
    coreOk_true_iff_op12.mpr ⟨sPost, hRun⟩
  have hCommit : runCore liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0) =
      commitTx liq1ChainF liq1MetasF [liqTakOwnK] sPost := runCore_eq_commit hRun
  have hD'C : (runCore liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0)).accts liqDexK =
      some d' := hCommit ▸ hD'Acc
  have hP'C : (runCore liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0)).accts liqPflK =
      some p' := hCommit ▸ hP'Acc
  have hLP'C : (runCore liq1ChainF liqPid liq1MetasF [liqTakOwnK] (liquidateIx 1 0)).accts liqTakPflK =
      some lp' := hCommit ▸ hLP'Acc
  have hDexOut : (Dex.readBytes d'.data).vaultBalance = 5_700_000 := by
    have hEq : (Dex.readBytes d'.data).vaultBalance =
        byteArrayReadU64 d'.data Dex.vaultBalanceOff.toNat := rfl
    rw [hEq, hD'8 Dex.vaultBalanceOff.toNat (by
      change Dex.vaultBalanceOff.toNat + 8 ≤ liq1DexAcct.data.size
      rw [hSzD]
      decide)]
    have hOffEq : UInt64.ofNat Dex.vaultBalanceOff.toNat = Dex.vaultBalanceOff := rfl
    rw [hOffEq]
    exact hVb
  have hVicOut : (legAt p'.data 0).rawBasis = 0 := by
    rw [legAt0_rawBasis_eq, hP'8 192 (by change 192 + 8 ≤ liq1Pfl2LegAcct.data.size
                                         rw [hSzP]
                                         decide)]
    have hPtr : b.dataPtr 2 + UInt64.ofNat 192 = legPtrAt (b.dataPtr 2) 0 + Leg.rawBasisOff := by
      change b.dataPtr 2 + (192 : UInt64) = b.dataPtr 2 + 144 + 0 * 104 + 48
      rw [UInt64.zero_mul, UInt64.add_zero, UInt64.add_assoc]
      rfl
    rw [hPtr]
    exact hVic
  have hTakOut : (legAt lp'.data 0).rawBasis = 2_000_000 := by
    rw [legAt0_rawBasis_eq, hLP'8 192 (by change 192 + 8 ≤ liqTakPflAcct.data.size
                                          rw [hSzL]
                                          decide)]
    have hPtr : b.dataPtr 7 + UInt64.ofNat 192 = legPtrAt (b.dataPtr 7) 0 + Leg.rawBasisOff := by
      change b.dataPtr 7 + (192 : UInt64) = b.dataPtr 7 + 144 + 0 * 104 + 48
      rw [UInt64.zero_mul, UInt64.add_zero, UInt64.add_assoc]
      rfl
    rw [hPtr]
    exact hTak
  have hD0Vb : (Dex.readBytes liq1DexAcct.data).vaultBalance = 5_900_000 :=
    liq1_dex_fee_props.2.1
  have hFeePos : 0 < (Dex.readBytes liq1DexAcct.data).vaultBalance -
      (Dex.readBytes d'.data).vaultBalance := by
    rw [hD0Vb, hDexOut]
    decide
  have hUni := liquidateMode1TakeoverAndPartial_proved liq1ChainF liqPid liq1MetasF [liqTakOwnK]
    (liquidateIx 1 0) S liq1F_vaultLive (by decide) (by decide) rfl rfl hOk
  rcases hUni with ⟨dexF, mktF, pflF, liqTokF, _, vaultF, _, _, _, _,
    dF2, _, pF2, _, hMsF, _, _, _, _, _, _, _, hDF2, _, hSplF, _, _, _, _, _, _, _, _, _,
    hPF2, _, _, _, hLegF, _⟩
  have hEqKeys : dexF.key = liqDexK ∧ mktF.key = liqMktK ∧ pflF.key = liqPflK ∧
      liqTokF.key = liqDestK ∧ vaultF.key = liqVaultK := by
    simp only [liq1MetasF, liquidateMetas] at hMsF
    obtain ⟨rfl, rfl, rfl, rfl, _, rfl, _⟩ := hMsF
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hK0, hK1, hK2, hK3, hK5⟩ := hEqKeys
  rw [hK0] at hDF2 hSplF
  rw [hK2] at hPF2 hLegF
  rw [hK1] at hLegF
  rw [hK3, hK5] at hSplF
  have hdF : d' = dF2 := Option.some.inj (hD'C.symm.trans hDF2)
  have hpF : p' = pF2 := Option.some.inj (hP'C.symm.trans hPF2)
  rcases hdF with rfl
  rcases hpF with rfl
  have hV0F : liq1ChainF.acctOrEmpty liqVaultK = liq1VaultAcct := rfl
  have hLT0F : liq1ChainF.acctOrEmpty liqDestK = liq0DestAcct := rfl
  have hD0F : liq1ChainF.acctOrEmpty liqDexK = liq1DexAcct := rfl
  have hM0F : liq1ChainF.acctOrEmpty liqMktK = mkLiq1MktAcct := rfl
  have hP0F : liq1ChainF.acctOrEmpty liqPflK = liq1Pfl2LegAcct := rfl
  rw [hD0F] at hSplF
  obtain ⟨⟨v', hVF', _, hVF'Amt⟩, ⟨lt', hLTF', _, hLTF'Amt⟩⟩ := hSplF.1 hFeePos
  rw [hV0F] at hVF'Amt
  rw [hLT0F] at hLTF'Amt
  have hF1Mid : (legAt liq1Pfl2LegAcct.data 1).marketId = 1 := by decide +kernel
  have hM0Mid : (Market.readBytes mkLiq1MktAcct.data).marketId = 0 := by decide +kernel
  have hLeg1F : legAt p'.data 1 = legAt liq1Pfl2LegAcct.data 1 := by
    rcases hLegF with ⟨j, hjLt, _, _, _, hAct, hMid, _, _, _, _, _, hOther, _⟩
    rw [hP0F] at hAct hMid hOther
    rw [hM0F] at hMid
    have hj0 : j = 0 := by
      have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
        have : MAX_LEGS.toNat = 8 := rfl
        omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (hF1Mid.symm.trans (hMid.trans hM0Mid)) (by decide)
      · exact absurd hA2 hAct
      · exact absurd hA3 hAct
      · exact absurd hA4 hAct
      · exact absurd hA5 hAct
      · exact absurd hA6 hAct
      · exact absurd hA7 hAct
    subst hj0
    exact hOther 1 (by decide) (by decide)
  exact ⟨d', p', lp', v', lt', hOk, hD'C, hP'C, hLP'C, hVF', hLTF',
    hDexOut, hVF'Amt, hLTF'Amt, hVicOut, hLeg1F, hTakOut⟩

theorem liq1Cap_run_fwd
    (S : LocalTxSetup liq1ChainCap liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid) :
    ∃ d' p' v' lt',
      coreOk liq1ChainCap liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0) = true ∧
      (runCore liq1ChainCap liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0)).accts liqDexK = some d' ∧
      (runCore liq1ChainCap liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0)).accts liqPflK = some p' ∧
      (runCore liq1ChainCap liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0)).accts liqVaultK = some v' ∧
      (runCore liq1ChainCap liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0)).accts liqDestK = some lt' ∧
      (Dex.readBytes d'.data).vaultBalance = 5_800_000 ∧
      ((Dex.readBytes liq1DexAcct.data).vaultBalance - (Dex.readBytes d'.data).vaultBalance).toNat <
        liqMaxFeeNat (Market.readBytes mkLiq1MktAcct.data) SIDE_LONG (legAt liq1CapPflAcct.data 0).rawBasis ∧
      (PortfolioHeader.readBytes p'.data).capital = 0 ∧
      v'.splAmount = liq1VaultAcct.splAmount -
        ((Dex.readBytes liq1DexAcct.data).vaultBalance - (Dex.readBytes d'.data).vaultBalance) ∧
      lt'.splAmount = liq0DestAcct.splAmount +
        ((Dex.readBytes liq1DexAcct.data).vaultBalance - (Dex.readBytes d'.data).vaultBalance) := by
  let b := S.slots
  have hSzD : liq1DexAcct.data.size = Dex.size.toNat := liq1_data_props.1
  obtain ⟨hSzP, _, _, _, hSide0C, _, _, hRaw0C, _, _, _, _, _, _, _,
    hC1, hC2, hC3, hC4, hC5, hC6, hC7, _⟩ := liq1Cap_props
  obtain ⟨sPost, hRun, hMso, hVb, hVic⟩ := liq1Cap_exec S
  have hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtyDataSlots [0, 1, 2, 7] x → ¬ b.inDirtySlots [5, 3] x → sPost.mem x = b.sPre.mem x :=
    fun x hLo hN1 hN2 => hMso x fun hW => hW.elim
      (fun hSt => by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega)
      (fun hDir => hDir.elim hN1 hN2)
  obtain ⟨d', hD'Acc, _, _, _, _, hD'8, _⟩ :=
    commit_slot_readback b (j := ⟨0, by decide⟩) rfl (by decide) (S.metaWritable ⟨0, by decide⟩ rfl)
      liq1Cap_vaultLive.1 (by change 0 < liq1DexAcct.data.size
                              rw [hSzD]
                              decide) hFr
  obtain ⟨p', hP'Acc, _, _, _, _, hP'8, _⟩ :=
    commit_slot_readback b (j := ⟨2, by decide⟩) rfl (by decide) (S.metaWritable ⟨2, by decide⟩ rfl)
      liq1Cap_vaultLive.1 (by change 0 < liq1CapPflAcct.data.size
                              rw [hSzP]
                              decide) hFr
  have hOk : coreOk liq1ChainCap liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0) = true :=
    coreOk_true_iff_op12.mpr ⟨sPost, hRun⟩
  have hCommit : runCore liq1ChainCap liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0) =
      commitTx liq1ChainCap liq1Metas [liqTakOwnK] sPost := runCore_eq_commit hRun
  have hD'C : (runCore liq1ChainCap liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0)).accts liqDexK =
      some d' := hCommit ▸ hD'Acc
  have hP'C : (runCore liq1ChainCap liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0)).accts liqPflK =
      some p' := hCommit ▸ hP'Acc
  have hDexOut : (Dex.readBytes d'.data).vaultBalance = 5_800_000 := by
    have hEq : (Dex.readBytes d'.data).vaultBalance =
        byteArrayReadU64 d'.data Dex.vaultBalanceOff.toNat := rfl
    rw [hEq, hD'8 Dex.vaultBalanceOff.toNat (by
      change Dex.vaultBalanceOff.toNat + 8 ≤ liq1DexAcct.data.size
      rw [hSzD]
      decide)]
    have hOffEq : UInt64.ofNat Dex.vaultBalanceOff.toNat = Dex.vaultBalanceOff := rfl
    rw [hOffEq]
    exact hVb
  have hVicOut : (legAt p'.data 0).rawBasis = 0 := by
    rw [legAt0_rawBasis_eq, hP'8 192 (by change 192 + 8 ≤ liq1CapPflAcct.data.size
                                         rw [hSzP]
                                         decide)]
    have hPtr : b.dataPtr 2 + UInt64.ofNat 192 = legPtrAt (b.dataPtr 2) 0 + Leg.rawBasisOff := by
      change b.dataPtr 2 + (192 : UInt64) = b.dataPtr 2 + 144 + 0 * 104 + 48
      rw [UInt64.zero_mul, UInt64.add_zero, UInt64.add_assoc]
      rfl
    rw [hPtr]
    exact hVic
  have hD0Vb : (Dex.readBytes liq1DexAcct.data).vaultBalance = 5_900_000 :=
    liq1_dex_fee_props.2.1
  have hFeePos : 0 < (Dex.readBytes liq1DexAcct.data).vaultBalance -
      (Dex.readBytes d'.data).vaultBalance := by
    rw [hD0Vb, hDexOut]
    decide
  have hMaxFee2M : liqMaxFeeNat (Market.readBytes mkLiq1MktAcct.data) SIDE_LONG 2_000_000 = 200_000 := by
    decide +kernel
  have hUni := liquidateMode1TakeoverAndPartial_proved liq1ChainCap liqPid liq1Metas [liqTakOwnK]
    (liquidateIx 1 0) S liq1Cap_vaultLive (by decide) (by decide) rfl rfl hOk
  rcases hUni with ⟨dexC, mktC, pflC, liqTokC, _, vaultC, _, _, _, _,
    dC2, _, pC2, _, hMsC, _, _, _, _, _, _, _, hDC2, _, hSplC, _, _, _, _, _, _, _, _, _,
    hPC2, _, _, _, hLegC, _⟩
  have hEqKeys : dexC.key = liqDexK ∧ mktC.key = liqMktK ∧ pflC.key = liqPflK ∧
      liqTokC.key = liqDestK ∧ vaultC.key = liqVaultK := by
    simp only [liq1Metas, liquidateMetas] at hMsC
    obtain ⟨rfl, rfl, rfl, rfl, _, rfl, _⟩ := hMsC
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hK0, hK1, hK2, hK3, hK5⟩ := hEqKeys
  rw [hK0] at hDC2 hSplC hLegC
  rw [hK2] at hPC2 hLegC
  rw [hK1] at hLegC
  rw [hK3, hK5] at hSplC
  have hdC : d' = dC2 := Option.some.inj (hD'C.symm.trans hDC2)
  have hpC : p' = pC2 := Option.some.inj (hP'C.symm.trans hPC2)
  rcases hdC with rfl
  rcases hpC with rfl
  have hV0C : liq1ChainCap.acctOrEmpty liqVaultK = liq1VaultAcct := rfl
  have hLT0C : liq1ChainCap.acctOrEmpty liqDestK = liq0DestAcct := rfl
  have hD0C : liq1ChainCap.acctOrEmpty liqDexK = liq1DexAcct := rfl
  have hM0C : liq1ChainCap.acctOrEmpty liqMktK = mkLiq1MktAcct := rfl
  have hP0C : liq1ChainCap.acctOrEmpty liqPflK = liq1CapPflAcct := rfl
  rw [hD0C] at hSplC
  obtain ⟨⟨v', hVCap', _, hVCap'Amt⟩, ⟨lt', hLTCap', _, hLTCap'Amt⟩⟩ := hSplC.1 hFeePos
  rw [hV0C] at hVCap'Amt
  rw [hLT0C] at hLTCap'Amt
  have hCapZero : (PortfolioHeader.readBytes p'.data).capital = 0 := by
    rcases hLegC with ⟨j, hjLt, _, _, closeQty, hAct, _, _, hLe, _, _, hRawRem, _, _, _, _, _, hFeeMin, _⟩
    rw [hP0C] at hAct hLe hRawRem hFeeMin
    rw [hM0C, hD0C] at hFeeMin
    have hj0 : j = 0 := by
      have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
        have : MAX_LEGS.toNat = 8 := rfl
        omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hC1 hAct
      · exact absurd hC2 hAct
      · exact absurd hC3 hAct
      · exact absurd hC4 hAct
      · exact absurd hC5 hAct
      · exact absurd hC6 hAct
      · exact absurd hC7 hAct
    subst hj0
    have hRaw0C' : (legAt liq1CapPflAcct.data 0).rawBasis = 2_000_000 := hRaw0C
    have hSide0C' : (legAt liq1CapPflAcct.data 0).side = SIDE_LONG := hSide0C
    rw [hVicOut, hRaw0C'] at hRawRem
    rw [hRaw0C'] at hLe
    have hClose2M : closeQty = 2_000_000 := by
      have hSub : ((2_000_000 : UInt64) - closeQty).toNat = 2_000_000 - closeQty.toNat :=
        UInt64.toNat_sub_of_le _ _ hLe
      have hZ : ((2_000_000 : UInt64) - closeQty).toNat = 0 := by
        rw [← hRawRem]
        rfl
      have hNat : closeQty.toNat = 2_000_000 := by
        have : closeQty.toNat ≤ 2_000_000 := UInt64.le_iff_toNat_le.mp hLe
        omega
      exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat)
    rw [hSide0C', hClose2M, hMaxFee2M, hD0Vb, hDexOut] at hFeeMin
    have hCap0Nat : (PortfolioHeader.readBytes p'.data).capital.toNat = (0 : UInt64).toNat := by
      have h100 : ((5_900_000 : UInt64) - 5_800_000).toNat = 100_000 := by decide
      rw [h100] at hFeeMin
      unfold Nat.min at hFeeMin
      rw [Nat.min_def] at hFeeMin
      split at hFeeMin
      · omega
      · change _ = 0
        omega
    exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hCap0Nat)
  have hCapFeeLt :
      ((Dex.readBytes liq1DexAcct.data).vaultBalance - (Dex.readBytes d'.data).vaultBalance).toNat <
        liqMaxFeeNat (Market.readBytes mkLiq1MktAcct.data) SIDE_LONG (legAt liq1CapPflAcct.data 0).rawBasis := by
    change ((Dex.readBytes liq1DexAcct.data).vaultBalance - (Dex.readBytes d'.data).vaultBalance).toNat <
      liqMaxFeeNat (Market.readBytes mkLiq1MktAcct.data) SIDE_LONG liq1CapL0.rawBasis
    rw [hD0Vb, hDexOut, hRaw0C, hMaxFee2M]
    decide
  exact ⟨d', p', v', lt', hOk, hD'C, hP'C, hVCap', hLTCap', hDexOut, hCapFeeLt,
    hCapZero, hVCap'Amt, hLTCap'Amt⟩

theorem liq1Eq_run_fwd
    (S : LocalTxSetup liq1ChainEq liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid) :
    ∃ lp',
      coreOk liq1ChainEq liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0) = true ∧
      (runCore liq1ChainEq liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0)).accts liqTakPflK = some lp' ∧
      (PortfolioHeader.readBytes lp'.data).totalIm.toNat =
        (PortfolioHeader.readBytes lp'.data).capital.toNat +
          (PortfolioHeader.readBytes lp'.data).totalLockedMm.toNat := by
  let b := S.slots
  obtain ⟨hSzT, _, _, _, _, _, _, _, _, _, _, _, hEqCap, hEqLk, hEqIm, _⟩ := liq1Eq_props
  obtain ⟨sPost, hRun, hMso, hHT⟩ := liq1Eq_exec S
  have hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtyDataSlots [0, 1, 2, 7] x → ¬ b.inDirtySlots [5, 3] x → sPost.mem x = b.sPre.mem x :=
    fun x hLo hN1 hN2 => hMso x fun hW => hW.elim
      (fun hSt => by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega)
      (fun hDir => hDir.elim hN1 hN2)
  obtain ⟨lp', hLP'Acc, _, _, _, _, hLP'8, _⟩ :=
    commit_slot_readback b (j := ⟨7, by decide⟩) rfl (by decide) (S.metaWritable ⟨7, by decide⟩ rfl)
      liq1Eq_vaultLive.1 (by change 0 < liq1TakEqPflAcct.data.size
                             rw [hSzT]
                             decide) hFr
  have hOk : coreOk liq1ChainEq liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0) = true :=
    coreOk_true_iff_op12.mpr ⟨sPost, hRun⟩
  have hCommit : runCore liq1ChainEq liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 0) =
      commitTx liq1ChainEq liq1Metas [liqTakOwnK] sPost := runCore_eq_commit hRun
  have hCapEq : (PortfolioHeader.readBytes lp'.data).capital = 1_000_000 := by
    have hEq : (PortfolioHeader.readBytes lp'.data).capital =
        byteArrayReadU64 lp'.data PortfolioHeader.capitalOff.toNat := rfl
    rw [hEq, hLP'8 PortfolioHeader.capitalOff.toNat (by
      change PortfolioHeader.capitalOff.toNat + 8 ≤ liq1TakEqPflAcct.data.size
      rw [hSzT]
      decide)]
    have hOff : UInt64.ofNat PortfolioHeader.capitalOff.toNat = PortfolioHeader.capitalOff := rfl
    rw [hOff]
    exact (congrArg PortfolioHeader.capital hHT).trans hEqCap
  have hLkEq : (PortfolioHeader.readBytes lp'.data).totalLockedMm = 1_000_000 := by
    have hEq : (PortfolioHeader.readBytes lp'.data).totalLockedMm =
        byteArrayReadU64 lp'.data PortfolioHeader.totalLockedMmOff.toNat := rfl
    rw [hEq, hLP'8 PortfolioHeader.totalLockedMmOff.toNat (by
      change PortfolioHeader.totalLockedMmOff.toNat + 8 ≤ liq1TakEqPflAcct.data.size
      rw [hSzT]
      decide)]
    have hOff : UInt64.ofNat PortfolioHeader.totalLockedMmOff.toNat =
        PortfolioHeader.totalLockedMmOff := rfl
    rw [hOff]
    exact (congrArg PortfolioHeader.totalLockedMm hHT).trans hEqLk
  have hImEq : (PortfolioHeader.readBytes lp'.data).totalIm = 2_000_000 := by
    have hEq : (PortfolioHeader.readBytes lp'.data).totalIm =
        byteArrayReadU64 lp'.data PortfolioHeader.totalImOff.toNat := rfl
    rw [hEq, hLP'8 PortfolioHeader.totalImOff.toNat (by
      change PortfolioHeader.totalImOff.toNat + 8 ≤ liq1TakEqPflAcct.data.size
      rw [hSzT]
      decide)]
    have hOff : UInt64.ofNat PortfolioHeader.totalImOff.toNat = PortfolioHeader.totalImOff := rfl
    rw [hOff]
    exact (congrArg PortfolioHeader.totalIm hHT).trans hEqIm
  exact ⟨lp', hOk, hCommit ▸ hLP'Acc, by
    rw [hCapEq, hLkEq, hImEq]
    decide⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
