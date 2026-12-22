import Percolator.Core.Proofs.LiquidateDslNVMode0ArmA
import Percolator.Core.Proofs.LiquidateDslModes

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx Wall legLayout legLayout_ptr inFieldSpans_inSpan)
open Percolator.Verify.PromiseCoreKernelFwd
  (Synced SyncFits refHdr refLeg freeLegIfEmpty_fwd syncLegMargins_fwd
   debitLegRaw_fwd findLegLoop_fwd debitLeg debitMkt clock_eq leg_in_pfl)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Mode 0 H2 Arm F4 & `LiquidateMode0BankruptcySafetyNV` -/

private theorem liqF4_exec
    (S : LocalTxSetup liqChainF4 liq0Metas [] (liquidateIx 0 0) liqPid) :
    let b := S.slots
    let mData := b.dataPtr 1
    ∃ sPost,
      Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx liqChainF4 liq0Metas [] (liquidateIx 0 0) liqPid) = .ok () sPost ∧
      MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) ∧
      (Market.read sPost mData).status = STATUS_WINDDOWN ∧
      (Market.read sPost mData).oiLong = 500_000 := by
  let b := S.slots
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  obtain ⟨hSzD, _, _, hDMag, hDMint, hDVault, hDTBuf, hDTRes, _⟩ := liqA_data_props
  obtain ⟨hSzM, hSzP, hMMag, hMDex, hMStat, hMId, hMLast, hMStale, hMBuf, hMFr, hMKL,
    hMOiL, hMOiS, hMRawL, hMRawS, hPMag, hPDex, hPCap,
    hL0Act, hL0Side, hL0Id, hL0Mkt, hL0Raw, hL0Ek, hL0Pnl, hL0Lock,
    hL1, hL2, hL3, hL4, hL5, hL6, hL7⟩ := liqF4_data_props
  obtain ⟨hL1CMm, _, hL1Lk, hL1Rb, hL1Sd, hL1Ek1, hL1Sl1, hL1Bk, hH1Cap⟩ := liqF4_sync_props
  have hPf : PFrame dData mData fData :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  obtain ⟨hUnp, hNum, hMode, hReqQ, hStDsl, hCust⟩ := liq_common_prefix_gen S (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl hSzD hSzM hSzP hDMag hDMint hDVault hMMag hMDex hMStat hMId
    hPMag hPDex (by decide) (by decide) (by decide) rfl
  have hRdD0 : Dex.read b.sPre dData = Dex.readBytes liqDexA.data :=
    (Dex.readBytes_eq_read_pre b (rfl : b.nonDup ⟨0, by decide⟩ = true) (by
      change Dex.size.toNat ≤ liqDexA.data.size
      omega)).symm
  have hRdM0 : Market.read b.sPre mData = Market.readBytes liqMktF4.data :=
    (Market.readBytes_eq_read_pre b (rfl : b.nonDup ⟨1, by decide⟩ = true) (by
      change Market.size.toNat ≤ liqMktF4.data.size
      omega)).symm
  have hRdH0 : PortfolioHeader.read b.sPre fData = PortfolioHeader.readBytes liqPflF4.data :=
    (PortfolioHeader.readBytes_eq_read_pre b (rfl : b.nonDup ⟨2, by decide⟩ = true) (by
      change PortfolioHeader.size.toNat ≤ liqPflF4.data.size
      have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
      omega)).symm
  have hRdL0 : Leg.read b.sPre (legPtrAt fData 0) = legAt liqPflF4.data 0 :=
    (legAt_eq_read_pre_gen b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP (by decide : 0 < 8)).symm
  have hCtx0 : Ctx b.sPre b.sPre dData mData fData (legPtrAt fData 0)
      (Dex.readBytes liqDexA.data) (Market.readBytes liqMktF4.data)
      liqF4H0 (legAt liqPflF4.data 0) :=
    ⟨hRdD0, hRdM0, hRdH0, hRdL0, MemStackOr.refl _ _⟩
  have hRoomPre : StackRoom b.sPre 256 := ⟨by change 256 ≤ STACK_MEM_HI.toNat
                                              decide, Nat.le_refl _⟩
  obtain ⟨slotV, sClk, hClkCert, hSlotEq, hSpClk⟩ :=
    TxForward.fwd_getClockSlot b.sPre (hRoomPre.mono (by decide)) (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
  have hSlot2 : slotV = 2 := hSlotEq
  subst hSlot2
  have hClk : Kernels.getClockSlot b.sPre = .ok 2 sClk := clock_eq hClkCert.run
  have hCtxClk := hCtx0.stackOnly (hPf.leg (i := 0) (by decide)) hClkCert.mem
  have hOrac : checkOracleFresh mData 2 sClk = .ok () sClk := by
    unfold checkOracleFresh
    have gL : Market.get_lastOracleSlot mData sClk = .ok 1 sClk := by
      change SvmStep.ok (Market.read sClk mData).lastOracleSlot sClk = _
      rw [hCtxClk.rm, hMLast]
    have gM : Market.get_maxStaleness mData sClk = .ok 10 sClk := by
      change SvmStep.ok (Market.read sClk mData).maxStaleness sClk = _
      rw [hCtxClk.rm, hMStale]
    rw [bind_ok gL, bind_ok gM, ite_eq_left (by decide),
      require_succeeds _ _ sClk (by decide)]
  have hFind0 : findLegLoop fData 0 0 sClk = .ok 0 sClk :=
    findLegLoop_fwd fData 0 0 sClk (by decide) ⟨by
      rw [hCtxClk.rl, hL0Act]
      decide, by
      rw [hCtxClk.rl]
      exact hL0Id⟩ (by
        intro j _ hj0
        have : (0 : UInt64).toNat = 0 := rfl
        omega)
  have hReqMkt : Leg.require_market (legPtrAt fData 0) (AccountView.keyPtr (b.slotPtr 1))
      PErr.marketMismatch sClk = .ok () sClk := by
    unfold Leg.require_market requireKeyEq
    have hK1 : readPubkey sClk (AccountView.keyPtr (b.slotPtr 1)) = liqMktK :=
      (wall_slot_key_owner_len S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxClk.w
        ⟨1, by decide⟩ rfl).2.1.trans (S.facts 1 (by decide)).key
    have hEq : pubkeyEq (legPtrAt fData 0 + Leg.marketOff) (AccountView.keyPtr (b.slotPtr 1)) sClk =
        .ok true sClk := (pubkeyEq_ok_iff ..).mpr ⟨by
      have hLM : readPubkey sClk (legPtrAt fData 0 + Leg.marketOff) = liqMktK := by
        have := (congrArg Leg.market hCtxClk.rl).trans hL0Mkt
        simpa [Leg.read] using this
      simp [hLM, hK1], rfl⟩
    rw [bind_ok hEq, require_succeeds _ _ sClk rfl]
  have hHiGe : 4000 ≤ STACK_MEM_HI.toNat := by decide
  have hSpClkVal : sClk.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
    have hPreSp : b.sPre.stackSp = STACK_MEM_HI := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [hSpClk, hPreSp, UInt64.toNat_sub_of_le _ _ (by decide), h40]
  have hRoomClk : StackRoom sClk 200 := ⟨by omega, by omega⟩
  have hM0Real : (Market.readBytes liqMktF4.data).realizedPool = 0 := by decide +kernel
  have hM0Bad : (Market.readBytes liqMktF4.data).cumBadDebtPaid = 0 := by decide +kernel
  obtain ⟨sSet, hSet, hStepSet, hCtxSet0⟩ :=
    settle_mode0_buf_fwd hPf hCtxClk (hRoomClk.mono (by decide)) (Or.inr ⟨rfl, rfl⟩)
      hMStat hMBuf hMFr hDTBuf hDTRes hM0Real hM0Bad hMKL hL0Side hL0Raw hL0Ek hL0Pnl hPCap hL0Lock
      liqF4_sf0
  have hCtxSet : Ctx b.sPre sSet dData mData fData (legPtrAt fData 0)
      ({ Dex.readBytes liqDexA.data with totalBuffer := 350_000, totalResidual := 150_000 } : Dex)
      liqMktF4AfterSettle liqF4H1 liqF4L1 := by
    have hSub : (500_000 : UInt64) - 150_000 = 350_000 := by decide
    rw [hSub] at hCtxSet0
    exact hCtxSet0
  have hSpSetGe : sSet.stackSp.toNat ≥ 600 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hStepSet.1
    have h2 := hStepSet.2
    omega
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  obtain ⟨sFc1, sFc, hAlloc8, hStMkt, hAlloc40, hW5, _, hFcMso, hSpFc, hFcNe0, _,
      hFcPid, hFcArr, hFcNArr, hFcTrS, hFcTrC, hFcArr0⟩ :=
    setup_fresh_stack_opaque sSet (b.slotPtr 1) b.progIdPtr 0 0 hSpSetGe
  have hCtxFc := hCtxSet.stackOnly (hPf.leg (i := 0) (by decide)) hFcMso
  have hM1Prop :
      (Market.read sFc mData).magic = MAGIC_MARKET ∧
      (Market.read sFc mData).kLong = K_ZERO ∧
      (Market.read sFc mData).oiLong = 2_000_000 ∧
      (Market.read sFc mData).rawBasisLong = 2_000_000 ∧
      (Market.read sFc mData).markPrice = 10_000_000 ∧
      (Market.read sFc mData).mmBps = 500 ∧
      (Market.read sFc mData).imBps = 1000 ∧
      (Market.read sFc mData).minMm = 100 := by
    rw [hCtxFc.rm]
    refine ⟨hMMag, hMKL, hMOiL, hMRawL, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have hSlot1Ne0 : b.slotPtr 1 ≠ 0 := by
    intro e
    have h1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := (b.slot_info (i := ⟨1, by decide⟩) rfl).1
    have h2 : (b.slotPtr 1).toNat = 0 := by
      rw [e]
      rfl
    have h3 : 0 < ACC_MEM_LO.toNat := by decide
    omega
  have hL0Ver : verifyLegMktFresh fData (legPtrAt fData 0) fc 2 false sFc = .ok () sFc := by
    have hW1 := wall_slot_key_owner_len S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w
      ⟨1, by decide⟩ rfl
    have hK1Eq : readPubkey sFc (AccountView.keyPtr (b.slotPtr 1)) =
        readPubkey sFc (legPtrAt fData 0 + Leg.marketOff) := by
      have h1 : readPubkey sFc (AccountView.keyPtr (b.slotPtr 1)) = liqMktK :=
        hW1.2.1.trans (S.facts 1 (by decide)).key
      have h2 : readPubkey sFc (legPtrAt fData 0 + Leg.marketOff) = liqMktK := by
        have : (Leg.read sFc (legPtrAt fData 0)).market = liqMktK := by
          rw [hCtxFc.rl]
          exact hL0Mkt
        simpa [Leg.read] using this
      rw [h1, h2]
    have hM1Own : readPubkey sFc (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey sFc b.progIdPtr := by
      rw [hW1.2.2.1, wall_progId_agree S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w]
      exact (S.facts 1 (by decide)).owned (by
        change liqMktF4.owner = liqPid
        rfl)
    have hM1Len : sFc.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
      rw [hW1.2.2.2, (S.facts 1 (by decide)).dataLen]
      change UInt64.ofNat liqMktF4.data.size = Market.size
      rw [hSzM]
      rfl
    have hM1Last : (Market.read sFc mData).lastOracleSlot = 1 := by
      rw [hCtxFc.rm]
      exact hMLast
    exact verifyLegMktFresh_arr0_fwd hFcPid hFcArr hFcNArr hFcTrS hFcTrC hFcArr0 hK1Eq hSlot1Ne0
      (verifyLegFreshAgainstMkt_gen_fwd (oiVal := 2_000_000) (rawB := 1_500_000) (expMm := 750_000)
        hM1Own hM1Len hM1Prop.1 hM1Last hM1Prop.2.1
        hM1Prop.2.2.1 hM1Prop.2.2.2.1 (by decide) hM1Prop.2.2.2.2.1 hM1Prop.2.2.2.2.2.1
        hM1Prop.2.2.2.2.2.2.1 hM1Prop.2.2.2.2.2.2.2
        (by rw [hCtxFc.rl]
            exact hL1Sd)
        (by rw [hCtxFc.rl]
            exact hL1Ek1)
        (by rw [hCtxFc.rl]
            exact hL1Bk)
        (by rw [hCtxFc.rl]
            exact hL1Rb)
        (by rw [hCtxFc.rl]
            exact hL1CMm)
        (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hFresh : checkAllLegsFreshLoop fData fc 2 0 false sFc = .ok () sFc := by
    have hTail : ∀ j : UInt64, 1 ≤ j → j.toNat < 8 →
        (Leg.read sFc (legPtrAt fData j)).active = 0 := by
      intro j hj1 hj8
      have hPre0 : Leg.read b.sPre (legPtrAt fData (UInt64.ofNat j.toNat)) = legAt liqPflF4.data j.toNat :=
        (legAt_eq_read_pre_gen b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP hj8).symm
      have hPre : Leg.read b.sPre (legPtrAt fData j) = legAt liqPflF4.data j.toNat := by
        rwa [UInt64.ofNat_toNat] at hPre0
      have hLo : STACK_MEM_HI.toNat ≤ fData.toNat := by
        have hI2 := b.slot_info (i := ⟨2, by decide⟩) rfl
        have hI2a : ACC_MEM_LO.toNat ≤ (b.slotPtr 2).toNat := hI2.1
        have hI2b : (b.slotPtr 2).toNat + 88 + (b.acct ⟨2, by decide⟩).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI2.2.1
        have h88 : ABI.accDataOffset.toNat = 88 := rfl
        have hDP2 : fData.toNat = (b.slotPtr 2).toNat + 88 := u64_add_toNat_noWrap (by omega)
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega
      have hj1Nat : 1 ≤ j.toNat := by
        have := UInt64.le_iff_toNat_le.mp hj1
        have : (1 : UInt64).toNat = 1 := rfl
        omega
      rw [wall_leg_ne0_eq hPf hLo hCtxFc.w j hj1Nat hj8, hPre]
      have hjNat : j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨
          j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by
        have := UInt64.le_iff_toNat_le.mp hj1
        have : (1 : UInt64).toNat = 1 := rfl
        omega
      rcases hjNat with h | h | h | h | h | h | h
      all_goals rw [h]
      · exact hL1
      · exact hL2
      · exact hL3
      · exact hL4
      · exact hL5
      · exact hL6
      · exact hL7
    exact freshLoop_one_fresh_fwd hFcNe0
      (by rw [hCtxFc.rl]
          exact hL1Sl1)
      (fun h => absurd h (by decide))
      hL0Ver hTail
  let sWd := sFc.writeU8 (mData + Market.statusOff) STATUS_WINDDOWN
  have hWdRd := Market.read_after_set_status mData STATUS_WINDDOWN sFc sWd
    (hPf.leg (i := 0) (by decide)).vm rfl
  have hCtxWd := hCtxFc.wM (hPf.leg (i := 0) (by decide)) (by decide) (by decide)
    (by rw [hWdRd.1, hCtxFc.rm]) hWdRd.2
  obtain ⟨sCl, hCl, hSpCl, hCtxCl⟩ := closeSingleLegSide_f04_fwd hPf hCtxWd hMOiL hMRawL
  have hRoomCl : StackRoom sCl 40 := by
    unfold StackRoom
    rw [hSpCl]
    have hSpWd : sWd.stackSp = sFc.stackSp := rfl
    rw [hSpWd, hSpFc]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hFcNat : fc.toNat = sSet.stackSp.toNat - 48 := by
      have h1 : mktArr.toNat = sSet.stackSp.toNat - 8 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
      have h2 : fc.toNat = mktArr.toNat - 40 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h40]
      omega
    change 40 ≤ fc.toNat ∧ fc.toNat ≤ STACK_MEM_HI.toNat
    omega
  have hActLegs1 : (Market.readBytes liqMktF4.data).activeLegs = 1 := by decide +kernel
  have hSf1F4 : SyncFits (debitLeg liqF4L1 1_500_000) liqF4MktPost liqF4H1 := by
    have hEq : debitLeg liqF4L1 1_500_000 = { liqF4L1 with rawBasis := 0, side := SIDE_FLAT } := by
      unfold debitLeg
      rw [hL1Rb]
      rfl
    rw [hEq]
    exact liqF4_sf1
  obtain ⟨sDeb, hDeb, _, hCtxDeb⟩ := debitLegRaw_fwd hPf (i := 0) (by decide) 2 1_500_000
    hCtxCl hRoomCl (fun _ => by
      change 1 ≤ (Market.readBytes liqMktF4.data).activeLegs.toNat
      rw [hActLegs1]
      decide) hSf1F4
  obtain ⟨sPost, hFree, hRel⟩ := freeLegIfEmpty_fwd hPf 0 (by decide) sDeb
  have hHandler : handleLiquidateDsl ACC_MEM_LO b.sPre = .ok () sPost := by
    unfold handleLiquidateDsl
    apply nStepOk hUnp
    dsimp (config := { zeta := false }) only
    apply nStepOk hNum
    apply nStepOk hMode
    apply nStepOk (require_succeeds _ _ b.sPre (by decide))
    apply nStepOk hReqQ
    apply nStepOk hStDsl
    apply nStepOk hCust
    apply nStepOk hClk
    apply nStepOk hOrac
    apply nStepOk hFind0
    apply nStepOk hReqMkt
    have gS0 : Leg.get_side (legPtrAt fData 0) sClk = .ok SIDE_LONG sClk := by
      change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).side sClk = _
      rw [hCtxClk.rl, hL0Side]
    have gR0 : Leg.get_rawBasis (legPtrAt fData 0) sClk = .ok 1_500_000 sClk := by
      change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).rawBasis sClk = _
      rw [hCtxClk.rl, hL0Raw]
    have gO0 : loadU64 mData (if (SIDE_LONG == SIDE_LONG) = true
        then Market.oiLongOff else Market.oiShortOff) sClk = .ok 2_000_000 sClk := by
      rw [ite_eq_left (by decide)]
      change SvmStep.ok (Market.read sClk mData).oiLong sClk = _
      rw [hCtxClk.rm, hMOiL]
    apply nStepOk gS0
    apply nStepOk gR0
    apply nStepOk (require_succeeds _ _ sClk (by decide))
    apply nStepOk gO0
    apply nStepOk (require_succeeds _ _ sClk (by decide))
    have hSet' : settleAndRefreshLeg dData mData fData 0 2 ((0 : UInt8) == 0) sClk = .ok 150_000 sSet := hSet
    apply nStepOk hSet'
    have gCapS : PortfolioHeader.get_capital fData sSet = .ok 0 sSet := by
      change SvmStep.ok (PortfolioHeader.read sSet fData).capital sSet = _
      rw [hCtxSet.rh, hH1Cap]
    have gLkS : Leg.get_lockedMm (legPtrAt fData 0) sSet = .ok 0 sSet := by
      change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).lockedMm sSet = _
      rw [hCtxSet.rl, hL1Lk]
    have gPnlS : Leg.get_posPnl (legPtrAt fData 0) sSet = .ok 0 sSet := by
      change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).posPnl sSet = _
      rw [hCtxSet.rl]
      exact congrArg (SvmStep.ok · sSet) (by decide +kernel : liqF4L1.posPnl = 0)
    apply nStepOk gCapS
    apply nStepOk gLkS
    apply nStepOk gPnlS
    apply nStepOk hAlloc8
    apply nStepOk hStMkt
    rw [ite_eq_right (by decide)]
    dsimp only
    rw [ite_eq_right (by decide)]
    apply nStepOk (rfl : (pure (0 : UInt64) : SolanaM UInt64) sFc1 = SvmStep.ok 0 sFc1)
    have hTc0 : (if UInt64.ofNat liq0Metas.length > 7 then UInt64.ofNat liq0Metas.length - 7
        else 0) = 0 := by decide
    rw [hTc0]
    apply nStepOk (rfl : (pure ((0 : UInt64), (0 : UInt64)) : SolanaM (Ptr × UInt64)) sFc1 =
      SvmStep.ok (0, 0) sFc1)
    apply nStepOk hAlloc40
    rw [hW5]
    apply nStepOk hFresh
    apply nStepOk (checkedAdd64_succeeds 0 0 sFc (by decide))
    rw [ite_eq_right (by decide)]
    apply nStepOk (require_succeeds _ _ sFc (by decide))
    have hRC : decide ((150_000 : UInt64) > 0) = true := by decide
    simp only [hRC, Bool.true_or, ↓reduceIte]
    have gMark : Market.get_markPrice mData sFc = .ok 10_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).markPrice sFc = _
      rw [hM1Prop.2.2.2.2.1]
    have gEff : sideEffQty mData SIDE_LONG 1_500_000 sFc = .ok 1_500_000 sFc := by
      unfold sideEffQty
      have g1 : loadU64 mData Market.oiLongOff sFc = .ok 2_000_000 sFc := by
        change SvmStep.ok (Market.read sFc mData).oiLong sFc = _
        rw [hM1Prop.2.2.1]
      have g2 : loadU64 mData Market.rawBasisLongOff sFc = .ok 2_000_000 sFc := by
        change SvmStep.ok (Market.read sFc mData).rawBasisLong sFc = _
        rw [hM1Prop.2.2.2.1]
      rw [ite_eq_left (by decide), bind_ok g1, ite_eq_left (by decide), bind_ok g2]
      rfl
    have gNot : Math.mulDiv64Ceil 1_500_000 10_000_000 POS_SCALE sFc = .ok 15_000_000 sFc := by
      unfold Math.mulDiv64Ceil
      have hMd : Math.mulDiv64 1_500_000 10_000_000 POS_SCALE sFc = .ok 15_000_000 sFc :=
        (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
      rw [bind_ok (require_succeeds _ _ sFc (by decide)), ite_eq_right (by decide),
        bind_ok hMd, ite_eq_left (by decide), ite_eq_left (by decide)]
      rfl
    have gFeeB : Market.get_liqFeeBps mData sFc = .ok 0 sFc := by
      change SvmStep.ok (Market.read sFc mData).liqFeeBps sFc = _
      rw [hCtxFc.rm]
      exact congrArg (SvmStep.ok · sFc) (by decide +kernel : liqMktF4AfterSettle.liqFeeBps = 0)
    have gMax : Math.mulDiv64 15_000_000 0 BPS_DEN sFc = .ok 0 sFc :=
      (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
    apply nStepOk gMark
    apply nStepOk gEff
    apply nStepOk gNot
    apply nStepOk gFeeB
    apply nStepOk gMax
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    have gSt : Market.get_status mData sFc = .ok STATUS_ACTIVE sFc := by
      change SvmStep.ok (Market.read sFc mData).status sFc = _
      rw [hCtxFc.rm]
      exact congrArg (SvmStep.ok · sFc) (by decide +kernel : liqMktF4AfterSettle.status = STATUS_ACTIVE)
    apply nStepOk gSt
    rw [ite_eq_right (by decide)]
    have gOiL : Market.get_oiLong mData sFc = .ok 2_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).oiLong sFc = _
      rw [hM1Prop.2.2.1]
    have gOiS : Market.get_oiShort mData sFc = .ok 1_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).oiShort sFc = _
      rw [hCtxFc.rm]
      exact congrArg (SvmStep.ok · sFc) hMOiS
    have gRL : Market.get_rawBasisLong mData sFc = .ok 2_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).rawBasisLong sFc = _
      rw [hM1Prop.2.2.2.1]
    have gRS : Market.get_rawBasisShort mData sFc = .ok 1_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).rawBasisShort sFc = _
      rw [hCtxFc.rm]
      exact congrArg (SvmStep.ok · sFc) hMRawS
    have hPropOi : proportionalOiForRawU64 1_500_000 2_000_000 2_000_000 sFc = .ok 1_500_000 sFc := by
      unfold proportionalOiForRawU64
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      rfl
    have hSubRL : (checkedSub64 2_000_000 1_500_000) sFc = .ok 500_000 sFc :=
      (checkedSub64_ok_iff ..).mpr ⟨by decide, rfl, by decide, rfl⟩
    have hSubRS : (checkedSub64 1_000_000 0) sFc = .ok 1_000_000 sFc :=
      (checkedSub64_ok_iff ..).mpr ⟨by decide, rfl, by decide, rfl⟩
    have hD1 : deriveAdlU64 0 500_000 sFc = .ok 0 sFc := by
      unfold deriveAdlU64
      rw [ite_eq_right (by decide)]
      exact (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
    have hD2 : deriveAdlU64 0 1_000_000 sFc = .ok 0 sFc := by
      unfold deriveAdlU64
      rw [ite_eq_right (by decide)]
      exact (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
    apply nStepOk gOiL
    apply nStepOk gOiS
    apply nStepOk gRL
    apply nStepOk gRS
    apply nStepOk hPropOi
    apply nStepOk hSubRL
    apply nStepOk hSubRS
    apply nStepOk hD1
    apply nStepOk hD2
    rw [ite_eq_left (by decide)]
    refine (bind_ok_iff ..).mpr ⟨(), sWd, rfl, ?_⟩
    rw [ite_eq_left (by decide)]
    apply nStepOk hCl
    apply nStepOk hDeb
    exact hFree
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx liqChainF4 liq0Metas [] (liquidateIx 0 0) liqPid) = .ok () sPost :=
    (dispatch_route_op12 S (by decide) rfl).trans hHandler
  have hPostMso : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) := by
    have hWallSub (x : Ptr) (hx : Wall dData mData fData (legPtrAt fData 0) x) :
        b.inDirtyDataSlots [0, 1, 2] x :=
      wall_sub_dirty b (by decide) rfl rfl rfl hSzD hSzM hSzP hPf
        (dirty := [0, 1, 2]) (by simp) (by simp) (by simp) hx
    have hDebMso : MemStackOr b.sPre sDeb (b.inDirtyDataSlots [0, 1, 2]) :=
      hCtxDeb.w.weaken fun _ hx => hWallSub _ hx
    have hRelMso : MemStackOr sDeb sPost (b.inDirtyDataSlots [0, 1, 2]) := fun x hx =>
      hRel.memory x fun hInL => hx (.inr ⟨⟨2, by decide⟩, by simp, rfl, by
        have hInP : inSpan fData PflOff.size x := leg_in_pfl hPf (by decide) hInL
        unfold inSpan at hInP
        unfold inSpanNat
        change fData.toNat ≤ x.toNat ∧
          x.toNat < fData.toNat + (liqPflF4.data.size + ABI.maxPermittedDataIncrease.toNat)
        rw [hSzP]
        omega⟩)
    exact hDebMso.trans_same hRelMso
  have hMktAgree : Market.read sPost mData = Market.read sDeb mData :=
    Market.read_eq_of_mem_agree hPf.vm fun x hx =>
      (hRel.memory x fun hInL =>
        not_inSpan_of_spansDisjoint hPf.mp (leg_in_pfl hPf (by decide) hInL) hx).symm
  have hMktPost : Market.read sPost mData = debitMkt liqF4MktPost liqF4L1 1_500_000 := by
    rw [hMktAgree, hCtxDeb.rm]
    rfl
  exact ⟨sPost, hDisp, hPostMso,
    by rw [hMktPost]
       decide +kernel,
    by rw [hMktPost]
       decide +kernel⟩

theorem liquidateMode0BankruptcySafetyNV_proved : LiquidateMode0BankruptcySafetyNV := by
  obtain ⟨sPostA, hDispA, hMsoA, hStA, hOiLA, hOiSA⟩ := liqA_exec liqA_setup
  obtain ⟨sPostF4, hDispF4, hMsoF4, hStF4, hOiLF4⟩ := liqF4_exec liqF4_setup
  have hOkA : coreOk liqChainA liqPid liqMetasA [] (liquidateIx 0 0) = true :=
    coreOk_true_iff_op12.mpr ⟨sPostA, hDispA⟩
  have hOkF4 : coreOk liqChainF4 liqPid liq0Metas [] (liquidateIx 0 0) = true :=
    coreOk_true_iff_op12.mpr ⟨sPostF4, hDispF4⟩
  have hComA : runCore liqChainA liqPid liqMetasA [] (liquidateIx 0 0) =
      commitTx liqChainA liqMetasA [] sPostA := by
    unfold runCore executeChainTxn
    dsimp only
    rw [hDispA]
  have hComF4 : runCore liqChainF4 liqPid liq0Metas [] (liquidateIx 0 0) =
      commitTx liqChainF4 liq0Metas [] sPostF4 := by
    unfold runCore executeChainTxn
    dsimp only
    rw [hDispF4]
  have hFrA : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ liqA_setup.slots.inDirtyDataSlots [0, 1, 2] x →
      ¬ liqA_setup.slots.inDirtySlots [5, 3] x → sPostA.mem x = liqA_setup.slots.sPre.mem x :=
    fun x hLo hN _ => hMsoA x fun hW => hW.elim (fun hSt => by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega) hN
  have hFrF4 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ liqF4_setup.slots.inDirtyDataSlots [0, 1, 2] x →
      ¬ liqF4_setup.slots.inDirtySlots [5, 3] x → sPostF4.mem x = liqF4_setup.slots.sPre.mem x :=
    fun x hLo hN _ => hMsoF4 x fun hW => hW.elim (fun hSt => by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega) hN
  obtain ⟨mA'rb, hMA'rb, _, hMA'1, _, _, hMA'8, _⟩ :=
    commit_slot_readback liqA_setup.slots (j := ⟨1, by decide⟩) rfl (by decide)
      (liqA_setup.metaWritable ⟨1, by decide⟩ rfl) liqA_vaultLive.1 (by decide +kernel) hFrA
  obtain ⟨mF4'rb, hMF4'rb, _, hMF4'1, _, _, hMF4'8, _⟩ :=
    commit_slot_readback liqF4_setup.slots (j := ⟨1, by decide⟩) rfl (by decide)
      (liqF4_setup.metaWritable ⟨1, by decide⟩ rfl) liqF4_vaultLive.1 (by decide +kernel) hFrF4
  obtain ⟨dexA, mktA, pflA, liqTokA, mintA, vaultA, tokA, restA, dA', mA', pA',
    hMsA, _, _, hDA', hVBalA, hSplA, _, hMA', _, hAdlA, _, _, hPA', _,
    ⟨jA, hjA8, hL0ActA, hL0MidA, _, _, _, _, hBufA, _, hInsA, _, hCapA, hRawA, hActA, _, hOthA⟩, _⟩ :=
    liquidateMode0BankruptcySafety_proved liqChainA liqPid liqMetasA [] (liquidateIx 0 0)
      liqA_setup liqA_vaultLive (by decide) (by decide) (by decide) (Or.inr (by decide)) hOkA
  have hEqA : dexA.key = liqDexK ∧ mktA.key = liqMktK ∧ pflA.key = liqPflK ∧
      liqTokA.key = liqDestK ∧ vaultA.key = liqVaultK := by
    simp only [liqMetasA, liquidateMetas] at hMsA
    obtain ⟨rfl, rfl, rfl, rfl, _, rfl, _, _⟩ := hMsA
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hKA0, hKA1, hKA2, hKA3, hKA5⟩ := hEqA
  have hDA0 : liqChainA.acctOrEmpty liqDexK = liqDexA := rfl
  have hMA0 : liqChainA.acctOrEmpty liqMktK = liqMktA := rfl
  have hPA0 : liqChainA.acctOrEmpty liqPflK = liqPflA := rfl
  rw [hKA0] at hDA' hVBalA hSplA
  rw [hDA0] at hVBalA hSplA
  rw [hKA1] at hMA' hL0MidA hBufA hInsA
  rw [hMA0] at hL0MidA hBufA hInsA
  rw [hKA2] at hPA' hL0ActA hL0MidA hBufA hOthA
  rw [hPA0] at hL0ActA hL0MidA hBufA hOthA
  rw [hKA3, hKA5] at hSplA
  have hMAEq : mA' = mA'rb := Option.some.inj (hMA'.symm.trans (hComA ▸ hMA'rb))
  have hStA' : (Market.readBytes mA'.data).status = STATUS_ACTIVE := by
    rw [hMAEq]
    change byteArrayRead mA'rb.data 4 = STATUS_ACTIVE
    rw [hMA'1 4 (by decide +kernel)]
    exact hStA
  have hOiLA' : (Market.readBytes mA'.data).oiLong = 2_000_000 := by
    rw [hMAEq]
    change byteArrayReadU64 mA'rb.data 208 = 2_000_000
    rw [hMA'8 208 (by decide +kernel)]
    exact hOiLA
  have hOiSA' : (Market.readBytes mA'.data).oiShort = 2_000_000 := by
    rw [hMAEq]
    change byteArrayReadU64 mA'rb.data 216 = 2_000_000
    rw [hMA'8 216 (by decide +kernel)]
    exact hOiSA
  have hFeeA0 : (Dex.readBytes liqDexA.data).vaultBalance - (Dex.readBytes dA'.data).vaultBalance = 0 := by
    have hV : (Dex.readBytes dA'.data).vaultBalance = (Dex.readBytes liqDexA.data).vaultBalance := hVBalA
    rw [hV, UInt64.sub_self]
  have hVA' : (runCore liqChainA liqPid liqMetasA [] (liquidateIx 0 0)).accts liqVaultK = some liqVaultA :=
    hSplA.2 hFeeA0 |>.1 liqVaultA rfl
  have hLtA' : (runCore liqChainA liqPid liqMetasA [] (liquidateIx 0 0)).accts liqDestK = some liq0DestAcct :=
    hSplA.2 hFeeA0 |>.2.1 liq0DestAcct rfl
  have hjA0 : jA = 0 := by
    have hML : MAX_LEGS.toNat = 8 := rfl
    have hCases : jA = 0 ∨ jA = 1 ∨ jA = 2 ∨ jA = 3 ∨ jA = 4 ∨ jA = 5 ∨ jA = 6 ∨ jA = 7 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hL0MidA (by decide +kernel)
    · exact absurd (by decide +kernel) hL0ActA
    · exact absurd (by decide +kernel) hL0ActA
    · exact absurd (by decide +kernel) hL0ActA
    · exact absurd (by decide +kernel) hL0ActA
    · exact absurd (by decide +kernel) hL0ActA
    · exact absurd (by decide +kernel) hL0ActA
  subst hjA0
  have hBufALt : (Market.readBytes mA'.data).buffer < (Market.readBytes liqMktA.data).buffer := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [hBufA]
    have hVal : (Market.readBytes liqMktA.data).buffer.toNat -
        Nat.min (Nat.min (liqRawLossNat (Market.readBytes liqMktA.data) (legAt liqPflA.data 0))
          (2 ^ 64 - 1) -
          ((PortfolioHeader.readBytes liqPflA.data).capital.toNat +
            (legAt liqPflA.data 0).lockedMm.toNat + (legAt liqPflA.data 0).posPnl.toNat))
        (Market.readBytes liqMktA.data).buffer.toNat < (Market.readBytes liqMktA.data).buffer.toNat := by
      decide +kernel
    exact hVal
  have hInsAEq : (Market.readBytes mA'.data).insurance = (Market.readBytes liqMktA.data).insurance :=
    hInsA (by decide +kernel)
  have hOiLA'Pos : 0 < (Market.readBytes mA'.data).oiLong := by
    rw [hOiLA']
    decide
  have hOiSA'Pos : 0 < (Market.readBytes mA'.data).oiShort := by
    rw [hOiSA']
    decide
  have hAdlABnd := hAdlA hStA' ⟨hOiLA'Pos, hOiSA'Pos⟩
  obtain ⟨dexF, mktF, pflF, _, _, _, _, _, dF4', mF4', pF4',
    hMsF, _, _, hDF4', _, _, _, hMF4', _, _, _, _, hPF4', _,
    ⟨jF, hjF8, hL0ActF, _, _, _, _, _, hBufF, _, _, _, _, hRawF, _, _, _⟩, _⟩ :=
    liquidateMode0BankruptcySafety_proved liqChainF4 liqPid liq0Metas [] (liquidateIx 0 0)
      liqF4_setup liqF4_vaultLive (by decide) (by decide) (by decide) (Or.inr (by decide)) hOkF4
  have hEqF : dexF.key = liqDexK ∧ mktF.key = liqMktK ∧ pflF.key = liqPflK := by
    simp only [liq0Metas, liquidateMetas] at hMsF
    obtain ⟨rfl, rfl, rfl, _⟩ := hMsF
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hKF0, hKF1, hKF2⟩ := hEqF
  have hMF0 : liqChainF4.acctOrEmpty liqMktK = liqMktF4 := rfl
  have hPF0 : liqChainF4.acctOrEmpty liqPflK = liqPflF4 := rfl
  rw [hKF0] at hDF4'
  rw [hKF1] at hMF4' hBufF
  rw [hMF0] at hBufF
  rw [hKF2] at hPF4' hL0ActF hBufF
  rw [hPF0] at hL0ActF hBufF
  have hMF4Eq : mF4' = mF4'rb := Option.some.inj (hMF4'.symm.trans (hComF4 ▸ hMF4'rb))
  have hStF4' : (Market.readBytes mF4'.data).status = STATUS_WINDDOWN := by
    rw [hMF4Eq]
    change byteArrayRead mF4'rb.data 4 = STATUS_WINDDOWN
    rw [hMF4'1 4 (by decide +kernel)]
    exact hStF4
  have hOiLF4' : (Market.readBytes mF4'.data).oiLong = 500_000 := by
    rw [hMF4Eq]
    change byteArrayReadU64 mF4'rb.data 208 = 500_000
    rw [hMF4'8 208 (by decide +kernel)]
    exact hOiLF4
  have hjF0 : jF = 0 := by
    have hML : MAX_LEGS.toNat = 8 := rfl
    have hCases : jF = 0 ∨ jF = 1 ∨ jF = 2 ∨ jF = 3 ∨ jF = 4 ∨ jF = 5 ∨ jF = 6 ∨ jF = 7 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals exact absurd (by decide +kernel) hL0ActF
  subst hjF0
  have hBufF4Pos : 0 < (Market.readBytes mF4'.data).buffer := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [hBufF]
    have hVal : (Market.readBytes liqMktF4.data).buffer.toNat -
        Nat.min (Nat.min (liqRawLossNat (Market.readBytes liqMktF4.data) (legAt liqPflF4.data 0))
          (2 ^ 64 - 1) -
          ((PortfolioHeader.readBytes liqPflF4.data).capital.toNat +
            (legAt liqPflF4.data 0).lockedMm.toNat + (legAt liqPflF4.data 0).posPnl.toNat))
        (Market.readBytes liqMktF4.data).buffer.toNat = 350_000 := by decide +kernel
    change 0 < (Market.readBytes liqMktF4.data).buffer.toNat - _
    rw [hVal]
    decide
  have hOiALt : (Market.readBytes mA'.data).oiLong < (Market.readBytes liqMktA.data).oiLong := by
    rw [hOiLA']
    decide +kernel
  have hOiF4Lt : (Market.readBytes mF4'.data).oiLong < (Market.readBytes liqMktF4.data).oiLong := by
    rw [hOiLF4']
    decide +kernel
  exact ⟨liqChainA, liqChainF4, liqPid, liqDexK, liqMktK, liqMkt2K, liqPflK, liqDestK, liqMintK,
    liqVaultK, liqDexA, liqMktA, liqPflA, liqVaultA, liq0DestAcct, dA', mA', pA', liqVaultA,
    liq0DestAcct, liqMktF4, dF4', mF4', pF4',
    liqA_setup, liqA_vaultLive, by decide, rfl, rfl, rfl, rfl, rfl, liqDexA_solvent,
    by decide +kernel, hOkA, hDA', hMA', hPA', hVA', hLtA', hVBalA, rfl, rfl,
    hStA', hOiALt, hBufALt, hInsAEq, hAdlABnd.1, hAdlABnd.2,
    hCapA, hRawA, hActA, hOthA 1 (by decide) (by decide),
    liqF4_setup, liqF4_vaultLive, rfl, by decide +kernel, hOkF4, hDF4', hMF4', hPF4',
    hStF4', hBufF4Pos, hOiF4Lt, hRawF⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
