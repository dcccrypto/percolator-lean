import Percolator.Core.Proofs.LiquidateDslNVMode0Helpers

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
   debitLegRaw_fwd findLegLoop_fwd debitLeg debitMkt clock_eq leg_in_pfl so64 soSp)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Mode 0 H2 Arm A (`cA`: Proportional-ADL Active + Buffer-First + Multi-Leg Victim) -/

private theorem mode0_prop_adl_write_fwd {d m p : Ptr} (pf : PFrame d m p)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L) (hRS : M.rawBasisShort = 4_000_000) :
    let M' : Market := { M with
      oiLong := 2_000_000, oiShort := 2_000_000, rawBasisLong := 2_000_000,
      adlLong := ADL_ONE, adlShort := 500_000_000 }
    ∃ sProp,
      (∀ {α : Type} (k : SolanaM α),
        (do
          Market.set_oiLong m 2_000_000
          Market.set_oiShort m 2_000_000
          Market.set_rawBasisLong m 2_000_000
          Market.set_rawBasisShort m 4_000_000
          Market.set_adlLong m (← deriveAdlU64 2_000_000 2_000_000)
          Market.set_adlShort m (← deriveAdlU64 2_000_000 4_000_000)
          k) s = k sProp) ∧
      sProp.stackSp = s.stackSp ∧ Ctx s0 sProp d m p (legPtrAt p 0) D M' H L := by
  have f := pf.leg (i := 0) (by decide)
  let s1 := s.writeU64 (m + Market.oiLongOff) 2_000_000
  have h1 := Market.read_after_set_oiLong m 2_000_000 s s1 f.vm rfl
  have c1 := c.wM f (by decide) (by decide) (by rw [h1.1, c.rm]) h1.2
  let s2 := s1.writeU64 (m + Market.oiShortOff) 2_000_000
  have h2 := Market.read_after_set_oiShort m 2_000_000 s1 s2 f.vm rfl
  have c2 := c1.wM f (by decide) (by decide) (by rw [h2.1, c1.rm]) h2.2
  let s3 := s2.writeU64 (m + Market.rawBasisLongOff) 2_000_000
  have h3 := Market.read_after_set_rawBasisLong m 2_000_000 s2 s3 f.vm rfl
  have c3 := c2.wM f (by decide) (by decide) (by rw [h3.1, c2.rm]) h3.2
  let s4 := s3.writeU64 (m + Market.rawBasisShortOff) 4_000_000
  have h4 := Market.read_after_set_rawBasisShort m 4_000_000 s3 s4 f.vm rfl
  have hM4Eq : Market.read s4 m =
      ({ M with oiLong := 2_000_000, oiShort := 2_000_000, rawBasisLong := 2_000_000 } : Market) := by
    rw [h4.1, c3.rm]
    cases M
    dsimp only at hRS
    subst hRS
    rfl
  have c4 := c3.wM f (by decide) (by decide) hM4Eq h4.2
  let s5 := s4.writeU64 (m + Market.adlLongOff) ADL_ONE
  have h5 := Market.read_after_set_adlLong m ADL_ONE s4 s5 f.vm rfl
  have c5 := c4.wM f (by decide) (by decide) (by rw [h5.1, c4.rm]) h5.2
  let s6 := s5.writeU64 (m + Market.adlShortOff) 500_000_000
  have h6 := Market.read_after_set_adlShort m 500_000_000 s5 s6 f.vm rfl
  have c6 := c5.wM f (by decide) (by decide) (by rw [h6.1, c5.rm]) h6.2
  have hAdlL : deriveAdlU64 2_000_000 2_000_000 s4 = .ok ADL_ONE s4 := by
    unfold deriveAdlU64
    rw [ite_eq_left (by decide)]
    rfl
  have hAdlS : deriveAdlU64 2_000_000 4_000_000 s5 = .ok 500_000_000 s5 := by
    unfold deriveAdlU64
    rw [ite_eq_right (by decide)]
    exact (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
  have hRun : ∀ {α : Type} (k : SolanaM α),
      (do
        Market.set_oiLong m 2_000_000
        Market.set_oiShort m 2_000_000
        Market.set_rawBasisLong m 2_000_000
        Market.set_rawBasisShort m 4_000_000
        Market.set_adlLong m (← deriveAdlU64 2_000_000 2_000_000)
        Market.set_adlShort m (← deriveAdlU64 2_000_000 4_000_000)
        k) s = k s6 := by
    intro α k
    have hW1 : Market.set_oiLong m 2_000_000 s = .ok () s1 := rfl
    have hW2 : Market.set_oiShort m 2_000_000 s1 = .ok () s2 := rfl
    have hW3 : Market.set_rawBasisLong m 2_000_000 s2 = .ok () s3 := rfl
    have hW4 : Market.set_rawBasisShort m 4_000_000 s3 = .ok () s4 := rfl
    have hW5 : Market.set_adlLong m ADL_ONE s4 = .ok () s5 := rfl
    have hW6 : Market.set_adlShort m 500_000_000 s5 = .ok () s6 := rfl
    rw [bind_ok hW1, bind_ok hW2, bind_ok hW3, bind_ok hW4, bind_ok hAdlL, bind_ok hW5,
      bind_ok hAdlS, bind_ok hW6]
  exact ⟨s6, hRun, rfl, c6⟩

theorem liqA_exec
    (S : LocalTxSetup liqChainA liqMetasA [] (liquidateIx 0 0) liqPid) :
    let b := S.slots
    let mData := b.dataPtr 1
    ∃ sPost,
      Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx liqChainA liqMetasA [] (liquidateIx 0 0) liqPid) = .ok () sPost ∧
      MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) ∧
      (Market.read sPost mData).status = STATUS_ACTIVE ∧
      (Market.read sPost mData).oiLong = 2_000_000 ∧
      (Market.read sPost mData).oiShort = 2_000_000 := by
  let b := S.slots
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  obtain ⟨hSzD, hSzM, hSzP, hDMag, hDMint, hDVault, hDTBuf, hDTRes, hMMag, hMDex, hMStat,
    hMId, hMLast, hMStale, hMBuf, hMFr, hMKL, hMOiL, hMOiS, hMRawL, hMRawS, hPMag, hPDex,
    hPCap, hL0Act, hL0Side, hL0Id, hL0Mkt, hL0Raw, hL0Ek, hL0Pnl, hL0Lock,
    hL1Act, hL1Side, hL1Mkt, hL1Raw, hL1Ek, hL1Mm, _, hL1Slot,
    hL2, hL3, hL4, hL5, hL6, hL7⟩ := liqA_data_props
  obtain ⟨hM2Sz, hM2Mag, _, _, hM2Mark, _, hM2Im, hM2Mm, hM2Min,
    hM2OiL, hM2RawL, hM2KL⟩ := liqMkt2_props
  obtain ⟨hL1CMm, _, hL1Lk, hL1Rb, hL1Sd, hL1Ek1, hL1Sl1, hL1Bk, hH1Cap⟩ := liqA_sync_props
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
  have hRdM0 : Market.read b.sPre mData = Market.readBytes liqMktA.data :=
    (Market.readBytes_eq_read_pre b (rfl : b.nonDup ⟨1, by decide⟩ = true) (by
      change Market.size.toNat ≤ liqMktA.data.size
      omega)).symm
  have hRdH0 : PortfolioHeader.read b.sPre fData = PortfolioHeader.readBytes liqPflA.data :=
    (PortfolioHeader.readBytes_eq_read_pre b (rfl : b.nonDup ⟨2, by decide⟩ = true) (by
      change PortfolioHeader.size.toNat ≤ liqPflA.data.size
      have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
      omega)).symm
  have hRdL0 : Leg.read b.sPre (legPtrAt fData 0) = legAt liqPflA.data 0 :=
    (legAt_eq_read_pre_gen b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP (by decide : 0 < 8)).symm
  have hCtx0 : Ctx b.sPre b.sPre dData mData fData (legPtrAt fData 0)
      (Dex.readBytes liqDexA.data) (Market.readBytes liqMktA.data)
      liqAH0 (legAt liqPflA.data 0) :=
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
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpClkVal : sClk.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
    have hPreSp : b.sPre.stackSp = STACK_MEM_HI := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [hSpClk, hPreSp, UInt64.toNat_sub_of_le _ _ (by decide), h40]
  have hRoomClk : StackRoom sClk 200 := ⟨by omega, by omega⟩
  have hM0Real : (Market.readBytes liqMktA.data).realizedPool = 0 := by decide +kernel
  have hM0Bad : (Market.readBytes liqMktA.data).cumBadDebtPaid = 0 := by decide +kernel
  obtain ⟨sSet, hSet, hStepSet, hCtxSet0⟩ :=
    settle_mode0_buf_fwd hPf hCtxClk (hRoomClk.mono (by decide)) (Or.inl ⟨rfl, rfl⟩)
      hMStat hMBuf hMFr hDTBuf hDTRes hM0Real hM0Bad hMKL hL0Side hL0Raw hL0Ek hL0Pnl hPCap hL0Lock
      liqA_sf0
  have hCtxSet : Ctx b.sPre sSet dData mData fData (legPtrAt fData 0)
      ({ Dex.readBytes liqDexA.data with totalBuffer := 300_000, totalResidual := 200_000 } : Dex)
      liqMktAAfterSettle liqAH1 liqAL1 := by
    have hSub : (500_000 : UInt64) - 200_000 = 300_000 := by decide
    rw [hSub] at hCtxSet0
    exact hCtxSet0
  have hSpSetGe : sSet.stackSp.toNat ≥ 600 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hStepSet.1
    have h2 := hStepSet.2
    omega
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  obtain ⟨sFc1, sFc, hAlloc8, hStMkt, hAlloc40, hW5, hFc1Mso, hFcMso, hSpFc, hFcNe0, _,
      hFcPid, hFcArr, hFcNArr, hFcTrS, hFcTrC, hFcArr0⟩ :=
    setup_fresh_stack_opaque sSet (b.slotPtr 1) b.progIdPtr (b.slotPtr 7) 1 hSpSetGe
  have hCtxFc1 := hCtxSet.stackOnly (hPf.leg (i := 0) (by decide)) hFc1Mso
  have hCtxFc := hCtxSet.stackOnly (hPf.leg (i := 0) (by decide)) hFcMso
  have hNext6 : AccountView.nextCursor (b.slotPtr 6) sFc1 = .ok (b.slotPtr 7) sFc1 :=
    wall_nextCursor_eq S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc1.w ⟨6, by decide⟩ rfl
  have hM1Prop :
      (Market.read sFc mData).magic = MAGIC_MARKET ∧
      (Market.read sFc mData).kLong = K_ZERO ∧
      (Market.read sFc mData).oiLong = 4_000_000 ∧
      (Market.read sFc mData).rawBasisLong = 4_000_000 ∧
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
  have hSlot7Ne0 : b.slotPtr 7 ≠ 0 := by
    intro e
    have h1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 7).toNat := (b.slot_info (i := ⟨7, by decide⟩) rfl).1
    have h2 : (b.slotPtr 7).toNat = 0 := by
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
        change liqMktA.owner = liqPid
        rfl)
    have hM1Len : sFc.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
      rw [hW1.2.2.2, (S.facts 1 (by decide)).dataLen]
      change UInt64.ofNat liqMktA.data.size = Market.size
      rw [hSzM]
      rfl
    have hM1Last : (Market.read sFc mData).lastOracleSlot = 1 := by
      rw [hCtxFc.rm]
      exact hMLast
    exact verifyLegMktFresh_arr0_fwd hFcPid hFcArr hFcNArr hFcTrS hFcTrC hFcArr0 hK1Eq hSlot1Ne0
      (verifyLegFreshAgainstMkt_gen_fwd (oiVal := 4_000_000) (rawB := 2_000_000) (expMm := 1_000_000)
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
        (Or.inl ⟨rfl, rfl⟩))
  have hLegOther (j : UInt64) (hj1 : 1 ≤ j.toNat) (hj8 : j.toNat < 8) :
      Leg.read sFc (legPtrAt fData j) = legAt liqPflA.data j.toNat := by
    have hPre0 : Leg.read b.sPre (legPtrAt fData (UInt64.ofNat j.toNat)) = legAt liqPflA.data j.toNat :=
      (legAt_eq_read_pre_gen b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP hj8).symm
    have hPre : Leg.read b.sPre (legPtrAt fData j) = legAt liqPflA.data j.toNat := by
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
    exact (wall_leg_ne0_eq hPf hLo hCtxFc.w j hj1 hj8).trans hPre
  have hL1Rd : Leg.read sFc (legPtrAt fData 1) = legAt liqPflA.data 1 :=
    hLegOther 1 (by decide) (by decide)
  have hM2Rd : Market.read sFc (AccountView.dataPtr (b.slotPtr 7)) =
      Market.readBytes liqMkt2Acct.data := by
    have hPre : Market.read b.sPre (b.dataPtr 7) = Market.readBytes liqMkt2Acct.data :=
      (Market.readBytes_eq_read_pre b (rfl : b.nonDup ⟨7, by decide⟩ = true) (by
        change Market.size.toNat ≤ liqMkt2Acct.data.size
        omega)).symm
    have hI7 := b.slot_info (i := ⟨7, by decide⟩) rfl
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hI7a : ACC_MEM_LO.toNat ≤ (b.slotPtr 7).toNat := hI7.1
    have hI7b : (b.slotPtr 7).toNat + 88 + (b.acct ⟨7, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI7.2.1
    have hDP7 : (b.dataPtr 7).toNat = (b.slotPtr 7).toNat + 88 :=
      u64_add_toNat_noWrap (by omega)
    have hVM2 : SpanValid (b.dataPtr 7) Market.size := by
      have : (b.acct ⟨7, by decide⟩).data.size = Market.size.toNat := hM2Sz
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      exact ⟨by omega, by omega⟩
    have hAgree : Market.read sFc (b.dataPtr 7) = Market.read b.sPre (b.dataPtr 7) :=
      Market.read_eq_of_mem_agree hVM2 fun x hx => (hCtxFc.w x fun hW => hW.elim
        (fun hSt => by
          have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          unfold inSpan at hx
          have hSt' : x.toNat < STACK_MEM_HI.toNat := hSt
          omega)
        (fun hWl => by
          have hD012 := wall_sub_dirty b (by decide) rfl rfl rfl hSzD hSzM hSzP hPf
            (dirty := [0, 1, 2]) (by simp) (by simp) (by simp) hWl
          obtain ⟨j, hjM, hNdJ, hjIn⟩ := hD012
          have hIJ := b.slot_info (i := j) hNdJ
          have hIJb : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hIJ.2.1
          have hDPJ : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
            u64_add_toNat_noWrap (by omega)
          have hIn7 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs liqChainA liqMetasA []) 7)
              (liqChainA.acctOrEmpty (liqMetasA[7]'(by decide)).key).data.size x := by
            have hEqS : accPtr ACC_MEM_LO (txAccSpecs liqChainA liqMetasA []) 7 = b.slotPtr 7 := rfl
            have hEqSz : (liqChainA.acctOrEmpty (liqMetasA[7]'(by decide)).key).data.size =
                Market.size.toNat := hM2Sz
            unfold inSlotFull inSpanNat
            rw [hEqS, hEqSz]
            unfold inSpan at hx
            omega
          have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs liqChainA liqMetasA []) j.val)
              (liqChainA.acctOrEmpty (liqMetasA[j.val]'j.isLt).key).data.size x := by
            have hEqS : accPtr ACC_MEM_LO (txAccSpecs liqChainA liqMetasA []) j.val = b.slotPtr j.val := rfl
            have hEqSz : (liqChainA.acctOrEmpty (liqMetasA[j.val]'j.isLt).key).data.size =
                (b.acct j).data.size := rfl
            unfold inSlotFull inSpanNat
            rw [hEqS, hEqSz]
            unfold inSpanNat at hjIn
            omega
          have hNe : j.val ≠ 7 := by
            intro e
            simp [e] at hjM
          exact inSlotFull_disjoint_of_ne liqChainA liqMetasA [] (liquidateIx 0 0) liqPid b.hB
            j.isLt (by decide) hNe (b.hNonDup j hNdJ) (b.hNonDup ⟨7, by decide⟩ rfl) hIn7 hInJ)).symm
    exact hAgree.trans hPre
  have hL1Ver : verifyLegMktFresh fData (legPtrAt fData 1) fc 2 false sFc = .ok () sFc := by
    have hW1 := wall_slot_key_owner_len S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w
      ⟨1, by decide⟩ rfl
    have hW7 := wall_slot_key_owner_len S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w
      ⟨7, by decide⟩ rfl
    have hM0Ne : readPubkey sFc (AccountView.keyPtr (b.slotPtr 1)) ≠
        readPubkey sFc (legPtrAt fData 1 + Leg.marketOff) := by
      have h1 : readPubkey sFc (AccountView.keyPtr (b.slotPtr 1)) = liqMktK :=
        hW1.2.1.trans (S.facts 1 (by decide)).key
      have h2 : readPubkey sFc (legPtrAt fData 1 + Leg.marketOff) = liqMkt2K := by
        have := (congrArg Leg.market hL1Rd).trans hL1Mkt
        simpa [Leg.read] using this
      rw [h1, h2]
      decide
    have hTrND : sFc.readU8 (b.slotPtr 7) = ABI.nonDupMarker :=
      hW7.1.trans (S.facts 7 (by decide)).marker
    have hTrKey : readPubkey sFc (AccountView.keyPtr (b.slotPtr 7)) =
        readPubkey sFc (legPtrAt fData 1 + Leg.marketOff) := by
      have h1 : readPubkey sFc (AccountView.keyPtr (b.slotPtr 7)) = liqMkt2K :=
        hW7.2.1.trans (S.facts 7 (by decide)).key
      have h2 : readPubkey sFc (legPtrAt fData 1 + Leg.marketOff) = liqMkt2K := by
        have := (congrArg Leg.market hL1Rd).trans hL1Mkt
        simpa [Leg.read] using this
      rw [h1, h2]
    have hTrOwn : readPubkey sFc (AccountView.ownerPtr (b.slotPtr 7)) =
        readPubkey sFc b.progIdPtr := by
      rw [hW7.2.2.1, wall_progId_agree S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w]
      exact (S.facts 7 (by decide)).owned (by
        change liqMkt2Acct.owner = liqPid
        rfl)
    have hTrLen : sFc.readU64 (b.slotPtr 7 + ABI.accDataLenOffset) = Market.size := by
      rw [hW7.2.2.2, (S.facts 7 (by decide)).dataLen]
      change UInt64.ofNat liqMkt2Acct.data.size = Market.size
      rw [hM2Sz]
      rfl
    have hL1Bk0 : (legAt liqPflA.data 1).bankruptMark = 0 := by decide +kernel
    have hM2Last : (Market.readBytes liqMkt2Acct.data).lastOracleSlot = 1 := liqMkt2_props.2.2.2.2.2.1
    exact verifyLegMktFresh_trail0_fwd hFcPid hFcArr hFcNArr hFcTrS hFcTrC hFcArr0 hM0Ne
      hTrND hTrKey hSlot7Ne0
      (verifyLegFreshAgainstMkt_gen_fwd (oiVal := 2_000_000) (rawB := 500_000) (expMm := 250_000)
        hTrOwn hTrLen
        (by rw [hM2Rd]
            exact hM2Mag)
        (by rw [hM2Rd]
            exact hM2Last)
        (by rw [hM2Rd]
            exact hM2KL)
        (by rw [hM2Rd]
            exact hM2OiL)
        (by rw [hM2Rd]
            exact hM2RawL)
        (by decide)
        (by rw [hM2Rd]
            exact hM2Mark)
        (by rw [hM2Rd]
            exact hM2Mm)
        (by rw [hM2Rd]
            exact hM2Im)
        (by rw [hM2Rd]
            exact hM2Min)
        (by rw [hL1Rd]
            exact hL1Side)
        (by rw [hL1Rd]
            exact hL1Ek)
        (by rw [hL1Rd]
            exact hL1Bk0)
        (by rw [hL1Rd]
            exact hL1Raw)
        (by rw [hL1Rd]
            exact hL1Mm)
        (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hFresh : checkAllLegsFreshLoop fData fc 2 0 false sFc = .ok () sFc :=
    freshLoop_two_fresh_fwd hFcNe0
      (by rw [hCtxFc.rl]
          exact hL0Act)
      (hCtxFc.rl ▸ hL1Sd) (hCtxFc.rl ▸ hL1Sl1) hL0Ver
      (hL1Rd ▸ hL1Act) (hL1Rd ▸ hL1Side) (hL1Rd ▸ hL1Slot) hL1Ver
      (fun j hj2 hj8 => by
        rw [hLegOther j (by
          have : (2 : UInt64).toNat = 2 := rfl
          have := UInt64.le_iff_toNat_le.mp hj2
          omega) hj8]
        have hjNat : j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨
            j.toNat = 6 ∨ j.toNat = 7 := by
          have := UInt64.le_iff_toNat_le.mp hj2
          have : (2 : UInt64).toNat = 2 := rfl
          omega
        rcases hjNat with h | h | h | h | h | h
        all_goals rw [h]
        · exact hL2
        · exact hL3
        · exact hL4
        · exact hL5
        · exact hL6
        · exact hL7)
  obtain ⟨sProp, hPropWr, hSpProp, hCtxProp⟩ := mode0_prop_adl_write_fwd hPf hCtxFc hMRawS
  have hRoomProp : StackRoom sProp 40 := by
    unfold StackRoom
    rw [hSpProp, hSpFc]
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
  have hActLegs1 : (Market.readBytes liqMktA.data).activeLegs = 1 := by decide +kernel
  have hSf1A : SyncFits (debitLeg liqAL1 2_000_000) liqAMktPost liqAH1 := by
    have hEq : debitLeg liqAL1 2_000_000 = { liqAL1 with rawBasis := 0, side := SIDE_FLAT } := by
      unfold debitLeg
      rw [hL1Rb]
      rfl
    rw [hEq]
    exact liqA_sf1
  obtain ⟨sDeb, hDeb, _, hCtxDeb⟩ := debitLegRaw_fwd hPf (i := 0) (by decide) 2 2_000_000
    hCtxProp hRoomProp (fun _ => by
      change 1 ≤ (Market.readBytes liqMktA.data).activeLegs.toNat
      rw [hActLegs1]
      decide) hSf1A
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
    have gR0 : Leg.get_rawBasis (legPtrAt fData 0) sClk = .ok 2_000_000 sClk := by
      change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).rawBasis sClk = _
      rw [hCtxClk.rl, hL0Raw]
    have gO0 : loadU64 mData (if (SIDE_LONG == SIDE_LONG) = true
        then Market.oiLongOff else Market.oiShortOff) sClk = .ok 4_000_000 sClk := by
      rw [ite_eq_left (by decide)]
      change SvmStep.ok (Market.read sClk mData).oiLong sClk = _
      rw [hCtxClk.rm, hMOiL]
    apply nStepOk gS0
    apply nStepOk gR0
    apply nStepOk (require_succeeds _ _ sClk (by decide))
    apply nStepOk gO0
    apply nStepOk (require_succeeds _ _ sClk (by decide))
    have hSet' : settleAndRefreshLeg dData mData fData 0 2 ((0 : UInt8) == 0) sClk = .ok 200_000 sSet := hSet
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
      exact congrArg (SvmStep.ok · sSet) (by decide +kernel : liqAL1.posPnl = 0)
    apply nStepOk gCapS
    apply nStepOk gLkS
    apply nStepOk gPnlS
    apply nStepOk hAlloc8
    apply nStepOk hStMkt
    rw [ite_eq_right (by decide)]
    dsimp only
    rw [ite_eq_left (by decide)]
    apply nStepOk hNext6
    have hTc1 : (if UInt64.ofNat liqMetasA.length > 7
        then UInt64.ofNat liqMetasA.length - 7 else 0) = 1 := by decide
    rw [hTc1]
    apply nStepOk (rfl : (pure (b.slotPtr 7, (1 : UInt64)) : SolanaM (Ptr × UInt64)) sFc1 =
      SvmStep.ok (b.slotPtr 7, 1) sFc1)
    apply nStepOk hAlloc40
    rw [hW5]
    apply nStepOk hFresh
    apply nStepOk (checkedAdd64_succeeds 0 0 sFc (by decide))
    rw [ite_eq_right (by decide)]
    apply nStepOk (require_succeeds _ _ sFc (by decide))
    have hRC : decide ((200_000 : UInt64) > 0) = true := by decide
    simp only [hRC, Bool.true_or, ↓reduceIte]
    have gMark : Market.get_markPrice mData sFc = .ok 10_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).markPrice sFc = _
      rw [hM1Prop.2.2.2.2.1]
    have gEff : sideEffQty mData SIDE_LONG 2_000_000 sFc = .ok 2_000_000 sFc := by
      unfold sideEffQty
      have g1 : loadU64 mData Market.oiLongOff sFc = .ok 4_000_000 sFc := by
        change SvmStep.ok (Market.read sFc mData).oiLong sFc = _
        rw [hM1Prop.2.2.1]
      have g2 : loadU64 mData Market.rawBasisLongOff sFc = .ok 4_000_000 sFc := by
        change SvmStep.ok (Market.read sFc mData).rawBasisLong sFc = _
        rw [hM1Prop.2.2.2.1]
      rw [ite_eq_left (by decide), bind_ok g1, ite_eq_left (by decide), bind_ok g2]
      rfl
    have gNot : Math.mulDiv64Ceil 2_000_000 10_000_000 POS_SCALE sFc = .ok 20_000_000 sFc := by
      unfold Math.mulDiv64Ceil
      have hMd : Math.mulDiv64 2_000_000 10_000_000 POS_SCALE sFc = .ok 20_000_000 sFc :=
        (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
      rw [bind_ok (require_succeeds _ _ sFc (by decide)), ite_eq_right (by decide),
        bind_ok hMd, ite_eq_left (by decide), ite_eq_left (by decide)]
      rfl
    have gFeeB : Market.get_liqFeeBps mData sFc = .ok 0 sFc := by
      change SvmStep.ok (Market.read sFc mData).liqFeeBps sFc = _
      rw [hCtxFc.rm]
      exact congrArg (SvmStep.ok · sFc) (by decide +kernel : liqMktAAfterSettle.liqFeeBps = 0)
    have gMax : Math.mulDiv64 20_000_000 0 BPS_DEN sFc = .ok 0 sFc :=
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
      exact congrArg (SvmStep.ok · sFc) (by decide +kernel : liqMktAAfterSettle.status = STATUS_ACTIVE)
    apply nStepOk gSt
    rw [ite_eq_right (by decide)]
    have gOiL : Market.get_oiLong mData sFc = .ok 4_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).oiLong sFc = _
      rw [hM1Prop.2.2.1]
    have gOiS : Market.get_oiShort mData sFc = .ok 4_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).oiShort sFc = _
      rw [hCtxFc.rm]
      exact congrArg (SvmStep.ok · sFc) hMOiS
    have gRL : Market.get_rawBasisLong mData sFc = .ok 4_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).rawBasisLong sFc = _
      rw [hM1Prop.2.2.2.1]
    have gRS : Market.get_rawBasisShort mData sFc = .ok 4_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).rawBasisShort sFc = _
      rw [hCtxFc.rm]
      exact congrArg (SvmStep.ok · sFc) hMRawS
    have hPropOi : proportionalOiForRawU64 2_000_000 4_000_000 4_000_000 sFc = .ok 2_000_000 sFc := by
      unfold proportionalOiForRawU64
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      rfl
    have hSubRL : (checkedSub64 4_000_000 2_000_000) sFc = .ok 2_000_000 sFc :=
      (checkedSub64_ok_iff ..).mpr ⟨by decide, rfl, by decide, rfl⟩
    have hSubRS : (checkedSub64 4_000_000 0) sFc = .ok 4_000_000 sFc :=
      (checkedSub64_ok_iff ..).mpr ⟨by decide, rfl, by decide, rfl⟩
    have hD1 : deriveAdlU64 2_000_000 2_000_000 sFc = .ok ADL_ONE sFc := by
      unfold deriveAdlU64
      rw [ite_eq_left (by decide)]
      rfl
    have hD2 : deriveAdlU64 2_000_000 4_000_000 sFc = .ok 500_000_000 sFc := by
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
    rw [ite_eq_right (by decide)]
    apply nStepOk (require_succeeds _ _ sFc (by decide))
    have hNL : ¬ ((4_000_000 : UInt64) < 4_000_000) := by decide
    have hL : (2_000_000 : UInt64) < 4_000_000 := by decide
    have h42 : (4_000_000 : UInt64) - 2_000_000 = 2_000_000 := by decide
    simp only [hNL, hL, ↓reduceIte, h42]
    exact (hPropWr (debitLegRaw mData fData 0 2_000_000 2 >>= fun _ =>
      freeLegIfEmpty fData 0)).trans ((bind_ok hDeb).trans hFree)
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx liqChainA liqMetasA [] (liquidateIx 0 0) liqPid) = .ok () sPost :=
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
          x.toNat < fData.toNat + (liqPflA.data.size + ABI.maxPermittedDataIncrease.toNat)
        rw [hSzP]
        omega⟩)
    exact hDebMso.trans_same hRelMso
  have hMktAgree : Market.read sPost mData = Market.read sDeb mData :=
    Market.read_eq_of_mem_agree hPf.vm fun x hx =>
      (hRel.memory x fun hInL =>
        not_inSpan_of_spansDisjoint hPf.mp (leg_in_pfl hPf (by decide) hInL) hx).symm
  have hMktPost : Market.read sPost mData = debitMkt liqAMktPost liqAL1 2_000_000 := by
    rw [hMktAgree, hCtxDeb.rm]
    rfl
  exact ⟨sPost, hDisp, hPostMso,
    by rw [hMktPost]
       decide +kernel,
    by rw [hMktPost]
       decide +kernel,
    by rw [hMktPost]
       decide +kernel⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
