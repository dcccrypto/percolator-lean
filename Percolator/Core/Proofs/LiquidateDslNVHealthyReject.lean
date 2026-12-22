import Percolator.Core.Proofs.LiquidateDslNVSettle
import Percolator.Core.Proofs.LiquidateDslNVPortFwd
import Percolator.Core.Proofs.LiquidateDslNVRejCross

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
  (Synced SyncFits refHdr refLeg syncLegMargins_fwd settleAndRefreshLeg_fwd
   findLegLoop_fwd clock_eq leg_in_pfl)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Shared Mode 1 Settle-Stage Helper & Healthy/Stale Reject NV (`106`, `122`, `116`) -/
/-! ### Reject Arms: `oracleStale` (`106`), `stalePortfolioLeg` (`122`), `positionHealthy` (`116`) -/

private theorem liqOrac_err :
    ∃ s', Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx liqOracChain liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid) =
      .err PErr.oracleStale s' := by
  let S := liqOrac_setup
  let b := S.slots
  obtain ⟨hSzD, _, hSzP, _, hDMag, hDMint, hDVault, hPMag, hPDex, _⟩ := liq1_data_props
  obtain ⟨hSzM, hMMag, hMDex, hMStat, hMId, _, hLast, hStale, _⟩ := liq1_mkt_props
  obtain ⟨hUnp, hNum, hMode, hReq, hStDsl, hCust⟩ :=
    liq_common_prefix_gen S (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl hSzD hSzM hSzP hDMag hDMint hDVault
      hMMag hMDex hMStat hMId hPMag hPDex (by decide) (by decide) (by decide) rfl
  have hRoomPre : StackRoom b.sPre 256 := ⟨by change 256 ≤ STACK_MEM_HI.toNat
                                              decide, Nat.le_refl _⟩
  obtain ⟨slotV, sClk, hClkCert, hSlotEq, _⟩ :=
    TxForward.fwd_getClockSlot b.sPre (hRoomPre.mono (by decide)) (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
  have hSlot20 : slotV = 20 := hSlotEq
  subst hSlot20
  have hClk20 : Kernels.getClockSlot b.sPre = .ok 20 sClk := clock_eq hClkCert.run
  have hVm : SpanValid (b.dataPtr 1) Market.size :=
    (bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP).vm
  have hRdMClk : Market.read sClk (b.dataPtr 1) = Market.readBytes mkLiq1MktAcct.data :=
    (Market.read_eq_of_memStackOr hVm hClkCert.mem fun _ _ h => h).trans
      (Market.readBytes_eq_read_pre b (rfl : b.nonDup ⟨1, by decide⟩ = true) (by
        change Market.size.toNat ≤ mkLiq1MktAcct.data.size
        omega)).symm
  have hOracFail : checkOracleFresh (b.dataPtr 1) 20 sClk = .err PErr.oracleStale sClk := by
    unfold checkOracleFresh
    have g1 : Market.get_lastOracleSlot (b.dataPtr 1) sClk = .ok 1 sClk := by
      change SvmStep.ok (Market.read sClk (b.dataPtr 1)).lastOracleSlot sClk = _
      rw [hRdMClk, hLast]
    have g2 : Market.get_maxStaleness (b.dataPtr 1) sClk = .ok 10 sClk := by
      change SvmStep.ok (Market.read sClk (b.dataPtr 1)).maxStaleness sClk = _
      rw [hRdMClk, hStale]
    rw [bind_ok g1, bind_ok g2]
    rfl
  refine ⟨sClk, (dispatch_route_op12 S (by decide) (by decide)).trans ?_⟩
  unfold handleLiquidateDsl
  apply nStepErr hUnp
  dsimp (config := { zeta := false }) only
  apply nStepErr hNum
  apply nStepErr hMode
  apply nStepErr (require_succeeds _ _ b.sPre (by decide))
  apply nStepErr hReq
  apply nStepErr hStDsl
  apply nStepErr hCust
  apply nStepErr hClk20
  exact nBindErrLeft hOracFail

private theorem liq1_fresh_stack_step {c : Chain} {pAcct : ChainAcct}
    (S : LocalTxSetup c liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid)
    (hD0 : c.acctOrEmpty liqDexK = liq1DexAcct)
    (hM0 : c.acctOrEmpty liqMktK = mkLiq1MktAcct)
    (hP0 : c.acctOrEmpty liqPflK = pAcct)
    (hSzP : pAcct.data.size = PflOff.size.toNat)
    {sSet : SvmState} {H1 : PortfolioHeader} {L1 : Leg}
    (hCtxSet : Ctx S.slots.sPre sSet (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) liq1D0 liq1M0 H1 L1)
    (hSpSet : sSet.stackSp.toNat ≥ 600 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOther : ∀ j : Nat, 1 ≤ j → j < 8 →
      Leg.read sSet (legPtrAt (S.slots.dataPtr 2) (UInt64.ofNat j)) = legAt pAcct.data j)
    (hLSide : L1.side = SIDE_LONG) (hLMkt : L1.market = liqMktK)
    (hLRaw : L1.rawBasis = 2_000_000) (hLEk : L1.entryK = K_ZERO) (hLBk : L1.bankruptMark = 0)
    (hLCMm : L1.cachedMm = 1_000_000) (hLCIm : L1.cachedIm = 2_000_000) :
    let b := S.slots
    let mktArr := sSet.stackSp - 8
    let fc := mktArr - 40
    ∃ s1 sFc,
      stackAlloc 8 sSet = .ok mktArr { sSet with stackSp := mktArr } ∧
      storeU64 mktArr 0 (b.slotPtr 1) { sSet with stackSp := mktArr } = .ok () s1 ∧
      stackAlloc 40 s1 = .ok fc { s1 with stackSp := fc } ∧
      AccountView.nextCursor (b.slotPtr 6) s1 = .ok (b.slotPtr 7) s1 ∧
      AccountView.nextCursor (b.slotPtr 7) s1 = .ok (b.slotPtr 8) s1 ∧
      (∀ {α : Type} (k : SolanaM α),
        (do
          storeU64 fc 0 b.progIdPtr
          storeU64 fc 8 mktArr
          storeU64 fc 16 1
          storeU64 fc 24 0
          storeU64 fc 32 0
          k) { s1 with stackSp := fc } = k sFc) ∧
      fc ≠ 0 ∧
      Ctx b.sPre sFc (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        liq1D0 liq1M0 H1 L1 ∧
      verifyLegMktFresh (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) fc 2 false sFc = .ok () sFc ∧
      (∀ j : Nat, 1 ≤ j → j < 8 →
        Leg.read sFc (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legAt pAcct.data j) := by
  let b := S.slots
  obtain ⟨hSzD, _⟩ := liq1_data_props
  obtain ⟨hSzM, hMMag, _, _, _, hMPrice, hMLast, _, hMImB, hMMmB, _, hMOiL, hMRawL,
    hMKL, _, hMMinMm⟩ := liq1_mkt_props
  have hSzD0 : (b.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := by
    change (c.acctOrEmpty liqDexK).data.size = _
    rw [hD0]
    exact hSzD
  have hSzM1 : (b.acct ⟨1, by decide⟩).data.size = Market.size.toNat := by
    change (c.acctOrEmpty liqMktK).data.size = _
    rw [hM0]
    exact hSzM
  have hSzP2 : (b.acct ⟨2, by decide⟩).data.size = PflOff.size.toNat := by
    change (c.acctOrEmpty liqPflK).data.size = _
    rw [hP0]
    exact hSzP
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD0 hSzM1 hSzP2
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  obtain ⟨s1, hS1Eq⟩ : ∃ u,
      ({ sSet with stackSp := mktArr } : SvmState).writeU64 mktArr (b.slotPtr 1) = u := ⟨_, rfl⟩
  let s2 := ({ s1 with stackSp := fc } : SvmState)
  obtain ⟨sFc, hFcEq⟩ : ∃ u,
      ((((s2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64
        (fc + 16) 1).writeU64 (fc + 24) 0).writeU64 (fc + 32) 0 = u := ⟨_, rfl⟩
  have hStF := setup_fresh_stack_gen (s := sSet) (mkt := b.slotPtr 1) (pidPtr := b.progIdPtr)
    (trailStart := 0) (trailCnt := 0) hSpSet
  dsimp only [mktArr, fc, s2] at hStF hFcEq
  rw [hS1Eq] at hStF
  rw [hFcEq] at hStF
  obtain ⟨hAl1, hAl2, _, hFcNe0, _, hMsoFc, hR0, hR1, hR2, _, _, hRArr⟩ := hStF
  have hCtxFc := hCtxSet.stackOnly (hPf.leg (i := 0) (by decide)) hMsoFc
  have hVer0 := liq_verify_leg0_fresh S (by decide) rfl rfl rfl rfl
    (by
      change (c.acctOrEmpty liqMktK).owner = liqPid
      rw [hM0]
      rfl)
    hSzD0 hSzM1 hSzP2 hCtxFc hR0 hR1 hR2 hRArr hMMag hMPrice hMLast hMImB hMMmB hMMinMm
    hMOiL hMRawL hMKL hLSide hLMkt hLRaw hLEk hLBk hLCMm hLCIm (.inl ⟨rfl, rfl, rfl⟩)
  have hM1 : MemStackOr b.sPre s1
      (Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)) := by
    have hMA : mktArr.toNat = sSet.stackSp.toNat - 8 := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
    have hSo1 : MemStackOr sSet s1 (fun _ => False) := by
      rw [← hS1Eq]
      exact Percolator.Verify.PromiseCoreKernelFwd.so64
        (Percolator.Verify.PromiseCoreKernelFwd.soSp (MemStackOr.refl _ _) _) _ _ (by omega)
    intro x hx
    exact (hSo1 x fun h => h.elim (fun hS => hx (.inl hS)) False.elim).trans (hCtxSet.w x hx)
  have hNxt6 := wall_nextCursor_eq S (by decide) rfl rfl rfl hSzD0 hSzM1 hSzP2 hM1
    ⟨6, by decide⟩ rfl
  have hNxt7 := wall_nextCursor_eq S (by decide) rfl rfl rfl hSzD0 hSzM1 hSzP2 hM1
    ⟨7, by decide⟩ rfl
  have hBindFc : ∀ {α : Type} (k : SolanaM α),
      (do
        storeU64 fc 0 b.progIdPtr
        storeU64 fc 8 mktArr
        storeU64 fc 16 1
        storeU64 fc 24 0
        storeU64 fc 32 0
        k) s2 = k sFc := by
    intro α k
    have h0 : storeU64 fc 0 b.progIdPtr s2 = .ok () (s2.writeU64 (fc + 0) b.progIdPtr) := rfl
    have h1 : storeU64 fc 8 mktArr (s2.writeU64 (fc + 0) b.progIdPtr) =
        .ok () ((s2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr) := rfl
    have h2 : storeU64 fc 16 1 ((s2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr) =
        .ok () (((s2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64 (fc + 16) 1) := rfl
    have h3 : storeU64 fc 24 0
        (((s2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64 (fc + 16) 1) =
        .ok () ((((s2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64
          (fc + 16) 1).writeU64 (fc + 24) 0) := rfl
    have h4 : storeU64 fc 32 0
        ((((s2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64
          (fc + 16) 1).writeU64 (fc + 24) 0) = .ok () sFc := by
      rw [← hFcEq]
      rfl
    rw [bind_ok h0, bind_ok h1, bind_ok h2, bind_ok h3, bind_ok h4]
  have hOtherFc : ∀ j : Nat, 1 ≤ j → j < 8 →
      Leg.read sFc (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legAt pAcct.data j := by
    intro j hj1 hj8
    have hjLt : (UInt64.ofNat j).toNat < 8 := by
      rw [u64_ofNat_small j (by omega)]
      exact hj8
    have hVj := (hPf.leg (i := UInt64.ofNat j) hjLt).vl
    exact (Leg.read_eq_of_memStackOr hVj hMsoFc fun _ _ h => h).trans (hOther j hj1 hj8)
  have hStMkt : storeU64 mktArr 0 (b.slotPtr 1) { sSet with stackSp := mktArr } = .ok () s1 := by
    rw [← hS1Eq]
    unfold storeU64
    rw [UInt64.add_zero]
    rfl
  exact ⟨s1, sFc, hAl1, hStMkt, hAl2, hNxt6, hNxt7, hBindFc, hFcNe0, hCtxFc, hVer0, hOtherFc⟩

private theorem liq1_dispatch_to_fresh {c : Chain} {pAcct : ChainAcct}
    (S : LocalTxSetup c liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid)
    (hSlot : c.slot = 2)
    (hD0 : c.acctOrEmpty liqDexK = liq1DexAcct)
    (hM0 : c.acctOrEmpty liqMktK = mkLiq1MktAcct)
    (hP0 : c.acctOrEmpty liqPflK = pAcct)
    (hPOwn : pAcct.owner = liqPid)
    (hMintOwn : (c.acctOrEmpty liqMintK).owner = splTokenProgId)
    (hVaultOwn : (c.acctOrEmpty liqVaultK).owner = splTokenProgId)
    (hSzP : pAcct.data.size = PflOff.size.toNat)
    (hPMag : (PortfolioHeader.readBytes pAcct.data).magic = MAGIC_PORTFOLIO)
    (hPDex : (PortfolioHeader.readBytes pAcct.data).dex = liqDexK)
    (hAct0 : (legAt pAcct.data 0).active = 1) (hSide0 : (legAt pAcct.data 0).side = SIDE_LONG)
    (hMid0 : (legAt pAcct.data 0).marketId = 0) (hMkt0 : (legAt pAcct.data 0).market = liqMktK)
    (hRaw0 : (legAt pAcct.data 0).rawBasis = 2_000_000) (hEk0 : (legAt pAcct.data 0).entryK = K_ZERO)
    (hPnl0 : (legAt pAcct.data 0).posPnl = 0)
    (hBk1 : (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).bankruptMark = 0)
    (hFit : SyncFits (legAt pAcct.data 0) liq1M0 (PortfolioHeader.readBytes pAcct.data))
    (hCap1 : (refHdr (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0).capital = 0)
    (hLk1 : (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).lockedMm = lk)
    (hMm1 : (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).cachedMm = 1_000_000)
    (hIm1 : (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).cachedIm = 2_000_000)
    (e : UInt64)
    (hCont : ∀ (fc : Ptr) (sFc : SvmState),
      fc ≠ 0 →
      Ctx S.slots.sPre sFc (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
        (legPtrAt (S.slots.dataPtr 2) 0) liq1D0 liq1M0
        (refHdr (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0)
        (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2) →
      verifyLegMktFresh (S.slots.dataPtr 2) (legPtrAt (S.slots.dataPtr 2) 0) fc 2 false sFc =
        .ok () sFc →
      (∀ j : Nat, 1 ≤ j → j < 8 →
        Leg.read sFc (legPtrAt (S.slots.dataPtr 2) (UInt64.ofNat j)) = legAt pAcct.data j) →
      checkAllLegsFreshLoop (S.slots.dataPtr 2) fc 2 0 false sFc = .err e sFc ∨
      (checkAllLegsFreshLoop (S.slots.dataPtr 2) fc 2 0 false sFc = .ok () sFc ∧
        checkedAdd64 0 lk sFc = .ok lk sFc ∧
        ∃ totMm portEq,
          sumPortfolioMmLoop (S.slots.dataPtr 2) 0 0 sFc = .ok totMm sFc ∧
          sumPortfolioEqLoop (S.slots.dataPtr 2) fc 2 0 0 sFc = .ok portEq sFc ∧
          SolanaM.require (portEq < totMm) PErr.positionHealthy sFc = .err e sFc)) :
    ∃ s', Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid) = .err e s' := by
  let b := S.slots
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hMOiL, _, _, _, _⟩ := liq1_mkt_props
  obtain ⟨sClk, sSet, hUnp, hNum, hMode, hReq, hStDsl, hCust, hClk, hOrac, hFind0, hReqMkt,
    hSettle, hCtxClk, hCtxSet, hSpSet, hOther⟩ :=
    liq1_to_settle_stage S (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hSlot hD0 hM0 hP0 hPOwn hMintOwn hVaultOwn hSzP hPMag hPDex hAct0 hSide0 hMid0 hMkt0
      hEk0 hPnl0 hFit
  have hRefF : ∀ (H : PortfolioHeader) (L : Leg) (M : Market) (sl : UInt64),
      (refLeg H L M sl).side = L.side ∧ (refLeg H L M sl).market = L.market ∧
      (refLeg H L M sl).rawBasis = L.rawBasis ∧ (refLeg H L M sl).entryK = L.entryK ∧
      (refLeg H L M sl).posPnl = L.posPnl :=
    fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hRF := hRefF (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2
  have hL1Props :
      (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).side = SIDE_LONG ∧
      (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).market = liqMktK ∧
      (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).rawBasis = 2_000_000 ∧
      (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).entryK = K_ZERO ∧
      (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).bankruptMark = 0 ∧
      (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).posPnl = 0 :=
    ⟨hRF.1.trans hSide0, hRF.2.1.trans hMkt0, hRF.2.2.1.trans hRaw0, hRF.2.2.2.1.trans hEk0,
      hBk1, hRF.2.2.2.2.trans hPnl0⟩
  obtain ⟨s1, sFc, hAl1, hStMkt, hAl2, hNxt6, hNxt7, hBindFc, hFcNe0, hCtxFc, hVer0, hOtherFc⟩ :=
    liq1_fresh_stack_step S hD0 hM0 hP0 hSzP hCtxSet hSpSet hOther
      hL1Props.1 hL1Props.2.1 hL1Props.2.2.1 hL1Props.2.2.2.1 hL1Props.2.2.2.2.1 hMm1 hIm1
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  have gSideClk : Leg.get_side (legPtrAt (b.dataPtr 2) 0) sClk = .ok SIDE_LONG sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt (b.dataPtr 2) 0)).side sClk = _
    rw [hCtxClk.rl, hSide0]
  have gRawClk : Leg.get_rawBasis (legPtrAt (b.dataPtr 2) 0) sClk = .ok 2_000_000 sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt (b.dataPtr 2) 0)).rawBasis sClk = _
    rw [hCtxClk.rl, hRaw0]
  have gOiClk : loadU64 (b.dataPtr 1) Market.oiLongOff sClk = .ok 2_000_000 sClk := by
    change SvmStep.ok (Market.read sClk (b.dataPtr 1)).oiLong sClk = _
    rw [hCtxClk.rm]
    exact congrArg (SvmStep.ok · sClk) hMOiL
  have gCapSet : PortfolioHeader.get_capital (b.dataPtr 2) sSet = .ok 0 sSet := by
    change SvmStep.ok (PortfolioHeader.read sSet (b.dataPtr 2)).capital sSet = _
    rw [hCtxSet.rh, hCap1]
  have gLkSet : Leg.get_lockedMm (legPtrAt (b.dataPtr 2) 0) sSet = .ok lk sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt (b.dataPtr 2) 0)).lockedMm sSet = _
    rw [hCtxSet.rl, hLk1]
  have gPnlSet : Leg.get_posPnl (legPtrAt (b.dataPtr 2) 0) sSet = .ok 0 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt (b.dataPtr 2) 0)).posPnl sSet = _
    rw [hCtxSet.rl, hL1Props.2.2.2.2.2]
  have hTailErr := hCont fc sFc hFcNe0 hCtxFc hVer0 hOtherFc
  refine ⟨sFc, (dispatch_route_op12 S (by decide) (by decide)).trans ?_⟩
  unfold handleLiquidateDsl
  apply nStepErr hUnp
  dsimp (config := { zeta := false }) only
  apply nStepErr hNum
  apply nStepErr hMode
  apply nStepErr (require_succeeds _ _ b.sPre (by decide))
  apply nStepErr hReq
  apply nStepErr hStDsl
  apply nStepErr hCust
  apply nStepErr hClk
  apply nStepErr hOrac
  apply nStepErr hFind0
  apply nStepErr (require_succeeds _ _ sClk (by decide))
  apply nStepErr hReqMkt
  apply nStepErr gSideClk
  apply nStepErr gRawClk
  apply nStepErr (require_succeeds _ _ sClk (by decide))
  apply nStepErr gOiClk
  apply nStepErr (require_succeeds _ _ sClk (by decide))
  apply nStepErr hSettle
  apply nStepErr gCapSet
  apply nStepErr gLkSet
  apply nStepErr gPnlSet
  apply nStepErr hAl1
  apply nStepErr hStMkt
  rw [ite_eq_left (by decide)]
  apply nStepErr (require_succeeds _ _ s1 (by decide))
  apply nStepErr hNxt6
  apply nStepErr hNxt7
  rw [ite_eq_right (by decide)]
  apply nStepErr (rfl : (Pure.pure 0 : SolanaM UInt64) s1 = .ok 0 s1)
  apply nStepErr (rfl : (Pure.pure (0, (0 : UInt64)) : SolanaM (UInt64 × UInt64)) s1 = .ok (0, 0) s1)
  dsimp (config := { zeta := false }) only
  apply nStepErr hAl2
  rw [hBindFc]
  rcases hTailErr with hFErr | ⟨hFOk, hA1, totMm, portEq, hMmOk, hEqOk, hReqErr⟩
  · exact nBindErrLeft hFErr
  · apply nStepErr hFOk
    apply nStepErr hA1
    rw [ite_eq_left (by decide)]
    apply nStepErr hMmOk
    apply nStepErr hEqOk
    exact nBindErrLeft hReqErr

private theorem liqStaleLeg_err :
    ∃ s', Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx liqStaleLegChain liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid) =
      .err PErr.stalePortfolioLeg s' := by
  obtain ⟨hSzP, hPMag, hPDex, hAct0, hSide0, hMid0, hMkt0, hRaw0, hEk0, hPnl0,
    hCap1, hLk1, hMm1, hIm1, hAct1, hSide1, hSlot1⟩ := liqStaleLeg_props
  apply liq1_dispatch_to_fresh liqStaleLeg_setup rfl rfl rfl rfl rfl rfl rfl hSzP hPMag hPDex
    hAct0 hSide0 hMid0 hMkt0 hRaw0 hEk0 hPnl0 (by decide +kernel) liqStaleLeg_sf0 hCap1 hLk1 hMm1 hIm1
    PErr.stalePortfolioLeg
  intro fc sFc hFcNe0 hCtxFc hVer0 hOtherFc
  have hLeg1 : Leg.read sFc (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 1) =
      legAt liqStaleLegPflAcct.data 1 := hOtherFc 1 (Nat.le_refl 1) (by decide)
  have hFreshFail : checkAllLegsFreshLoop (liqStaleLeg_setup.slots.dataPtr 2) fc 2 0 false sFc =
      .err PErr.stalePortfolioLeg sFc := by
    rw [checkAllLegsFreshLoop, dite_eq_right (by decide)]
    have gA0 : Leg.get_active (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 0) sFc = .ok 1 sFc := by
      change SvmStep.ok (Leg.read sFc (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 0)).active sFc = _
      rw [hCtxFc.rl]
      exact congrArg (SvmStep.ok · sFc) hAct0
    have gS0 : Leg.get_side (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 0) sFc = .ok SIDE_LONG sFc := by
      change SvmStep.ok (Leg.read sFc (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 0)).side sFc = _
      rw [hCtxFc.rl]
      exact congrArg (SvmStep.ok · sFc) hSide0
    have gSl0 : Leg.get_lastRefreshSlot (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 0) sFc = .ok 2 sFc := by
      change SvmStep.ok (Leg.read sFc (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 0)).lastRefreshSlot sFc = _
      rw [hCtxFc.rl]
      rfl
    rw [bind_ok gA0, ite_eq_left (by decide), bind_ok gS0, ite_eq_left (by decide),
      bind_ok gSl0, bind_ok (require_succeeds _ _ sFc (by decide)), ite_eq_right (by decide)]
    dsimp only
    rw [ite_eq_left (bne_iff_ne.mpr hFcNe0), bind_ok hVer0]
    have h01 : (0 : UInt64) + 1 = 1 := rfl
    rw [h01, checkAllLegsFreshLoop, dite_eq_right (by decide)]
    have gA1 : Leg.get_active (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 1) sFc = .ok 1 sFc := by
      change SvmStep.ok (Leg.read sFc (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 1)).active sFc = _
      rw [hLeg1, hAct1]
    have gS1 : Leg.get_side (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 1) sFc = .ok SIDE_LONG sFc := by
      change SvmStep.ok (Leg.read sFc (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 1)).side sFc = _
      rw [hLeg1, hSide1]
    have gSl1 : Leg.get_lastRefreshSlot (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 1) sFc = .ok 1 sFc := by
      change SvmStep.ok (Leg.read sFc (legPtrAt (liqStaleLeg_setup.slots.dataPtr 2) 1)).lastRefreshSlot sFc = _
      rw [hLeg1, hSlot1]
    rw [bind_ok gA1, ite_eq_left (by decide), bind_ok gS1, ite_eq_left (by decide), bind_ok gSl1]
    exact nBindErrLeft (by rfl)
  exact .inl hFreshFail

private theorem liqHlth_err :
    ∃ s', Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx liqHlthChain liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid) =
      .err PErr.positionHealthy s' := by
  obtain ⟨hSzP, hPMag, hPDex, hAct0, hSide0, hMid0, hMkt0, hRaw0, hEk0, hPnl0,
    hCap1, hLk1, hMm1, hIm1, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩ := liqHlth_props
  apply liq1_dispatch_to_fresh liqHlth_setup rfl rfl rfl rfl rfl rfl rfl hSzP hPMag hPDex
    hAct0 hSide0 hMid0 hMkt0 hRaw0 hEk0 hPnl0 (by decide +kernel) liqHlth_sf0 hCap1 hLk1 hMm1 hIm1
    PErr.positionHealthy
  intro fc sFc hFcNe0 hCtxFc hVer0 hOtherFc
  have hInact1 : ∀ j : UInt64, (1 : UInt64) ≤ j → j.toNat < 8 →
      (Leg.read sFc (legPtrAt (liqHlth_setup.slots.dataPtr 2) j)).active = 0 := fun j hj1 hj8 => by
    have hjEq : j = UInt64.ofNat j.toNat := UInt64.ofNat_toNat.symm
    rw [hjEq, hOtherFc j.toNat (UInt64.le_iff_toNat_le.mp hj1) hj8]
    match hN : j.toNat with
    | 1 => exact hA1
    | 2 => exact hA2
    | 3 => exact hA3
    | 4 => exact hA4
    | 5 => exact hA5
    | 6 => exact hA6
    | 7 => exact hA7
    | _ + 8 => omega
    | 0 =>
      have : (1 : UInt64).toNat = 1 := rfl
      have := UInt64.le_iff_toNat_le.mp hj1
      omega
  have hFreshOk : checkAllLegsFreshLoop (liqHlth_setup.slots.dataPtr 2) fc 2 0 false sFc =
      .ok () sFc :=
    freshLoop_one_fresh_fwd hFcNe0 (by
      rw [hCtxFc.rl]
      rfl) (fun h => Bool.noConfusion h) hVer0 hInact1
  have hL0Act : (refLeg (PortfolioHeader.readBytes liqHlthPflAcct.data)
      (legAt liqHlthPflAcct.data 0) liq1M0 2).active = 1 := by decide +kernel
  have hL0Bk : (refLeg (PortfolioHeader.readBytes liqHlthPflAcct.data)
      (legAt liqHlthPflAcct.data 0) liq1M0 2).bankruptMark = 0 := by decide +kernel
  have hPflEq : liqHlthChain.acctOrEmpty liqPflK = liqHlthPflAcct := rfl
  have hTotMm : sumPortfolioMmLoop (liqHlth_setup.slots.dataPtr 2) 0 0 sFc = .ok 1_000_000 sFc :=
    sumPortfolioMmLoop_one_fwd
      (by rw [hCtxFc.rl, hPflEq, hL0Act]
          decide)
      (by rw [hCtxFc.rl, hPflEq]
          change (legAt liqHlthPflAcct.data 0).side ≠ SIDE_FLAT
          rw [hSide0]
          decide)
      (by rw [hCtxFc.rl, hPflEq]
          exact hMm1) hInact1
  have hPortEq : sumPortfolioEqLoop (liqHlth_setup.slots.dataPtr 2) fc 2 0 0 sFc =
      .ok 1_000_000 sFc := by
    have hS := sumPortfolioEqLoop_one_zeroPnl_fwd
      (p := liqHlth_setup.slots.dataPtr 2) (fc := fc) (curSlot := 2) (acc := 0) (lk0 := 1_000_000) (s := sFc)
      (by rw [hCtxFc.rl, hPflEq, hL0Act]
          decide)
      (by rw [hCtxFc.rl, hPflEq]
          change (legAt liqHlthPflAcct.data 0).side ≠ SIDE_FLAT
          rw [hSide0]
          decide)
      (by rw [hCtxFc.rl, hPflEq]
          exact hL0Bk)
      (by rw [hCtxFc.rl, hPflEq]
          exact hLk1)
      (by rw [hCtxFc.rl, hPflEq]
          exact hPnl0) hInact1
    have hSat : Kernels.satAdd64 0 1_000_000 = 1_000_000 := by decide
    rw [hSat] at hS
    exact hS
  exact .inr ⟨hFreshOk,
    checkedAdd64_succeeds 0 1_000_000 sFc (by decide),
    1_000_000, 1_000_000, hTotMm, hPortEq, rfl⟩

theorem liquidateRejectsHealthyOrStaleNV_proved : LiquidateRejectsHealthyOrStaleNV := by
  obtain ⟨_, hE1⟩ := liqOrac_err
  obtain ⟨_, hE2⟩ := liqStaleLeg_err
  obtain ⟨_, hE3⟩ := liqHlth_err
  obtain ⟨_, hE4⟩ := liqCross_err
  obtain ⟨hCode1, hOk1, hAc1⟩ := err_dispatch_props (by decide) hE1
  obtain ⟨hCode2, hOk2, hAc2⟩ := err_dispatch_props (by decide) hE2
  obtain ⟨hCode3, hOk3, hAc3⟩ := err_dispatch_props (by decide) hE3
  obtain ⟨hCode4, hOk4, hAc4⟩ := err_dispatch_props (by decide) hE4
  obtain ⟨_, _, _, _, _, _, hLast, hStale, _⟩ := liq1_mkt_props
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hAct1, _, hSlot1⟩ := liqStaleLeg_props
  refine ⟨liqOracChain, liqStaleLegChain, liqHlthChain, liqCrossChain, liqPid, liqDexK, liqMktK,
    liqMkt2K, liqPflK, liqDestK, liqMintK, liqVaultK, liqTakPflK, liqTakOwnK,
    liqOrac_setup.slots.hB, ?_, hCode1, hOk1, hAc1,
    liqStaleLeg_setup.slots.hB, ?_, ?_, hCode2, hOk2, hAc2,
    liqHlth_setup.slots.hB, hCode3, hOk3, hAc3,
    liqCross_setup.slots.hB, ?_, ?_, ?_, ?_, ?_, ?_, hCode4, hOk4, hAc4⟩
  · have hM : liqOracChain.acctOrEmpty liqMktK = mkLiq1MktAcct := rfl
    unfold mktOracleFresh
    rw [hM, hLast, hStale]
    decide
  · have hP : liqStaleLegChain.acctOrEmpty liqPflK = liqStaleLegPflAcct := rfl
    rw [hP, hAct1]
    decide
  · have hP : liqStaleLegChain.acctOrEmpty liqPflK = liqStaleLegPflAcct := rfl
    rw [hP, hSlot1]
    decide
  · change (Market.readBytes liqCrossMkt2Acct.data).status = STATUS_ACTIVE
    decide +kernel
  · change (Market.readBytes liqCrossMkt2Acct.data).realizedPool = 0
    decide +kernel
  · change (Market.readBytes liqCrossMkt2Acct.data).totalPosPnl = (legAt liqCrossPflAcct.data 1).posPnl
    decide +kernel
  · change 0 < (legAt liqCrossPflAcct.data 1).posPnl
    decide +kernel
  · change liqSettledEquityMinNat (Market.readBytes mkLiq1MktAcct.data)
      (PortfolioHeader.readBytes liqCrossPflAcct.data) (legAt liqCrossPflAcct.data 0) <
      liqLegMmNat (Market.readBytes mkLiq1MktAcct.data) (legAt liqCrossPflAcct.data 0).side
        (legAt liqCrossPflAcct.data 0).rawBasis
    decide +kernel
  · have hPfl : liqCrossChain.acctOrEmpty liqPflK = liqCrossPflAcct := rfl
    have hMkt : liqCrossChain.acctOrEmpty liqMktK = mkLiq1MktAcct := rfl
    have hCred : liqOtherCredPnlSumNat liqCrossChain liqCrossPflAcct.data 0 =
        liqCreditedPnlNat (Market.readBytes liqCrossMkt2Acct.data)
          (legAt liqCrossPflAcct.data 1).posPnl 2 := by
      have h1 : (legAt liqCrossPflAcct.data 1).active ≠ 0 ∧
          ((legAt liqCrossPflAcct.data 1).side = SIDE_FLAT ∨
            (legAt liqCrossPflAcct.data 1).bankruptMark = 0) := by decide +kernel
      have hM : (legAt liqCrossPflAcct.data 1).market = liqMkt2K := by decide +kernel
      have hInact : (legAt liqCrossPflAcct.data 2).active = 0 ∧
          (legAt liqCrossPflAcct.data 3).active = 0 ∧
          (legAt liqCrossPflAcct.data 4).active = 0 ∧
          (legAt liqCrossPflAcct.data 5).active = 0 ∧
          (legAt liqCrossPflAcct.data 6).active = 0 ∧
          (legAt liqCrossPflAcct.data 7).active = 0 := by decide +kernel
      have hM2 : liqCrossChain.acctOrEmpty liqMkt2K = liqCrossMkt2Acct := rfl
      have hSl : liqCrossChain.slot = 2 := rfl
      unfold liqOtherCredPnlSumNat
      change List.foldl _ 0 [0, 1, 2, 3, 4, 5, 6, 7] = _
      simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte,
        show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
        show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide,
        show (5 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 0 by decide,
        show (7 : Nat) ≠ 0 by decide,
        h1, hM, hM2, hSl, hInact.1, hInact.2.1, hInact.2.2.1,
        hInact.2.2.2.1, hInact.2.2.2.2.1, hInact.2.2.2.2.2,
        ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_self, Nat.zero_add]
    rw [hPfl, hMkt, hCred]
    decide +kernel

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
