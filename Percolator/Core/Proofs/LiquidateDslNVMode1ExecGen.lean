import Percolator.Core.Proofs.LiquidateDslNVMode1FullGlue

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec LeanSVM.Verify.ExecAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs (PFrame Ctx Wall legLayout)
open Percolator.Verify.PromiseCoreKernelFwd
  (SyncFits refHdr refLeg debitLeg settleAndRefreshLeg_fwd findLegLoop_fwd clock_eq)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Generic Mode 1 Full-Takeover Executor (Stage 1 Prefix/Settle/Fresh + Stage 2/3 Glue) -/

private theorem liq1_pre_fresh_stage_gen {c : Chain} {ms : List TxAccMeta}
    (pAcct : ChainAcct)
    (S : LocalTxSetup c ms [liqTakOwnK] (liquidateIx 1 0) liqPid)
    (hLen : 9 ≤ ms.length)
    (hSpecsLen : S.slots.specs.length = ms.length)
    (hSlot : c.slot = 2)
    (hNd : ∀ i : Fin ms.length, i.val < 9 → S.slots.nonDup i = true)
    (hK0 : (ms[0]'(by omega)).key = liqDexK)
    (hK1 : (ms[1]'(by omega)).key = liqMktK)
    (hK2 : (ms[2]'(by omega)).key = liqPflK)
    (hK3 : (ms[3]'(by omega)).key = liqDestK)
    (hK4 : (ms[4]'(by omega)).key = liqMintK)
    (hK5 : (ms[5]'(by omega)).key = liqVaultK)
    (hK6 : (ms[6]'(by omega)).key = splTokenProgId)
    (hW0 : (ms[0]'(by omega)).isWritable = true)
    (hW1 : (ms[1]'(by omega)).isWritable = true)
    (hW2 : (ms[2]'(by omega)).isWritable = true)
    (hD0 : c.acctOrEmpty liqDexK = liq1DexAcct)
    (hM0 : c.acctOrEmpty liqMktK = mkLiq1MktAcct)
    (hP0 : c.acctOrEmpty liqPflK = pAcct)
    (hA4 : S.slots.acct ⟨4, by omega⟩ = Core.Abi.abiMintAcct)
    (hA5 : S.slots.acct ⟨5, by omega⟩ = liq1VaultAcct)
    (hPOwn : pAcct.owner = liqPid)
    (hSzP : pAcct.data.size = PflOff.size.toNat)
    (hPMag : (PortfolioHeader.readBytes pAcct.data).magic = MAGIC_PORTFOLIO)
    (hPDex : (PortfolioHeader.readBytes pAcct.data).dex = liqDexK)
    (hAct0 : (legAt pAcct.data 0).active = 1)
    (hSide0 : (legAt pAcct.data 0).side = SIDE_LONG)
    (hMid0 : (legAt pAcct.data 0).marketId = 0)
    (hMkt0 : (legAt pAcct.data 0).market = liqMktK)
    (hRaw0 : (legAt pAcct.data 0).rawBasis = 2_000_000)
    (hEk0 : (legAt pAcct.data 0).entryK = K_ZERO)
    (hPnl0 : (legAt pAcct.data 0).posPnl = 0)
    {trailStart trailCnt : Ptr}
    (hNAccts : (UInt64.ofNat ms.length = 9 ∧ trailStart = 0 ∧ trailCnt = 0) ∨
      (UInt64.ofNat ms.length = 10 ∧ trailStart = S.slots.slotPtr 9 ∧ trailCnt = 1))
    (hFit0 : SyncFits (legAt pAcct.data 0) liq1M0 (PortfolioHeader.readBytes pAcct.data)) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    let H0 := PortfolioHeader.readBytes pAcct.data
    let L0 := legAt pAcct.data 0
    let H1 := refHdr H0 L0 liq1M0
    let L1 := refLeg H0 L0 liq1M0 2
    ∃ sClk sSet sFc1 sFc,
      let mktArr := sSet.stackSp - 8
      let fc := mktArr - 40
      unpackLiq7Flat ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
          b.slotPtr 6, TxBuilderAuto.ixSlice b, b.progIdPtr) b.sPre ∧
      Input.numAccounts ACC_MEM_LO b.sPre = .ok (UInt64.ofNat ms.length) b.sPre ∧
      loadOptU8 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 1 b.sPre = .ok 1 b.sPre ∧
      loadOptU64 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 2 b.sPre = .ok 0 b.sPre ∧
      checkLiqStateDsl (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre = .ok 0 b.sPre ∧
      checkLiqCustodyDsl (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
        b.sPre = .ok () b.sPre ∧
      Kernels.getClockSlot b.sPre = .ok 2 sClk ∧
      checkOracleFresh mData 2 sClk = .ok () sClk ∧
      findLegLoop fData 0 0 sClk = .ok 0 sClk ∧
      Leg.require_market (legPtrAt fData 0) (AccountView.keyPtr (b.slotPtr 1))
        PErr.marketMismatch sClk = .ok () sClk ∧
      settleAndRefreshLeg dData mData fData 0 2 false sClk = .ok 0 sSet ∧
      stackAlloc 8 sSet = .ok mktArr { sSet with stackSp := mktArr } ∧
      storeU64 mktArr 0 (b.slotPtr 1) { sSet with stackSp := mktArr } = .ok () sFc1 ∧
      AccountView.nextCursor (b.slotPtr 6) sFc1 = .ok (b.slotPtr 7) sFc1 ∧
      AccountView.nextCursor (b.slotPtr 7) sFc1 = .ok (b.slotPtr 8) sFc1 ∧
      (UInt64.ofNat ms.length > 9 → AccountView.nextCursor (b.slotPtr 8) sFc1 = .ok trailStart sFc1) ∧
      stackAlloc 40 sFc1 = .ok fc { sFc1 with stackSp := fc } ∧
      (∀ {α : Type} (k : SolanaM α),
        (do
          storeU64 fc 0 b.progIdPtr
          storeU64 fc 8 mktArr
          storeU64 fc 16 1
          storeU64 fc 24 trailStart
          storeU64 fc 32 trailCnt
          k) { sFc1 with stackSp := fc } = k sFc) ∧
      Ctx b.sPre sClk dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 H0 L0 ∧
      Ctx b.sPre sSet dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 H1 L1 ∧
      Ctx b.sPre sFc dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 H1 L1 ∧
      PlainEq b.sPre sFc ∧
      (sSet.stackSp.toNat ≥ 2000 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
      sFc.stackSp = fc ∧ fc ≠ 0 ∧
      sFc.readU64 (fc + FreshCtx.progIdOff) = b.progIdPtr ∧
      sFc.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 ∧
      sFc.readU64 (fc + FreshCtx.nArrOff) = 1 ∧
      sFc.readU64 (fc + FreshCtx.trailStartOff) = trailStart ∧
      sFc.readU64 (fc + FreshCtx.trailCntOff) = trailCnt ∧
      sFc.readU64 (fc + 40) = b.slotPtr 1 := by
  let b := S.slots
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  let H0 := PortfolioHeader.readBytes pAcct.data
  let L0 := legAt pAcct.data 0
  let H1 := refHdr H0 L0 liq1M0
  let L1 := refLeg H0 L0 liq1M0 2
  obtain ⟨hSzD, hSzM, _, _, hDMag, hDMint, hDVault, _⟩ := liq1_data_props
  obtain ⟨_, hMMag, hMDex, hMStat, hMId, _, hMLast, hMStale, _, _, _, _, _, hMKL, _, _⟩ :=
    liq1_mkt_props
  have hNd' : ∀ (k : Nat) (hk : k < 9), b.nonDup ⟨k, by omega⟩ = true :=
    fun k hk => hNd ⟨k, by omega⟩ hk
  have hA0 : b.acct ⟨0, by omega⟩ = liq1DexAcct := by
    have h0 : b.acct ⟨0, by omega⟩ = c.acctOrEmpty (ms[0]'(by omega)).key := by
      simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [h0, hK0]
    exact hD0
  have hA1 : b.acct ⟨1, by omega⟩ = mkLiq1MktAcct := by
    have h1 : b.acct ⟨1, by omega⟩ = c.acctOrEmpty (ms[1]'(by omega)).key := by
      simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [h1, hK1]
    exact hM0
  have hA2 : b.acct ⟨2, by omega⟩ = pAcct := by
    have h2 : b.acct ⟨2, by omega⟩ = c.acctOrEmpty (ms[2]'(by omega)).key := by
      simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [h2, hK2]
    exact hP0
  have hSz0 : (b.acct ⟨0, by omega⟩).data.size = Dex.size.toNat := hA0 ▸ hSzD
  have hSz1 : (b.acct ⟨1, by omega⟩).data.size = Market.size.toNat := hA1 ▸ hSzM
  have hSz2 : (b.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat := hA2 ▸ hSzP
  have hPf : PFrame dData mData fData :=
    bundle_pframe b (by omega) (hNd' 0 (by decide)) (hNd' 1 (by decide))
      (hNd' 2 (by decide)) hSz0 hSz1 hSz2
  obtain ⟨hUnp, hNum, hMode, hReqQ, hStDsl, hCust⟩ :=
    liq_common_prefix_gen S (by omega) hK0 hK1 hK2 hK3 hK4 hK5 hK6 hW0 hW1 hW2
      (hNd' 0 (by decide)) (hNd' 1 (by decide)) (hNd' 2 (by decide))
      hD0 hM0 hP0 rfl rfl hPOwn
      (by have h4 : b.acct ⟨4, by omega⟩ = c.acctOrEmpty (ms[4]'(by omega)).key := by
            simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
          rw [← hK4, ← h4, hA4]
          rfl)
      (by have h5 : b.acct ⟨5, by omega⟩ = c.acctOrEmpty (ms[5]'(by omega)).key := by
            simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
          rw [← hK5, ← h5, hA5]
          rfl)
      hSzD hSzM hSzP hDMag hDMint hDVault hMMag hMDex hMStat hMId hPMag hPDex
      (by decide) (by decide) (by decide) hSpecsLen
  have hRdD0 : Dex.read b.sPre dData = liq1D0 :=
    (Dex.readBytes_eq_read_pre b (hNd' 0 (by decide)) (Nat.le_of_eq hSz0.symm)).symm.trans
      (by rw [hA0]
          rfl)
  have hRdM0 : Market.read b.sPre mData = liq1M0 :=
    (Market.readBytes_eq_read_pre b (hNd' 1 (by decide)) (Nat.le_of_eq hSz1.symm)).symm.trans
      (by rw [hA1]
          rfl)
  have hRdH0 : PortfolioHeader.read b.sPre fData = H0 :=
    (PortfolioHeader.readBytes_eq_read_pre b (hNd' 2 (by decide)) (by
      have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
      omega)).symm.trans (by rw [hA2])
  have hRdL0 : Leg.read b.sPre (legPtrAt fData 0) = L0 := by
    have h := (legAt_eq_read_pre_gen b (i := ⟨2, by omega⟩) (hNd' 2 (by decide)) hPf.vp hSz2
      (by decide : 0 < 8)).symm
    simpa [hA2] using h
  have hCtxPre : Ctx b.sPre b.sPre dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 H0 L0 :=
    ⟨hRdD0, hRdM0, hRdH0, hRdL0, MemStackOr.refl _ _⟩
  have hRoomPre : StackRoom b.sPre 256 := ⟨by change 256 ≤ STACK_MEM_HI.toNat
                                              decide, Nat.le_refl _⟩
  obtain ⟨slotV, sClk, hClkCert, hSlotEq, hSpClk⟩ :=
    TxForward.fwd_getClockSlot b.sPre (hRoomPre.mono (by decide)) (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
  have hSlot2 : slotV = 2 := hSlotEq.trans hSlot
  subst hSlot2
  have hClk : Kernels.getClockSlot b.sPre = .ok 2 sClk := clock_eq hClkCert.run
  have hCtxClk := hCtxPre.stackOnly (hPf.leg (i := 0) (by decide)) hClkCert.mem
  have hOrac : checkOracleFresh mData 2 sClk = .ok () sClk := by
    unfold checkOracleFresh
    have gL : Market.get_lastOracleSlot mData sClk = .ok 1 sClk := by
      change SvmStep.ok (Market.read sClk mData).lastOracleSlot sClk = _
      rw [hCtxClk.rm]
      exact congrArg (SvmStep.ok · sClk) hMLast
    have gS : Market.get_maxStaleness mData sClk = .ok 10 sClk := by
      change SvmStep.ok (Market.read sClk mData).maxStaleness sClk = _
      rw [hCtxClk.rm]
      exact congrArg (SvmStep.ok · sClk) hMStale
    rw [bind_ok gL, bind_ok gS, ite_eq_left (by decide),
      require_succeeds _ _ sClk (by decide)]
  have hFind0 : findLegLoop fData 0 0 sClk = .ok 0 sClk :=
    findLegLoop_fwd fData 0 0 sClk (by decide)
      ⟨(by rw [hCtxClk.rl, hAct0]
           decide),
       (by rw [hCtxClk.rl]
           exact hMid0)⟩
      (fun j _ hj0 => by
        have : (0 : UInt64).toNat = 0 := rfl
        omega)
  have hReqMkt : Leg.require_market (legPtrAt fData 0) (AccountView.keyPtr (b.slotPtr 1))
      PErr.marketMismatch sClk = .ok () sClk := by
    unfold Leg.require_market requireKeyEq
    have hK1' : readPubkey sClk (AccountView.keyPtr (b.slotPtr 1)) = liqMktK :=
      ((wall_slot_key_owner_len S (by omega) (hNd' 0 (by decide)) (hNd' 1 (by decide))
        (hNd' 2 (by decide)) hSz0 hSz1 hSz2 hCtxClk.w ⟨1, by omega⟩
        (hNd' 1 (by decide))).2.1.trans (S.facts 1 (by omega)).key).trans hK1
    have hEq : pubkeyEq (legPtrAt fData 0 + Leg.marketOff) (AccountView.keyPtr (b.slotPtr 1)) sClk =
        .ok true sClk := (pubkeyEq_ok_iff ..).mpr ⟨by
      have hLM : readPubkey sClk (legPtrAt fData 0 + Leg.marketOff) = liqMktK := by
        have := (congrArg Leg.market hCtxClk.rl).trans hMkt0
        simpa [Leg.read] using this
      simp [hLM, hK1'], rfl⟩
    rw [bind_ok hEq, require_succeeds _ _ sClk rfl]
  have hSpClkVal : sClk.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
    have hPreSp : b.sPre.stackSp = STACK_MEM_HI := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [hSpClk, hPreSp, UInt64.toNat_sub_of_le _ _ (by decide), h40]
  have hHiGe : 4000 ≤ STACK_MEM_HI.toNat := by decide
  have hRoomClk : StackRoom sClk 200 := ⟨by omega, by omega⟩
  obtain ⟨sSet, hSet, hSySet⟩ := settleAndRefreshLeg_fwd hPf (i := 0) (by decide) 2 false hCtxClk
    (hRoomClk.mono (by decide)) hFit0
    (fun _ _ => by
      rw [hEk0]
      change K_ZERO = if ((legAt pAcct.data 0).side == SIDE_LONG) = true then liq1M0.kLong else liq1M0.kShort
      rw [hSide0, ite_eq_left (by decide)]
      exact hMKL.symm)
    hPnl0
  have hCtxSet := hSySet.ref.2
  have hSpSet : sSet.stackSp.toNat ≥ 2000 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hSySet.ref.1.1
    have h2 := hSySet.ref.1.2
    omega
  have hPlainSet : PlainEq b.sPre sSet :=
    (plainEq_of_getClockSlot hClk).trans
      (plainEq_of_settleAndRefreshLeg_noPnl (by rw [hCtxClk.rl]
                                                exact hSide0)
        (by rw [hCtxClk.rl]
            exact hRaw0)
        (by rw [hCtxClk.rl]
            exact hPnl0)
        (by rw [hCtxClk.rl, hCtxClk.rm, hEk0]
            exact hMKL.symm) hSet)
  obtain ⟨sFc1, sFc, hAlloc8, hStoreMkt, hAlloc40, hStore5, hPlainFc, hMsoFc1, hMsoFc,
    hSpFc, hFcNe, _, hFc0, hFc1, hFc2, hFc3, hFc4, hArr0⟩ :=
    setup_fresh_stack_plain b.sPre sSet (b.slotPtr 1) b.progIdPtr trailStart trailCnt hPlainSet
      ⟨by omega, hSpSet.2⟩
  have hCtxFc1 : Ctx b.sPre sFc1 dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 H1 L1 :=
    hCtxSet.stackOnly (hPf.leg (i := 0) (by decide)) hMsoFc1
  have hCtxFc : Ctx b.sPre sFc dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 H1 L1 :=
    hCtxSet.stackOnly (hPf.leg (i := 0) (by decide)) hMsoFc
  have hNext6 : AccountView.nextCursor (b.slotPtr 6) sFc1 = .ok (b.slotPtr 7) sFc1 :=
    wall_nextCursor_eq S (by omega) (hNd' 0 (by decide)) (hNd' 1 (by decide)) (hNd' 2 (by decide))
      hSz0 hSz1 hSz2 hCtxFc1.w ⟨6, by omega⟩ (hNd' 6 (by decide))
  have hNext7 : AccountView.nextCursor (b.slotPtr 7) sFc1 = .ok (b.slotPtr 8) sFc1 :=
    wall_nextCursor_eq S (by omega) (hNd' 0 (by decide)) (hNd' 1 (by decide)) (hNd' 2 (by decide))
      hSz0 hSz1 hSz2 hCtxFc1.w ⟨7, by omega⟩ (hNd' 7 (by decide))
  have hNext8 : UInt64.ofNat ms.length > 9 →
      AccountView.nextCursor (b.slotPtr 8) sFc1 = .ok trailStart sFc1 := by
    intro hGt9
    rcases hNAccts with ⟨hEq9, _, _⟩ | ⟨_, rfl, _⟩
    · rw [hEq9] at hGt9
      exact absurd hGt9 (by decide)
    · exact wall_nextCursor_eq S (by omega) (hNd' 0 (by decide)) (hNd' 1 (by decide))
        (hNd' 2 (by decide)) hSz0 hSz1 hSz2 hCtxFc1.w ⟨8, by omega⟩ (hNd' 8 (by decide))
  exact ⟨sClk, sSet, sFc1, sFc, hUnp, hNum, hMode, hReqQ, hStDsl, hCust, hClk, hOrac, hFind0,
    hReqMkt, hSet, hAlloc8, hStoreMkt, hNext6, hNext7, hNext8, hAlloc40, hStore5,
    hCtxClk, hCtxSet, hCtxFc, hPlainFc, hSpSet, hSpFc, hFcNe, hFc0, hFc1, hFc2, hFc3, hFc4, hArr0⟩

theorem liq1_full_arm_exec_gen {c : Chain} {ms : List TxAccMeta}
    (pAcct tAcct : ChainAcct)
    (S : LocalTxSetup c ms [liqTakOwnK] (liquidateIx 1 0) liqPid)
    (hLen : 9 ≤ ms.length)
    (hSpecsLen : S.slots.specs.length = ms.length)
    (hSlot : c.slot = 2)
    (hNd : ∀ i : Fin ms.length, i.val < 9 → S.slots.nonDup i = true)
    (hK0 : (ms[0]'(by omega)).key = liqDexK)
    (hK1 : (ms[1]'(by omega)).key = liqMktK)
    (hK2 : (ms[2]'(by omega)).key = liqPflK)
    (hK3 : (ms[3]'(by omega)).key = liqDestK)
    (hK4 : (ms[4]'(by omega)).key = liqMintK)
    (hK5 : (ms[5]'(by omega)).key = liqVaultK)
    (hK6 : (ms[6]'(by omega)).key = splTokenProgId)
    (hK7 : (ms[7]'(by omega)).key = liqTakPflK)
    (hK8 : (ms[8]'(by omega)).key = liqTakOwnK)
    (hW0 : (ms[0]'(by omega)).isWritable = true)
    (hW1 : (ms[1]'(by omega)).isWritable = true)
    (hW2 : (ms[2]'(by omega)).isWritable = true)
    (hW3 : (ms[3]'(by omega)).isWritable = true)
    (hW5 : (ms[5]'(by omega)).isWritable = true)
    (hW7 : (ms[7]'(by omega)).isWritable = true)
    (hD0 : c.acctOrEmpty liqDexK = liq1DexAcct)
    (hM0 : c.acctOrEmpty liqMktK = mkLiq1MktAcct)
    (hP0 : c.acctOrEmpty liqPflK = pAcct)
    (hT0 : c.acctOrEmpty liqTakPflK = tAcct)
    (hA3 : S.slots.acct ⟨3, by omega⟩ = liq0DestAcct)
    (hA4 : S.slots.acct ⟨4, by omega⟩ = Core.Abi.abiMintAcct)
    (hA5 : S.slots.acct ⟨5, by omega⟩ = liq1VaultAcct)
    (hPOwn : pAcct.owner = liqPid) (hTOwnA : tAcct.owner = liqPid)
    (hSzP : pAcct.data.size = PflOff.size.toNat)
    (hSzT : tAcct.data.size = PflOff.size.toNat)
    (hPMag : (PortfolioHeader.readBytes pAcct.data).magic = MAGIC_PORTFOLIO)
    (hPDex : (PortfolioHeader.readBytes pAcct.data).dex = liqDexK)
    (hAct0 : (legAt pAcct.data 0).active = 1)
    (hSide0 : (legAt pAcct.data 0).side = SIDE_LONG)
    (hMid0 : (legAt pAcct.data 0).marketId = 0)
    (hMkt0 : (legAt pAcct.data 0).market = liqMktK)
    (hRaw0 : (legAt pAcct.data 0).rawBasis = 2_000_000)
    (hEk0 : (legAt pAcct.data 0).entryK = K_ZERO)
    (hPnl0 : (legAt pAcct.data 0).posPnl = 0)
    {lk0 totLk0 fee : UInt64} {trailStart trailCnt : Ptr}
    (hNAccts : (UInt64.ofNat ms.length = 9 ∧ trailStart = 0 ∧ trailCnt = 0) ∨
      (UInt64.ofNat ms.length = 10 ∧ trailStart = S.slots.slotPtr 9 ∧ trailCnt = 1))
    (hFeeCase : (lk0 = 900_000 ∧ fee = 200_000) ∨ (lk0 = 100_000 ∧ fee = 100_000))
    (hFeeTot : fee ≤ totLk0) (hFee5900 : fee ≤ 5_900_000)
    (hSpl : SplTransferFacts liq1VaultAcct Core.Abi.abiMintAcct liq0DestAcct liqMintK liqVaultK fee 6)
    (hFit0 : SyncFits (legAt pAcct.data 0) liq1M0 (PortfolioHeader.readBytes pAcct.data))
    (hH1Cap : (refHdr (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0).capital = 0)
    (hH1TotLk : (refHdr (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0).totalLockedMm = totLk0)
    (hL1Lk : (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).lockedMm = lk0)
    (_hL1Mm : (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).cachedMm = 1_000_000)
    (hL1Pnl : (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2).posPnl = 0)
    (hFreshFn : ∀ {sFc : SvmState} {fc : Ptr},
      let b := S.slots
      Ctx b.sPre sFc (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        liq1D0 liq1M0 (refHdr (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0)
        (refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2) →
      fc ≠ 0 →
      sFc.readU64 (fc + FreshCtx.progIdOff) = b.progIdPtr →
      sFc.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 →
      sFc.readU64 (fc + FreshCtx.nArrOff) = 1 →
      sFc.readU64 (fc + FreshCtx.trailStartOff) = trailStart →
      sFc.readU64 (fc + FreshCtx.trailCntOff) = trailCnt →
      sFc.readU64 (fc + 40) = b.slotPtr 1 →
      checkAllLegsFreshLoop (b.dataPtr 2) fc 2 0 false sFc = .ok () sFc ∧
      ∃ totMm portEq,
        sumPortfolioMmLoop (b.dataPtr 2) 0 0 sFc = .ok totMm sFc ∧
        sumPortfolioEqLoop (b.dataPtr 2) fc 2 0 0 sFc = .ok portEq sFc ∧
        portEq < totMm)
    (hFit3 : SyncFits (debitLeg
        { refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2 with
            lockedMm := lk0 - fee } 2_000_000) liq1M1
        { refHdr (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 with
            totalLockedMm := totLk0 - fee })
    (hDebRaw : (debitLeg
        { refLeg (PortfolioHeader.readBytes pAcct.data) (legAt pAcct.data 0) liq1M0 2 with
            lockedMm := lk0 - fee } 2_000_000).rawBasis = 0)
    (hLT0Eq : legAt tAcct.data 0 = liq1LT0)
    (hLT2Eq : refLeg (PortfolioHeader.readBytes tAcct.data) liq1LT1 liq1M0 2 = liq1LT2)
    (hTMag : (PortfolioHeader.readBytes tAcct.data).magic = MAGIC_PORTFOLIO)
    (hTDex : (PortfolioHeader.readBytes tAcct.data).dex = liqDexK)
    (hTOwn : (PortfolioHeader.readBytes tAcct.data).owner = liqTakOwnK)
    (hTZero : ∀ j : Nat, j < 8 → (legAt tAcct.data j).active = 0)
    (hFit1 : SyncFits liq1LT1 liq1M0 (PortfolioHeader.readBytes tAcct.data))
    (hFit2 : SyncFits (liq1LT3 2_000_000) liq1M1
      (refHdr (PortfolioHeader.readBytes tAcct.data) liq1LT1 liq1M0))
    (hLT4 :
      let HT1 := refHdr (PortfolioHeader.readBytes tAcct.data) liq1LT1 liq1M0
      let HT2 := refHdr HT1 (liq1LT3 2_000_000) liq1M1
      let LT4 := refLeg HT1 (liq1LT3 2_000_000) liq1M1 2
      LT4.side = SIDE_LONG ∧ LT4.rawBasis = 2_000_000 ∧ LT4.entryK = K_ZERO ∧
      LT4.bankruptMark = 0 ∧ LT4.lastRefreshSlot = 2 ∧ LT4.market = liqMktK ∧
      LT4.lockedMm = 1_000_000 ∧ LT4.cachedMm = 1_000_000 ∧ LT4.cachedIm = 2_000_000 ∧
      HT2.capital.toNat + HT2.totalLockedMm.toNat < 2 ^ 64 ∧
      HT2.totalIm.toNat ≤ HT2.capital.toNat + HT2.totalLockedMm.toNat) :
    let b := S.slots
    let HT1 := refHdr (PortfolioHeader.readBytes tAcct.data) liq1LT1 liq1M0
    let HT2 := refHdr HT1 (liq1LT3 2_000_000) liq1M1
    ∃ sPost,
      Percolator.Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      MemStackOr b.sPre sPost
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) ∧
      (Dex.read sPost (b.dataPtr 0)).vaultBalance = 5_900_000 - fee ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis = 0 ∧
      PortfolioHeader.read sPost (b.dataPtr 7) = HT2 ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).rawBasis = 2_000_000 := by
  let b := S.slots
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  obtain ⟨_, _, _, _, _, hMark, _, _, _, _, hFeeB, hOiL, hRawL, _, _, _⟩ := liq1_mkt_props
  have hA0 : b.acct ⟨0, by omega⟩ = liq1DexAcct := by
    have h0 : b.acct ⟨0, by omega⟩ = c.acctOrEmpty (ms[0]'(by omega)).key := by
      simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [h0, hK0]
    exact hD0
  have hA1 : b.acct ⟨1, by omega⟩ = mkLiq1MktAcct := by
    have h1 : b.acct ⟨1, by omega⟩ = c.acctOrEmpty (ms[1]'(by omega)).key := by
      simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [h1, hK1]
    exact hM0
  have hA2 : b.acct ⟨2, by omega⟩ = pAcct := by
    have h2 : b.acct ⟨2, by omega⟩ = c.acctOrEmpty (ms[2]'(by omega)).key := by
      simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [h2, hK2]
    exact hP0
  have hA7 : b.acct ⟨7, by omega⟩ = tAcct := by
    have h7 : b.acct ⟨7, by omega⟩ = c.acctOrEmpty (ms[7]'(by omega)).key := by
      simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [h7, hK7]
    exact hT0
  have hSz2 : (b.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat := hA2 ▸ hSzP
  have hSz7 : (b.acct ⟨7, by omega⟩).data.size = PflOff.size.toNat := hA7 ▸ hSzT
  obtain ⟨sClk, sSet, sFc1, sFc, hUnp, hNum, hMode, hReqQ, hStDsl, hCust, hClk, hOrac, hFind0,
    hReqMkt, hSet, hAlloc8, hStoreMkt, hNext6, hNext7, hNext8, hAlloc40, hStore5,
    hCtxClk, hCtxSet, hCtxFc, hPlainFc, hSpSet, hSpFc, hFcNe, hFc0, hFc1, hFc2, hFc3, hFc4, hArr0⟩ :=
    liq1_pre_fresh_stage_gen pAcct S hLen hSpecsLen hSlot hNd hK0 hK1 hK2 hK3 hK4 hK5 hK6
      hW0 hW1 hW2 hD0 hM0 hP0 hA4 hA5 hPOwn hSzP hPMag hPDex hAct0 hSide0 hMid0 hMkt0 hRaw0
      hEk0 hPnl0 hNAccts hFit0
  obtain ⟨hFreshVic, totMm, portEq, hTotMm, hPortEq, hPortLt⟩ :=
    hFreshFn hCtxFc hFcNe hFc0 hFc1 hFc2 hFc3 hFc4 hArr0
  obtain ⟨sF1, sF2, sF3, sF4, sFee, hF1, hF2, hF3, hF4, hDecF4, hBumpF4, hCpiRun,
    hDexFee, hMktFee, hPflFee, hLegFee, hHTFee, hLTFee, hTakLegs, hSpFee,
    hFc0Fee, hFc1Fee, hFc2Fee, _, _, hArr0Fee, hFeeMso⟩ :=
    liq1_stage_fee_gen S hLen (fun i hi => hNd i (by omega)) hA0 hA1 hA3 hA4 hA5
      hK0 hK4 hK5 hK6 hW3 hW5 hSz2 hSz7 hH1TotLk hFeeTot hFee5900 hSpl
      hSpSet hCtxFc hPlainFc hSpFc hFc0 hFc1 hFc2 hFc3 hFc4 hArr0
  obtain ⟨sAlloc, sTSet, sCr, hNext6Fee, hNext7Fee, hNd7, hNd8, hSig8, hWr7, hNe27, hOwnMag7,
    hTDex, hTOwn, hAlloc, gTSide, hTSet, hCr, hImTak, hCtxVicCr, hRoomCr, hCrMso, hHTCr, hTakRawCr⟩ :=
    liq1_stage2b_taker_gen S hLen hNd hA0 hA1 hK0 hK1 hK2 hK7 hK8
      (by rw [hA1]
          rfl)
      (hA7 ▸ hTOwnA)
      hW7 hSz2 hSz7 hLT0Eq hLT2Eq hTMag hTDex hTOwn hFit1 hFit2 hLT4
      hSpSet hDexFee hMktFee hPflFee hLegFee (hA7 ▸ hHTFee) (hA7 ▸ hLTFee)
      (fun j hj => by rw [hTakLegs j hj, hA7]
                      exact hTZero j.toNat hj)
      hSpFee hFcNe hFc0Fee hFc1Fee hFc2Fee hArr0Fee hFeeMso
  obtain ⟨sDeb, sPost, hDeb, hFree, hPostMso, hDexVbPost, hVicRawPost, hHTPost, hTakRawPost⟩ :=
    liq1_stage3_close_gen S hLen (fun i hi => hNd i (by omega)) hA0 hA1 hSz2 hSz7
      hFit3 hDebRaw hCtxVicCr hRoomCr hCrMso hHTCr hTakRawCr
  refine ⟨sPost, ?_, hPostMso, hDexVbPost, hVicRawPost, hHTPost, hTakRawPost⟩
  rw [dispatch_route_op12 S (by decide) (by decide)]
  have gSide0 : Leg.get_side (legPtrAt fData 0) sClk = .ok SIDE_LONG sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).side sClk = _
    rw [hCtxClk.rl, hSide0]
  have gRaw0 : Leg.get_rawBasis (legPtrAt fData 0) sClk = .ok 2_000_000 sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).rawBasis sClk = _
    rw [hCtxClk.rl, hRaw0]
  have gOi0 : loadU64 mData (if (SIDE_LONG == SIDE_LONG) = true then Market.oiLongOff else
      Market.oiShortOff) sClk = .ok 2_000_000 sClk := by
    change SvmStep.ok (Market.read sClk mData).oiLong sClk = _
    rw [hCtxClk.rm]
    exact congrArg (SvmStep.ok · sClk) hOiL
  have gCapS : PortfolioHeader.get_capital fData sSet = .ok 0 sSet := by
    change SvmStep.ok (PortfolioHeader.read sSet fData).capital sSet = _
    rw [hCtxSet.rh, hH1Cap]
  have gLkS : Leg.get_lockedMm (legPtrAt fData 0) sSet = .ok lk0 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).lockedMm sSet = _
    rw [hCtxSet.rl, hL1Lk]
  have gPnlS : Leg.get_posPnl (legPtrAt fData 0) sSet = .ok 0 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).posPnl sSet = _
    rw [hCtxSet.rl, hL1Pnl]
  have gMarkF : Market.get_markPrice mData sFc = .ok 10_000_000 sFc := by
    change SvmStep.ok (Market.read sFc mData).markPrice sFc = _
    rw [hCtxFc.rm]
    exact congrArg (SvmStep.ok · sFc) hMark
  have gEffF : sideEffQty mData SIDE_LONG 2_000_000 sFc = .ok 2_000_000 sFc := by
    unfold sideEffQty
    have g1 : loadU64 mData Market.oiLongOff sFc = .ok 2_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).oiLong sFc = _
      rw [hCtxFc.rm]
      exact congrArg (SvmStep.ok · sFc) hOiL
    have g2 : loadU64 mData Market.rawBasisLongOff sFc = .ok 2_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).rawBasisLong sFc = _
      rw [hCtxFc.rm]
      exact congrArg (SvmStep.ok · sFc) hRawL
    rw [ite_eq_left (by decide), bind_ok g1, ite_eq_left (by decide), bind_ok g2]
    unfold effQtyCeil
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rfl
  have gNotF : Math.mulDiv64Ceil 2_000_000 10_000_000 POS_SCALE sFc = .ok 20_000_000 sFc := by
    unfold Math.mulDiv64Ceil
    have hMd : Math.mulDiv64 2_000_000 10_000_000 POS_SCALE sFc = .ok 20_000_000 sFc :=
      (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
    rw [bind_ok (require_succeeds _ _ sFc (by decide)), ite_eq_right (by decide),
      bind_ok hMd, ite_eq_left (by decide), ite_eq_left (by decide)]
    rfl
  have gFeeF : Market.get_liqFeeBps mData sFc = .ok 100 sFc := by
    change SvmStep.ok (Market.read sFc mData).liqFeeBps sFc = _
    rw [hCtxFc.rm]
    exact congrArg (SvmStep.ok · sFc) hFeeB
  have gMaxF : Math.mulDiv64 20_000_000 100 BPS_DEN sFc = .ok 200_000 sFc :=
    (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
  have gOiFee : Market.get_oiLong mData sFee = .ok 2_000_000 sFee := by
    change SvmStep.ok (Market.read sFee mData).oiLong sFee = _
    rw [hMktFee]
    exact congrArg (SvmStep.ok · sFee) hOiL
  have hAdd1 : checkedAdd64 0 lk0 sFc = .ok lk0 sFc := by
    rcases hFeeCase with ⟨rfl, _⟩ | ⟨rfl, _⟩
    all_goals exact checkedAdd64_succeeds _ _ sFc (by decide)
  exact handleLiquidateDsl_mode1_full_gen_fwd (hNAccts.imp (fun h => h) (fun h => ⟨h.1, h.2.2⟩))
    hFeeCase hUnp hNum hMode hReqQ hStDsl hCust hClk hOrac hFind0 hReqMkt gSide0 gRaw0 gOi0
    hSet gCapS gLkS gPnlS hAlloc8 hStoreMkt hNext6 hNext7 hNext8 hAlloc40 hStore5 hFreshVic
    hAdd1 hTotMm hPortEq hPortLt gMarkF gEffF gNotF gFeeF gMaxF hF1 hF2 hF3 hF4 hDecF4 hBumpF4
    hCpiRun hNext6Fee hNext7Fee hNd7 hNd8 hSig8 hWr7 hNe27 hOwnMag7 hTDex hTOwn gOiFee hAlloc
    gTSide hTSet hCr hImTak hDeb hFree

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
