import Percolator.Core.Proofs.LiquidateDslNVMode1Fee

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
open Percolator.Verify.PromiseCoreKernelFootprints (Rec findOrAllocLegSlot_foot wspan_off)
open Percolator.Verify.PromiseCoreKernelFwd
  (Synced SyncFits refHdr refLeg freeLegIfEmpty_fwd syncLegMargins_fwd settleAndRefreshLeg_fwd
   debitLegRaw_fwd findLegLoop_fwd debitLeg debitMkt clock_eq room_sub40 allocAt so64 soSp
   leg_in_pfl wall_sub other_of)
open Percolator.Core.Proofs.LiqHelpers

/-! ### Mode 1 Staged Forward Lemmas (`liq1_stage1_settle`, `liq1_stage2_fresh_and_taker`) -/

private theorem readDataU32_0_eq (acc : Ptr) (s : SvmState) (v : UInt32)
    (h : (PortfolioHeader.read s (AccountView.dataPtr acc)).magic = v) :
    AccountView.readDataU32 acc 0 s = .ok v s := by
  unfold AccountView.readDataU32 rawLoadU32
  have h1 : ABI.accDataOffset + (0 : UInt64) = ABI.accDataOffset := rfl
  rw [h1]
  change SvmStep.ok (s.readU32 (AccountView.dataPtr acc)) s = SvmStep.ok v s
  rw [← h]
  unfold PortfolioHeader.read
  simp only [UInt64.add_zero]

theorem liq1_stage1_settle (reqQty q : UInt64)
    (hCase : (reqQty = 0 ∧ q = 2_000_000) ∨ (reqQty = 500_000 ∧ q = 500_000))
    (S : LocalTxSetup liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    ∃ sClk sSet,
      checkLiqStateDsl (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre = .ok 0 b.sPre ∧
      checkLiqCustodyDsl (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) b.sPre =
        .ok () b.sPre ∧
      Kernels.getClockSlot b.sPre = .ok 2 sClk ∧
      checkOracleFresh mData 2 sClk = .ok () sClk ∧
      findLegLoop fData 0 0 sClk = .ok 0 sClk ∧
      Leg.require_market (legPtrAt fData 0) (AccountView.keyPtr (b.slotPtr 1)) PErr.marketMismatch sClk =
        .ok () sClk ∧
      settleAndRefreshLeg dData mData fData 0 2 false sClk = .ok 0 sSet ∧
      Ctx b.sPre sClk dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 liq1H0 liq1L0 ∧
      Ctx b.sPre sSet dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 liq1H1 liq1L1 ∧
      (sSet.stackSp.toNat ≥ 2000 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
      PlainEq b.sPre sSet := by
  let b := S.slots
  obtain ⟨hSzM, hMMag, hMDex, hMStat, hMId, _, hMLast, hMStale,
    _, _, _, _, _, hKL, _, _⟩ := liq1_mkt_props
  obtain ⟨hSzD, _, hSzP, _, hDMag, hDMint, hDVault, hPMag, hPDex, _, _, _, _,
    hLAct, hLSide, _, hLId, hLMkt, hLRaw, hLEntry, hLPnl, _⟩ := liq1_data_props
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  have hRdD0 : Dex.read b.sPre dData = liq1D0 :=
    (Dex.readBytes_eq_read_pre b (rfl : b.nonDup ⟨0, by decide⟩ = true) (by
      change Dex.size.toNat ≤ liq1DexAcct.data.size
      omega)).symm
  have hRdM0 : Market.read b.sPre mData = liq1M0 :=
    (Market.readBytes_eq_read_pre b (rfl : b.nonDup ⟨1, by decide⟩ = true) (by
      change Market.size.toNat ≤ mkLiq1MktAcct.data.size
      omega)).symm
  have hRdH0 : PortfolioHeader.read b.sPre fData = liq1H0 :=
    (PortfolioHeader.readBytes_eq_read_pre b (rfl : b.nonDup ⟨2, by decide⟩ = true) (by
      change PortfolioHeader.size.toNat ≤ liq1PflAcct.data.size
      have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
      omega)).symm
  have hRdL0 : Leg.read b.sPre (legPtrAt fData 0) = liq1L0 :=
    (legAt_eq_read_pre b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP (by decide : 0 < 8)).symm
  have hCtx0 : Ctx b.sPre b.sPre dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 liq1H0 liq1L0 :=
    ⟨hRdD0, hRdM0, hRdH0, hRdL0, MemStackOr.refl _ _⟩
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f3 := S.facts 3 (by decide)
  have f4 := S.facts 4 (by decide)
  have f5 := S.facts 5 (by decide)
  have f6 := S.facts 6 (by decide)
  have fk0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = liqDexK := f0.key
  have fk1 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = liqMktK := f1.key
  have fk2 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = liqPflK := f2.key
  have fk3 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)) = liqDestK := f3.key
  have fk4 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)) = liqMintK := f4.key
  have fk5 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 5)) = liqVaultK := f5.key
  have fk6 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 6)) = splTokenProgId := f6.key
  have fo4 : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 4)) = splTokenProgId := f4.owner
  have fo5 : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 5)) = splTokenProgId := f5.owner
  have hdPtrEq : AccountView.dataPtr (b.slotPtr 0) = dData := rfl
  have hmPtrEq : AccountView.dataPtr (b.slotPtr 1) = mData := rfl
  have hfPtrEq : AccountView.dataPtr (b.slotPtr 2) = fData := rfl
  have hStDsl : checkLiqStateDsl (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre =
      .ok 0 b.sPre := by
    have hC := checkLiqStateDsl_fwd
      (f0.writable_ne (S.metaWritable ⟨0, by decide⟩ rfl))
      (f1.writable_ne (S.metaWritable ⟨1, by decide⟩ rfl))
      (f2.writable_ne (S.metaWritable ⟨2, by decide⟩ rfl))
      (f0.owned rfl)
      (by rw [f0.dataLen]
          change UInt64.ofNat liq1DexAcct.data.size = Dex.size
          rw [hSzD]
          rfl)
      (by rw [hdPtrEq]
          have h1 : (Dex.read b.sPre dData).magic = MAGIC_DEX := by
            rw [hRdD0]
            exact hDMag
          simpa [Dex.read] using h1)
      (f1.owned rfl)
      (by rw [f1.dataLen]
          change UInt64.ofNat mkLiq1MktAcct.data.size = Market.size
          rw [hSzM]
          rfl)
      (by rw [hmPtrEq]
          have h1 : (Market.read b.sPre mData).magic = MAGIC_MARKET := by
            rw [hRdM0]
            exact hMMag
          simpa [Market.read] using h1)
      (f2.owned rfl)
      (by rw [f2.dataLen]
          change UInt64.ofNat liq1PflAcct.data.size = PflOff.size
          rw [hSzP]
          rfl)
      (by rw [hfPtrEq]
          have h1 : (PortfolioHeader.read b.sPre fData).magic = MAGIC_PORTFOLIO := by
            rw [hRdH0]
            exact hPMag
          simpa [PortfolioHeader.read] using h1)
      (by rw [fk0, fk1]
          decide)
      (by rw [fk0, fk2]
          decide)
      (by rw [fk1, fk2]
          decide)
      (by rw [hmPtrEq, fk0]
          have h1 : (Market.read b.sPre mData).dex = liqDexK := by
            rw [hRdM0]
            exact hMDex
          simpa [Market.read] using h1)
      (by rw [hfPtrEq, fk0]
          have h1 : (PortfolioHeader.read b.sPre fData).dex = liqDexK := by
            rw [hRdH0]
            exact hPDex
          simpa [PortfolioHeader.read] using h1)
      (by rw [hmPtrEq]
          have h1 : (Market.read b.sPre mData).status = STATUS_ACTIVE := by
            rw [hRdM0]
            exact hMStat
          simpa [Market.read] using h1)
    have hMid0 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + Market.marketIdOff) = 0 := by
      rw [hmPtrEq]
      have h1 : (Market.read b.sPre mData).marketId = 0 := by
        rw [hRdM0]
        exact hMId
      simpa [Market.read] using h1
    rwa [hMid0] at hC
  have hCust : checkLiqCustodyDsl (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5)
      (b.slotPtr 6) b.sPre = .ok () b.sPre :=
    checkLiqCustodyDsl_fwd fk6
      (by rw [hdPtrEq, fk4]
          have h1 : (Dex.read b.sPre dData).quoteMint = liqMintK := by
            rw [hRdD0]
            exact hDMint
          simpa [Dex.read] using h1)
      (by rw [hdPtrEq, fk5]
          have h1 : (Dex.read b.sPre dData).vaultPda = liqVaultK := by
            rw [hRdD0]
            exact hDVault
          simpa [Dex.read] using h1)
      (by rw [fo4, fk6])
      (by rw [fo5, fk6])
      (by rw [fk3, fk5]
          decide)
  have hRoomPre : StackRoom b.sPre 256 :=
    ⟨by change 256 ≤ STACK_MEM_HI.toNat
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
    have gLast : Market.get_lastOracleSlot mData sClk = .ok 1 sClk := by
      change SvmStep.ok (Market.read sClk mData).lastOracleSlot sClk = _
      rw [hCtxClk.rm]
      exact congrArg (SvmStep.ok · sClk) hMLast
    have gMax : Market.get_maxStaleness mData sClk = .ok 10 sClk := by
      change SvmStep.ok (Market.read sClk mData).maxStaleness sClk = _
      rw [hCtxClk.rm]
      exact congrArg (SvmStep.ok · sClk) hMStale
    rw [bind_ok gLast, bind_ok gMax, ite_eq_left (by decide),
      require_succeeds _ _ sClk (by decide)]
  have hFind0 : findLegLoop fData 0 0 sClk = .ok 0 sClk :=
    findLegLoop_fwd fData 0 0 sClk (by decide) ⟨by
      have hA : liq1L0.active = 1 := hLAct
      rw [hCtxClk.rl, hA]
      decide, by
      rw [hCtxClk.rl]
      exact hLId⟩ (by
        intro j _ hj0
        have : (0 : UInt64).toNat = 0 := rfl
        omega)
  have hClkSlot1Key : readPubkey sClk (AccountView.keyPtr (b.slotPtr 1)) = liqMktK := by
    have hInfo1 := b.slot_info (i := ⟨1, by decide⟩) rfl
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have h2 : (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
    have hAdd : (b.slotPtr 1 + ABI.accKeyOffset).toNat = (b.slotPtr 1).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hEq : readPubkey sClk (AccountView.keyPtr (b.slotPtr 1)) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) :=
      readPubkey_eq_of_mem_agree (by
        change (b.slotPtr 1 + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64
        omega) fun x hx => hClkCert.mem x fun hW => hW.elim
          (fun hSt => by
            have h1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := hInfo1.1
            have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            unfold inSpanNat at hx
            change (b.slotPtr 1 + ABI.accKeyOffset).toNat ≤ x.toNat ∧ _ at hx
            omega)
          False.elim
    exact hEq.trans fk1
  have hReqMkt : Leg.require_market (legPtrAt fData 0) (AccountView.keyPtr (b.slotPtr 1))
      PErr.marketMismatch sClk = .ok () sClk :=
    (requireKeyEq_ok_iff ..).mpr ⟨by
      change (Leg.read sClk (legPtrAt fData 0)).market = readPubkey sClk (AccountView.keyPtr (b.slotPtr 1))
      rw [hCtxClk.rl, hClkSlot1Key]
      exact hLMkt, rfl⟩
  have hQCase : q = 2_000_000 ∨ q = 500_000 := hCase.elim (fun h => .inl h.2) (fun h => .inr h.2)
  have hRoomClk : StackRoom sClk 40 := (room_sub40 hRoomPre hSpClk).mono (by decide)
  obtain ⟨sSet, hSet, hSySet⟩ := settleAndRefreshLeg_fwd hPf (i := 0) (by decide) 2 false
    hCtxClk hRoomClk liq1_sf0
    (fun _ _ => by
      have hLE : liq1L0.entryK = K_ZERO := hLEntry
      have hLS : liq1L0.side = SIDE_LONG := hLSide
      have hMK : liq1M0.kLong = K_ZERO := hKL
      rw [hLE]
      change K_ZERO = if (liq1L0.side == SIDE_LONG) = true then liq1M0.kLong else liq1M0.kShort
      rw [hLS]
      exact hMK.symm)
    hLPnl
  have hCtxSet := hSySet.ref.2
  have hStepSet := hSySet.ref.1
  have hSpSet : sSet.stackSp.toNat ≥ 2000 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hStepSet.1
    have h2 := hStepSet.2
    have hPreSp : b.sPre.stackSp = STACK_MEM_HI := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hHi : STACK_MEM_HI.toNat ≥ 4000 := by decide
    have hClkN : sClk.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
      rw [hSpClk, hPreSp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h40]
    exact ⟨by omega, Nat.le_trans h2 (by omega)⟩
  have hPlainSet : PlainEq b.sPre sSet :=
    (plainEq_of_getClockSlot hClk).trans
      (plainEq_of_settleAndRefreshLeg_noPnl
        (by rw [hCtxClk.rl]
            exact hLSide)
        (by rw [hCtxClk.rl]
            exact hLRaw)
        (by rw [hCtxClk.rl]
            exact hLPnl)
        (by rw [hCtxClk.rl, hCtxClk.rm]
            have hLE : liq1L0.entryK = K_ZERO := hLEntry
            have hMK : liq1M0.kLong = K_ZERO := hKL
            rw [hLE, hMK]) hSet)
  exact ⟨sClk, sSet, hStDsl, hCust, hClk, hOrac, hFind0, hReqMkt, hSet, hCtxClk, hCtxSet,
    hSpSet, hPlainSet⟩

theorem liq1_stage2a_fresh (reqQty : UInt64)
    (hCase : reqQty = 0 ∨ reqQty = 500_000)
    (S : LocalTxSetup liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid)
    {sSet : SvmState}
    (hCtxSet :
      let b := S.slots
      Ctx b.sPre sSet (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        liq1D0 liq1M0 liq1H1 liq1L1)
    (hSpSet : sSet.stackSp.toNat ≥ 2000 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPlainSet : PlainEq S.slots.sPre sSet) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    let mktArr := sSet.stackSp - 8
    let fc := mktArr - 40
    ∃ sFc1 sFc,
      stackAlloc 8 sSet = .ok mktArr { sSet with stackSp := mktArr } ∧
      storeU64 mktArr 0 (b.slotPtr 1) { sSet with stackSp := mktArr } = .ok () sFc1 ∧
      AccountView.nextCursor (b.slotPtr 6) sFc1 = .ok (b.slotPtr 7) sFc1 ∧
      AccountView.nextCursor (b.slotPtr 7) sFc1 = .ok (b.slotPtr 8) sFc1 ∧
      stackAlloc 40 sFc1 = .ok fc { sFc1 with stackSp := fc } ∧
      (∀ {α : Type} (k : SolanaM α),
        (do
          storeU64 fc 0 b.progIdPtr
          storeU64 fc 8 mktArr
          storeU64 fc 16 1
          storeU64 fc 24 0
          storeU64 fc 32 0
          k) { sFc1 with stackSp := fc } = k sFc) ∧
      checkAllLegsFreshLoop fData fc 2 0 false sFc = .ok () sFc ∧
      Ctx b.sPre sFc dData mData fData (legPtrAt fData 0) liq1D0 liq1M0 liq1H1 liq1L1 ∧
      PlainEq b.sPre sFc ∧
      sFc.stackSp = fc ∧ fc ≠ 0 ∧
      sFc.readU64 (fc + FreshCtx.progIdOff) = b.progIdPtr ∧
      sFc.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 ∧
      sFc.readU64 (fc + FreshCtx.nArrOff) = 1 ∧
      sFc.readU64 (fc + 40) = b.slotPtr 1 ∧
      MemStackOr b.sPre sFc (b.inDirtyDataSlots [0, 1, 2, 7]) := by
  let b := S.slots
  have _ := hCase
  obtain ⟨hSzM, hMMag, _, _, _, hMark, hMLast, _, hImB, hMmB, _,
    hOiL, hRawL, hKL, _, hMinMm⟩ := liq1_mkt_props
  obtain ⟨hSzD, _, hSzP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hVicTail, _, _, _, _, _⟩ := liq1_data_props
  obtain ⟨hL1Side, hL1Raw, hL1Entry, hL1Bk, hL1Mm, hL1Im, hL1Slot, _, _, hL1Mkt, _⟩ := liq1_vic_props
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  have hRdL0 : ∀ j : Nat, j < 8 →
      Leg.read b.sPre (legPtrAt fData (UInt64.ofNat j)) = legAt liq1PflAcct.data j :=
    fun j hj => (legAt_eq_read_pre b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP hj).symm
  have f1 := S.facts 1 (by decide)
  have fk1 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = liqMktK := f1.key
  have hmPtrEq : AccountView.dataPtr (b.slotPtr 1) = mData := rfl
  have hStF := setup_fresh_stack (mkt := b.slotPtr 1) (pidPtr := b.progIdPtr)
    ⟨by omega, hSpSet.2⟩
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  obtain ⟨sFc1, hFc1Def⟩ : ∃ u,
      ({ sSet with stackSp := mktArr } : SvmState).writeU64 mktArr (b.slotPtr 1) = u := ⟨_, rfl⟩
  let sFc2 := ({ sFc1 with stackSp := fc } : SvmState)
  obtain ⟨sFc, hFcDef⟩ : ∃ u,
      ((((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64
        (fc + 16) 1).writeU64 (fc + 24) 0).writeU64 (fc + 32) 0 = u := ⟨_, rfl⟩
  have hStF' := hStF
  dsimp only [mktArr, fc, sFc2] at hStF' hFcDef
  rw [hFc1Def] at hStF'
  rw [hFcDef] at hStF'
  have hCtxFc := hCtxSet.stackOnly (hPf.leg (i := 0) (by decide)) hStF'.2.2.2.2.2.1
  have hWallSub012 (x : Ptr) (hx : Wall dData mData fData (legPtrAt fData 0) x) :
      b.inDirtyDataSlots [0, 1, 2] x :=
    wall_sub_dirty b (by decide) rfl rfl rfl hSzD hSzM hSzP hPf
      (dirty := [0, 1, 2]) (by simp) (by simp) (by simp) hx
  have hHdrAgree (u : SvmState) (hU : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2, 7]))
      (i : Fin liq1Metas.length) :
      ∀ x, inSpanNat (b.slotPtr i.val) 88 x → u.mem x = b.sPre.mem x := fun x hx => by
    have hInfoI := b.slot_info (i := i) rfl
    refine hU x fun hW => hW.elim
      (fun hSt => by
        have := hInfoI.1
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        unfold inSpanNat at hx
        omega)
      (fun ⟨j, _, _, hInJ⟩ => by
        have hP88 : (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88 := by
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have := (b.slot_info (i := j) rfl).2.1
          exact u64_add_toNat_noWrap (by omega)
        by_cases hEq : j = i
        · subst hEq
          unfold inSpanNat at hx hInJ
          change (b.slotPtr j.val + 88).toNat ≤ x.toNat ∧ _ at hInJ
          omega
        · have hInFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) i.val)
              (liq1Chain.acctOrEmpty (liq1Metas[i.val]'i.isLt).key).data.size x := by
            have hEqS : accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) i.val =
                b.slotPtr i.val := rfl
            have hEqSz : (liq1Chain.acctOrEmpty (liq1Metas[i.val]'i.isLt).key).data.size =
                (b.acct i).data.size := rfl
            unfold inSlotFull inSpanNat
            rw [hEqS, hEqSz]
            unfold inSpanNat at hx
            omega
          have hInFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) j.val)
              (liq1Chain.acctOrEmpty (liq1Metas[j.val]'j.isLt).key).data.size x := by
            have hEqS : accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) j.val =
                b.slotPtr j.val := rfl
            have hEqSz : (liq1Chain.acctOrEmpty (liq1Metas[j.val]'j.isLt).key).data.size =
                (b.acct j).data.size := rfl
            have hD : b.dataPtr j.val = b.slotPtr j.val + 88 := rfl
            unfold inSlotFull inSpanNat
            rw [hEqS, hEqSz]
            unfold inSpanNat at hInJ
            rw [hD, hP88] at hInJ
            omega
          exact inSlotFull_disjoint_of_ne liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid b.hB
            j.isLt i.isLt (fun e => hEq (Fin.ext e)) (b.hNonDup j rfl) (b.hNonDup i rfl) hInFullI hInFullJ)
  have hFcMso0127 : MemStackOr b.sPre sFc (b.inDirtyDataSlots [0, 1, 2, 7]) :=
    hCtxFc.w.weaken fun x hx => by
      obtain ⟨j, hj, hNd, hIn⟩ := hWallSub012 x hx
      exact ⟨j, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
                   omega, hNd, hIn⟩
  have hFc1Mso0127 : MemStackOr b.sPre sFc1 (b.inDirtyDataSlots [0, 1, 2, 7]) := by
    rw [← hFc1Def]
    have hSt1 : MemStackOr sSet
        (({ sSet with stackSp := mktArr } : SvmState).writeU64 mktArr (b.slotPtr 1))
        (Wall dData mData fData (legPtrAt fData 0)) :=
      (so64 (soSp (MemStackOr.refl _ _) mktArr) mktArr (b.slotPtr 1) (by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hMA : mktArr.toNat = sSet.stackSp.toNat - 8 := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
        omega)).weaken fun _ => False.elim
    exact (hCtxSet.w.trans_same hSt1).weaken fun x hx => by
      obtain ⟨j, hj, hNd, hIn⟩ := hWallSub012 x hx
      exact ⟨j, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
                   omega, hNd, hIn⟩
  have hNextSlot (u : SvmState) (hU : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2, 7]))
      (k : Fin liq1Metas.length) (hkLt : k.val < 8) :
      AccountView.nextCursor (b.slotPtr k.val) u = .ok (b.slotPtr (k.val + 1)) u := by
    have hInfoK := b.slot_info (i := k) rfl
    have hPre := b.validInput.nextCursor_at (k := k.val) (by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      change k.val < 9
      omega)
    have hA8 : u.readU8 (b.slotPtr k.val) = b.sPre.readU8 (b.slotPtr k.val) :=
      hHdrAgree u hU k (b.slotPtr k.val) (by
        unfold inSpanNat
        omega)
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hInfoK2 : (b.slotPtr k.val).toNat + 88 + (b.acct k).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
    have hAdd : (b.slotPtr k.val + ABI.accDataLenOffset).toNat = (b.slotPtr k.val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have hA64 : u.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => hHdrAgree u hU k x (by
        unfold inSpanNat at hx ⊢
        omega)
    have h1 := (nextCursor_ok_iff (b.slotPtr k.val) (b.slotPtr (k.val + 1)) b.sPre b.sPre).mp hPre
    refine (nextCursor_ok_iff (b.slotPtr k.val) (b.slotPtr (k.val + 1)) u u).mpr ⟨rfl, ?_⟩
    rw [hA8, hA64]
    exact h1.2
  have hPidAgree (u : SvmState) (hU : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2, 7])) :
      readPubkey u b.progIdPtr = readPubkey b.sPre b.progIdPtr := by
    have hInfoP : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ b.progIdPtr.toNat ∧
        b.progIdPtr.toNat + 32 < 2 ^ 64 := b.disj_progId (i := ⟨0, by decide⟩) rfl
    refine readPubkey_eq_of_mem_agree (Nat.le_of_lt hInfoP.2) fun x hx =>
      hU x fun hW => hW.elim
        (fun hSt => by
          have hSep : STACK_MEM_HI.toNat ≤ (b.slotPtr 0).toNat :=
            Nat.le_of_lt (b.disj_stack (i := ⟨0, by decide⟩) rfl).1
          unfold inSpanNat at hx
          omega)
        (fun ⟨j, _, hNdJ, hInJ⟩ => by
          have hDj := b.disj_progId hNdJ
          have hInfoJ := b.slot_info hNdJ
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hA88 : (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88 :=
            u64_add_toNat_noWrap (by omega)
          unfold inSpanNat at hInJ hx
          change (b.slotPtr j.val + 88).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr j.val + 88).toNat +
              ((b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) at hInJ
          omega)
  have hSlotKeyEq (u : SvmState) (hU : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2, 7]))
      (i : Fin liq1Metas.length) :
      readPubkey u (AccountView.keyPtr (b.slotPtr i.val)) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) := by
    have hInfoI := b.slot_info (i := i) rfl
    have hInfoI2 : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hAdd : (b.slotPtr i.val + ABI.accKeyOffset).toNat = (b.slotPtr i.val).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_mem_agree (by
      change (b.slotPtr i.val + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64
      omega) fun x hx => hHdrAgree u hU i x (by
        unfold inSpanNat at hx ⊢
        change (b.slotPtr i.val + ABI.accKeyOffset).toNat ≤ x.toNat ∧
          x.toNat < (b.slotPtr i.val + ABI.accKeyOffset).toNat + 32 at hx
        change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88
        omega)
  have hSlotOwnEq (u : SvmState) (hU : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2, 7]))
      (i : Fin liq1Metas.length) :
      readPubkey u (AccountView.ownerPtr (b.slotPtr i.val)) =
        readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr i.val)) := by
    have hInfoI := b.slot_info (i := i) rfl
    have hInfoI2 : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have hAdd : (b.slotPtr i.val + ABI.accOwnerOffset).toNat = (b.slotPtr i.val).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_mem_agree (by
      change (b.slotPtr i.val + ABI.accOwnerOffset).toNat + 32 ≤ 2 ^ 64
      omega) fun x hx => hHdrAgree u hU i x (by
        unfold inSpanNat at hx ⊢
        change (b.slotPtr i.val + ABI.accOwnerOffset).toNat ≤ x.toNat ∧
          x.toNat < (b.slotPtr i.val + ABI.accOwnerOffset).toNat + 32 at hx
        change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88
        omega)
  have hSlotLenEq (u : SvmState) (hU : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2, 7]))
      (i : Fin liq1Metas.length) :
      u.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) := by
    have hInfoI := b.slot_info (i := i) rfl
    have hInfoI2 : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hAdd : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_mem_agree (by omega) fun x hx => hHdrAgree u hU i x (by
      unfold inSpanNat at hx ⊢
      omega)
  have hTailVicInactive : ∀ j : UInt64, 1 ≤ j → j.toNat < 8 →
      (Leg.read sFc (legPtrAt fData j)).active = 0 := by
    intro j hj1 hj8
    have hVpf : SpanValid fData PflOff.size := hPf.vp
    have hVlj := legSpanValid hVpf (UInt64.lt_iff_toNat_lt.mpr hj8)
    have hEqJ : (Leg.read sFc (legPtrAt fData j)).active =
        (Leg.read b.sPre (legPtrAt fData j)).active := by
      refine hCtxFc.w (legPtrAt fData j + Leg.activeOff) fun hW => hW.elim
        (fun hSt => by
          have h1 : STACK_MEM_HI.toNat ≤ (legPtrAt fData j).toNat := hVlj.1
          have h0 : Leg.activeOff = 0 := rfl
          rw [h0, UInt64.add_zero] at hSt
          omega)
        (fun hWall => by
          have hInJ : inSpan (legPtrAt fData j) Leg.size (legPtrAt fData j + Leg.activeOff) := by
            have h0 : Leg.activeOff.toNat = 0 := rfl
            have hLeg : Leg.size.toNat = 104 := by decide
            unfold inSpan
            rw [UInt64.add_zero]
            omega
          have hInP := leg_in_pfl hPf hj8 hInJ
          rcases hWall with hD | hM | hH | hL0
          · exact not_inSpan_of_spansDisjoint hPf.dp hInP (inFieldSpans_inSpan hPf.vd (by decide) hD)
          · exact not_inSpan_of_spansDisjoint hPf.mp hInP (inFieldSpans_inSpan hPf.vm (by decide) hM)
          · have hVh : SpanValid fData PortfolioHeader.size := legLayout.hdrSpan_valid hVpf
            have hHdr := inFieldSpans_inSpan hVh (by decide) hH
            have hLpJ := legPtrAt_toNat hVpf (UInt64.lt_iff_toNat_lt.mpr hj8)
            have hH144 : PortfolioHeader.size.toNat = 144 := by decide
            unfold inSpan at hHdr
            have h0 : Leg.activeOff = 0 := rfl
            rw [h0, UInt64.add_zero] at hHdr
            omega
          · have hLp0 := legPtrAt_toNat hVpf (by decide : (0 : UInt64) < MAX_LEGS)
            have hLpJ := legPtrAt_toNat hVpf (UInt64.lt_iff_toNat_lt.mpr hj8)
            have hL0S := inFieldSpans_inSpan (legSpanValid hVpf (by decide : (0 : UInt64) < MAX_LEGS))
              (by decide) hL0
            have h1 : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj1
            have hLeg : Leg.size.toNat = 104 := by decide
            have h0N : (0 : UInt64).toNat = 0 := rfl
            unfold inSpan at hL0S
            have h0 : Leg.activeOff = 0 := rfl
            rw [h0, UInt64.add_zero] at hL0S
            omega)
    have hJ : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    have hPreJ := hRdL0 j.toNat hj8
    rw [hJ] at hPreJ
    rw [hEqJ, hPreJ]
    have h1 : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj1
    have hIdx : j.toNat = (j.toNat - 1) + 1 := by omega
    rw [hIdx]
    exact hVicTail ⟨j.toNat - 1, by omega⟩
  have hVerVic := verifyLegFresh_std_fwd (p := fData) (mkt := b.slotPtr 1) (pidPtr := b.progIdPtr)
    (fc := fc) (s := sFc) (rl := false) (rawB := 2_000_000) (expMm := 1_000_000) (expIm := 2_000_000)
    hStF'.2.2.2.2.2.2.1 hStF'.2.2.2.2.2.2.2.1 hStF'.2.2.2.2.2.2.2.2.1 hStF'.2.2.2.2.2.2.2.2.2
    (fun e => by
      have := (b.slot_info (i := ⟨1, by decide⟩) rfl).1
      have : (0 : UInt64).toNat = 0 := rfl
      have : 0 < ACC_MEM_LO.toNat := by decide
      rw [e] at *
      omega)
    (by rw [hSlotKeyEq sFc hFcMso0127 ⟨1, by decide⟩, fk1]
        change liqMktK = (Leg.read sFc (legPtrAt fData 0)).market
        rw [hCtxFc.rl, hL1Mkt])
    (by rw [hSlotOwnEq sFc hFcMso0127 ⟨1, by decide⟩, hPidAgree sFc hFcMso0127]
        exact f1.owned rfl)
    (by rw [hSlotLenEq sFc hFcMso0127 ⟨1, by decide⟩, f1.dataLen]
        change UInt64.ofNat mkLiq1MktAcct.data.size = Market.size
        rw [hSzM]
        rfl)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hMMag)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hMLast)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hKL)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hOiL)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hRawL)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hMark)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hMmB)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hImB)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hMinMm)
    (by rw [hCtxFc.rl]
        exact hL1Side)
    (by rw [hCtxFc.rl]
        exact hL1Entry)
    (by rw [hCtxFc.rl]
        exact hL1Bk)
    (by rw [hCtxFc.rl]
        exact hL1Raw)
    (by rw [hCtxFc.rl]
        exact hL1Mm)
    (by rw [hCtxFc.rl]
        exact hL1Im)
    (.inl ⟨rfl, rfl, rfl⟩)
  have hFreshVic := freshLoop_one_fresh_fwd hStF'.2.2.2.1
    (by rw [hCtxFc.rl]
        exact hL1Slot)
    (fun h => by cases h) hVerVic hTailVicInactive
  have hStoreMkt : storeU64 mktArr 0 (b.slotPtr 1) { sSet with stackSp := mktArr } = .ok () sFc1 := by
    unfold storeU64 rawStoreU64
    rw [UInt64.add_zero, hFc1Def]
  have hStore5 : ∀ {α : Type} (k : SolanaM α),
      (do
        storeU64 fc 0 b.progIdPtr
        storeU64 fc 8 mktArr
        storeU64 fc 16 1
        storeU64 fc 24 0
        storeU64 fc 32 0
        k) sFc2 = k sFc := by
    intro α k
    have hW0 : storeU64 fc 0 b.progIdPtr sFc2 = .ok () (sFc2.writeU64 (fc + 0) b.progIdPtr) := rfl
    have hW1 : storeU64 fc 8 mktArr (sFc2.writeU64 (fc + 0) b.progIdPtr) =
        .ok () ((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr) := rfl
    have hW2 : storeU64 fc 16 1 ((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr) =
        .ok () (((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64 (fc + 16) 1) := rfl
    have hW3 : storeU64 fc 24 0
        (((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64 (fc + 16) 1) =
        .ok () ((((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64
          (fc + 16) 1).writeU64 (fc + 24) 0) := rfl
    have hW4 : storeU64 fc 32 0
        ((((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64
          (fc + 16) 1).writeU64 (fc + 24) 0) = .ok () sFc := by
      unfold storeU64 rawStoreU64
      exact congrArg (SvmStep.ok ()) hFcDef
    rw [bind_ok hW0, bind_ok hW1, bind_ok hW2, bind_ok hW3, bind_ok hW4]
  have hNext6 : AccountView.nextCursor (b.slotPtr 6) sFc1 = .ok (b.slotPtr 7) sFc1 :=
    hNextSlot sFc1 hFc1Mso0127 ⟨6, by decide⟩ (by decide)
  have hNext7 : AccountView.nextCursor (b.slotPtr 7) sFc1 = .ok (b.slotPtr 8) sFc1 :=
    hNextSlot sFc1 hFc1Mso0127 ⟨7, by decide⟩ (by decide)
  have hPlainFc1 : PlainEq b.sPre sFc1 := by
    rw [← hFc1Def]
    exact (hPlainSet.withStackSp mktArr).writeU64 mktArr (b.slotPtr 1)
  have hPlainFc : PlainEq b.sPre sFc := by
    rw [← hFcDef]
    exact (((((hPlainFc1.withStackSp fc).writeU64 (fc + 0) b.progIdPtr).writeU64
      (fc + 8) mktArr).writeU64 (fc + 16) 1).writeU64 (fc + 24) 0).writeU64 (fc + 32) 0
  exact ⟨sFc1, sFc, hStF'.1, hStoreMkt, hNext6, hNext7, hStF'.2.1, hStore5, hFreshVic, hCtxFc,
    hPlainFc, hStF'.2.2.1, hStF'.2.2.2.1, hStF'.2.2.2.2.2.2.1, hStF'.2.2.2.2.2.2.2.1,
    hStF'.2.2.2.2.2.2.2.2.1, hStF'.2.2.2.2.2.2.2.2.2, hFcMso0127⟩

theorem liq1_stage2b_taker (reqQty q : UInt64)
    (hCase : (reqQty = 0 ∧ q = 2_000_000) ∨ (reqQty = 500_000 ∧ q = 500_000))
    (S : LocalTxSetup liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid)
    {sSet sFee : SvmState}
    (hSpSet : sSet.stackSp.toNat ≥ 2000 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDexFee : Dex.read sFee (S.slots.dataPtr 0) = liq1DFee q)
    (hMktFee : Market.read sFee (S.slots.dataPtr 1) = liq1M0)
    (hPflFee : PortfolioHeader.read sFee (S.slots.dataPtr 2) = liq1HFee q)
    (hLegFee : Leg.read sFee (legPtrAt (S.slots.dataPtr 2) 0) = liq1LFee q)
    (hHTFee : PortfolioHeader.read sFee (S.slots.dataPtr 7) = liq1HT0)
    (hLTFee : Leg.read sFee (legPtrAt (S.slots.dataPtr 7) 0) = liq1LT0)
    (hTakAllZero : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read sFee (legPtrAt (S.slots.dataPtr 7) j)).active = 0)
    (hSpFee : sFee.stackSp = ((sSet.stackSp - 8) - 40) - 448)
    (hFcNe : (sSet.stackSp - 8) - 40 ≠ 0)
    (hFc0 : sFee.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.progIdOff) = S.slots.progIdPtr)
    (hFc1 : sFee.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.mktArrOff) =
      (sSet.stackSp - 8) - 40 + 40)
    (hFc2 : sFee.readU64 ((sSet.stackSp - 8) - 40 + FreshCtx.nArrOff) = 1)
    (hArr0 : sFee.readU64 ((sSet.stackSp - 8) - 40 + 40) = S.slots.slotPtr 1)
    (hFeeMso : MemStackOr S.slots.sPre sFee
      (fun x => S.slots.inDirtyDataSlots [0, 1, 2, 7] x ∨ S.slots.inDirtySlots [5, 3] x)) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    let lData := b.dataPtr 7
    let fc := (sSet.stackSp - 8) - 40
    ∃ sAlloc sTSet sCr,
      AccountView.nextCursor (b.slotPtr 6) sFee = .ok (b.slotPtr 7) sFee ∧
      AccountView.nextCursor (b.slotPtr 7) sFee = .ok (b.slotPtr 8) sFee ∧
      AccountView.requireNonDup (b.slotPtr 7) PErr.aliasedAccounts sFee = .ok () sFee ∧
      AccountView.requireNonDup (b.slotPtr 8) PErr.aliasedAccounts sFee = .ok () sFee ∧
      (AccountView.requireSigner (b.slotPtr 8)) sFee = .ok () sFee ∧
      (AccountView.requireWritable (b.slotPtr 7)) sFee = .ok () sFee ∧
      requireKeyNe (AccountView.keyPtr (b.slotPtr 2)) (AccountView.keyPtr (b.slotPtr 7))
        PErr.aliasedAccounts sFee = .ok () sFee ∧
      checkOwnedMagic (b.slotPtr 7) b.progIdPtr PflOff.size MAGIC_PORTFOLIO
        PErr.invalidMagic sFee = .ok () sFee ∧
      PortfolioHeader.require_dex lData (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch sFee =
        .ok () sFee ∧
      PortfolioHeader.require_owner lData (AccountView.keyPtr (b.slotPtr 8)) PErr.ownerMismatch sFee =
        .ok () sFee ∧
      findOrAllocLegSlot lData (AccountView.keyPtr (b.slotPtr 1)) 0 sFee = .ok 0 sAlloc ∧
      Leg.get_side (legPtrAt lData 0) sAlloc = .ok SIDE_FLAT sAlloc ∧
      settleAndRefreshLeg dData mData lData 0 2 false sAlloc = .ok 0 sTSet ∧
      creditLegRaw mData lData 0 SIDE_LONG q 2 sTSet = .ok () sCr ∧
      requirePortfolioIm lData fc 2 sCr = .ok () sCr ∧
      Ctx sCr sCr dData mData fData (legPtrAt fData 0) (liq1DFee q) liq1M1 (liq1HFee q) (liq1LFee q) ∧
      StackRoom sCr 350 ∧
      MemStackOr b.sPre sCr (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) ∧
      (Leg.read sCr (legPtrAt lData 0)).rawBasis = q := by
  let b := S.slots
  obtain ⟨hSzM, hMMag, _, _, _, hMark, hMLast, _, hImB, hMmB, _,
    hOiL, hRawL, hKL, hActL, hMinMm⟩ := liq1_mkt_props
  obtain ⟨hSzD, _, hSzP, hSzL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hTMag, hTDexP, hTOwnP, _, _⟩ := liq1_data_props
  have hQCase : q = 2_000_000 ∨ q = 500_000 := hCase.elim (fun h => .inl h.2) (fun h => .inr h.2)
  obtain ⟨_, hFit1, hFit2, _, _, hTakP, _⟩ := liq1_sync_fits q hQCase
  obtain ⟨hLT2Side, hLT2Raw, hLT4Side, hLT4Raw, hLT4Entry, hLT4Bk, hLT4Slot, hLT4Mkt,
    hLT4Lock, hHT2CapAdd, hHT2ImLe, hTakMmIm⟩ := hTakP
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  let lData := b.dataPtr 7
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  have hVl : SpanValid lData PflOff.size :=
    (S.facts 7 (by decide)).spanValid (w := PflOff.size) (by
      change PflOff.size.toNat ≤ liqTakPflAcct.data.size
      omega)
  have hDisjDL : spansDisjoint dData Dex.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨0, by decide⟩) (j := ⟨7, by decide⟩) (by decide) rfl rfl
      (by change Dex.size.toNat ≤ liq1DexAcct.data.size
          omega)
      (by change PflOff.size.toNat ≤ liqTakPflAcct.data.size
          omega)
  have hDisjML : spansDisjoint mData Market.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨1, by decide⟩) (j := ⟨7, by decide⟩) (by decide) rfl rfl
      (by change Market.size.toNat ≤ mkLiq1MktAcct.data.size
          omega)
      (by change PflOff.size.toNat ≤ liqTakPflAcct.data.size
          omega)
  have hDisjPL : spansDisjoint fData PflOff.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨2, by decide⟩) (j := ⟨7, by decide⟩) (by decide) rfl rfl
      (by change PflOff.size.toNat ≤ liq1PflAcct.data.size
          omega)
      (by change PflOff.size.toNat ≤ liqTakPflAcct.data.size
          omega)
  have hPfL : PFrame dData mData lData := ⟨hPf.vd, hPf.vm, hVl, hPf.dm, hDisjDL, hDisjML⟩
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f7 := S.facts 7 (by decide)
  have f8 := S.facts 8 (by decide)
  have fk0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = liqDexK := f0.key
  have fk1 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = liqMktK := f1.key
  have fk2 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = liqPflK := f2.key
  have fk7 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 7)) = liqTakPflK := f7.key
  have fk8 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 8)) = liqTakOwnK := f8.key
  have hmPtrEq : AccountView.dataPtr (b.slotPtr 1) = mData := rfl
  have hlPtrEq : AccountView.dataPtr (b.slotPtr 7) = lData := rfl
  have hHdrAgree (u : SvmState)
      (hU : MemStackOr b.sPre u (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x))
      (i : Fin liq1Metas.length) (hNe5 : i.val ≠ 5) (hNe3 : i.val ≠ 3) :
      ∀ x, inSpanNat (b.slotPtr i.val) 88 x → u.mem x = b.sPre.mem x := fun x hx => by
    have hInfoI := b.slot_info (i := i) rfl
    refine hU x fun hW => hW.elim
      (fun hSt => by
        have := hInfoI.1
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        unfold inSpanNat at hx
        omega)
      (fun hDir => by
        have hInFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) i.val)
            (liq1Chain.acctOrEmpty (liq1Metas[i.val]'i.isLt).key).data.size x := by
          have hEqS : accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) i.val =
              b.slotPtr i.val := rfl
          have hEqSz : (liq1Chain.acctOrEmpty (liq1Metas[i.val]'i.isLt).key).data.size =
              (b.acct i).data.size := rfl
          unfold inSlotFull inSpanNat
          rw [hEqS, hEqSz]
          unfold inSpanNat at hx
          omega
        rcases hDir with ⟨j, _, _, hInJ⟩ | ⟨j, hj, hNdJ, hInJ⟩
        · have hP88 : (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88 := by
            have h88 : (88 : UInt64).toNat = 88 := rfl
            have := (b.slot_info (i := j) rfl).2.1
            exact u64_add_toNat_noWrap (by omega)
          by_cases hEq : j = i
          · subst hEq
            unfold inSpanNat at hx hInJ
            change (b.slotPtr j.val + 88).toNat ≤ x.toNat ∧ _ at hInJ
            omega
          · have hInFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) j.val)
                (liq1Chain.acctOrEmpty (liq1Metas[j.val]'j.isLt).key).data.size x := by
              have hEqS : accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) j.val =
                  b.slotPtr j.val := rfl
              have hEqSz : (liq1Chain.acctOrEmpty (liq1Metas[j.val]'j.isLt).key).data.size =
                  (b.acct j).data.size := rfl
              have hD : b.dataPtr j.val = b.slotPtr j.val + 88 := rfl
              unfold inSlotFull inSpanNat
              rw [hEqS, hEqSz]
              unfold inSpanNat at hInJ
              rw [hD, hP88] at hInJ
              omega
            exact inSlotFull_disjoint_of_ne liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid b.hB
              j.isLt i.isLt (fun e => hEq (Fin.ext e)) (b.hNonDup j rfl) (b.hNonDup i rfl) hInFullI hInFullJ
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          have hNeJI : j.val ≠ i.val := by omega
          exact inSlotFull_disjoint_of_ne liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid b.hB
            j.isLt i.isLt hNeJI (b.hNonDup j hNdJ) (b.hNonDup i rfl) hInFullI hInJ)
  have hPidAgree (u : SvmState)
      (hU : MemStackOr b.sPre u (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x)) :
      readPubkey u b.progIdPtr = readPubkey b.sPre b.progIdPtr := by
    have hInfoP : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ b.progIdPtr.toNat ∧
        b.progIdPtr.toNat + 32 < 2 ^ 64 := b.disj_progId (i := ⟨0, by decide⟩) rfl
    refine readPubkey_eq_of_mem_agree (Nat.le_of_lt hInfoP.2) fun x hx =>
      hU x fun hW => hW.elim
        (fun hSt => by
          have hSep : STACK_MEM_HI.toNat ≤ (b.slotPtr 0).toNat :=
            Nat.le_of_lt (b.disj_stack (i := ⟨0, by decide⟩) rfl).1
          unfold inSpanNat at hx
          omega)
        (fun hDir => by
          rcases hDir with ⟨j, _, hNdJ, hInJ⟩ | ⟨j, _, hNdJ, hInJ⟩
          · have hDj := b.disj_progId hNdJ
            have hInfoJ := b.slot_info hNdJ
            have h88 : (88 : UInt64).toNat = 88 := rfl
            have hA88 : (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88 :=
              u64_add_toNat_noWrap (by omega)
            unfold inSpanNat at hInJ hx
            change (b.slotPtr j.val + 88).toNat ≤ x.toNat ∧
              x.toNat < (b.slotPtr j.val + 88).toNat +
                ((b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) at hInJ
            omega
          · have hDj := b.disj_progId hNdJ
            unfold inSlotFull inSpanNat at hInJ
            unfold inSpanNat at hx
            omega)
  have hSlotKeyEq (u : SvmState)
      (hU : MemStackOr b.sPre u (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x))
      (i : Fin liq1Metas.length) (hNe5 : i.val ≠ 5) (hNe3 : i.val ≠ 3) :
      readPubkey u (AccountView.keyPtr (b.slotPtr i.val)) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) := by
    have hInfoI := b.slot_info (i := i) rfl
    have hInfoI2 : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hAdd : (b.slotPtr i.val + ABI.accKeyOffset).toNat = (b.slotPtr i.val).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_mem_agree (by
      change (b.slotPtr i.val + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64
      omega) fun x hx => hHdrAgree u hU i hNe5 hNe3 x (by
        unfold inSpanNat at hx ⊢
        change (b.slotPtr i.val + ABI.accKeyOffset).toNat ≤ x.toNat ∧
          x.toNat < (b.slotPtr i.val + ABI.accKeyOffset).toNat + 32 at hx
        change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88
        omega)
  have hSlotOwnEq (u : SvmState)
      (hU : MemStackOr b.sPre u (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x))
      (i : Fin liq1Metas.length) (hNe5 : i.val ≠ 5) (hNe3 : i.val ≠ 3) :
      readPubkey u (AccountView.ownerPtr (b.slotPtr i.val)) =
        readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr i.val)) := by
    have hInfoI := b.slot_info (i := i) rfl
    have hInfoI2 : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have hAdd : (b.slotPtr i.val + ABI.accOwnerOffset).toNat = (b.slotPtr i.val).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_mem_agree (by
      change (b.slotPtr i.val + ABI.accOwnerOffset).toNat + 32 ≤ 2 ^ 64
      omega) fun x hx => hHdrAgree u hU i hNe5 hNe3 x (by
        unfold inSpanNat at hx ⊢
        change (b.slotPtr i.val + ABI.accOwnerOffset).toNat ≤ x.toNat ∧
          x.toNat < (b.slotPtr i.val + ABI.accOwnerOffset).toNat + 32 at hx
        change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88
        omega)
  have hSlotLenEq (u : SvmState)
      (hU : MemStackOr b.sPre u (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x))
      (i : Fin liq1Metas.length) (hNe5 : i.val ≠ 5) (hNe3 : i.val ≠ 3) :
      u.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) := by
    have hInfoI := b.slot_info (i := i) rfl
    have hInfoI2 : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hAdd : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_mem_agree (by omega) fun x hx => hHdrAgree u hU i hNe5 hNe3 x (by
      unfold inSpanNat at hx ⊢
      omega)
  have hNextSlot (k : Fin liq1Metas.length) (hkLt : k.val < 8) (hNe5 : k.val ≠ 5) (hNe3 : k.val ≠ 3) :
      AccountView.nextCursor (b.slotPtr k.val) sFee = .ok (b.slotPtr (k.val + 1)) sFee := by
    have hInfoK := b.slot_info (i := k) rfl
    have hPre := b.validInput.nextCursor_at (k := k.val) (by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      change k.val < 9
      omega)
    have hA8 : sFee.readU8 (b.slotPtr k.val) = b.sPre.readU8 (b.slotPtr k.val) :=
      hHdrAgree sFee hFeeMso k hNe5 hNe3 (b.slotPtr k.val) (by
        unfold inSpanNat
        omega)
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hInfoK2 : (b.slotPtr k.val).toNat + 88 + (b.acct k).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
    have hAdd : (b.slotPtr k.val + ABI.accDataLenOffset).toNat = (b.slotPtr k.val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have hA64 : sFee.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => hHdrAgree sFee hFeeMso k hNe5 hNe3 x (by
        unfold inSpanNat at hx ⊢
        omega)
    have h1 := (nextCursor_ok_iff (b.slotPtr k.val) (b.slotPtr (k.val + 1)) b.sPre b.sPre).mp hPre
    refine (nextCursor_ok_iff (b.slotPtr k.val) (b.slotPtr (k.val + 1)) sFee sFee).mpr ⟨rfl, ?_⟩
    rw [hA8, hA64]
    exact h1.2
  have hNext6Fee : AccountView.nextCursor (b.slotPtr 6) sFee = .ok (b.slotPtr 7) sFee :=
    hNextSlot ⟨6, by decide⟩ (by decide) (by decide) (by decide)
  have hNext7Fee : AccountView.nextCursor (b.slotPtr 7) sFee = .ok (b.slotPtr 8) sFee :=
    hNextSlot ⟨7, by decide⟩ (by decide) (by decide) (by decide)
  have hNd7 : AccountView.requireNonDup (b.slotPtr 7) PErr.aliasedAccounts sFee = .ok () sFee := by
    unfold AccountView.requireNonDup
    have hA : sFee.readU8 (b.slotPtr 7) = b.sPre.readU8 (b.slotPtr 7) :=
      hHdrAgree sFee hFeeMso ⟨7, by decide⟩ (by decide) (by decide) (b.slotPtr 7) (by
        unfold inSpanNat
        change (b.slotPtr 7).toNat ≤ (b.slotPtr 7).toNat ∧
          (b.slotPtr 7).toNat < (b.slotPtr 7).toNat + 88
        omega)
    have hPre : b.sPre.readU8 (b.slotPtr 7) = ABI.nonDupMarker :=
      (b.slot_info (i := ⟨7, by decide⟩) rfl).2.2.1
    rw [bind_ok (rfl : rawLoadU8 (b.slotPtr 7) sFee = .ok (sFee.readU8 (b.slotPtr 7)) sFee), hA, hPre]
    exact require_succeeds _ _ sFee (by decide)
  have hNd8 : AccountView.requireNonDup (b.slotPtr 8) PErr.aliasedAccounts sFee = .ok () sFee := by
    unfold AccountView.requireNonDup
    have hA : sFee.readU8 (b.slotPtr 8) = b.sPre.readU8 (b.slotPtr 8) :=
      hHdrAgree sFee hFeeMso ⟨8, by decide⟩ (by decide) (by decide) (b.slotPtr 8) (by
        unfold inSpanNat
        change (b.slotPtr 8).toNat ≤ (b.slotPtr 8).toNat ∧
          (b.slotPtr 8).toNat < (b.slotPtr 8).toNat + 88
        omega)
    have hPre : b.sPre.readU8 (b.slotPtr 8) = ABI.nonDupMarker :=
      (b.slot_info (i := ⟨8, by decide⟩) rfl).2.2.1
    rw [bind_ok (rfl : rawLoadU8 (b.slotPtr 8) sFee = .ok (sFee.readU8 (b.slotPtr 8)) sFee), hA, hPre]
    exact require_succeeds _ _ sFee (by decide)
  have hSig8 : (AccountView.requireSigner (b.slotPtr 8)) sFee = .ok () sFee := by
    unfold AccountView.requireSigner
    have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
    have hInfo8 := b.slot_info (i := ⟨8, by decide⟩) rfl
    have hInfo8_2 : (b.slotPtr 8).toNat + 88 + (b.acct ⟨8, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo8.2.1
    have hAdd : (b.slotPtr 8 + ABI.accIsSignerOffset).toNat = (b.slotPtr 8).toNat + 1 :=
      u64_add_toNat_noWrap (by omega)
    have hA : sFee.readU8 (b.slotPtr 8 + ABI.accIsSignerOffset) =
        b.sPre.readU8 (b.slotPtr 8 + ABI.accIsSignerOffset) :=
      hHdrAgree sFee hFeeMso ⟨8, by decide⟩ (by decide) (by decide) (b.slotPtr 8 + ABI.accIsSignerOffset) (by
        unfold inSpanNat
        change (b.slotPtr 8).toNat ≤ (b.slotPtr 8 + ABI.accIsSignerOffset).toNat ∧
          (b.slotPtr 8 + ABI.accIsSignerOffset).toNat < (b.slotPtr 8).toNat + 88
        omega)
    have hS : (b.sPre.readU8 (b.slotPtr 8 + ABI.accIsSignerOffset) != 0) = true :=
      bne_iff_ne.mpr (f8.signer_ne (List.mem_singleton_self _))
    have hIs : AccountView.isSigner (b.slotPtr 8) sFee = .ok true sFee := by
      unfold AccountView.isSigner
      rw [bind_ok (rfl : rawLoadU8 (b.slotPtr 8 + ABI.accIsSignerOffset) sFee =
        .ok (sFee.readU8 (b.slotPtr 8 + ABI.accIsSignerOffset)) sFee), hA]
      exact congrArg (SvmStep.ok · sFee) hS
    rw [bind_ok hIs]
    exact require_succeeds _ _ sFee rfl
  have hWr7 : (AccountView.requireWritable (b.slotPtr 7)) sFee = .ok () sFee := by
    unfold AccountView.requireWritable
    have h2 : ABI.accIsWritableOffset.toNat = 2 := rfl
    have hInfo7 := b.slot_info (i := ⟨7, by decide⟩) rfl
    have hInfo7_2 : (b.slotPtr 7).toNat + 88 + (b.acct ⟨7, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo7.2.1
    have hAdd : (b.slotPtr 7 + ABI.accIsWritableOffset).toNat = (b.slotPtr 7).toNat + 2 :=
      u64_add_toNat_noWrap (by omega)
    have hA : sFee.readU8 (b.slotPtr 7 + ABI.accIsWritableOffset) =
        b.sPre.readU8 (b.slotPtr 7 + ABI.accIsWritableOffset) :=
      hHdrAgree sFee hFeeMso ⟨7, by decide⟩ (by decide) (by decide) (b.slotPtr 7 + ABI.accIsWritableOffset) (by
        unfold inSpanNat
        change (b.slotPtr 7).toNat ≤ (b.slotPtr 7 + ABI.accIsWritableOffset).toNat ∧
          (b.slotPtr 7 + ABI.accIsWritableOffset).toNat < (b.slotPtr 7).toNat + 88
        omega)
    have hW : (b.sPre.readU8 (b.slotPtr 7 + ABI.accIsWritableOffset) != 0) = true :=
      bne_iff_ne.mpr (f7.writable_ne (S.metaWritable ⟨7, by decide⟩ rfl))
    have hIs : AccountView.isWritable (b.slotPtr 7) sFee = .ok true sFee := by
      unfold AccountView.isWritable
      rw [bind_ok (rfl : rawLoadU8 (b.slotPtr 7 + ABI.accIsWritableOffset) sFee =
        .ok (sFee.readU8 (b.slotPtr 7 + ABI.accIsWritableOffset)) sFee), hA]
      exact congrArg (SvmStep.ok · sFee) hW
    rw [bind_ok hIs]
    exact require_succeeds _ _ sFee rfl
  have hNe27 : requireKeyNe (AccountView.keyPtr (b.slotPtr 2)) (AccountView.keyPtr (b.slotPtr 7))
      PErr.aliasedAccounts sFee = .ok () sFee :=
    (requireKeyNe_ok_iff ..).mpr ⟨by
      rw [hSlotKeyEq sFee hFeeMso ⟨2, by decide⟩ (by decide) (by decide),
        hSlotKeyEq sFee hFeeMso ⟨7, by decide⟩ (by decide) (by decide), fk2, fk7]
      decide, rfl⟩
  have hOwnMag7 : checkOwnedMagic (b.slotPtr 7) b.progIdPtr PflOff.size MAGIC_PORTFOLIO
      PErr.invalidMagic sFee = .ok () sFee := by
    unfold checkOwnedMagic checkOwned checkMagic
    have hO : requireKeyEq (AccountView.ownerPtr (b.slotPtr 7)) b.progIdPtr Err.illegalOwner sFee =
        .ok () sFee :=
      (requireKeyEq_ok_iff ..).mpr ⟨by
        rw [hSlotOwnEq sFee hFeeMso ⟨7, by decide⟩ (by decide) (by decide), hPidAgree sFee hFeeMso]
        exact f7.owned rfl, rfl⟩
    have hL : AccountView.dataLen (b.slotPtr 7) sFee = .ok PflOff.size sFee := by
      change SvmStep.ok (sFee.readU64 (b.slotPtr 7 + ABI.accDataLenOffset)) sFee = _
      rw [hSlotLenEq sFee hFeeMso ⟨7, by decide⟩ (by decide) (by decide), f7.dataLen]
      change SvmStep.ok (UInt64.ofNat liqTakPflAcct.data.size) sFee = _
      rw [hSzL]
      rfl
    have hM : AccountView.readDataU32 (b.slotPtr 7) 0 sFee = .ok MAGIC_PORTFOLIO sFee :=
      readDataU32_0_eq (b.slotPtr 7) sFee MAGIC_PORTFOLIO (by
        rw [hlPtrEq, hHTFee]
        exact hTMag)
    have hCO : (do
        requireKeyEq (AccountView.ownerPtr (b.slotPtr 7)) b.progIdPtr Err.illegalOwner
        let dlen ← AccountView.dataLen (b.slotPtr 7)
        SolanaM.require (dlen == PflOff.size) Err.invalidAccountData) sFee = .ok () sFee := by
      rw [bind_ok hO, bind_ok hL]
      exact require_succeeds _ _ sFee (by decide)
    rw [bind_ok hCO, bind_ok hM]
    exact require_succeeds _ _ sFee (by decide)
  have hTDex : PortfolioHeader.require_dex lData (AccountView.keyPtr (b.slotPtr 0))
      PErr.dexMismatch sFee = .ok () sFee :=
    (requireKeyEq_ok_iff ..).mpr ⟨by
      change (PortfolioHeader.read sFee lData).dex = readPubkey sFee (AccountView.keyPtr (b.slotPtr 0))
      rw [hHTFee, hSlotKeyEq sFee hFeeMso ⟨0, by decide⟩ (by decide) (by decide), fk0]
      exact hTDexP, rfl⟩
  have hTOwn : PortfolioHeader.require_owner lData (AccountView.keyPtr (b.slotPtr 8))
      PErr.ownerMismatch sFee = .ok () sFee :=
    (requireKeyEq_ok_iff ..).mpr ⟨by
      change (PortfolioHeader.read sFee lData).owner = readPubkey sFee (AccountView.keyPtr (b.slotPtr 8))
      rw [hHTFee, hSlotKeyEq sFee hFeeMso ⟨8, by decide⟩ (by decide) (by decide), fk8]
      exact hTOwnP, rfl⟩
  have hCtxTakFee : Ctx sFee sFee dData mData lData (legPtrAt lData 0)
      (liq1DFee q) liq1M0 liq1HT0 liq1LT0 :=
    ⟨hDexFee, hMktFee, hHTFee, hLTFee, MemStackOr.refl _ _⟩
  have hMktKeySpan : SpanValid (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    have hInfo1 := b.slot_info (i := ⟨1, by decide⟩) rfl
    have hInfo1_1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := hInfo1.1
    have hInfo1_2 : (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hAdd : (b.slotPtr 1 + ABI.accKeyOffset).toNat = (b.slotPtr 1).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    change STACK_MEM_HI.toNat ≤ (b.slotPtr 1 + ABI.accKeyOffset).toNat ∧
      (b.slotPtr 1 + ABI.accKeyOffset).toNat + (32 : UInt64).toNat < 2 ^ 64
    have : (32 : UInt64).toNat = 32 := rfl
    omega
  have hDisjLegMktKey : spansDisjoint (legPtrAt lData 0) Leg.size (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    unfold spansDisjoint
    refine Classical.byContradiction fun hNot => ?_
    have hLeg : Leg.size.toNat = 104 := by decide
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hV0 := legSpanValid hVl (by decide : (0 : UInt64) < MAX_LEGS)
    let xN := max (legPtrAt lData 0).toNat (AccountView.keyPtr (b.slotPtr 1)).toNat
    have hxLt : xN < 2 ^ 64 := by
      have h02 : (legPtrAt lData 0).toNat + Leg.size.toNat < 2 ^ 64 := hV0.2
      have hk2 : (AccountView.keyPtr (b.slotPtr 1)).toNat + (32 : UInt64).toNat < 2 ^ 64 :=
        hMktKeySpan.2
      omega
    let x := UInt64.ofNat xN
    have hxEq : x.toNat = xN := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hxLt]
    have hInL : inSpan (legPtrAt lData 0) Leg.size x := by
      unfold inSpan
      omega
    have hInK : inSpan (AccountView.keyPtr (b.slotPtr 1)) 32 x := by
      unfold inSpan
      omega
    have hInP := leg_in_pfl hPfL (by decide) hInL
    have hInfo1 := b.slot_info (i := ⟨1, by decide⟩) rfl
    have hInfo7 := b.slot_info (i := ⟨7, by decide⟩) rfl
    have hInfo1_2 : (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
    have hInfo7_2 : (b.slotPtr 7).toNat + 88 + (b.acct ⟨7, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo7.2.1
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hA1 : (b.slotPtr 1 + ABI.accKeyOffset).toNat = (b.slotPtr 1).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hA7 : (b.slotPtr 7 + 88).toNat = (b.slotPtr 7).toNat + 88 :=
      u64_add_toNat_noWrap (by omega)
    have hFull1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) 1)
        (liq1Chain.acctOrEmpty (liq1Metas[1]'(by decide)).key).data.size x := by
      have hEqS : accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) 1 = b.slotPtr 1 := rfl
      have hEqSz : (liq1Chain.acctOrEmpty (liq1Metas[1]'(by decide)).key).data.size =
          (b.acct ⟨1, by decide⟩).data.size := rfl
      unfold inSlotFull inSpanNat
      rw [hEqS, hEqSz]
      unfold inSpan at hInK
      change (b.slotPtr 1 + ABI.accKeyOffset).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr 1 + ABI.accKeyOffset).toNat + 32 at hInK
      omega
    have hFull7 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) 7)
        (liq1Chain.acctOrEmpty (liq1Metas[7]'(by decide)).key).data.size x := by
      have hEqS : accPtr ACC_MEM_LO (txAccSpecs liq1Chain liq1Metas [liqTakOwnK]) 7 = b.slotPtr 7 := rfl
      have hEqSz : (liq1Chain.acctOrEmpty (liq1Metas[7]'(by decide)).key).data.size =
          (b.acct ⟨7, by decide⟩).data.size := rfl
      unfold inSlotFull inSpanNat
      rw [hEqS, hEqSz]
      unfold inSpan at hInP
      change (b.slotPtr 7 + 88).toNat ≤ x.toNat ∧
        x.toNat < (b.slotPtr 7 + 88).toNat + PflOff.size.toNat at hInP
      have hSz7 : (b.acct ⟨7, by decide⟩).data.size = PflOff.size.toNat := hSzL
      omega
    exact inSlotFull_disjoint_of_ne liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid b.hB
      (by decide : 7 < liq1Metas.length) (by decide : 1 < liq1Metas.length) (by decide : (7 : Nat) ≠ 1)
      (b.hNonDup ⟨7, by decide⟩ rfl) (b.hNonDup ⟨1, by decide⟩ rfl) hFull1 hFull7
  have hFcNat : fc.toNat = sSet.stackSp.toNat - 48 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hMA : mktArr.toNat = sSet.stackSp.toNat - 8 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hMA, h40]
    omega
  have hFeeSpNat : sFee.stackSp.toNat = fc.toNat - 448 := by
    have h448 : (448 : UInt64).toNat = 448 := rfl
    rw [hSpFee]
    change (fc - 448).toNat = fc.toNat - 448
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h448]
  have hRoomFee : StackRoom sFee 500 := by
    unfold StackRoom
    exact ⟨by omega, by omega⟩
  obtain ⟨sAlloc, hAlloc, hSpAlloc, _, hCtxAlloc⟩ := findOrAllocLegSlot_empty0_fwd hPfL hCtxTakFee
    hTakAllZero hMktKeySpan hDisjLegMktKey hRoomFee.2
    (by rw [hSlotKeyEq sFee hFeeMso ⟨1, by decide⟩ (by decide) (by decide), fk1])
  have hRoomAlloc : StackRoom sAlloc 450 := by
    unfold StackRoom
    rw [hSpAlloc]
    exact hRoomFee.mono (by decide)
  obtain ⟨sTSet, hTSet, hSyTSet⟩ := settleAndRefreshLeg_fwd hPfL (i := 0) (by decide) 2 false hCtxAlloc
    (hRoomAlloc.mono (by decide)) hFit1 (fun h => absurd rfl h) rfl
  have hCtxTSet := hSyTSet.ref.2
  have hRoomTSet : StackRoom sTSet 400 := ⟨by
    have := hSyTSet.ref.1.1
    have := hRoomAlloc.1
    omega, Nat.le_trans hSyTSet.ref.1.2 hRoomAlloc.2⟩
  obtain ⟨sCr, hCr, hStepCr, hCtxCr⟩ := creditLegRaw_fromFlat_fwd hPfL hCtxTSet
    (hRoomTSet.mono (by decide)) hLT2Side hLT2Raw
    (by have hActL' : liq1M0.activeLegs = 1 := hActL
        rw [hActL']
        decide)
    hFit2
  have hRoomCr : StackRoom sCr 350 := ⟨by
    have := hStepCr.1
    have := hRoomTSet.1
    omega, Nat.le_trans hStepCr.2 hRoomTSet.2⟩
  have hCrMso : MemStackOr b.sPre sCr
      (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) := by
    have hW7 : ∀ x, Wall dData mData lData (legPtrAt lData 0) x →
        b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x := fun x hx => Or.inl (by
      rcases wall_sub hPfL (i := 0) (by decide) hx with hD | hM | hL
      · refine ⟨⟨0, by decide⟩, by simp, rfl, ?_⟩
        unfold inSpan at hD
        unfold inSpanNat
        change dData.toNat ≤ x.toNat ∧
          x.toNat < dData.toNat + ((b.acct ⟨0, by decide⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
        have hSz0 : (b.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := hSzD
        omega
      · refine ⟨⟨1, by decide⟩, by simp, rfl, ?_⟩
        unfold inSpan at hM
        unfold inSpanNat
        change mData.toNat ≤ x.toNat ∧
          x.toNat < mData.toNat + ((b.acct ⟨1, by decide⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
        have hSz1 : (b.acct ⟨1, by decide⟩).data.size = Market.size.toNat := hSzM
        omega
      · refine ⟨⟨7, by decide⟩, by simp, rfl, ?_⟩
        unfold inSpan at hL
        unfold inSpanNat
        change lData.toNat ≤ x.toNat ∧
          x.toNat < lData.toNat + ((b.acct ⟨7, by decide⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
        have hSz7 : (b.acct ⟨7, by decide⟩).data.size = PflOff.size.toNat := hSzL
        omega)
    exact hFeeMso.trans_same (hCtxCr.w.weaken hW7)
  have hFcCellsPres : ∀ off : UInt64, off.toNat ≤ 40 →
      sCr.readU64 (fc + off) = sFee.readU64 (fc + off) := by
    intro off hoff
    have hF1 : SymFrame (Rec lData 976) sFee sAlloc := (findOrAllocLegSlot_foot hAlloc).2.1
    have hF2 : SymFrame (fun x => Rec dData 136 x ∨ NoOiM mData x ∨ NoLegSRP lData 0 x) sAlloc sTSet :=
      (settleAndRefreshLeg_noOiSR (by decide) (by have := hRoomAlloc.1
                                                  omega) hTSet).1
    have hF3 : SymFrame (fun x => WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec lData 976 x)
        sTSet sCr :=
      (creditLegRaw_noOi (by decide) (by have := hRoomTSet.1
                                         omega) hCr).1
    have hAbove (u v : SvmState) (P : Ptr → Prop) (hF : SymFrame P u v)
        (hLe : u.stackSp.toNat ≤ fc.toNat)
        (hNoSt : ∀ x, P x → STACK_MEM_HI.toNat ≤ x.toNat) :
        ∀ x, fc.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → v.mem x = u.mem x :=
      fun x hxLo hxHi => hF.mem x fun hW => hW.elim (fun hLt => by omega) (fun hP => by
        have := hNoSt x hP
        omega)
    have hNoStL : ∀ x, Rec lData 976 x → STACK_MEM_HI.toNat ≤ x.toNat := fun x h => by
      have hIn := rec_inSpan hVl (by decide) h
      have h1 : STACK_MEM_HI.toNat ≤ lData.toNat := hVl.1
      unfold inSpan at hIn
      omega
    have hNoSt2 : ∀ x, (Rec dData 136 x ∨ NoOiM mData x ∨ NoLegSRP lData 0 x) →
        STACK_MEM_HI.toNat ≤ x.toNat := by
      intro x h
      rcases h with hD | hM | hL
      · have hIn := rec_inSpan hPf.vd (by decide) hD
        have h1 : STACK_MEM_HI.toNat ≤ (b.dataPtr 0).toNat := hPf.vd.1
        unfold inSpan at hIn
        omega
      · have h1 : mData.toNat + Market.size.toNat < 2 ^ 64 := hPf.vm.2
        have hMkt : Market.size.toNat = 464 := by decide
        simp only [NoOiM, Percolator.Verify.PromiseCoreKernelFootprints.BankruptW] at hM
        have hSub : (x - mData).toNat < 464 := hM.1.2.1
        have hxN := x.toNat_lt
        have hmN := mData.toNat_lt
        rw [UInt64.toNat_sub] at hSub
        have hLoM : STACK_MEM_HI.toNat ≤ mData.toNat := hPf.vm.1
        omega
      · simp only [NoLegSRP] at hL
        exact hNoStL x hL.1
    have hNoSt3 : ∀ x, (WSpan (mData + Market.activeLegsOff) 8 x ∨ Rec lData 976 x) →
        STACK_MEM_HI.toNat ≤ x.toNat := by
      intro x h
      rcases h with hA | hL
      · have hOff := (wspan_off (m := mData) (c := Market.activeLegsOff) (k := 8) (x := x)
          (by decide)).mp hA
        have h1 : mData.toNat + Market.size.toNat < 2 ^ 64 := hPf.vm.2
        have hFit : Market.activeLegsOff.toNat + 8 ≤ Market.size.toNat := by decide
        have hxN := x.toNat_lt
        have hmN := mData.toNat_lt
        rw [UInt64.toNat_sub] at hOff
        have hLoM : STACK_MEM_HI.toNat ≤ mData.toNat := hPf.vm.1
        omega
      · exact hNoStL x hL
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hSpFeeLe : sFee.stackSp.toNat ≤ fc.toNat := by omega
    have hSpAl : sAlloc.stackSp.toNat ≤ fc.toNat := by
      rw [hSpAlloc]
      exact hSpFeeLe
    have hSpTS : sTSet.stackSp.toNat ≤ fc.toNat := Nat.le_trans hSyTSet.ref.1.2 hSpAl
    have hAdd : (fc + off).toNat = fc.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_mem_agree (by omega) fun x hx => ?_
    unfold inSpanNat at hx
    have hLo : fc.toNat ≤ x.toNat := by omega
    have hHiX : x.toNat < STACK_MEM_HI.toNat := by omega
    exact (hAbove sTSet sCr _ hF3 hSpTS hNoSt3 x hLo hHiX).trans
      ((hAbove sAlloc sTSet _ hF2 hSpAl hNoSt2 x hLo hHiX).trans
        (hAbove sFee sAlloc _ hF1 hSpFeeLe hNoStL x hLo hHiX))
  have hTakTailCr : ∀ j : UInt64, 1 ≤ j → j.toNat < 8 →
      (Leg.read sCr (legPtrAt lData j)).active = 0 := by
    intro j hj1 hj8
    have hVlj := legSpanValid hVl (UInt64.lt_iff_toNat_lt.mpr hj8)
    have hEqJ : (Leg.read sCr (legPtrAt lData j)).active =
        (Leg.read sFee (legPtrAt lData j)).active := by
      refine hCtxCr.w (legPtrAt lData j + Leg.activeOff) fun hW => hW.elim
        (fun hSt => by
          have h1 : STACK_MEM_HI.toNat ≤ (legPtrAt lData j).toNat := hVlj.1
          have h0 : Leg.activeOff = 0 := rfl
          rw [h0, UInt64.add_zero] at hSt
          omega)
        (fun hWall => by
          have hInJ : inSpan (legPtrAt lData j) Leg.size (legPtrAt lData j + Leg.activeOff) := by
            have h0 : Leg.activeOff.toNat = 0 := rfl
            have hLeg : Leg.size.toNat = 104 := by decide
            unfold inSpan
            rw [UInt64.add_zero]
            omega
          have hInL := leg_in_pfl hPfL hj8 hInJ
          rcases hWall with hD | hM | hH | hL0
          · exact not_inSpan_of_spansDisjoint hDisjDL hInL (inFieldSpans_inSpan hPf.vd (by decide) hD)
          · exact not_inSpan_of_spansDisjoint hDisjML hInL (inFieldSpans_inSpan hPf.vm (by decide) hM)
          · have hVh : SpanValid lData PortfolioHeader.size := legLayout.hdrSpan_valid hVl
            have hHdr := inFieldSpans_inSpan hVh (by decide) hH
            have hLpJ := legPtrAt_toNat hVl (UInt64.lt_iff_toNat_lt.mpr hj8)
            have hH144 : PortfolioHeader.size.toNat = 144 := by decide
            unfold inSpan at hHdr
            have h0 : Leg.activeOff = 0 := rfl
            rw [h0, UInt64.add_zero] at hHdr
            omega
          · have hLp0 := legPtrAt_toNat hVl (by decide : (0 : UInt64) < MAX_LEGS)
            have hLpJ := legPtrAt_toNat hVl (UInt64.lt_iff_toNat_lt.mpr hj8)
            have hL0S := inFieldSpans_inSpan (legSpanValid hVl (by decide : (0 : UInt64) < MAX_LEGS))
              (by decide) hL0
            have h1 : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj1
            have hLeg : Leg.size.toNat = 104 := by decide
            have h0N : (0 : UInt64).toNat = 0 := rfl
            unfold inSpan at hL0S
            have h0 : Leg.activeOff = 0 := rfl
            rw [h0, UInt64.add_zero] at hL0S
            omega)
    exact hEqJ.trans (hTakAllZero j hj8)
  have hFc0Cr : sCr.readU64 (fc + FreshCtx.progIdOff) = b.progIdPtr :=
    (hFcCellsPres FreshCtx.progIdOff (by decide)).trans hFc0
  have hFc1Cr : sCr.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 :=
    (hFcCellsPres FreshCtx.mktArrOff (by decide)).trans hFc1
  have hFc2Cr : sCr.readU64 (fc + FreshCtx.nArrOff) = 1 :=
    (hFcCellsPres FreshCtx.nArrOff (by decide)).trans hFc2
  have hArr0Cr : sCr.readU64 (fc + 40) = b.slotPtr 1 :=
    (hFcCellsPres 40 (by decide)).trans hArr0
  let expTakMm : UInt64 := if q == 2_000_000 then 1_000_000 else 250_000
  let expTakIm : UInt64 := if q == 2_000_000 then 2_000_000 else 500_000
  have hTakVals : (q = 2_000_000 ∧ expTakMm = 1_000_000 ∧ expTakIm = 2_000_000) ∨
      (q = 500_000 ∧ expTakMm = 250_000 ∧ expTakIm = 500_000) := by
    rcases hQCase with rfl | rfl
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl⟩
  have hTakCMm : (Leg.read sCr (legPtrAt lData 0)).cachedMm = expTakMm := by
    rw [hCtxCr.rl]
    rcases hTakMmIm with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · have hq : q = 2_000_000 := by rw [← hLT4Raw, h1]
      subst hq
      exact h2
    · have hq : q = 500_000 := by rw [← hLT4Raw, h1]
      subst hq
      exact h2
  have hTakCIm : (Leg.read sCr (legPtrAt lData 0)).cachedIm = expTakIm := by
    rw [hCtxCr.rl]
    rcases hTakMmIm with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
    · have hq : q = 2_000_000 := by rw [← hLT4Raw, h1]
      subst hq
      exact h3
    · have hq : q = 500_000 := by rw [← hLT4Raw, h1]
      subst hq
      exact h3
  have hVerTak := verifyLegFresh_std_fwd (p := lData) (mkt := b.slotPtr 1) (pidPtr := b.progIdPtr)
    (fc := fc) (s := sCr) (rl := true) (rawB := q) (expMm := expTakMm) (expIm := expTakIm)
    hFc0Cr hFc1Cr hFc2Cr hArr0Cr
    (fun e => by
      have := (b.slot_info (i := ⟨1, by decide⟩) rfl).1
      have : (0 : UInt64).toNat = 0 := rfl
      have : 0 < ACC_MEM_LO.toNat := by decide
      rw [e] at *
      omega)
    (by rw [hSlotKeyEq sCr hCrMso ⟨1, by decide⟩ (by decide) (by decide), fk1]
        change liqMktK = (Leg.read sCr (legPtrAt lData 0)).market
        rw [hCtxCr.rl]
        exact hLT4Mkt.symm)
    (by rw [hSlotOwnEq sCr hCrMso ⟨1, by decide⟩ (by decide) (by decide), hPidAgree sCr hCrMso]
        exact f1.owned rfl)
    (by rw [hSlotLenEq sCr hCrMso ⟨1, by decide⟩ (by decide) (by decide), f1.dataLen]
        change UInt64.ofNat mkLiq1MktAcct.data.size = Market.size
        rw [hSzM]
        rfl)
    (by rw [hmPtrEq, hCtxCr.rm]
        exact hMMag)
    (by rw [hmPtrEq, hCtxCr.rm]
        exact hMLast)
    (by rw [hmPtrEq, hCtxCr.rm]
        exact hKL)
    (by rw [hmPtrEq, hCtxCr.rm]
        exact hOiL)
    (by rw [hmPtrEq, hCtxCr.rm]
        exact hRawL)
    (by rw [hmPtrEq, hCtxCr.rm]
        exact hMark)
    (by rw [hmPtrEq, hCtxCr.rm]
        exact hMmB)
    (by rw [hmPtrEq, hCtxCr.rm]
        exact hImB)
    (by rw [hmPtrEq, hCtxCr.rm]
        exact hMinMm)
    (by rw [hCtxCr.rl]
        exact hLT4Side)
    (by rw [hCtxCr.rl]
        exact hLT4Entry)
    (by rw [hCtxCr.rl]
        exact hLT4Bk)
    (by rw [hCtxCr.rl]
        exact hLT4Raw)
    hTakCMm hTakCIm hTakVals
  have hFreshTak := freshLoop_one_fresh_fwd hFcNe
    (by rw [hCtxCr.rl]
        exact hLT4Slot)
    (fun _ => ⟨by rw [hCtxCr.rl]
                  exact hLT4Bk,
               by rw [hCtxCr.rl]
                  exact hLT4Lock⟩)
    hVerTak hTakTailCr
  have hImTak : requirePortfolioIm lData fc 2 sCr = .ok () sCr :=
    requirePortfolioIm_one_fwd hFreshTak
      (by rw [hCtxCr.rh]
          exact hHT2CapAdd)
      (by rw [hCtxCr.rh]
          exact hHT2ImLe)
  have hFDataUnchCr : ∀ x, inSpan fData PflOff.size x → sCr.mem x = sFee.mem x := fun x hx =>
    hCtxCr.w x fun hW => hW.elim
      (fun hSt => by
        have h1 : STACK_MEM_HI.toNat ≤ fData.toNat := hPf.vp.1
        unfold inSpan at hx
        omega)
      (fun hWall => by
        rcases wall_sub hPfL (i := 0) (by decide) hWall with hD | hM | hL
        · exact not_inSpan_of_spansDisjoint hPf.dp hx hD
        · exact not_inSpan_of_spansDisjoint hPf.mp hx hM
        · exact not_inSpan_of_spansDisjoint hDisjPL hL hx)
  have hCtxVicCr : Ctx sCr sCr dData mData fData (legPtrAt fData 0)
      (liq1DFee q) liq1M1 (liq1HFee q) (liq1LFee q) := by
    have hHCr : PortfolioHeader.read sCr fData = liq1HFee q := by
      rw [← hPflFee]
      exact PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hPf.vp) fun x hx =>
        (hFDataUnchCr x (by
          unfold inSpan at hx ⊢
          have : PortfolioHeader.size.toNat = 144 := by decide
          have : PflOff.size.toNat = 976 := by decide
          omega)).symm
    have hLCr : Leg.read sCr (legPtrAt fData 0) = liq1LFee q := by
      rw [← hLegFee]
      exact Leg.read_eq_of_mem_agree (legSpanValid hPf.vp (by decide)) fun x hx =>
        (hFDataUnchCr x (leg_in_pfl hPf (by decide) hx)).symm
    exact ⟨hCtxCr.rd, hCtxCr.rm, hHCr, hLCr, MemStackOr.refl _ _⟩
  have gTSide : Leg.get_side (legPtrAt lData 0) sAlloc = .ok SIDE_FLAT sAlloc := by
    change SvmStep.ok (Leg.read sAlloc (legPtrAt lData 0)).side sAlloc = _
    rw [hCtxAlloc.rl]
  have hTakRawCr : (Leg.read sCr (legPtrAt lData 0)).rawBasis = q := by
    rw [hCtxCr.rl]
    exact hLT4Raw
  exact ⟨sAlloc, sTSet, sCr, hNext6Fee, hNext7Fee, hNd7, hNd8, hSig8, hWr7, hNe27, hOwnMag7,
    hTDex, hTOwn, hAlloc, gTSide, hTSet, hCr, hImTak, hCtxVicCr, hRoomCr, hCrMso, hTakRawCr⟩

end Percolator.Core.Proofs
