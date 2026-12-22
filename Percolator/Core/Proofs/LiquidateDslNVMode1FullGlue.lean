import Percolator.Core.Proofs.LiquidateDslNVMode1TakerGen
import Percolator.Core.Proofs.LiquidateDslNVMode0Helpers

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
  (SyncFits debitLeg debitLegRaw_fwd freeLegIfEmpty_fwd leg_in_pfl wall_sub so64 soSp)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Generic Mode 1 Full-Takeover Handler Glue (`cF`, `cCap`, `cEq`) -/

theorem handleLiquidateDsl_mode1_full_gen_fwd
    {input dex mkt pfl liqTok mint vault tokProg pid liqPfl liqOwner mktArr fc : Ptr}
    {nAccts trailStart trailCnt lk0 totLk0 fee totMm portEq : UInt64}
    {ix : LeanSVM.ByteSlice}
    {sPre sClk sSet sFc1 sFc sF1 sF2 sF3 sF4 sFee sAlloc sTSet sCr sDeb sPost : SvmState}
    (hNAccts : (nAccts = 9 ∧ trailStart = 0 ∧ trailCnt = 0) ∨
      (nAccts = 10 ∧ trailCnt = 1))
    (hFeeCase : (lk0 = 900_000 ∧ fee = 200_000) ∨ (lk0 = 100_000 ∧ fee = 100_000))
    (hUnp : unpackLiq7Flat input sPre = .ok (dex, mkt, pfl, liqTok, mint, vault, tokProg, ix, pid) sPre)
    (hNum : Input.numAccounts input sPre = .ok nAccts sPre)
    (hMode : loadOptU8 ix.ptr ix.len 1 sPre = .ok 1 sPre)
    (hReqQ : loadOptU64 ix.ptr ix.len 2 sPre = .ok 0 sPre)
    (hStDsl : checkLiqStateDsl dex mkt pfl pid sPre = .ok 0 sPre)
    (hCust : checkLiqCustodyDsl dex liqTok mint vault tokProg sPre = .ok () sPre)
    (hClk : Kernels.getClockSlot sPre = .ok 2 sClk)
    (hOrac : checkOracleFresh (AccountView.dataPtr mkt) 2 sClk = .ok () sClk)
    (hFind0 : findLegLoop (AccountView.dataPtr pfl) 0 0 sClk = .ok 0 sClk)
    (hReqMkt : Leg.require_market (legPtrAt (AccountView.dataPtr pfl) 0)
      (AccountView.keyPtr mkt) PErr.marketMismatch sClk = .ok () sClk)
    (gSide0 : Leg.get_side (legPtrAt (AccountView.dataPtr pfl) 0) sClk = .ok SIDE_LONG sClk)
    (gRaw0 : Leg.get_rawBasis (legPtrAt (AccountView.dataPtr pfl) 0) sClk = .ok 2_000_000 sClk)
    (gOi0 : loadU64 (AccountView.dataPtr mkt)
      (if (SIDE_LONG == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) sClk =
      .ok 2_000_000 sClk)
    (hSet : settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr pfl) 0 2 ((1 : UInt8) == 0) sClk = .ok 0 sSet)
    (gCapS : PortfolioHeader.get_capital (AccountView.dataPtr pfl) sSet = .ok 0 sSet)
    (gLkS : Leg.get_lockedMm (legPtrAt (AccountView.dataPtr pfl) 0) sSet = .ok lk0 sSet)
    (gPnlS : Leg.get_posPnl (legPtrAt (AccountView.dataPtr pfl) 0) sSet = .ok 0 sSet)
    (hAlloc8 : stackAlloc 8 sSet = .ok mktArr { sSet with stackSp := mktArr })
    (hStoreMkt : storeU64 mktArr 0 mkt { sSet with stackSp := mktArr } = .ok () sFc1)
    (hNext6 : AccountView.nextCursor tokProg sFc1 = .ok liqPfl sFc1)
    (hNext7 : AccountView.nextCursor liqPfl sFc1 = .ok liqOwner sFc1)
    (hNext8 : nAccts > 9 → AccountView.nextCursor liqOwner sFc1 = .ok trailStart sFc1)
    (hAlloc40 : stackAlloc 40 sFc1 = .ok fc { sFc1 with stackSp := fc })
    (hStore5 : ∀ {α : Type} (k : SolanaM α),
      (do
        storeU64 fc 0 pid
        storeU64 fc 8 mktArr
        storeU64 fc 16 1
        storeU64 fc 24 trailStart
        storeU64 fc 32 trailCnt
        k) { sFc1 with stackSp := fc } = k sFc)
    (hFresh : checkAllLegsFreshLoop (AccountView.dataPtr pfl) fc 2 0 false sFc = .ok () sFc)
    (hAdd1 : checkedAdd64 0 lk0 sFc = .ok lk0 sFc)
    (hTotMm : sumPortfolioMmLoop (AccountView.dataPtr pfl) 0 0 sFc = .ok totMm sFc)
    (hPortEq : sumPortfolioEqLoop (AccountView.dataPtr pfl) fc 2 0 0 sFc = .ok portEq sFc)
    (hPortLt : portEq < totMm)
    (gMarkF : Market.get_markPrice (AccountView.dataPtr mkt) sFc = .ok 10_000_000 sFc)
    (gEffF : sideEffQty (AccountView.dataPtr mkt) SIDE_LONG 2_000_000 sFc = .ok 2_000_000 sFc)
    (gNotF : Math.mulDiv64Ceil 2_000_000 10_000_000 POS_SCALE sFc = .ok 20_000_000 sFc)
    (gFeeF : Market.get_liqFeeBps (AccountView.dataPtr mkt) sFc = .ok 100 sFc)
    (gMaxF : Math.mulDiv64 20_000_000 100 BPS_DEN sFc = .ok 200_000 sFc)
    (hF1 : Leg.set_lockedMm (legPtrAt (AccountView.dataPtr pfl) 0) (lk0 - fee) sFc = .ok () sF1)
    (hF2 : (PortfolioHeader.sub_totalLockedMm (AccountView.dataPtr pfl) fee) sF1 =
      .ok (totLk0 - fee) sF2)
    (hF3 : (Dex.sub_totalCapital (AccountView.dataPtr dex) fee) sF2 =
      .ok (5_900_000 - fee) sF3)
    (hF4 : (Dex.sub_vaultBalance (AccountView.dataPtr dex) fee) sF3 =
      .ok (5_900_000 - fee) sF4)
    (hDecF4 : Dex.get_decimals (AccountView.dataPtr dex) sF4 = .ok 6 sF4)
    (hBumpF4 : Dex.get_vaultBump (AccountView.dataPtr dex) sF4 = .ok 255 sF4)
    (hCpiRun : runLiqFeeCpi dex liqTok mint vault tokProg 6 255 fee sF4 = .ok () sFee)
    (hNext6Fee : AccountView.nextCursor tokProg sFee = .ok liqPfl sFee)
    (hNext7Fee : AccountView.nextCursor liqPfl sFee = .ok liqOwner sFee)
    (hNd7 : AccountView.requireNonDup liqPfl PErr.aliasedAccounts sFee = .ok () sFee)
    (hNd8 : AccountView.requireNonDup liqOwner PErr.aliasedAccounts sFee = .ok () sFee)
    (hSig8 : (AccountView.requireSigner liqOwner) sFee = .ok () sFee)
    (hWr7 : (AccountView.requireWritable liqPfl) sFee = .ok () sFee)
    (hNe27 : requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl)
      PErr.aliasedAccounts sFee = .ok () sFee)
    (hOwnMag7 : checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic sFee =
      .ok () sFee)
    (hTDex : PortfolioHeader.require_dex (AccountView.dataPtr liqPfl) (AccountView.keyPtr dex)
      PErr.dexMismatch sFee = .ok () sFee)
    (hTOwn : PortfolioHeader.require_owner (AccountView.dataPtr liqPfl) (AccountView.keyPtr liqOwner)
      PErr.ownerMismatch sFee = .ok () sFee)
    (gOiFee : Market.get_oiLong (AccountView.dataPtr mkt) sFee = .ok 2_000_000 sFee)
    (hAlloc : findOrAllocLegSlot (AccountView.dataPtr liqPfl) (AccountView.keyPtr mkt) 0 sFee =
      .ok 0 sAlloc)
    (gTSide : Leg.get_side (legPtrAt (AccountView.dataPtr liqPfl) 0) sAlloc = .ok SIDE_FLAT sAlloc)
    (hTSet : settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr liqPfl) 0 2 false sAlloc = .ok 0 sTSet)
    (hCr : creditLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) 0 SIDE_LONG 2_000_000 2 sTSet =
      .ok () sCr)
    (hImTak : requirePortfolioIm (AccountView.dataPtr liqPfl) fc 2 sCr = .ok () sCr)
    (hDeb : debitLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) 0 2_000_000 2 sCr = .ok () sDeb)
    (hFree : freeLegIfEmpty (AccountView.dataPtr pfl) 0 sDeb = .ok () sPost) :
    handleLiquidateDsl input sPre = .ok () sPost := by
  have hNumGe9 : decide (nAccts ≥ 9) = true := by
    rcases hNAccts with ⟨rfl, _, _⟩ | ⟨rfl, _⟩
    all_goals decide
  have hTail : ∀ {α : Type} (k : Ptr × UInt64 → SolanaM α),
      (if (if nAccts > 9 then nAccts - 9 else 0) > 0 then
        AccountView.nextCursor liqOwner >>= fun ts =>
          pure (ts, if nAccts > 9 then nAccts - 9 else 0) >>= k
      else
        pure (0 : Ptr) >>= fun ts =>
          pure (ts, if nAccts > 9 then nAccts - 9 else 0) >>= k) sFc1 =
      k (trailStart, trailCnt) sFc1 := by
    intro α k
    rcases hNAccts with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_right (by decide)]
      rfl
    · rw [ite_eq_left (by decide), bind_ok (hNext8 (by decide))]
      rfl
  unfold handleLiquidateDsl
  apply step_ok hUnp
  dsimp (config := { zeta := false }) only
  apply step_ok hNum
  apply step_ok hMode
  apply step_ok (require_succeeds _ _ sPre (by decide))
  apply step_ok hReqQ
  apply step_ok hStDsl
  apply step_ok hCust
  apply step_ok hClk
  apply step_ok hOrac
  apply step_ok hFind0
  apply step_ok (require_succeeds _ _ sClk (by decide))
  apply step_ok hReqMkt
  apply step_ok gSide0
  apply step_ok gRaw0
  apply step_ok (require_succeeds _ _ sClk (by decide))
  apply step_ok gOi0
  apply step_ok (require_succeeds _ _ sClk (by decide))
  apply step_ok hSet
  apply step_ok gCapS
  apply step_ok gLkS
  apply step_ok gPnlS
  apply step_ok hAlloc8
  apply step_ok hStoreMkt
  apply if_true_ok (by decide)
  apply step_ok (require_succeeds _ _ sFc1 hNumGe9)
  apply step_ok hNext6
  apply step_ok hNext7
  refine (hTail _).trans ?_
  dsimp (config := { zeta := false }) only
  apply step_ok hAlloc40
  refine (hStore5 _).trans ?_
  apply step_ok hFresh
  apply step_ok hAdd1
  apply if_true_ok (by decide)
  apply step_ok hTotMm
  apply step_ok hPortEq
  apply step_ok (require_succeeds _ _ sFc (by simp [hPortLt]))
  apply step_ok (require_succeeds _ _ sFc (by decide))
  apply step_ok gMarkF
  have hRc : (if (decide ((0 : UInt64) > 0) || ((0 : UInt64) == 0 && (lk0 == 0)) ||
      (0 : UInt64) == 0 || decide ((0 : UInt64) ≥ 2000000)) = true then (2000000 : UInt64) else 0) =
      2_000_000 := by
    rcases hFeeCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals decide
  have gEffF' : sideEffQty (AccountView.dataPtr mkt) SIDE_LONG
      (if (decide ((0 : UInt64) > 0) || ((0 : UInt64) == 0 && (lk0 == 0)) ||
        (0 : UInt64) == 0 || decide ((0 : UInt64) ≥ 2000000)) = true then (2000000 : UInt64) else 0)
      sFc = .ok 2_000_000 sFc := by
    rw [hRc]
    exact gEffF
  apply step_ok gEffF'
  apply step_ok gNotF
  apply step_ok gFeeF
  apply step_ok gMaxF
  have hFeeV : (if (200_000 : UInt64) < lk0 then (200_000 : UInt64) else lk0) = fee := by
    rcases hFeeCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals decide
  have hFeeGt0 : fee > 0 := by
    rcases hFeeCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals decide
  have hNotLt0 : ¬ (fee < 0) := by
    rcases hFeeCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals decide
  have hSub0 : fee - 0 = fee := by
    rcases hFeeCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals decide
  have hRem0 : ¬ ((2_000_000 : UInt64) - (if (decide ((0 : UInt64) > 0) ||
      ((0 : UInt64) == 0 && (lk0 == 0)) || (0 : UInt64) == 0 ||
      decide ((0 : UInt64) ≥ 2000000)) = true then (2000000 : UInt64) else 0) > 0) := by
    rcases hFeeCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals decide
  apply if_neg_ok hRem0
  rw [hFeeV]
  apply if_pos_ok hFeeGt0
  rw [ite_eq_right hNotLt0, hSub0]
  apply if_neg_ok (by decide)
  apply if_pos_ok hFeeGt0
  apply step_ok hF1
  apply step_ok hF2
  apply step_ok hF3
  apply step_ok hF4
  apply step_ok hDecF4
  apply step_ok hBumpF4
  apply step_ok hCpiRun
  apply if_true_ok (by decide)
  apply step_ok (require_succeeds _ _ sFee hNumGe9)
  apply step_ok hNext6Fee
  apply step_ok hNext7Fee
  apply step_ok hNd7
  apply step_ok hNd8
  apply step_ok hSig8
  apply step_ok hWr7
  apply step_ok hNe27
  apply step_ok hOwnMag7
  apply step_ok hTDex
  apply step_ok hTOwn
  apply if_true_ok (by decide)
  apply step_ok gOiFee
  apply step_ok (require_succeeds _ _ sFee (by decide))
  apply step_ok hAlloc
  apply step_ok gTSide
  apply step_ok (require_succeeds _ _ sAlloc (by decide))
  apply step_ok hTSet
  have hCr' : creditLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) 0 SIDE_LONG
      _ 2 sTSet = .ok () sCr := hRc.symm ▸ hCr
  have hDeb' : debitLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) 0 _ 2 sCr =
      .ok () sDeb := hRc.symm ▸ hDeb
  apply step_ok hCr'
  apply step_ok hImTak
  apply step_ok hDeb'
  exact hFree

theorem setup_fresh_stack_plain (s0 s : SvmState) (mkt pidPtr trailStart trailCnt : Ptr)
    (hPl : PlainEq s0 s)
    (hSp : s.stackSp.toNat ≥ 600 ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    let mktArr := s.stackSp - 8
    let fc := mktArr - 40
    ∃ sFc1 sFc,
      stackAlloc 8 s = .ok mktArr { s with stackSp := mktArr } ∧
      storeU64 mktArr 0 mkt { s with stackSp := mktArr } = .ok () sFc1 ∧
      stackAlloc 40 sFc1 = .ok fc { sFc1 with stackSp := fc } ∧
      (∀ {α : Type} (k : SolanaM α),
        (do
          storeU64 fc 0 pidPtr
          storeU64 fc 8 mktArr
          storeU64 fc 16 1
          storeU64 fc 24 trailStart
          storeU64 fc 32 trailCnt
          k) { sFc1 with stackSp := fc } = k sFc) ∧
      PlainEq s0 sFc ∧
      MemStackOr s sFc1 (fun _ => False) ∧
      MemStackOr s sFc (fun _ => False) ∧
      sFc.stackSp = fc ∧ fc ≠ 0 ∧ fc + 40 = mktArr ∧
      sFc.readU64 (fc + FreshCtx.progIdOff) = pidPtr ∧
      sFc.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 ∧
      sFc.readU64 (fc + FreshCtx.nArrOff) = 1 ∧
      sFc.readU64 (fc + FreshCtx.trailStartOff) = trailStart ∧
      sFc.readU64 (fc + FreshCtx.trailCntOff) = trailCnt ∧
      sFc.readU64 (fc + 40) = mkt := by
  let mktArr := s.stackSp - 8
  let fc := mktArr - 40
  let s1 := ({ s with stackSp := mktArr } : SvmState).writeU64 mktArr mkt
  let s2 := ({ s1 with stackSp := fc } : SvmState)
  let s3 := ((((s2.writeU64 (fc + 0) pidPtr).writeU64 (fc + 8) mktArr).writeU64
    (fc + 16) 1).writeU64 (fc + 24) trailStart).writeU64 (fc + 32) trailCnt
  obtain ⟨hA8, hA40, hSp3, hNe, h40, hMso, hR0, hR1, hR2, hR3, hR4, hR5⟩ :=
    setup_fresh_stack_gen (s := s) (mkt := mkt) (pidPtr := pidPtr)
      (trailStart := trailStart) (trailCnt := trailCnt) hSp
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMA : mktArr.toNat = s.stackSp.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
  have hM1 : MemStackOr s s1 (fun _ => False) :=
    so64 (soSp (MemStackOr.refl _ _) mktArr) mktArr mkt (by omega)
  have hSt : storeU64 mktArr 0 mkt { s with stackSp := mktArr } = .ok () s1 := by
    unfold storeU64 rawStoreU64
    rw [UInt64.add_zero]
  have hPl1 : PlainEq s0 s1 := (hPl.withStackSp mktArr).writeU64 mktArr mkt
  have hPl3 : PlainEq s0 s3 :=
    (((((hPl1.withStackSp fc).writeU64 (fc + 0) pidPtr).writeU64 (fc + 8) mktArr).writeU64
      (fc + 16) 1).writeU64 (fc + 24) trailStart).writeU64 (fc + 32) trailCnt
  exact ⟨s1, s3, hA8, hSt, hA40, fun _ => rfl, hPl3, hM1, hMso, hSp3, hNe, h40,
    hR0, hR1, hR2, hR3, hR4, hR5⟩

theorem liq1_stage3_close_gen {c : Chain} {ms : List TxAccMeta}
    (S : LocalTxSetup c ms [liqTakOwnK] (liquidateIx 1 0) liqPid)
    (hLen : 9 ≤ ms.length)
    (hNd : ∀ i : Fin ms.length, i.val < 8 → S.slots.nonDup i = true)
    (hA0 : S.slots.acct ⟨0, by omega⟩ = liq1DexAcct)
    (hA1 : S.slots.acct ⟨1, by omega⟩ = mkLiq1MktAcct)
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat)
    (hSz7 : (S.slots.acct ⟨7, by omega⟩).data.size = PflOff.size.toNat)
    {fee : UInt64} {HFee : PortfolioHeader} {LFee : Leg} {HT2 : PortfolioHeader}
    (hFit3 : SyncFits (debitLeg LFee 2_000_000) liq1M1 HFee)
    (hDebRaw : (debitLeg LFee 2_000_000).rawBasis = 0)
    {sCr : SvmState}
    (hCtxVicCr :
      let b := S.slots
      Ctx sCr sCr (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        { liq1D0 with totalCapital := 5_900_000 - fee, vaultBalance := 5_900_000 - fee }
        liq1M1 HFee LFee)
    (hRoomCr : StackRoom sCr 350)
    (hCrMso : MemStackOr S.slots.sPre sCr
      (fun x => S.slots.inDirtyDataSlots [0, 1, 2, 7] x ∨ S.slots.inDirtySlots [5, 3] x))
    (hHTCr : PortfolioHeader.read sCr (S.slots.dataPtr 7) = HT2)
    (hTakRawCr : (Leg.read sCr (legPtrAt (S.slots.dataPtr 7) 0)).rawBasis = 2_000_000) :
    let b := S.slots
    ∃ sDeb sPost,
      debitLegRaw (b.dataPtr 1) (b.dataPtr 2) 0 2_000_000 2 sCr = .ok () sDeb ∧
      freeLegIfEmpty (b.dataPtr 2) 0 sDeb = .ok () sPost ∧
      MemStackOr b.sPre sPost
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) ∧
      (Dex.read sPost (b.dataPtr 0)).vaultBalance = 5_900_000 - fee ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis = 0 ∧
      PortfolioHeader.read sPost (b.dataPtr 7) = HT2 ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).rawBasis = 2_000_000 := by
  let b := S.slots
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  let lData := b.dataPtr 7
  obtain ⟨hSzD, hSzM, _⟩ := liq1_data_props
  have hActL : liq1M0.activeLegs = 1 := liq1_mkt_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSz0 : (b.acct ⟨0, by omega⟩).data.size = Dex.size.toNat := hA0 ▸ hSzD
  have hSz1 : (b.acct ⟨1, by omega⟩).data.size = Market.size.toNat := hA1 ▸ hSzM
  have hS2 : (b.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat := hSz2
  have hS7 : (b.acct ⟨7, by omega⟩).data.size = PflOff.size.toNat := hSz7
  have hNd' : ∀ (k : Nat) (hk : k < 8), b.nonDup ⟨k, by omega⟩ = true :=
    fun k hk => hNd ⟨k, by omega⟩ hk
  have hPf : PFrame dData mData fData :=
    bundle_pframe b (by omega) (hNd' 0 (by decide)) (hNd' 1 (by decide))
      (hNd' 2 (by decide)) hSz0 hSz1 hS2
  have hVl : SpanValid lData PflOff.size :=
    (S.facts 7 (by omega)).spanValid (w := PflOff.size) (Nat.le_of_eq hS7.symm)
  have hDisjDL : spansDisjoint dData Dex.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨0, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
      (hNd' 0 (by decide)) (hNd' 7 (by decide)) (Nat.le_of_eq hSz0.symm) (Nat.le_of_eq hS7.symm)
  have hDisjML : spansDisjoint mData Market.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨1, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
      (hNd' 1 (by decide)) (hNd' 7 (by decide)) (Nat.le_of_eq hSz1.symm) (Nat.le_of_eq hS7.symm)
  have hDisjPL : spansDisjoint fData PflOff.size lData PflOff.size :=
    b.lift_disj_data (i := ⟨2, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
      (hNd' 2 (by decide)) (hNd' 7 (by decide)) (Nat.le_of_eq hS2.symm) (Nat.le_of_eq hS7.symm)
  have hPfL : PFrame dData mData lData := ⟨hPf.vd, hPf.vm, hVl, hPf.dm, hDisjDL, hDisjML⟩
  obtain ⟨sDeb, hDeb, _, hCtxDeb⟩ := debitLegRaw_fwd hPf (i := 0) (by decide) 2 2_000_000 hCtxVicCr
    (hRoomCr.mono (by decide))
    (fun _ => by
      change 1 ≤ (liq1M0.activeLegs + 1).toNat
      rw [hActL]
      decide) hFit3
  obtain ⟨sPost, hFree, hRel⟩ := freeLegIfEmpty_fwd hPf 0 (by decide) sDeb
  have hDexVbPost : (Dex.read sPost dData).vaultBalance = 5_900_000 - fee := by
    have hEqD : Dex.read sPost dData = Dex.read sDeb dData :=
      Dex.read_eq_of_mem_agree hPf.vd fun x hx =>
        (hRel.memory x fun hInF =>
          not_inSpan_of_spansDisjoint hPf.dp (leg_in_pfl hPf (by decide) hInF) hx).symm
    rw [hEqD, hCtxDeb.rd]
  have hVicRawPost : (Leg.read sPost (legPtrAt fData 0)).rawBasis = 0 := by
    by_cases hr : Kernels.Specs.releasable (Leg.read sDeb (legPtrAt fData 0))
    · rw [hRel.clear hr]
      rfl
    · rw [hRel.keep hr, hCtxDeb.rl]
      exact hDebRaw
  have hPostMso : MemStackOr b.sPre sPost
      (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) := by
    have hDebW : MemStackOr sCr sDeb
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) :=
      hCtxDeb.w.weaken fun x hx => Or.inl (by
        rcases wall_sub hPf (i := 0) (by decide) hx with hD | hM | hP
        · refine ⟨⟨0, by omega⟩, by simp, hNd' 0 (by decide), ?_⟩
          unfold inSpan at hD
          unfold inSpanNat
          change dData.toNat ≤ x.toNat ∧
            x.toNat < dData.toNat + ((b.acct ⟨0, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
          omega
        · refine ⟨⟨1, by omega⟩, by simp, hNd' 1 (by decide), ?_⟩
          unfold inSpan at hM
          unfold inSpanNat
          change mData.toNat ≤ x.toNat ∧
            x.toNat < mData.toNat + ((b.acct ⟨1, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
          omega
        · refine ⟨⟨2, by omega⟩, by simp, hNd' 2 (by decide), ?_⟩
          unfold inSpan at hP
          unfold inSpanNat
          change fData.toNat ≤ x.toNat ∧
            x.toNat < fData.toNat + ((b.acct ⟨2, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
          omega)
    have hRelW : MemStackOr sDeb sPost
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) := fun x hx =>
      hRel.memory x fun hInL => hx (.inr (.inl ⟨⟨2, by omega⟩, by simp, hNd' 2 (by decide), by
        have hInP := leg_in_pfl hPf (by decide) hInL
        unfold inSpan at hInP
        unfold inSpanNat
        change fData.toNat ≤ x.toNat ∧
          x.toNat < fData.toNat + ((b.acct ⟨2, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
        omega⟩))
    exact (hCrMso.trans_same hDebW).trans_same hRelW
  have hLDataUnch : ∀ x, inSpan lData PflOff.size x → sPost.mem x = sCr.mem x := fun x hx => by
    have h1 : sDeb.mem x = sCr.mem x :=
      hCtxDeb.w x fun hW => hW.elim
        (fun hSt => by
          have := hVl.1
          unfold inSpan at hx
          omega)
        (fun hWall => by
          rcases wall_sub hPf (i := 0) (by decide) hWall with hD | hM | hP
          · exact not_inSpan_of_spansDisjoint hDisjDL hx hD
          · exact not_inSpan_of_spansDisjoint hDisjML hx hM
          · exact not_inSpan_of_spansDisjoint hDisjPL hx hP)
    have h2 : sPost.mem x = sDeb.mem x :=
      hRel.memory x fun hInF =>
        not_inSpan_of_spansDisjoint hDisjPL hx (leg_in_pfl hPf (by decide) hInF)
    exact h2.trans h1
  have hHTPost : PortfolioHeader.read sPost lData = HT2 := by
    rw [← hHTCr]
    exact PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid hVl) fun x hx =>
      (hLDataUnch x (by
        unfold inSpan at hx ⊢
        have : PortfolioHeader.size.toNat = 144 := by decide
        have : PflOff.size.toNat = 976 := by decide
        omega)).symm
  have hTakRawPost : (Leg.read sPost (legPtrAt lData 0)).rawBasis = 2_000_000 := by
    have hEq := Leg.read_eq_of_mem_agree (legSpanValid hVl (i := 0) (by decide)) fun x hx =>
      (hLDataUnch x (leg_in_pfl hPfL (j := 0) (by decide) hx)).symm
    rw [hEq, hTakRawCr]
  exact ⟨sDeb, sPost, hDeb, hFree, hPostMso, hDexVbPost, hVicRawPost, hHTPost, hTakRawPost⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
