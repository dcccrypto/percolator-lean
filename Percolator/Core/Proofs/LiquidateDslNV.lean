import Percolator.Core.Proofs.LiquidateDslNVMode1Pre
import Percolator.Core.Proofs.LiquidateDslNVHealthyReject
import Percolator.Core.Proofs.LiquidateDslNVMode0Arms
import Percolator.Core.Proofs.LiquidateDslNVMode1Run
import Percolator.Core.Proofs.LiquidateDslNVPortFwd
import Percolator.Core.Proofs.LiquidateDslHealthyReject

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
  (Synced SyncFits refHdr refLeg freeLegIfEmpty_fwd syncLegMargins_fwd settleAndRefreshLeg_fwd
   debitLegRaw_fwd findLegLoop_fwd debitLeg debitMkt clock_eq room_sub40 allocAt so64 soSp
   leg_in_pfl wall_sub other_of)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route)
open Percolator.Core.Proofs.LiqHelpers

/-! ### 5. Mode 1 Full & Partial Forward & Non-Vacuity (`LiquidateMode1TakeoverAndPartialNV`) -/

private theorem handleLiquidateDsl_mode1_full_fwd
    {input dex mkt pfl liqTok mint vault tokProg pid liqPfl liqOwner mktArr fc : Ptr}
    {ix : LeanSVM.ByteSlice}
    {sPre sClk sSet sFc1 sFc sF1 sF2 sF3 sF4 sFee sAlloc sTSet sCr sDeb sPost : SvmState}
    (hUnp : unpackLiq7Flat input sPre = .ok (dex, mkt, pfl, liqTok, mint, vault, tokProg, ix, pid) sPre)
    (hNum : Input.numAccounts input sPre = .ok 9 sPre)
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
    (gLkS : Leg.get_lockedMm (legPtrAt (AccountView.dataPtr pfl) 0) sSet = .ok 900_000 sSet)
    (gPnlS : Leg.get_posPnl (legPtrAt (AccountView.dataPtr pfl) 0) sSet = .ok 0 sSet)
    (hAlloc8 : stackAlloc 8 sSet = .ok mktArr { sSet with stackSp := mktArr })
    (hStoreMkt : storeU64 mktArr 0 mkt { sSet with stackSp := mktArr } = .ok () sFc1)
    (hNext6 : AccountView.nextCursor tokProg sFc1 = .ok liqPfl sFc1)
    (hNext7 : AccountView.nextCursor liqPfl sFc1 = .ok liqOwner sFc1)
    (hAlloc40 : stackAlloc 40 sFc1 = .ok fc { sFc1 with stackSp := fc })
    (hStore5 : ∀ {α : Type} (k : SolanaM α),
      (do
        storeU64 fc 0 pid
        storeU64 fc 8 mktArr
        storeU64 fc 16 1
        storeU64 fc 24 0
        storeU64 fc 32 0
        k) { sFc1 with stackSp := fc } = k sFc)
    (hFresh : checkAllLegsFreshLoop (AccountView.dataPtr pfl) fc 2 0 false sFc = .ok () sFc)
    (hAdd1 : checkedAdd64 0 900_000 sFc = .ok 900_000 sFc)
    (hTotMm : sumPortfolioMmLoop (AccountView.dataPtr pfl) 0 0 sFc = .ok 1_000_000 sFc)
    (hPortEq : sumPortfolioEqLoop (AccountView.dataPtr pfl) fc 2 0 0 sFc = .ok 900_000 sFc)
    (gMarkF : Market.get_markPrice (AccountView.dataPtr mkt) sFc = .ok 10_000_000 sFc)
    (gEffF : sideEffQty (AccountView.dataPtr mkt) SIDE_LONG 2_000_000 sFc = .ok 2_000_000 sFc)
    (gNotF : Math.mulDiv64Ceil 2_000_000 10_000_000 POS_SCALE sFc = .ok 20_000_000 sFc)
    (gFeeF : Market.get_liqFeeBps (AccountView.dataPtr mkt) sFc = .ok 100 sFc)
    (gMaxF : Math.mulDiv64 20_000_000 100 BPS_DEN sFc = .ok 200_000 sFc)
    (hF1 : Leg.set_lockedMm (legPtrAt (AccountView.dataPtr pfl) 0) (900_000 - 200_000) sFc =
      .ok () sF1)
    (hF2 : (PortfolioHeader.sub_totalLockedMm (AccountView.dataPtr pfl) 200_000) sF1 =
      .ok (900_000 - 200_000) sF2)
    (hF3 : (Dex.sub_totalCapital (AccountView.dataPtr dex) 200_000) sF2 =
      .ok (5_900_000 - 200_000) sF3)
    (hF4 : (Dex.sub_vaultBalance (AccountView.dataPtr dex) 200_000) sF3 =
      .ok (5_900_000 - 200_000) sF4)
    (hDecF4 : Dex.get_decimals (AccountView.dataPtr dex) sF4 = .ok 6 sF4)
    (hBumpF4 : Dex.get_vaultBump (AccountView.dataPtr dex) sF4 = .ok 255 sF4)
    (hCpiRun : runLiqFeeCpi dex liqTok mint vault tokProg 6 255 200_000 sF4 = .ok () sFee)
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
  apply step_ok (require_succeeds _ _ sFc1 (by decide))
  apply step_ok hNext6
  apply step_ok hNext7
  apply if_neg_ok (by decide)
  apply step_ok (rfl : (Pure.pure (0 : UInt64) : SolanaM UInt64) sFc1 = .ok 0 sFc1)
  apply step_ok (rfl : (Pure.pure ((0 : UInt64), (0 : UInt64)) : SolanaM (UInt64 × UInt64)) sFc1 =
    .ok (0, 0) sFc1)
  dsimp (config := { zeta := false }) only
  apply step_ok hAlloc40
  refine (hStore5 _).trans ?_
  apply step_ok hFresh
  apply step_ok hAdd1
  apply if_true_ok (by decide)
  apply step_ok hTotMm
  apply step_ok hPortEq
  apply step_ok (require_succeeds _ _ sFc (by decide))
  apply step_ok (require_succeeds _ _ sFc (by decide))
  apply step_ok gMarkF
  have hRc : (if (decide ((0 : UInt64) > 0) || ((0 : UInt64) == 0 && (900000 : UInt64) == 0) ||
      (0 : UInt64) == 0 || decide ((0 : UInt64) ≥ 2000000)) = true then (2000000 : UInt64) else 0) =
      2_000_000 := by decide
  have gEffF' : sideEffQty (AccountView.dataPtr mkt) SIDE_LONG _ sFc = .ok 2_000_000 sFc :=
    hRc.symm ▸ gEffF
  apply step_ok gEffF'
  apply step_ok gNotF
  apply step_ok gFeeF
  apply step_ok gMaxF
  apply if_neg_ok (by decide)
  apply if_pos_ok (by decide)
  apply if_neg_ok (by decide)
  apply if_pos_ok (by decide)
  have hFeeV : (if (200000 : UInt64) < 900000 then (200000 : UInt64) else 900000) = 200_000 := by
    decide
  have hFLk : (if (200000 : UInt64) < 900000 then (200000 : UInt64) else 900000) -
      (if (if (200000 : UInt64) < 900000 then (200000 : UInt64) else 900000) < 0 then
        (if (200000 : UInt64) < 900000 then (200000 : UInt64) else 900000) else 0) = 200_000 := by
    decide
  have hF1' : Leg.set_lockedMm (legPtrAt (AccountView.dataPtr pfl) 0) (900_000 - _) sFc = .ok () sF1 :=
    hFLk.symm ▸ hF1
  have hF2' : (PortfolioHeader.sub_totalLockedMm (AccountView.dataPtr pfl) _) sF1 =
      .ok (900_000 - 200_000) sF2 := hFLk.symm ▸ hF2
  have hF3' : (Dex.sub_totalCapital (AccountView.dataPtr dex) _) sF2 =
      .ok (5_900_000 - 200_000) sF3 := hFeeV.symm ▸ hF3
  have hF4' : (Dex.sub_vaultBalance (AccountView.dataPtr dex) _) sF3 =
      .ok (5_900_000 - 200_000) sF4 := hFeeV.symm ▸ hF4
  have hCpi' : runLiqFeeCpi dex liqTok mint vault tokProg 6 255 _ sF4 = .ok () sFee :=
    hFeeV.symm ▸ hCpiRun
  apply step_ok hF1'
  apply step_ok hF2'
  apply step_ok hF3'
  apply step_ok hF4'
  apply step_ok hDecF4
  apply step_ok hBumpF4
  apply step_ok hCpi'
  apply if_true_ok (by decide)
  apply step_ok (require_succeeds _ _ sFee (by decide))
  apply step_ok (require_succeeds _ _ sFee (by decide))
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

private theorem handleLiquidateDsl_mode1_part_fwd
    {input dex mkt pfl liqTok mint vault tokProg pid liqPfl liqOwner mktArr fc : Ptr}
    {ix : LeanSVM.ByteSlice}
    {sPre sClk sSet sFc1 sFc sF1 sF2 sF3 sF4 sFee sAlloc sTSet sCr sDeb sPost : SvmState}
    (hUnp : unpackLiq7Flat input sPre = .ok (dex, mkt, pfl, liqTok, mint, vault, tokProg, ix, pid) sPre)
    (hNum : Input.numAccounts input sPre = .ok 9 sPre)
    (hMode : loadOptU8 ix.ptr ix.len 1 sPre = .ok 1 sPre)
    (hReqQ : loadOptU64 ix.ptr ix.len 2 sPre = .ok 500_000 sPre)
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
    (gLkS : Leg.get_lockedMm (legPtrAt (AccountView.dataPtr pfl) 0) sSet = .ok 900_000 sSet)
    (gPnlS : Leg.get_posPnl (legPtrAt (AccountView.dataPtr pfl) 0) sSet = .ok 0 sSet)
    (hAlloc8 : stackAlloc 8 sSet = .ok mktArr { sSet with stackSp := mktArr })
    (hStoreMkt : storeU64 mktArr 0 mkt { sSet with stackSp := mktArr } = .ok () sFc1)
    (hNext6 : AccountView.nextCursor tokProg sFc1 = .ok liqPfl sFc1)
    (hNext7 : AccountView.nextCursor liqPfl sFc1 = .ok liqOwner sFc1)
    (hAlloc40 : stackAlloc 40 sFc1 = .ok fc { sFc1 with stackSp := fc })
    (hStore5 : ∀ {α : Type} (k : SolanaM α),
      (do
        storeU64 fc 0 pid
        storeU64 fc 8 mktArr
        storeU64 fc 16 1
        storeU64 fc 24 0
        storeU64 fc 32 0
        k) { sFc1 with stackSp := fc } = k sFc)
    (hFresh : checkAllLegsFreshLoop (AccountView.dataPtr pfl) fc 2 0 false sFc = .ok () sFc)
    (hAdd1 : checkedAdd64 0 900_000 sFc = .ok 900_000 sFc)
    (hTotMm : sumPortfolioMmLoop (AccountView.dataPtr pfl) 0 0 sFc = .ok 1_000_000 sFc)
    (hPortEq : sumPortfolioEqLoop (AccountView.dataPtr pfl) fc 2 0 0 sFc = .ok 900_000 sFc)
    (hAddPost : checkedAdd64 850_000 0 sFc = .ok 850_000 sFc)
    (gMarkF : Market.get_markPrice (AccountView.dataPtr mkt) sFc = .ok 10_000_000 sFc)
    (gEffF : sideEffQty (AccountView.dataPtr mkt) SIDE_LONG 500_000 sFc = .ok 500_000 sFc)
    (gNotF : Math.mulDiv64Ceil 500_000 10_000_000 POS_SCALE sFc = .ok 5_000_000 sFc)
    (gFeeF : Market.get_liqFeeBps (AccountView.dataPtr mkt) sFc = .ok 100 sFc)
    (gMaxF : Math.mulDiv64 5_000_000 100 BPS_DEN sFc = .ok 50_000 sFc)
    (gMinF : Market.get_minMm (AccountView.dataPtr mkt) sFc = .ok 100 sFc)
    (gMmBF : Market.get_mmBps (AccountView.dataPtr mkt) sFc = .ok 500 sFc)
    (gOiLoadF : loadU64 (AccountView.dataPtr mkt)
      (if (SIDE_LONG == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) sFc =
      .ok 2_000_000 sFc)
    (gRawLoadF : loadU64 (AccountView.dataPtr mkt)
      (if (SIDE_LONG == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) sFc =
      .ok 2_000_000 sFc)
    (gRemEff : effQtyCeil 1_500_000 2_000_000 2_000_000 sFc = .ok 1_500_000 sFc)
    (gRemCap : legCloseCap 1_500_000 2_000_000 2_000_000 sFc = .ok 1_500_000 sFc)
    (gRemMm : computeMarginWithAdlFloor 1_500_000 2_000_000 2_000_000 10_000_000 500 100 sFc =
      .ok 750_000 sFc)
    (hF1 : Leg.set_lockedMm (legPtrAt (AccountView.dataPtr pfl) 0) (900_000 - 50_000) sFc =
      .ok () sF1)
    (hF2 : (PortfolioHeader.sub_totalLockedMm (AccountView.dataPtr pfl) 50_000) sF1 =
      .ok (900_000 - 50_000) sF2)
    (hF3 : (Dex.sub_totalCapital (AccountView.dataPtr dex) 50_000) sF2 =
      .ok (5_900_000 - 50_000) sF3)
    (hF4 : (Dex.sub_vaultBalance (AccountView.dataPtr dex) 50_000) sF3 =
      .ok (5_900_000 - 50_000) sF4)
    (hDecF4 : Dex.get_decimals (AccountView.dataPtr dex) sF4 = .ok 6 sF4)
    (hBumpF4 : Dex.get_vaultBump (AccountView.dataPtr dex) sF4 = .ok 255 sF4)
    (hCpiRun : runLiqFeeCpi dex liqTok mint vault tokProg 6 255 50_000 sF4 = .ok () sFee)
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
    (hCr : creditLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr liqPfl) 0 SIDE_LONG 500_000 2 sTSet =
      .ok () sCr)
    (hImTak : requirePortfolioIm (AccountView.dataPtr liqPfl) fc 2 sCr = .ok () sCr)
    (hDeb : debitLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) 0 500_000 2 sCr = .ok () sDeb)
    (hFree : freeLegIfEmpty (AccountView.dataPtr pfl) 0 sDeb = .ok () sPost) :
    handleLiquidateDsl input sPre = .ok () sPost := by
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
  apply step_ok (require_succeeds _ _ sFc1 (by decide))
  apply step_ok hNext6
  apply step_ok hNext7
  apply if_neg_ok (by decide)
  apply step_ok (rfl : (Pure.pure (0 : UInt64) : SolanaM UInt64) sFc1 = .ok 0 sFc1)
  apply step_ok (rfl : (Pure.pure ((0 : UInt64), (0 : UInt64)) : SolanaM (UInt64 × UInt64)) sFc1 =
    .ok (0, 0) sFc1)
  dsimp (config := { zeta := false }) only
  apply step_ok hAlloc40
  refine (hStore5 _).trans ?_
  apply step_ok hFresh
  apply step_ok hAdd1
  apply if_true_ok (by decide)
  apply step_ok hTotMm
  apply step_ok hPortEq
  apply step_ok (require_succeeds _ _ sFc (by decide))
  apply step_ok (require_succeeds _ _ sFc (by decide))
  apply step_ok gMarkF
  have hRc : (if (decide ((0 : UInt64) > 0) || ((0 : UInt64) == 0 && (900000 : UInt64) == 0) ||
      (500000 : UInt64) == 0 || decide ((500000 : UInt64) ≥ 2000000)) = true then
      (2000000 : UInt64) else 500000) = 500_000 := by decide
  have hRem : (2_000_000 : UInt64) - (if (decide ((0 : UInt64) > 0) ||
      ((0 : UInt64) == 0 && (900000 : UInt64) == 0) || (500000 : UInt64) == 0 ||
      decide ((500000 : UInt64) ≥ 2000000)) = true then (2000000 : UInt64) else 500000) =
      1_500_000 := by decide
  have hPA : (900_000 : UInt64) - (if (50_000 : UInt64) < 900_000 then 50_000 else 900_000) =
      850_000 := by decide
  have gEffF' : sideEffQty (AccountView.dataPtr mkt) SIDE_LONG _ sFc = .ok 500_000 sFc :=
    hRc.symm ▸ gEffF
  apply step_ok gEffF'
  apply step_ok gNotF
  apply step_ok gFeeF
  apply step_ok gMaxF
  apply if_pos_ok (by decide)
  apply step_ok gMinF
  apply step_ok gMmBF
  apply step_ok gOiLoadF
  apply step_ok gRawLoadF
  have gRemEff' : effQtyCeil _ 2_000_000 2_000_000 sFc = .ok 1_500_000 sFc := hRem.symm ▸ gRemEff
  have gRemCap' : legCloseCap _ 2_000_000 2_000_000 sFc = .ok 1_500_000 sFc := hRem.symm ▸ gRemCap
  have hAddPost' : checkedAdd64 _ 0 sFc = .ok 850_000 sFc := hPA.symm ▸ hAddPost
  apply step_ok gRemEff'
  apply step_ok gRemCap'
  apply step_ok gRemMm
  apply step_ok hAddPost'
  apply step_ok (require_succeeds _ _ sFc (by decide))
  apply if_pos_ok (by decide)
  apply if_neg_ok (by decide)
  apply if_pos_ok (by decide)
  have hFeeV : (if (50000 : UInt64) < 900000 then (50000 : UInt64) else 900000) = 50_000 := by
    decide
  have hFLk : (if (50000 : UInt64) < 900000 then (50000 : UInt64) else 900000) -
      (if (if (50000 : UInt64) < 900000 then (50000 : UInt64) else 900000) < 0 then
        (if (50000 : UInt64) < 900000 then (50000 : UInt64) else 900000) else 0) = 50_000 := by
    decide
  have hF1' : Leg.set_lockedMm (legPtrAt (AccountView.dataPtr pfl) 0) (900_000 - _) sFc = .ok () sF1 :=
    hFLk.symm ▸ hF1
  have hF2' : (PortfolioHeader.sub_totalLockedMm (AccountView.dataPtr pfl) _) sF1 =
      .ok (900_000 - 50_000) sF2 := hFLk.symm ▸ hF2
  have hF3' : (Dex.sub_totalCapital (AccountView.dataPtr dex) _) sF2 =
      .ok (5_900_000 - 50_000) sF3 := hFeeV.symm ▸ hF3
  have hF4' : (Dex.sub_vaultBalance (AccountView.dataPtr dex) _) sF3 =
      .ok (5_900_000 - 50_000) sF4 := hFeeV.symm ▸ hF4
  have hCpi' : runLiqFeeCpi dex liqTok mint vault tokProg 6 255 _ sF4 = .ok () sFee :=
    hFeeV.symm ▸ hCpiRun
  apply step_ok hF1'
  apply step_ok hF2'
  apply step_ok hF3'
  apply step_ok hF4'
  apply step_ok hDecF4
  apply step_ok hBumpF4
  apply step_ok hCpi'
  apply if_true_ok (by decide)
  apply step_ok (require_succeeds _ _ sFee (by decide))
  apply step_ok (require_succeeds _ _ sFee (by decide))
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

private theorem liq1_stage3_close (reqQty q : UInt64)
    (hCase : (reqQty = 0 ∧ q = 2_000_000) ∨ (reqQty = 500_000 ∧ q = 500_000))
    (S : LocalTxSetup liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid)
    {sCr : SvmState}
    (hCtxVicCr :
      let b := S.slots
      Ctx sCr sCr (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        (liq1DFee q) liq1M1 (liq1HFee q) (liq1LFee q))
    (hRoomCr : StackRoom sCr 350)
    (hCrMso : MemStackOr S.slots.sPre sCr
      (fun x => S.slots.inDirtyDataSlots [0, 1, 2, 7] x ∨ S.slots.inDirtySlots [5, 3] x))
    (hTakRawCr : (Leg.read sCr (legPtrAt (S.slots.dataPtr 7) 0)).rawBasis = q) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    let lData := b.dataPtr 7
    ∃ sDeb sPost,
      debitLegRaw mData fData 0 q 2 sCr = .ok () sDeb ∧
      freeLegIfEmpty fData 0 sDeb = .ok () sPost ∧
      MemStackOr b.sPre sPost
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) ∧
      (Dex.read sPost dData).vaultBalance = 5_900_000 - liq1Fee q ∧
      (Leg.read sPost (legPtrAt fData 0)).rawBasis = 2_000_000 - q ∧
      (Leg.read sPost (legPtrAt lData 0)).rawBasis = q := by
  let b := S.slots
  obtain ⟨hSzM, _, _, _, _, _, _, _, _, _, _, _, _, _, hActL, _⟩ := liq1_mkt_props
  obtain ⟨hSzD, _, hSzP, hSzL, _⟩ := liq1_data_props
  have hQCase : q = 2_000_000 ∨ q = 500_000 := hCase.elim (fun h => .inl h.2) (fun h => .inr h.2)
  obtain ⟨_, _, _, hFit3, _, _, hDebRaw⟩ := liq1_sync_fits q hQCase
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  let lData := b.dataPtr 7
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
  have hWallSub012 (x : Ptr) (hx : Wall dData mData fData (legPtrAt fData 0) x) :
      b.inDirtyDataSlots [0, 1, 2] x :=
    wall_sub_dirty b (by decide) rfl rfl rfl hSzD hSzM hSzP hPf
      (dirty := [0, 1, 2]) (by simp) (by simp) (by simp) hx
  obtain ⟨sDeb, hDeb, _, hCtxDeb⟩ := debitLegRaw_fwd hPf (i := 0) (by decide) 2 q hCtxVicCr
    (hRoomCr.mono (by decide))
    (fun _ => by
      have hActL' : liq1M0.activeLegs = 1 := hActL
      change 1 ≤ (liq1M0.activeLegs + 1).toNat
      rw [hActL']
      decide) hFit3
  obtain ⟨sPost, hFree, hRel⟩ := freeLegIfEmpty_fwd hPf 0 (by decide) sDeb
  have hDexVbPost : (Dex.read sPost dData).vaultBalance = 5_900_000 - liq1Fee q := by
    have hEqD : Dex.read sPost dData = Dex.read sDeb dData :=
      Dex.read_eq_of_mem_agree hPf.vd fun x hx =>
        (hRel.memory x fun hInF =>
          not_inSpan_of_spansDisjoint hPf.dp (leg_in_pfl hPf (by decide) hInF) hx).symm
    rw [hEqD, hCtxDeb.rd]
    have hV : (liq1DFee q).vaultBalance = liq1D0.vaultBalance - liq1Fee q := by
      unfold liq1DFee
      generalize liq1D0 = D
      rfl
    have hD0Vb : liq1D0.vaultBalance = 5_900_000 := liq1_dex_fee_props.2.1
    rw [hV, hD0Vb]
  have hVicRawPost : (Leg.read sPost (legPtrAt fData 0)).rawBasis = 2_000_000 - q := by
    by_cases hr : Kernels.Specs.releasable (Leg.read sDeb (legPtrAt fData 0))
    · rw [hRel.clear hr]
      have hZero := hr.2.2.1
      rw [hCtxDeb.rl, hDebRaw] at hZero
      exact hZero.symm
    · rw [hRel.keep hr, hCtxDeb.rl]
      exact hDebRaw
  have hPostMso : MemStackOr b.sPre sPost
      (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) := by
    have hDebW : MemStackOr sCr sDeb
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) :=
      hCtxDeb.w.weaken fun _ hx => Or.inl (by
        obtain ⟨j, hj, hNd, hIn⟩ := hWallSub012 _ hx
        exact ⟨j, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
                     omega, hNd, hIn⟩)
    have hRelW : MemStackOr sDeb sPost
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) := fun x hx =>
      hRel.memory x fun hInL => hx (.inr (.inl ⟨⟨2, by decide⟩, by simp, rfl, by
        have hInP := leg_in_pfl hPf (by decide) hInL
        unfold inSpan at hInP
        unfold inSpanNat
        change (b.dataPtr 2).toNat ≤ x.toNat ∧
          x.toNat < (b.dataPtr 2).toNat + (liq1PflAcct.data.size + ABI.maxPermittedDataIncrease.toNat)
        rw [hSzP]
        omega⟩))
    exact (hCrMso.trans_same hDebW).trans_same hRelW
  have hTakRawPost : (Leg.read sPost (legPtrAt lData 0)).rawBasis = q := by
    have hSpL0 := legSpanValid hVl (by decide : (0 : UInt64) < MAX_LEGS)
    have hEq1 : Leg.read sDeb (legPtrAt lData 0) = Leg.read sCr (legPtrAt lData 0) :=
      Leg.read_eq_of_mem_agree hSpL0 fun x hx =>
        (hCtxDeb.w x fun hW => hW.elim
          (fun hSt => by
            have := hSpL0.1
            unfold inSpan at hx
            omega)
          (fun hWall => by
            have hInL := leg_in_pfl hPfL (by decide) hx
            rcases wall_sub hPf (i := 0) (by decide) hWall with hD | hM | hP
            · exact not_inSpan_of_spansDisjoint hDisjDL hInL hD
            · exact not_inSpan_of_spansDisjoint hDisjML hInL hM
            · exact not_inSpan_of_spansDisjoint hDisjPL hInL hP)).symm
    have hEq2 : Leg.read sPost (legPtrAt lData 0) = Leg.read sDeb (legPtrAt lData 0) :=
      Leg.read_eq_of_mem_agree hSpL0 fun x hx =>
        (hRel.memory x fun hInF =>
          not_inSpan_of_spansDisjoint hDisjPL (leg_in_pfl hPfL (by decide) hx)
            (leg_in_pfl hPf (by decide) hInF)).symm
    rw [hEq2, hEq1, hTakRawCr]
  exact ⟨sDeb, sPost, hDeb, hFree, hPostMso, hDexVbPost, hVicRawPost, hTakRawPost⟩

private theorem liq1_exec (reqQty q : UInt64)
    (hCase : (reqQty = 0 ∧ q = 2_000_000) ∨ (reqQty = 500_000 ∧ q = 500_000))
    (S : LocalTxSetup liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid) :
    let b := S.slots
    ∃ sPost,
      Percolator.Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      MemStackOr b.sPre sPost
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) ∧
      (Dex.read sPost (b.dataPtr 0)).vaultBalance = 5_900_000 - liq1Fee q ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis = 2_000_000 - q ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).rawBasis = q := by
  let b := S.slots
  obtain ⟨_, _, _, _, _, hMark, _, _, _, hMmB, hFeeB, hOiL, hRawL, _, _, hMinMm⟩ := liq1_mkt_props
  obtain ⟨hSzD, hSzM, hSzP, _, _, _, _, _, _, _, _, _, _, _, hLSide, _, _, _, hLRaw, _, _, _, _, _, _,
    hVicTail, _⟩ := liq1_data_props
  obtain ⟨hL1Side, _, _, hL1Bk, hL1Mm, _, _, hL1Lock, hL1Pnl, _, hH1Cap⟩ := liq1_vic_props
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  obtain ⟨sClk, sSet, hStDsl, hCust, hClk, hOrac, hFind0, hReqMkt, hSet, hCtxClk, hCtxSet,
    hSpSet, hPlainSet⟩ := liq1_stage1_settle reqQty q hCase S
  obtain ⟨sFc1, sFc, hAlloc8, hStoreMkt, hNext6, hNext7, hAlloc40, hStore5,
    hFreshVic, hCtxFc, hPlainFc, hSpFc, hFcNe, hFc0, hFc1, hFc2, hArr0, hFcMso0127⟩ :=
    liq1_stage2a_fresh reqQty (hCase.elim (fun h => .inl h.1) (fun h => .inr h.1)) S
      hCtxSet hSpSet hPlainSet
  obtain ⟨sF1, sF2, sF3, sF4, sFee, hF1, hF2, hF3, hF4, hDecF4, hBumpF4, hCpiRun,
    hDexFee, hMktFee, hPflFee, hLegFee, hHTFee, hLTFee, hTakZeroFee, hSpFee,
    hFc0Fee, hFc1Fee, hFc2Fee, hArr0Fee, hFeeMso⟩ :=
    liq1_stage_fee reqQty q hCase S hSpSet hCtxFc hPlainFc hSpFc hFc0 hFc1 hFc2 hArr0 hFcMso0127
  obtain ⟨sAlloc, sTSet, sCr, hNext6Fee, hNext7Fee, hNd7, hNd8, hSig8, hWr7, hNe27, hOwnMag7,
    hTDex, hTOwn, hAlloc, gTSide, hTSet, hCr, hImTak, hCtxVicCr, hRoomCr, hCrMso, hTakRawCr⟩ :=
    liq1_stage2b_taker reqQty q hCase S hSpSet hDexFee hMktFee hPflFee hLegFee hHTFee hLTFee
      hTakZeroFee hSpFee hFcNe hFc0Fee hFc1Fee hFc2Fee hArr0Fee hFeeMso
  obtain ⟨sDeb, sPost, hDeb, hFree, hPostMso, hDexVbPost, hVicRawPost, hTakRawPost⟩ :=
    liq1_stage3_close reqQty q hCase S hCtxVicCr hRoomCr hCrMso hTakRawCr
  refine ⟨sPost, ?_, hPostMso, hDexVbPost, hVicRawPost, hTakRawPost⟩
  have hIxSz : (liquidateIx 1 reqQty).size = 10 := by
    rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩
    all_goals decide
  have hOp12 : byteArrayRead (liquidateIx 1 reqQty) 0 = IxOp.liquidate := by
    rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩
    all_goals decide
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO b.sPre = handleLiquidateDsl ACC_MEM_LO b.sPre := by
    have hR := dispatch_route S (by omega)
    rw [hOp12] at hR
    exact hR.trans (route_op12 _)
  rw [hDisp]
  have hUnp := unpackLiq7Flat_fwd S (by decide)
  have hNum : Input.numAccounts ACC_MEM_LO b.sPre = .ok 9 b.sPre :=
    (rawLoadU64_ok_iff ..).mpr ⟨b.validInput.numAccsEq.symm, rfl⟩
  have hMode : loadOptU8 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 1 b.sPre =
      .ok 1 b.sPre := loadOptU8_1_fwd S (by omega)
  have hReqQ : loadOptU64 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 2 b.sPre =
      .ok reqQty b.sPre := by
    have hL := loadOptU64_2_fwd S (by omega)
    have hReadIx : byteArrayReadU64 (liquidateIx 1 reqQty) 2 = reqQty := by
      rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩
      all_goals decide
    rwa [hReadIx] at hL
  have gSide0 : Leg.get_side (legPtrAt fData 0) sClk = .ok SIDE_LONG sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).side sClk = _
    rw [hCtxClk.rl]
    exact congrArg (SvmStep.ok · sClk) hLSide
  have gRaw0 : Leg.get_rawBasis (legPtrAt fData 0) sClk = .ok 2_000_000 sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).rawBasis sClk = _
    rw [hCtxClk.rl]
    exact congrArg (SvmStep.ok · sClk) hLRaw
  have gOi0 : loadU64 mData
      (if (SIDE_LONG == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) sClk =
      .ok 2_000_000 sClk := by
    rw [ite_eq_left (by decide)]
    change SvmStep.ok (Market.read sClk mData).oiLong sClk = _
    rw [hCtxClk.rm]
    exact congrArg (SvmStep.ok · sClk) hOiL
  have hSet' : settleAndRefreshLeg dData mData fData 0 2 ((1 : UInt8) == 0) sClk = .ok 0 sSet := hSet
  have gCapS : PortfolioHeader.get_capital fData sSet = .ok 0 sSet := by
    change SvmStep.ok (PortfolioHeader.read sSet fData).capital sSet = _
    rw [hCtxSet.rh]
    exact congrArg (SvmStep.ok · sSet) hH1Cap.1
  have gLkS : Leg.get_lockedMm (legPtrAt fData 0) sSet = .ok 900_000 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).lockedMm sSet = _
    rw [hCtxSet.rl]
    exact congrArg (SvmStep.ok · sSet) hL1Lock
  have gPnlS : Leg.get_posPnl (legPtrAt fData 0) sSet = .ok 0 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).posPnl sSet = _
    rw [hCtxSet.rl]
    exact congrArg (SvmStep.ok · sSet) hL1Pnl
  have hAdd1 : checkedAdd64 0 900_000 sFc = .ok 900_000 sFc :=
    checkedAdd64_succeeds 0 900_000 sFc (by decide)
  have hPfV : PFrame dData mData fData :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  have hInact1V : ∀ j : UInt64, (1 : UInt64) ≤ j → j.toNat < 8 →
      (Leg.read sFc (legPtrAt fData j)).active = 0 := fun j hj1 hj8 => by
    have hEq := wall_leg_ne0_eq hPfV hPfV.vp.1 hCtxFc.w j (UInt64.le_iff_toNat_le.mp hj1) hj8
    have hRd := (legAt_eq_read_pre_gen b (i := ⟨2, by decide⟩) rfl hPfV.vp hSzP hj8).symm
    have hJ : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    rw [hJ] at hRd
    rw [hEq, hRd]
    have h1 : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj1
    have hSub : j.toNat - 1 + 1 = j.toNat := by omega
    rw [← hSub]
    exact hVicTail ⟨j.toNat - 1, by omega⟩
  have hL1ActV : liq1L1.active = 1 := by decide +kernel
  have hTotMmV : sumPortfolioMmLoop fData 0 0 sFc = .ok 1_000_000 sFc :=
    sumPortfolioMmLoop_one_fwd
      (by rw [hCtxFc.rl, hL1ActV]
          decide)
      (by rw [hCtxFc.rl, hL1Side]
          decide)
      (by rw [hCtxFc.rl]
          exact hL1Mm) hInact1V
  have hPortEqV : sumPortfolioEqLoop fData (sSet.stackSp - 8 - 40) 2 0 0 sFc = .ok 900_000 sFc := by
    have hS := sumPortfolioEqLoop_one_zeroPnl_fwd (fc := sSet.stackSp - 8 - 40) (curSlot := 2) (acc := 0)
      (lk0 := 900_000)
      (by rw [hCtxFc.rl, hL1ActV]
          decide)
      (by rw [hCtxFc.rl, hL1Side]
          decide)
      (by rw [hCtxFc.rl]
          exact hL1Bk)
      (by rw [hCtxFc.rl]
          exact hL1Lock)
      (by rw [hCtxFc.rl]
          exact hL1Pnl) hInact1V
    have hSat : Kernels.satAdd64 0 900_000 = 900_000 := by decide
    rw [hSat] at hS
    exact hS
  have hAddPost : checkedAdd64 850_000 0 sFc = .ok 850_000 sFc :=
    checkedAdd64_succeeds 850_000 0 sFc (by decide)
  have gMarkF : Market.get_markPrice mData sFc = .ok 10_000_000 sFc := by
    change SvmStep.ok (Market.read sFc mData).markPrice sFc = _
    rw [hCtxFc.rm]
    exact congrArg (SvmStep.ok · sFc) hMark
  have gFeeF : Market.get_liqFeeBps mData sFc = .ok 100 sFc := by
    change SvmStep.ok (Market.read sFc mData).liqFeeBps sFc = _
    rw [hCtxFc.rm]
    exact congrArg (SvmStep.ok · sFc) hFeeB
  have gOiF : Market.get_oiLong mData sFc = .ok 2_000_000 sFc := by
    change SvmStep.ok (Market.read sFc mData).oiLong sFc = _
    rw [hCtxFc.rm]
    exact congrArg (SvmStep.ok · sFc) hOiL
  have gOiFee : Market.get_oiLong mData sFee = .ok 2_000_000 sFee := by
    change SvmStep.ok (Market.read sFee mData).oiLong sFee = _
    rw [hMktFee]
    exact congrArg (SvmStep.ok · sFee) hOiL
  have gOiLoadF : loadU64 mData
      (if (SIDE_LONG == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) sFc =
      .ok 2_000_000 sFc := by
    rw [ite_eq_left (by decide)]
    exact gOiF
  have gRawLoadF : loadU64 mData
      (if (SIDE_LONG == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) sFc =
      .ok 2_000_000 sFc := by
    rw [ite_eq_left (by decide)]
    change SvmStep.ok (Market.read sFc mData).rawBasisLong sFc = _
    rw [hCtxFc.rm]
    exact congrArg (SvmStep.ok · sFc) hRawL
  have gMinF : Market.get_minMm mData sFc = .ok 100 sFc := by
    change SvmStep.ok (Market.read sFc mData).minMm sFc = _
    rw [hCtxFc.rm]
    exact congrArg (SvmStep.ok · sFc) hMinMm
  have gMmBF : Market.get_mmBps mData sFc = .ok 500 sFc := by
    change SvmStep.ok (Market.read sFc mData).mmBps sFc = _
    rw [hCtxFc.rm]
    exact congrArg (SvmStep.ok · sFc) hMmB
  have gEffF : sideEffQty mData SIDE_LONG q sFc = .ok q sFc := by
    unfold sideEffQty
    have gOi : loadU64 mData Market.oiLongOff sFc = .ok 2_000_000 sFc := gOiF
    have gR : loadU64 mData Market.rawBasisLongOff sFc = .ok 2_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).rawBasisLong sFc = _
      rw [hCtxFc.rm]
      exact congrArg (SvmStep.ok · sFc) hRawL
    rw [ite_eq_left (by decide), bind_ok gOi, ite_eq_left (by decide), bind_ok gR]
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    all_goals rfl
  have gNotF : Math.mulDiv64Ceil q 10_000_000 POS_SCALE sFc =
      .ok (if q == 2_000_000 then 20_000_000 else 5_000_000) sFc := by
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · unfold Math.mulDiv64Ceil
      have hMd : Math.mulDiv64 2_000_000 10_000_000 POS_SCALE sFc = .ok 20_000_000 sFc :=
        (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
      rw [bind_ok (require_succeeds _ _ sFc (by decide)), ite_eq_right (by decide),
        bind_ok hMd, ite_eq_left (by decide), ite_eq_left (by decide)]
      rfl
    · unfold Math.mulDiv64Ceil
      have hMd : Math.mulDiv64 500_000 10_000_000 POS_SCALE sFc = .ok 5_000_000 sFc :=
        (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
      rw [bind_ok (require_succeeds _ _ sFc (by decide)), ite_eq_right (by decide),
        bind_ok hMd, ite_eq_left (by decide), ite_eq_left (by decide)]
      rfl
  have gMaxF : Math.mulDiv64 (if q == 2_000_000 then 20_000_000 else 5_000_000) 100 BPS_DEN sFc =
      .ok (liq1Fee q) sFc := by
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
    · exact (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
  have gRemEff : effQtyCeil 1_500_000 2_000_000 2_000_000 sFc = .ok 1_500_000 sFc := by
    unfold effQtyCeil
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rfl
  have gRemCap : legCloseCap 1_500_000 2_000_000 2_000_000 sFc = .ok 1_500_000 sFc := by
    unfold legCloseCap
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rfl
  have gRemMm : computeMarginWithAdlFloor 1_500_000 2_000_000 2_000_000 10_000_000 500 100 sFc =
      .ok 750_000 sFc := by
    unfold computeMarginWithAdlFloor computeMarginReq adlDustMargin
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    have hNot : Math.mulDiv64Ceil 1_500_000 10_000_000 POS_SCALE sFc = .ok 15_000_000 sFc := by
      unfold Math.mulDiv64Ceil
      have hMd : Math.mulDiv64 1_500_000 10_000_000 POS_SCALE sFc = .ok 15_000_000 sFc :=
        (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
      rw [bind_ok (require_succeeds _ _ sFc (by decide)), ite_eq_right (by decide),
        bind_ok hMd, ite_eq_left (by decide), ite_eq_left (by decide)]
      rfl
    have hMgn : Math.mulDiv64Ceil 15_000_000 500 BPS_DEN sFc = .ok 750_000 sFc := by
      unfold Math.mulDiv64Ceil
      have hMd : Math.mulDiv64 15_000_000 500 BPS_DEN sFc = .ok 750_000 sFc :=
        (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
      rw [bind_ok (require_succeeds _ _ sFc (by decide)), ite_eq_right (by decide),
        bind_ok hMd, ite_eq_left (by decide), ite_eq_left (by decide)]
      rfl
    have hAddR : checkedAdd64 750_000 0 sFc = .ok 750_000 sFc :=
      checkedAdd64_succeeds 750_000 0 sFc (by decide)
    have hReqMgn : (Math.mulDiv64Ceil 1_500_000 10_000_000 POS_SCALE >>=
        fun n => Math.mulDiv64Ceil n 500 BPS_DEN) sFc = .ok 750_000 sFc := by
      rw [bind_ok hNot]
      exact hMgn
    rw [bind_ok hReqMgn, ite_eq_left (by decide), bind_ok hAddR, ite_eq_right (by decide)]
    rfl
  rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact handleLiquidateDsl_mode1_full_fwd hUnp hNum hMode hReqQ hStDsl hCust hClk hOrac hFind0
      hReqMkt gSide0 gRaw0 gOi0 hSet' gCapS gLkS gPnlS hAlloc8 hStoreMkt hNext6 hNext7 hAlloc40
      hStore5 hFreshVic hAdd1 hTotMmV hPortEqV gMarkF gEffF gNotF gFeeF gMaxF hF1 hF2 hF3 hF4
      hDecF4 hBumpF4 hCpiRun hNext6Fee hNext7Fee hNd7 hNd8 hSig8 hWr7 hNe27 hOwnMag7 hTDex hTOwn
      gOiFee hAlloc gTSide hTSet hCr hImTak hDeb hFree
  · exact handleLiquidateDsl_mode1_part_fwd hUnp hNum hMode hReqQ hStDsl hCust hClk hOrac hFind0
      hReqMkt gSide0 gRaw0 gOi0 hSet' gCapS gLkS gPnlS hAlloc8 hStoreMkt hNext6 hNext7 hAlloc40
      hStore5 hFreshVic hAdd1 hTotMmV hPortEqV hAddPost gMarkF gEffF gNotF gFeeF gMaxF gMinF gMmBF
      gOiLoadF gRawLoadF gRemEff gRemCap gRemMm hF1 hF2 hF3 hF4 hDecF4 hBumpF4 hCpiRun hNext6Fee
      hNext7Fee hNd7 hNd8 hSig8 hWr7 hNe27 hOwnMag7 hTDex hTOwn gOiFee hAlloc gTSide hTSet hCr
      hImTak hDeb hFree

private theorem liq1_run_fwd (reqQty q : UInt64)
    (hCase : (reqQty = 0 ∧ q = 2_000_000) ∨ (reqQty = 500_000 ∧ q = 500_000))
    (S : LocalTxSetup liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid) :
    ∃ d' p' lp',
      coreOk liq1Chain liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) = true ∧
      (runCore liq1Chain liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty)).accts liqDexK = some d' ∧
      (runCore liq1Chain liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty)).accts liqPflK = some p' ∧
      (runCore liq1Chain liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty)).accts liqTakPflK = some lp' ∧
      (Dex.readBytes d'.data).vaultBalance = 5_900_000 - liq1Fee q ∧
      (legAt p'.data 0).rawBasis = 2_000_000 - q ∧
      (legAt lp'.data 0).rawBasis = q := by
  let b := S.slots
  let fData := b.dataPtr 2
  let lData := b.dataPtr 7
  obtain ⟨hSzD, _, hSzP, hSzL, _⟩ := liq1_data_props
  obtain ⟨sPost, hRun, hMso, hDexVbPost, hVicRawPost, hTakRawPost⟩ := liq1_exec reqQty q hCase S
  have hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtyDataSlots [0, 1, 2, 7] x → ¬ b.inDirtySlots [5, 3] x → sPost.mem x = b.sPre.mem x :=
    fun x hLo hN1 hN2 => hMso x fun hW => hW.elim
      (fun hSt => by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega)
      (fun hDir => hDir.elim hN1 hN2)
  obtain ⟨d', hD'Acc, _, _, _, _, hD'8, _⟩ :=
    commit_slot_readback b (j := ⟨0, by decide⟩) rfl (by decide) (S.metaWritable ⟨0, by decide⟩ rfl)
      liq1_vaultLive.1 (by change 0 < liq1DexAcct.data.size
                           rw [hSzD]
                           decide) hFr
  obtain ⟨p', hP'Acc, _, _, _, _, hP'8, _⟩ :=
    commit_slot_readback b (j := ⟨2, by decide⟩) rfl (by decide) (S.metaWritable ⟨2, by decide⟩ rfl)
      liq1_vaultLive.1 (by change 0 < liq1PflAcct.data.size
                           rw [hSzP]
                           decide) hFr
  obtain ⟨lp', hLP'Acc, _, _, _, _, hLP'8, _⟩ :=
    commit_slot_readback b (j := ⟨7, by decide⟩) rfl (by decide) (S.metaWritable ⟨7, by decide⟩ rfl)
      liq1_vaultLive.1 (by change 0 < liqTakPflAcct.data.size
                           rw [hSzL]
                           decide) hFr
  have hOk : coreOk liq1Chain liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) = true :=
    coreOk_true_iff_op12.mpr ⟨sPost, hRun⟩
  have hCommit : runCore liq1Chain liqPid liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) =
      commitTx liq1Chain liq1Metas [liqTakOwnK] sPost := by
    have hRun' : Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 reqQty) liqPid) = .ok () sPost :=
      hRun
    unfold runCore executeChainTxn
    dsimp only
    rw [hRun']
  have hDexOut : (Dex.readBytes d'.data).vaultBalance = 5_900_000 - liq1Fee q := by
    have hEq : (Dex.readBytes d'.data).vaultBalance =
        byteArrayReadU64 d'.data Dex.vaultBalanceOff.toNat := rfl
    rw [hEq, hD'8 Dex.vaultBalanceOff.toNat (by
      change Dex.vaultBalanceOff.toNat + 8 ≤ liq1DexAcct.data.size
      rw [hSzD]
      decide)]
    have hOffEq : UInt64.ofNat Dex.vaultBalanceOff.toNat = Dex.vaultBalanceOff := rfl
    rw [hOffEq]
    exact hDexVbPost
  have hVicOut : (legAt p'.data 0).rawBasis = 2_000_000 - q := by
    rw [legAt0_rawBasis_eq, hP'8 192 (by change 192 + 8 ≤ liq1PflAcct.data.size
                                         rw [hSzP]
                                         decide)]
    have hPtr : b.dataPtr 2 + UInt64.ofNat 192 = legPtrAt fData 0 + Leg.rawBasisOff := by
      change fData + (192 : UInt64) = fData + 144 + 0 * 104 + 48
      rw [UInt64.zero_mul, UInt64.add_zero, UInt64.add_assoc]
      rfl
    rw [hPtr]
    exact hVicRawPost
  have hTakOut : (legAt lp'.data 0).rawBasis = q := by
    rw [legAt0_rawBasis_eq, hLP'8 192 (by change 192 + 8 ≤ liqTakPflAcct.data.size
                                          rw [hSzL]
                                          decide)]
    have hPtr : b.dataPtr 7 + UInt64.ofNat 192 = legPtrAt lData 0 + Leg.rawBasisOff := by
      change lData + (192 : UInt64) = lData + 144 + 0 * 104 + 48
      rw [UInt64.zero_mul, UInt64.add_zero, UInt64.add_assoc]
      rfl
    rw [hPtr]
    exact hTakRawPost
  exact ⟨d', p', lp', hOk, hCommit ▸ hD'Acc, hCommit ▸ hP'Acc, hCommit ▸ hLP'Acc,
    hDexOut, hVicOut, hTakOut⟩

theorem liquidateMode1TakeoverAndPartialNV_proved : LiquidateMode1TakeoverAndPartialNV := by
  have hFeeBpsPos : 0 < (Market.readBytes mkLiq1MktAcct.data).liqFeeBps := by
    rw [liq1_mkt_props.2.2.2.2.2.2.2.2.2.2.1]
    decide
  have hD0Vb : (Dex.readBytes liq1DexAcct.data).vaultBalance = 5_900_000 :=
    liq1_dex_fee_props.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLRaw, _⟩ := liq1_data_props
  obtain ⟨dF', pF', lpF', vF', ltF', hOkF, hDF', hPF', hLPF', hVF', hLTF',
    hVbF, hVF'Amt, hLTF'Amt, hVicF, hLeg1F, hTakF⟩ := liq1F_run_fwd liq1F_setup
  obtain ⟨dP', pP', lpP', hOkP, hDP', hPP', hLPP', hVbP, hVicP, hTakP⟩ :=
    liq1_run_fwd 500_000 500_000 (.inr ⟨rfl, rfl⟩) liq1_setup_part
  obtain ⟨dCap', pCap', vCap', ltCap', hOkCap, hDCap', hPCap', hVCap', hLTCap',
    hVbCap, hCapFeeLt, hCapZero, hVCap'Amt, hLTCap'Amt⟩ := liq1Cap_run_fwd liq1Cap_setup
  obtain ⟨lpEq', hOkEq, hLPEq', hEqIm⟩ := liq1Eq_run_fwd liq1Eq_setup
  have hFeeFPos : 0 < (Dex.readBytes liq1DexAcct.data).vaultBalance -
      (Dex.readBytes dF'.data).vaultBalance := by
    rw [hD0Vb, hVbF]
    decide
  have hFeePPos : 0 < (Dex.readBytes liq1DexAcct.data).vaultBalance -
      (Dex.readBytes dP'.data).vaultBalance := by
    rw [hD0Vb, hVbP]
    decide
  have hFeeCapPos : 0 < (Dex.readBytes liq1DexAcct.data).vaultBalance -
      (Dex.readBytes dCap'.data).vaultBalance := by
    rw [hD0Vb, hVbCap]
    decide
  have hUniP := liquidateMode1TakeoverAndPartial_proved liq1Chain liqPid liq1Metas [liqTakOwnK]
    (liquidateIx 1 500_000) liq1_setup_part liq1_vaultLive (by decide) (by decide) rfl rfl hOkP
  rcases hUniP with ⟨dexP, _, _, liqTokP, _, vaultP, _, _, _, _,
    dP2, _, _, _, hMsP, _, _, _, _, _, _, _, hDP2, _, hSplP, _⟩
  have hEqKeysP : dexP.key = liqDexK ∧ liqTokP.key = liqDestK ∧ vaultP.key = liqVaultK := by
    simp only [liq1Metas, liquidateMetas] at hMsP
    obtain ⟨rfl, _, _, rfl, _, rfl, _⟩ := hMsP
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hKP0, hKP3, hKP5⟩ := hEqKeysP
  rw [hKP0] at hDP2 hSplP
  rw [hKP3, hKP5] at hSplP
  have hdP : dP' = dP2 := Option.some.inj (hDP'.symm.trans hDP2)
  rcases hdP with rfl
  have hV0P : liq1Chain.acctOrEmpty liqVaultK = liq1VaultAcct := rfl
  have hLT0P : liq1Chain.acctOrEmpty liqDestK = liq0DestAcct := rfl
  have hD0P : liq1Chain.acctOrEmpty liqDexK = liq1DexAcct := rfl
  rw [hD0P] at hSplP
  obtain ⟨⟨vP', hVP', _, hVP'Amt⟩, ⟨ltP', hLTP', _, hLTP'Amt⟩⟩ := hSplP.1 hFeePPos
  rw [hV0P] at hVP'Amt
  rw [hLT0P] at hLTP'Amt
  have hMEqF : liquidateMetas liqDexK liqMktK liqPflK liqDestK liqMintK liqVaultK splTokenProgId
      (some (liqTakPflK, liqTakOwnK)) [liqMkt2K] = liq1MetasF := rfl
  have hMEq : liquidateMetas liqDexK liqMktK liqPflK liqDestK liqMintK liqVaultK splTokenProgId
      (some (liqTakPflK, liqTakOwnK)) = liq1Metas := rfl
  refine ⟨liq1ChainF, liq1Chain, liq1ChainCap, liq1ChainEq, liqPid, liqDexK, liqMktK, liqMkt2K,
    liqPflK, liqDestK, liqMintK, liqVaultK, liqTakPflK, liqTakOwnK,
    liq1DexAcct, mkLiq1MktAcct, liq1VaultAcct, liq0DestAcct, liq1Pfl2LegAcct,
    dF', pF', lpF', vF', ltF', liq1PflAcct, dP', pP', lpP', vP', ltP',
    liq1CapPflAcct, dCap', pCap', vCap', ltCap', lpEq', ?_⟩
  dsimp only
  rw [hMEqF, hMEq]
  exact ⟨liq1F_setup, liq1F_vaultLive, by decide,
    rfl, rfl, rfl, rfl, rfl, hFeeBpsPos,
    by rw [liq1F_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
       decide,
    hOkF, hDF', hPF', hLPF', hVF', hLTF', hFeeFPos, hVF'Amt, hLTF'Amt,
    hVicF, hLeg1F, by rw [hTakF]
                      decide,
    liq1_setup_part, liq1_vaultLive, rfl, rfl, rfl, rfl,
    hOkP, hDP', hPP', hLPP', hVP', hLTP', hFeePPos, hVP'Amt, hLTP'Amt,
    by rw [hVicP]
       decide,
    by rw [hVicP, hLRaw], hTakP,
    liq1Cap_setup, liq1Cap_vaultLive, rfl, rfl, rfl, rfl, rfl,
    hOkCap, hDCap', hPCap', hVCap', hLTCap', hFeeCapPos, hCapFeeLt, hCapZero, hVCap'Amt, hLTCap'Amt,
    liq1Eq_setup, liq1Eq_vaultLive, hOkEq, hLPEq', hEqIm⟩

/-! ### 6. Complete Op 12 Promise + Non-Vacuity Bundle -/

theorem liquidateDsl_complete : LiquidateDslPromises :=
  ⟨liquidateMode0BankruptcySafety_proved,
   liquidateMode1TakeoverAndPartial_proved,
   liquidateRejectsInvalid_proved,
   liquidateRejectsHealthyOrStale_proved,
   liquidateMode0BankruptcySafetyNV_proved,
   liquidateMode1TakeoverAndPartialNV_proved,
   liquidateRejectsInvalidNV_proved,
   liquidateRejectsHealthyOrStaleNV_proved⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
