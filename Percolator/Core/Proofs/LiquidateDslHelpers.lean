import Percolator.Core.Audit.LiquidateDsl
import Percolator.Verify.PromiseCoreWaveHandlersLiqFee
import Percolator.Verify.PromiseCoreKernelFootprints
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslHelpers

Kernel-pure universal proofs directly over REAL compiled `Percolator.Core.dispatch`
(`Impl.handleLiquidateDsl`) for Op 12 (`IxOp.liquidate`):
- `liquidateMode0BankruptcySafety_proved : LiquidateMode0BankruptcySafety`
- `liquidateMode1TakeoverAndPartial_proved : LiquidateMode1TakeoverAndPartial`
- `liquidateRejectsInvalid_proved : LiquidateRejectsInvalid`
-/
namespace Percolator.Core.Proofs.LiqHelpers

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout legLayout_ptr
   findLegLoop_spec Wall FirstRes inFieldSpans_inSpan)
open Percolator.Verify.TypedChainComposition (LiveOp routeOK mktAuthKeys marketRules MarketRules)
open Percolator.Verify.PromiseCoreKernelFootprints
  (getClockSlot_foot settleAndRefreshLeg_foot checkAllLegsFreshLoop_foot
   requirePortfolioIm_foot findOrAllocLegSlot_foot creditLegRaw_foot
   debitLegRaw_foot freeLegIfEmpty_foot closeSingleLegSide_foot
   deriveAdlU64_foot computeMarginWithAdlFloor_foot effQty_foot legCloseCap_foot
   wspan_range wspan_off wspan_leg Rec BankruptW AcctB OracleB
   mulDiv64Sat_foot mulDiv64CeilSat_foot creditSatGain_foot syncLegMargins_foot)
open Percolator.Verify.PromiseCoreWaveHandlersTrade
  (DM settle_dm)
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee
  (getClockSlot_rt settleAndRefreshLeg_rt checkAllLegsFreshLoop_rt
   effQtyCeil_rt legCloseCap_rt computeMarginWithAdlFloor_rt mulDiv64_rt mulDiv64Ceil_rt
   set_capital_rt set_lockedMm_rt sub_totalLockedMm_rt sub_totalCapital_rt sub_vaultBalance_rt
   slots_of_data clean_of_slots liq_frame others clean_region FeePost xfer_frame)

/-! ### 1. `#128` DSL Prefix & Query Unpack Bridges -/

theorem dispatch_op12 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hOp : byteArrayRead ix 0 = IxOp.liquidate)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost) :
    handleLiquidateDsl ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost := by
  have hRun' : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () sPost := hRun
  obtain ⟨o, hCode, hH⟩ := routeOK (hCpi := defaultCpiHandler) hB hRun'
  have hEq : o = .liquidate := by
    rw [hOp] at hCode
    cases o
    all_goals first | rfl | exact absurd hCode (by decide)
  subst hEq
  exact hH

theorem coreOk_true_iff_op12 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} :
    coreOk c pid ms sg ix = true ↔
      ∃ sPost, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost := by
  unfold coreOk Contract.succeeded
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u sPost =>
    cases u
    simp
  | err e sPost => simp

theorem coreFail_of_no_ok_op12 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (hNo : ∀ sPost, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () sPost) :
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts := by
  unfold coreOk runCore executeChainTxn Contract.succeeded
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u sPost =>
    cases u
    exact absurd h (hNo sPost)
  | err e sPost => exact ⟨rfl, by simp [h]⟩

private theorem unpackLiq7Flat_to_unpack7 {input : Ptr} {s parsed : SvmState}
    {dex mkt pfl liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (h : unpackLiq7Flat input s =
      .ok (dex, mkt, pfl, liqTok, mint, vault, tokProg, slice, pid) parsed) :
    Input.parseStrict7 input PErr.aliasedAccounts s =
      .ok (dex, mkt, pfl, liqTok, mint, vault, tokProg, slice, pid) parsed := by
  unfold unpackLiq7Flat LeanSVM.Verify.DslEvent.verifiedBody at h
  svm_symexec h
  subst_vars
  unfold Input.parseStrict7 Input.parse7
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, Input.numAccounts,
    SolanaM.require, rawLoadU64, hreq, decide_true, ↓reduceIte,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hskipAccounts,
    hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3, hrequireNonDup_4,
    hrequireNonDup_5, hrequireNonDup_6]
  exact congrArg (fun x => SvmStep.ok x parsed) hret.symm

theorem checkLiqStateDsl_extract {dex mkt pfl : AccountView} {pid mid : UInt64} {s t : SvmState}
    (h : checkLiqStateDsl dex mkt pfl pid s = .ok mid t) :
    t = s ∧ mid = s.readU64 (mkt.dataPtr + Market.marketIdOff) ∧
    s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr dex) = readPubkey s pid ∧
    s.readU64 (dex + ABI.accDataLenOffset) = Dex.size ∧
    s.readU32 (dex.dataPtr + Dex.magicOff) = MAGIC_DEX ∧
    readPubkey s (AccountView.ownerPtr mkt) = readPubkey s pid ∧
    s.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
    s.readU32 (mkt.dataPtr + Market.magicOff) = MAGIC_MARKET ∧
    readPubkey s (AccountView.ownerPtr pfl) = readPubkey s pid ∧
    s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
    s.readU32 (pfl.dataPtr + PortfolioHeader.magicOff) = MAGIC_PORTFOLIO ∧
    readPubkey s (AccountView.keyPtr dex) ≠ readPubkey s (AccountView.keyPtr mkt) ∧
    readPubkey s (AccountView.keyPtr dex) ≠ readPubkey s (AccountView.keyPtr pfl) ∧
    readPubkey s (AccountView.keyPtr mkt) ≠ readPubkey s (AccountView.keyPtr pfl) ∧
    readPubkey s (mkt.dataPtr + Market.dexOff) = readPubkey s (AccountView.keyPtr dex) ∧
    readPubkey s (pfl.dataPtr + PortfolioHeader.dexOff) = readPubkey s (AccountView.keyPtr dex) ∧
    s.readU8 (mkt.dataPtr + Market.statusOff) = STATUS_ACTIVE := by
  unfold checkLiqStateDsl LeanSVM.Verify.DslEvent.verifiedBody at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h
  svm_symexec h
  subst_vars
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | assumption | exact by simpa [UInt64.add_zero] using ‹_›

theorem checkLiqCustodyDsl_extract {dex liqTok mint vault tokProg : AccountView} {s t : SvmState}
    (h : checkLiqCustodyDsl dex liqTok mint vault tokProg s = .ok () t) :
    t = s ∧
    (readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∨
      readPubkey s (AccountView.keyPtr tokProg) = splToken2022ProgId) ∧
    readPubkey s (dex.dataPtr + Dex.quoteMintOff) = readPubkey s (AccountView.keyPtr mint) ∧
    readPubkey s (dex.dataPtr + Dex.vaultPdaOff) = readPubkey s (AccountView.keyPtr vault) ∧
    readPubkey s (AccountView.ownerPtr mint) = readPubkey s (AccountView.keyPtr tokProg) ∧
    readPubkey s (AccountView.ownerPtr vault) = readPubkey s (AccountView.keyPtr tokProg) ∧
    readPubkey s (AccountView.keyPtr liqTok) ≠ readPubkey s (AccountView.keyPtr vault) := by
  unfold checkLiqCustodyDsl LeanSVM.Verify.DslEvent.verifiedBody at h
  have h3 : (3 : Fin 5).val = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3] at h
  obtain ⟨_, s0, hTok, hRest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEq, hTokId⟩ := (LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp hTok
  have hS0 : s0 = s := hEq
  subst hS0
  svm_symexec hRest
  subst_vars
  refine ⟨rfl, hTokId, ?_, ?_, ?_, ?_, ?_⟩
  all_goals assumption

/-! ### 2. `TxSlotBundle 7` Prefix Extraction & Guard Coverage (`LiquidateRejectsInvalid`) -/

theorem read_dex_pre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    (hNd : b.nonDup 0 = true) (hSz : (b.acct 0).data.size = Dex.size.toNat) :
    Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes (c.acctOrEmpty (b.key 0)).data := by
  have hFit : Dex.size.toNat ≤ (b.acct 0).data.size := by omega
  exact (Dex.readBytes_eq_read_pre b hNd hFit).symm

theorem read_mkt_pre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    (hNd : b.nonDup 1 = true) (hSz : (b.acct 1).data.size = Market.size.toNat) :
    Market.read b.sPre (b.dataPtr 1) = Market.readBytes (c.acctOrEmpty (b.key 1)).data := by
  have hFit : Market.size.toNat ≤ (b.acct 1).data.size := by omega
  exact (Market.readBytes_eq_read_pre b hNd hFit).symm

theorem read_pfl_pre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    (hNd : b.nonDup 2 = true) (hSz : (b.acct 2).data.size = PflOff.size.toNat) :
    PortfolioHeader.read b.sPre (b.dataPtr 2) =
      PortfolioHeader.readBytes (c.acctOrEmpty (b.key 2)).data := by
  have hFit : PortfolioHeader.size.toNat ≤ (b.acct 2).data.size := by
    have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
    omega
  exact (PortfolioHeader.readBytes_eq_read_pre b hNd hFit).symm

private theorem loadOptU8_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    {v : UInt8} {t : SvmState}
    (h : loadOptU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) (UInt64.ofNat ix.size) 1 b.sPre = .ok v t) :
    t = b.sPre ∧ v = byteArrayRead ix 1 := by
  unfold loadOptU8 at h
  have sz : (UInt64.ofNat ix.size).toNat = ix.size :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) b.hB.2.2)
  by_cases long : UInt64.ofNat ix.size > 1
  · simp only [long, ↓reduceIte, loadU8, rawLoadU8] at h
    injection h with h1 h2'
    have h1lt : 1 < ix.size := sz ▸ UInt64.lt_iff_toNat_lt.mp long
    have hb := ChainLiveness.serializeTx_ix_readU8 c ms sg ix pid b.hB 1 h1lt
    exact ⟨h2'.symm, h1.symm.trans hb⟩
  · simp only [long, ↓reduceIte, Pure.pure, SolanaM.pure] at h
    injection h with h1 h2'
    have short : ¬ 1 < ix.size := fun fit =>
      long (UInt64.lt_iff_toNat_lt.mpr (show (1 : UInt64).toNat < (UInt64.ofNat ix.size).toNat from sz.symm ▸ fit))
    unfold byteArrayRead
    exact ⟨h2'.symm, h1.symm.trans (by simp [short])⟩

private theorem serializeTx_ix_readU64_at2 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (h10 : 10 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2) =
      byteArrayReadU64 ix 2 := by
  have hb : ∀ k : Nat, k < 8 →
      (serializeTx c ms sg ix pid).mem ((afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2) + UInt64.ofNat k) =
        byteArrayRead ix (2 + k) := by
    intro k hk
    have hEq : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2) + UInt64.ofNat k =
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) + UInt64.ofNat (2 + k) := by
      rw [UInt64.add_assoc, show (2 : UInt64) + UInt64.ofNat k = UInt64.ofNat (2 + k) from by
        rw [UInt64.ofNat_add]
        rfl]
    rw [hEq]
    exact ChainLiveness.serializeTx_ix_readU8 c ms sg ix pid hB (2 + k) (by omega)
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
  have h0 : (serializeTx c ms sg ix pid).mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2) =
      byteArrayRead ix 2 := by simpa [UInt64.add_zero] using hb 0 (by decide)
  have h1 : (serializeTx c ms sg ix pid).mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2 + 1) =
      byteArrayRead ix (2 + 1) := hb 1 (by decide)
  have h2 : (serializeTx c ms sg ix pid).mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2 + 2) =
      byteArrayRead ix (2 + 2) := hb 2 (by decide)
  have h3 : (serializeTx c ms sg ix pid).mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2 + 3) =
      byteArrayRead ix (2 + 3) := hb 3 (by decide)
  have h4 : (serializeTx c ms sg ix pid).mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2 + 4) =
      byteArrayRead ix (2 + 4) := hb 4 (by decide)
  have h5 : (serializeTx c ms sg ix pid).mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2 + 4 + 1) =
      byteArrayRead ix (2 + 4 + 1) := by
    rw [UInt64.add_assoc]
    exact hb 5 (by decide)
  have h6 : (serializeTx c ms sg ix pid).mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2 + 4 + 2) =
      byteArrayRead ix (2 + 4 + 2) := by
    rw [UInt64.add_assoc]
    exact hb 6 (by decide)
  have h7 : (serializeTx c ms sg ix pid).mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2 + 4 + 3) =
      byteArrayRead ix (2 + 4 + 3) := by
    rw [UInt64.add_assoc]
    exact hb 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem loadOptU64_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    {v : UInt64} {t : SvmState}
    (h : loadOptU64 (afterAccsPtr ACC_MEM_LO b.specs + 8) (UInt64.ofNat ix.size) 2 b.sPre = .ok v t) :
    t = b.sPre ∧ v = if 10 ≤ ix.size then byteArrayReadU64 ix 2 else 0 := by
  unfold loadOptU64 at h
  have sz : (UInt64.ofNat ix.size).toNat = ix.size :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) b.hB.2.2)
  by_cases long : UInt64.ofNat ix.size >= 2 + 8
  · simp only [long, ↓reduceIte, loadU64, rawLoadU64] at h
    injection h with h1 h2'
    have h10 : 10 ≤ ix.size := by
      have := UInt64.le_iff_toNat_le.mp long
      rw [sz] at this
      exact this
    have hw := serializeTx_ix_readU64_at2 (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid) b.hB h10
    exact ⟨h2'.symm, h1.symm.trans (by simp [h10, TxSlotBundle.sPre, TxSlotBundle.specs, hw])⟩
  · simp only [long, ↓reduceIte, Pure.pure, SolanaM.pure] at h
    injection h with h1 h2'
    have short : ¬ 10 ≤ ix.size := fun fit => by
      apply long
      rw [ge_iff_le, UInt64.le_iff_toNat_le, sz]
      exact fit
    exact ⟨h2'.symm, h1.symm.trans (by simp [short])⟩

structure LiqPrefixOut (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) where
  b : TxSlotBundle c ms sg ix pid 7
  nd : ∀ i, b.nonDup i = true
  dex : TxAccMeta
  mkt : TxAccMeta
  pfl : TxAccMeta
  liqTok : TxAccMeta
  mint : TxAccMeta
  vault : TxAccMeta
  tok : TxAccMeta
  rest : List TxAccMeta
  hMs : ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest
  hWr0 : metaIsWritable ms dex.key = true
  hWr1 : metaIsWritable ms mkt.key = true
  hWr2 : metaIsWritable ms pfl.key = true
  hSz0 : (b.acct 0).data.size = Dex.size.toNat
  hSz1 : (b.acct 1).data.size = Market.size.toNat
  hSz2 : (b.acct 2).data.size = PflOff.size.toNat
  hOwn0 : (b.acct 0).owner = pid
  hOwn1 : (b.acct 1).owner = pid
  hOwn2 : (b.acct 2).owner = pid
  hMag0 : (Dex.read b.sPre (b.dataPtr 0)).magic = MAGIC_DEX
  hMag1 : (Market.read b.sPre (b.dataPtr 1)).magic = MAGIC_MARKET
  hMag2 : (PortfolioHeader.read b.sPre (b.dataPtr 2)).magic = MAGIC_PORTFOLIO
  hNe01 : dex.key ≠ mkt.key
  hNe02 : dex.key ≠ pfl.key
  hNe12 : mkt.key ≠ pfl.key
  hLink : liqBaseLinked c dex mkt pfl liqTok mint vault tok
  hModeLe : byteArrayRead ix 1 ≤ 1

theorem peel_liq_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hH : handleLiquidateDsl ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost) :
    ∃ (P : LiqPrefixOut c ms sg ix pid),
      (let b := P.b
       let dData := b.dataPtr 0
       let mData := b.dataPtr 1
       let fData := b.dataPtr 2
       let mode := byteArrayRead ix 1
       let reqQty := if 10 ≤ ix.size then byteArrayReadU64 ix 2 else 0
       let mid := b.sPre.readU64 (mData + Market.marketIdOff)
       let n := UInt64.ofNat ms.length
       (do
         let curSlot ← Kernels.getClockSlot
         checkOracleFresh mData curSlot
         let slotIdx ← findLegLoop fData mid 0
         SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
         let lp := legPtrAt fData slotIdx
         Leg.require_market lp (AccountView.keyPtr (b.slotPtr 1)) PErr.marketMismatch
         let side ← Leg.get_side lp
         let rawB ← Leg.get_rawBasis lp
         SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
         let oiSide0 ← loadU64 mData (if side == SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
         SolanaM.require (oiSide0 > 0) PErr.adlHaircutActive
         let shortfall ← settleAndRefreshLeg dData mData fData slotIdx curSlot (mode == 0)
         let freeCap ← PortfolioHeader.get_capital fData
         let legLock ← Leg.get_lockedMm lp
         let posPnl ← Leg.get_posPnl lp
         let rawClose :=
           if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB
           else reqQty
         let remRaw := rawB - rawClose
         let mktArr ← stackAlloc 8
         storeU64 mktArr 0 (b.slotPtr 1)
         let (trailStart, trailCnt) ← if mode == 1 then do
             SolanaM.require (n >= 9) Err.notEnoughAccountKeys
             let lpTmp ← AccountView.nextCursor (b.slotPtr 6)
             let loTmp ← AccountView.nextCursor lpTmp
             let tc := if n > 9 then n - 9 else 0
             let ts ← if tc > 0 then AccountView.nextCursor loTmp else Pure.pure 0
             Pure.pure (ts, tc)
           else do
             let tc := if n > 7 then n - 7 else 0
             let ts ← if tc > 0 then AccountView.nextCursor (b.slotPtr 6) else Pure.pure 0
             Pure.pure (ts, tc)
         let freshCtx ← stackAlloc 40
         storeU64 freshCtx 0 b.progIdPtr
         storeU64 freshCtx 8 mktArr
         storeU64 freshCtx 16 1
         storeU64 freshCtx 24 trailStart
         storeU64 freshCtx 32 trailCnt
         checkAllLegsFreshLoop fData freshCtx curSlot 0 false
         let availCap ← checkedAdd64 freeCap legLock
         if shortfall == 0 then
           let totMm ← sumPortfolioMmLoop fData 0 0
           let portEq ← sumPortfolioEqLoop fData freshCtx curSlot 0 freeCap
           SolanaM.require (portEq < totMm) PErr.positionHealthy
         SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
         let markP ← Market.get_markPrice mData
         let closeEff ← sideEffQty mData side rawClose
         let notional ← mulDiv64Ceil closeEff markP POS_SCALE
         let maxFee ← mulDiv64 notional (← Market.get_liqFeeBps mData) BPS_DEN
         let liqFee := if maxFee < availCap then maxFee else availCap
         if remRaw > 0 then
           let minMm ← Market.get_minMm mData
           let mmBps ← Market.get_mmBps mData
           let isLong := side == SIDE_LONG
           let oiSide ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
           let rawSide ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
           let remEff ← effQtyCeil remRaw oiSide rawSide
           let remCap ← legCloseCap remRaw oiSide rawSide
           let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide markP mmBps minMm
           let postAvail := availCap - liqFee
           let postEq ← checkedAdd64 postAvail posPnl
           SolanaM.require (remCap > 0 && remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm)
             PErr.invalidParams
         if liqFee > 0 then
           let feeFree := if liqFee < freeCap then liqFee else freeCap
           let feeLock := liqFee - feeFree
           if feeFree > 0 then PortfolioHeader.set_capital fData (freeCap - feeFree)
           if feeLock > 0 then
             Leg.set_lockedMm lp (legLock - feeLock)
             let _ ← PortfolioHeader.sub_totalLockedMm fData feeLock
           let _ ← Dex.sub_totalCapital dData liqFee
           let _ ← Dex.sub_vaultBalance dData liqFee
           let dec ← Dex.get_decimals dData
           let bump ← Dex.get_vaultBump dData
           runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) dec bump liqFee
         if mode == 1 then
           SolanaM.require (shortfall == 0) PErr.insufficientMargin
           SolanaM.require (n >= 9) Err.notEnoughAccountKeys
           let liqPfl ← AccountView.nextCursor (b.slotPtr 6)
           let liqOwner ← AccountView.nextCursor liqPfl
           AccountView.requireNonDup liqPfl PErr.aliasedAccounts
           AccountView.requireNonDup liqOwner PErr.aliasedAccounts
           AccountView.requireSigner liqOwner
           AccountView.requireWritable liqPfl
           requireKeyNe (AccountView.keyPtr (b.slotPtr 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
           checkOwnedMagic liqPfl b.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
           let lData := AccountView.dataPtr liqPfl
           PortfolioHeader.require_dex lData (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch
           PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
           let oiSide ← if side == SIDE_LONG then Market.get_oiLong mData else Market.get_oiShort mData
           SolanaM.require (oiSide > 0) PErr.adlHaircutActive
           let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr (b.slotPtr 1)) mid
           let liqSide ← Leg.get_side (legPtrAt lData liqSlot)
           SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
           let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false
           creditLegRaw mData lData liqSlot side rawClose curSlot
           requirePortfolioIm lData freshCtx curSlot
         else
           if (← Market.get_status mData) == STATUS_WINDDOWN then
             if side == SIDE_LONG then
               closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
             else
               closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
           else
             let oiL ← Market.get_oiLong mData
             let oiS ← Market.get_oiShort mData
             let rL ← Market.get_rawBasisLong mData
             let rS ← Market.get_rawBasisShort mData
             let minOi := if oiL < oiS then oiL else oiS
             let oiSide := if side == SIDE_LONG then oiL else oiS
             let rawSide := if side == SIDE_LONG then rL else rS
             let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
             let eff := if effProp < minOi then effProp else minOi
             let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
             let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
             let remOi := minOi - eff
             let sameSideRem := if side == SIDE_LONG then rL' else rS'
             let belowFloor :=
               (eff == minOi && sameSideRem > 0) ||
               (eff < minOi &&
                ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
                 (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
             if belowFloor then
               Market.set_status mData STATUS_WINDDOWN
               if side == SIDE_LONG then
                 closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
               else
                 closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
             else
               let oiL' := oiL - eff
               let oiS' := oiS - eff
               SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
               Market.set_oiLong mData oiL'
               Market.set_oiShort mData oiS'
               Market.set_rawBasisLong mData rL'
               Market.set_rawBasisShort mData rS'
               Market.set_adlLong mData (← deriveAdlU64 oiL' rL')
               Market.set_adlShort mData (← deriveAdlU64 oiS' rS')
         debitLegRaw mData fData slotIdx rawClose curSlot
         freeLegIfEmpty fData slotIdx) b.sPre = .ok () sPost) := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  unfold handleLiquidateDsl at hH
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, slice, prog⟩, s1, hUnp, hH⟩ := (bind_ok_iff ..).mp hH
  have hP7 := unpackLiq7Flat_to_unpack7 hUnp
  obtain ⟨rfl, h7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5, m6⟩ :=
    hv.parseStrict7_ok hP7
  have hLen7 : 7 ≤ ms.length := by simpa [txAccSpecs_length] using h7
  obtain ⟨dex, mkt, pfl, liqTok, mint, vault, tok, rest, rfl⟩ :
      ∃ d m p lt mn v tk r, ms = d :: m :: p :: lt :: mn :: v :: tk :: r := by
    rcases ms with _ | ⟨d, _ | ⟨m, _ | ⟨p, _ | ⟨lt, _ | ⟨mn, _ | ⟨v, _ | ⟨tk, r⟩⟩⟩⟩⟩⟩⟩
    all_goals first | exact ⟨d, m, p, lt, mn, v, tk, r, rfl⟩ | (simp at hLen7)
  let b : TxSlotBundle c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix pid 7 :=
    mkStrictBundle hB hLen7 fun i => by
      rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | k, hk⟩
      all_goals first | assumption | omega
  have nd : ∀ i : Fin 7, b.nonDup i = true := fun _ => rfl
  have hNum : Input.numAccounts ACC_MEM_LO b.sPre =
      .ok (UInt64.ofNat (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest).length) b.sPre := by
    unfold Input.numAccounts rawLoadU64
    have h0 := hv.numAccsEq
    rw [txAccSpecs_length] at h0
    exact congrArg (fun v => SvmStep.ok v b.sPre) h0
  obtain ⟨n, s2, hN, hH⟩ := (bind_ok_iff ..).mp hH
  have ⟨hnEq, hs2⟩ : n = UInt64.ofNat (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest).length ∧
      s2 = b.sPre := by
    have := hN.symm.trans hNum
    injection this with h1 h2
    exact ⟨h1, h2⟩
  subst hnEq
  subst hs2
  obtain ⟨mode, s3, hMode, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, rfl⟩ := loadOptU8_eq b hMode
  obtain ⟨hModeLe, hH⟩ := bind_require_ok hH
  obtain ⟨reqQty, s4, hQty, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, rfl⟩ := loadOptU64_eq b hQty
  obtain ⟨mid, s5, hSt, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, rfl, hw0, hw1, hw2, ho0, hsz0, hmg0, ho1, hsz1, hmg1, ho2, hsz2, hmg2,
    hne01, hne02, hne12, hmdex, hpdex, hmst⟩ := checkLiqStateDsl_extract hSt
  obtain ⟨_, s6, hCu, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, htok, hqmint, hvlt, homint, hovlt, hnelv⟩ := checkLiqCustodyDsl_extract hCu
  have hKey : ∀ i : Fin 7, readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    fun i => b.lift_read_keyPtr (nd i)
  obtain ⟨_, _, _, _, hO0, _, hD0, _, hW0, _⟩ := b.slot_info (nd 0)
  obtain ⟨_, _, _, _, hO1, _, hD1, _, hW1, _⟩ := b.slot_info (nd 1)
  obtain ⟨_, _, _, _, hO2, _, hD2, _, hW2, _⟩ := b.slot_info (nd 2)
  have hWr0' : metaIsWritable (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) dex.key = true :=
    hW0.mp hw0
  have hWr1' : metaIsWritable (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) mkt.key = true :=
    hW1.mp hw1
  have hWr2' : metaIsWritable (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) pfl.key = true :=
    hW2.mp hw2
  have hSz0' : (b.acct 0).data.size = Dex.size.toNat := by
    have hEq : UInt64.ofNat (b.acct 0).data.size = Dex.size := hD0.symm.trans hsz0
    have hAc : b.acct 0 = c.acctOrEmpty dex.key := rfl
    have hLt : (b.acct 0).data.size < 2 ^ 64 := by
      rw [hAc]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (b.hB.2.1 dex (by simp))
    have hTo := congrArg UInt64.toNat hEq
    rwa [UInt64.toNat_ofNat_of_lt' hLt] at hTo
  have hSz1' : (b.acct 1).data.size = Market.size.toNat := by
    have hEq : UInt64.ofNat (b.acct 1).data.size = Market.size := hD1.symm.trans hsz1
    have hAc : b.acct 1 = c.acctOrEmpty mkt.key := rfl
    have hLt : (b.acct 1).data.size < 2 ^ 64 := by
      rw [hAc]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (b.hB.2.1 mkt (by simp))
    have hTo := congrArg UInt64.toNat hEq
    rwa [UInt64.toNat_ofNat_of_lt' hLt] at hTo
  have hSz2' : (b.acct 2).data.size = PflOff.size.toNat := by
    have hEq : UInt64.ofNat (b.acct 2).data.size = PflOff.size := hD2.symm.trans hsz2
    have hAc : b.acct 2 = c.acctOrEmpty pfl.key := rfl
    have hLt : (b.acct 2).data.size < 2 ^ 64 := by
      rw [hAc]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (b.hB.2.1 pfl (by simp))
    have hTo := congrArg UInt64.toNat hEq
    rwa [UInt64.toNat_ofNat_of_lt' hLt] at hTo
  have hOwn0' : (b.acct 0).owner = pid := hO0.symm.trans (ho0.trans b.lift_progId)
  have hOwn1' : (b.acct 1).owner = pid := hO1.symm.trans (ho1.trans b.lift_progId)
  have hOwn2' : (b.acct 2).owner = pid := hO2.symm.trans (ho2.trans b.lift_progId)
  have hRd0 := read_dex_pre b (nd 0) hSz0'
  have hRd1 := read_mkt_pre b (nd 1) hSz1'
  have hRd2 := read_pfl_pre b (nd 2) hSz2'
  have hk0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = dex.key := hKey 0
  have hk1 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = mkt.key := hKey 1
  have hk2 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = pfl.key := hKey 2
  have hk3 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)) = liqTok.key := hKey 3
  have hk4 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)) = mint.key := hKey 4
  have hk5 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 5)) = vault.key := hKey 5
  have hk6 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 6)) = tok.key := hKey 6
  have hLink : liqBaseLinked c dex mkt pfl liqTok mint vault tok := by
    unfold liqBaseLinked
    have hd0 : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hRd0.symm
    have hm0 : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hRd1.symm
    have hp0 : PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data =
        PortfolioHeader.read b.sPre (b.dataPtr 2) := hRd2.symm
    rw [hd0, hm0, hp0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hmdex.trans hk0
    · exact hpdex.trans hk0
    · exact hmst
    · exact (hqmint.trans hk4).symm
    · exact (hvlt.trans hk5).symm
    · intro hEq
      exact hnelv (hk3.trans (hEq.trans hk5.symm))
    · rcases htok with h1 | h2
      · exact Or.inl (hk6.symm.trans h1)
      · exact Or.inr (hk6.symm.trans h2)
  refine ⟨⟨b, nd, dex, mkt, pfl, liqTok, mint, vault, tok, rest, rfl,
    hWr0', hWr1', hWr2', hSz0', hSz1', hSz2', hOwn0', hOwn1', hOwn2',
    by simpa [Dex.read, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using hmg0,
    by simpa [Market.read, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using hmg1,
    by simpa [PortfolioHeader.read, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using hmg2,
    fun hEq => hne01 (hk0.trans (hEq.trans hk1.symm)),
    fun hEq => hne02 (hk0.trans (hEq.trans hk2.symm)),
    fun hEq => hne12 (hk1.trans (hEq.trans hk2.symm)),
    hLink, by simpa using hModeLe⟩, hH⟩

/-! ### 3. Algebraic, Ledger & Kernel Postcondition Helpers -/

theorem dexStep_bucketSum_eq {k : DexOp} {d0 d1 : Dex}
    (hStep : DexStep k d0 d1) (hOk : k = .pnl ∨ k = .loser ∨ k = .badDebt) :
    dexBucketSum d1 = dexBucketSum d0 := by
  rcases hOk with rfl | rfl | rfl
  · cases hStep with
    | realizePnl fromR fromIns _ hR hI hFit =>
      unfold dexBucketSum
      dsimp only
      rw [UInt64.toNat_sub_of_le _ _ hR, UInt64.toNat_sub_of_le _ _ hI]
      have hR' := UInt64.le_iff_toNat_le.mp hR
      have hI' := UInt64.le_iff_toNat_le.mp hI
      have hAdd1 : (fromR + fromIns).toNat = fromR.toNat + fromIns.toNat :=
        u64_add_toNat_noWrap (by omega)
      have hAdd2 : (d0.totalCapital + (fromR + fromIns)).toNat =
          d0.totalCapital.toNat + (fromR + fromIns).toNat :=
        u64_add_toNat_noWrap (by omega)
      rw [hAdd2, hAdd1]
      omega
  · cases hStep with
    | settleLoser rep toR _ hCap hI hR =>
      unfold dexBucketSum
      dsimp only
      have hAdd0 : (rep + toR).toNat = rep.toNat + toR.toNat :=
        u64_add_toNat_noWrap (by
          have := d0.totalCapital.toNat_lt
          omega)
      have hLe : rep + toR ≤ d0.totalCapital := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [UInt64.toNat_sub_of_le _ _ hLe, hAdd0, u64_add_toNat_noWrap hI, u64_add_toNat_noWrap hR]
      omega
  · cases hStep with
    | badDebtCover rep toR _ hBuf hI hR =>
      unfold dexBucketSum
      dsimp only
      have hAdd0 : (rep + toR).toNat = rep.toNat + toR.toNat :=
        u64_add_toNat_noWrap (by
          have := d0.totalBuffer.toNat_lt
          omega)
      have hLe : rep + toR ≤ d0.totalBuffer := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [UInt64.toNat_sub_of_le _ _ hLe, hAdd0, u64_add_toNat_noWrap hI, u64_add_toNat_noWrap hR]
      omega

theorem dexTrace_bucketSum_eq {ok : DexOp → Prop} {d0 d1 : Dex}
    (h : DexTrace ok d0 d1) (hOk : ∀ k, ok k → k = .pnl ∨ k = .loser ∨ k = .badDebt) :
    dexBucketSum d1 = dexBucketSum d0 := by
  induction h with
  | refl => rfl
  | snoc _ hSt ih =>
    obtain ⟨k, hk, hStep⟩ := hSt
    exact (dexStep_bucketSum_eq hStep (hOk k hk)).trans ih

theorem dm_to_mktRulesFrozen {ok : DexOp → Prop} {bad buf : Bool}
    {d0 d1 : Dex} {m0 m1 : Market} (h : DM ok bad buf d0 d1 m0 m1) :
    mktRulesFrozen m0 m1 := by
  obtain ⟨hMag, hDex, hFrz, _⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using h.mkt
  have hAuth : mktAuthKeys m1 = mktAuthKeys m0 := congrArg Prod.fst hFrz
  have hRules : marketRules m1 = marketRules m0 := congrArg Prod.snd hFrz
  obtain ⟨hOA, hIA, hBA, hRR⟩ : _ ∧ _ ∧ _ ∧ _ := by
    simpa only [mktAuthKeys, Prod.mk.injEq] using hAuth
  exact ⟨hMag, hDex, hOA, hIA, hBA, hRR,
    congrArg MarketRules.marketId hRules,
    congrArg MarketRules.imBps hRules,
    congrArg MarketRules.mmBps hRules,
    congrArg MarketRules.liqFeeBps hRules,
    congrArg MarketRules.tradeFeeBps hRules,
    congrArg MarketRules.maxMoveBps hRules,
    congrArg MarketRules.maxOi hRules,
    congrArg MarketRules.minMm hRules,
    congrArg MarketRules.fundingCfg hRules,
    congrArg MarketRules.maxStaleness hRules,
    congrArg MarketRules.maxFrontBps hRules⟩

theorem dexLiabilityLedger_total_eq (k : Pubkey) (accts : Pubkey → Option ChainAcct)
    {a : ChainAcct} (ha : accts k = some a) :
    (dexLiabilityLedger k).total accts = dexBucketSum (Dex.readBytes a.data) := by
  simp [LeanSVM.Verify.DslLedger.KeyedLedger.total, LeanSVM.Verify.DslLedger.sumKeys,
    dexLiabilityLedger, dexBucketSum, ha]

private theorem oi_sub_mulDiv_le {oi r rawB : Nat} (hOi : oi ≤ r) (hRaw : rawB ≤ r) (hr : 0 < r) :
    oi - rawB * oi / r ≤ r - rawB := by
  by_cases hSum : rawB + oi ≤ r
  · have := Nat.zero_le (rawB * oi / r)
    omega
  · have hNeed : rawB + oi - r ≤ rawB * oi / r := by
      rw [Nat.le_div_iff_mul_le hr]
      have h1 : (r - rawB) * (r - oi) + r * oi + r * rawB = r * r + rawB * oi := by
        have ha := Nat.mul_sub_right_distrib r rawB (r - oi)
        have hb := Nat.mul_sub_left_distrib r r oi
        have hc := Nat.mul_sub_left_distrib rawB r oi
        have hle1 : rawB * (r - oi) ≤ r * (r - oi) := Nat.mul_le_mul_right _ hRaw
        have hle2 : r * oi ≤ r * r := Nat.mul_le_mul_left _ hOi
        have hle3 : rawB * oi ≤ rawB * r := Nat.mul_le_mul_left _ hOi
        have hcm : rawB * r = r * rawB := Nat.mul_comm rawB r
        omega
      have h2 : (rawB + oi - r) * r + r * r = (rawB + oi) * r := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h3 : (rawB + oi) * r = r * rawB + r * oi := by
        rw [Nat.add_mul, Nat.mul_comm rawB r, Nat.mul_comm oi r]
      omega
    omega

theorem sub_span_valid {base off len tot : UInt64} (hV : SpanValid base tot)
    (hFit : off.toNat + len.toNat ≤ tot.toNat) : SpanValid (base + off) len := by
  have h1 := hV.1
  have h2 := hV.2
  have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact ⟨by omega, by omega⟩

theorem rd64_of_mso {s1 s2 : SvmState} {W : Ptr → Prop} {p : Ptr}
    (hSp : SpanValid p 8) (hM : MemStackOr s1 s2 W) (hDisj : ∀ x, inSpan p 8 x → ¬ W x) :
    s2.readU64 p = s1.readU64 p :=
  readU64_eq_of_mem_agree (Nat.le_of_lt hSp.2) fun x hx => hM x fun hW =>
    hW.elim
      (fun hLt => by
        have := hSp.1
        unfold inSpanNat at hx
        omega)
      (hDisj x hx)

theorem rd8_of_mso {s1 s2 : SvmState} {W : Ptr → Prop} {p : Ptr}
    (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hM : MemStackOr s1 s2 W) (hDisj : ¬ W p) :
    s2.readU8 p = s1.readU8 p :=
  hM p fun hW => hW.elim (fun hLt => by omega) hDisj

theorem off_disj {base tot : UInt64} (o1 l1 o2 l2 : UInt64) (hV : SpanValid base tot)
    (h1 : o1.toNat + l1.toNat ≤ tot.toNat) (h2 : o2.toNat + l2.toNat ≤ tot.toNat)
    (hSep : o1.toNat + l1.toNat ≤ o2.toNat ∨ o2.toNat + l2.toNat ≤ o1.toNat) :
    (base + o1).toNat + l1.toNat ≤ (base + o2).toNat ∨
      (base + o2).toNat + l2.toNat ≤ (base + o1).toNat := by
  have hB2 := hV.2
  have hA1 : (base + o1).toNat = base.toNat + o1.toNat := u64_add_toNat_noWrap (by omega)
  have hA2 : (base + o2).toNat = base.toNat + o2.toNat := u64_add_toNat_noWrap (by omega)
  omega

theorem closeSingleLegSide_oi_le {m oiOff rawOff adlOff rawB : UInt64} {s t : SvmState}
    (hRawOff : (oiOff = Market.oiLongOff ∧ rawOff = Market.rawBasisLongOff ∧ adlOff = Market.adlLongOff) ∨
      (oiOff = Market.oiShortOff ∧ rawOff = Market.rawBasisShortOff ∧ adlOff = Market.adlShortOff))
    (hr : 24 ≤ s.stackSp.toNat)
    (hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hVm : SpanValid m Market.size)
    (h : closeSingleLegSide m oiOff rawOff adlOff rawB true s = .ok () t) :
    SymFrame (fun x => WSpan (m + oiOff) 8 x ∨ WSpan (m + rawOff) 8 x ∨ WSpan (m + adlOff) 8 x) s t ∧
    StackStep s t 24 ∧
    (s.readU64 (m + oiOff) ≤ s.readU64 (m + rawOff) →
      t.readU64 (m + oiOff) ≤ t.readU64 (m + rawOff)) := by
  have hFoot := closeSingleLegSide_foot hr h
  refine ⟨hFoot.1, hFoot.2, fun hPre => ?_⟩
  unfold closeSingleLegSide at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨oi, s1, h1, ha⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hOiEq, rfl⟩ := (loadU64_ok_iff ..).mp h1
  obtain ⟨r, s2, h2, hb⟩ := (bind_ok_iff ..).mp ha
  obtain ⟨hREq, rfl⟩ := (loadU64_ok_iff ..).mp h2
  obtain ⟨r', s3, h3, hc⟩ := (bind_ok_iff ..).mp hb
  obtain ⟨hRawLe, hR'Eq, -, rfl⟩ := (checkedSub64_ok_iff ..).mp h3
  have hSpanO : SpanValid (m + oiOff) 8 := by
    rcases hRawOff with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    all_goals exact sub_span_valid hVm (by decide)
  have hSpanR : SpanValid (m + rawOff) 8 := by
    rcases hRawOff with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    all_goals exact sub_span_valid hVm (by decide)
  have hSpanA : SpanValid (m + adlOff) 8 := by
    rcases hRawOff with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    all_goals exact sub_span_valid hVm (by decide)
  have hDisjOR : (m + oiOff).toNat + 8 ≤ (m + rawOff).toNat ∨ (m + rawOff).toNat + 8 ≤ (m + oiOff).toNat := by
    rcases hRawOff with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals exact off_disj _ 8 _ 8 hVm (by decide) (by decide) (by decide)
  have hDisjOA : (m + oiOff).toNat + 8 ≤ (m + adlOff).toNat ∨ (m + adlOff).toNat + 8 ≤ (m + oiOff).toNat := by
    rcases hRawOff with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals exact off_disj _ 8 _ 8 hVm (by decide) (by decide) (by decide)
  have hDisjRA : (m + rawOff).toNat + 8 ≤ (m + adlOff).toNat ∨ (m + adlOff).toNat + 8 ≤ (m + rawOff).toNat := by
    rcases hRawOff with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals exact off_disj _ 8 _ 8 hVm (by decide) (by decide) (by decide)
  have hStepTail : ∀ {sM : SvmState} {oiRed : UInt64},
      (sM.stackSp.toNat ≤ STACK_MEM_HI.toNat) →
      (8 ≤ sM.stackSp.toNat) →
      (oi.toNat - oiRed.toNat ≤ r'.toNat) →
      ((do
        let oi' ← checkedSub64 oi oiRed
        storeU64 m oiOff oi'
        storeU64 m rawOff r'
        storeU64 m adlOff (← deriveAdlU64 oi' r')) sM = .ok () t) →
      t.readU64 (m + oiOff) ≤ t.readU64 (m + rawOff) := by
    intro sM oiRed hTopM hSpM hIneq hTail
    obtain ⟨oi', s4, h4, hTail1⟩ := (bind_ok_iff ..).mp hTail
    obtain ⟨hRedLe, hOi'Eq, -, rfl⟩ := (checkedSub64_ok_iff ..).mp h4
    obtain ⟨_, s5, h5, hTail2⟩ := (bind_ok_iff ..).mp hTail1
    obtain ⟨rfl⟩ := (storeU64_ok_iff ..).mp h5
    obtain ⟨_, s6, h6, hTail3⟩ := (bind_ok_iff ..).mp hTail2
    obtain ⟨rfl⟩ := (storeU64_ok_iff ..).mp h6
    obtain ⟨adl', s7, h7, hTail4⟩ := (bind_ok_iff ..).mp hTail3
    obtain ⟨hF7, _⟩ := deriveAdlU64_foot (by simpa using hSpM) h7
    obtain ⟨rfl⟩ := (storeU64_ok_iff ..).mp hTail4
    have hRdO : (s7.writeU64 (m + adlOff) adl').readU64 (m + oiOff) = oi' := by
      rw [readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpanA.2) (Nat.le_of_lt hSpanO.2) hDisjOA.symm]
      have hMem7 : s7.readU64 (m + oiOff) =
          ((s4.writeU64 (m + oiOff) oi').writeU64 (m + rawOff) r').readU64 (m + oiOff) :=
        rd64_of_mso hSpanO (hF7.mem.to_memStackOr (by simpa using hTopM)) (fun _ _ h => h)
      rw [hMem7, readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpanR.2) (Nat.le_of_lt hSpanO.2) hDisjOR.symm,
        SvmState.readU64_writeU64_same]
    have hRdR : (s7.writeU64 (m + adlOff) adl').readU64 (m + rawOff) = r' := by
      rw [readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpanA.2) (Nat.le_of_lt hSpanR.2) hDisjRA.symm]
      have hMem7 : s7.readU64 (m + rawOff) =
          ((s4.writeU64 (m + oiOff) oi').writeU64 (m + rawOff) r').readU64 (m + rawOff) :=
        rd64_of_mso hSpanR (hF7.mem.to_memStackOr (by simpa using hTopM)) (fun _ _ h => h)
      rw [hMem7, SvmState.readU64_writeU64_same]
    rw [hRdO, hRdR, UInt64.le_iff_toNat_le, hOi'Eq, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hRedLe)]
    exact hIneq
  have hOiLe : oi.toNat ≤ r.toNat := hOiEq ▸ hREq ▸ UInt64.le_iff_toNat_le.mp hPre
  have hSubR : r'.toNat = r.toNat - rawB.toNat :=
    hR'Eq ▸ UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hRawLe)
  split at hc
  · rename_i hZ
    obtain ⟨oiRed, sM, hP, hTail⟩ := (bind_ok_iff ..).mp hc
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
    apply hStepTail hTop (by omega) _ hTail
    have hZ' : oi = 0 ∨ r = 0 := by simpa [Bool.or_eq_true, beq_iff_eq] using hZ
    rcases hZ' with rfl | rfl
    · simp
    · have : oi.toNat = 0 := by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega
      omega
  · rename_i hNZ
    split at hc
    · obtain ⟨oiRed, sM, hP, hTail⟩ := (bind_ok_iff ..).mp hc
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
      apply hStepTail hTop (by omega) _ hTail
      simp
    · obtain ⟨oiRed, sM, hM, hTail⟩ := (bind_ok_iff ..).mp hc
      obtain ⟨hrPos, hEqRed, hStM⟩ := Specs.mulDiv64_step ⟨by omega, hTop⟩ hM
      have hTopM : sM.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStM.1.2 hTop
      have hSpM : 8 ≤ sM.stackSp.toNat := by
        have := hStM.1.1
        omega
      apply hStepTail hTopM hSpM _ hTail
      rw [hSubR, hEqRed]
      exact oi_sub_mulDiv_le hOiLe hRawLe hrPos

@[irreducible] def NoOiM (m x : Ptr) : Prop :=
  BankruptW m x ∧ ¬ (208 ≤ (x - m).toNat ∧ (x - m).toNat < 256)

@[irreducible] def NoLegSRP (p : Ptr) (i : UInt64) (x : Ptr) : Prop :=
  Rec p 976 x ∧
  ¬ (144 + 104 * i.toNat + 1 ≤ (x - p).toNat ∧ (x - p).toNat < 144 + 104 * i.toNat + 2) ∧
  ¬ (144 + 104 * i.toNat + 48 ≤ (x - p).toNat ∧ (x - p).toNat < 144 + 104 * i.toNat + 56)

local macro "noOi_close" : tactic => `(tactic| first
  | cases (by assumption : SvmStep.err _ _ = SvmStep.ok _ _)
  | exact ⟨SymFrame.weaken (by assumption) (by
      open Percolator.Verify.PromiseCoreKernelFootprints in
      foot_sub [NoOiM, NoLegSRP]),
    Percolator.Verify.KernelSpecs.stackStep_mono (by assumption) (by decide)⟩
  | exact (show _ = _ from by assumption) ▸ ⟨SymFrame.refl _ _, StackStep.refl _ _⟩)

private theorem creditMarketFromLoser_noOi {d m cap : UInt64} {s t : SvmState}
    (h : creditMarketFromLoser d m cap s = .ok () t) :
    SymFrame (fun x => Rec d 136 x ∨ NoOiM m x) s t ∧ StackStep s t 0 := by
  unfold creditMarketFromLoser at h
  svm_symexec +split h
  all_goals noOi_close

private theorem writeOffShortfall_noOi {d m sf : UInt64} {ab : Bool} {r : UInt64} {s t : SvmState}
    (h : writeOffShortfall d m sf ab s = .ok r t) :
    SymFrame (fun x => Rec d 136 x ∨ NoOiM m x) s t ∧ StackStep s t 0 := by
  unfold writeOffShortfall at h
  cases ab
  all_goals svm_symexec +split h using [creditMarketFromLoser_noOi]
  all_goals noOi_close

private theorem realizeFrontedPnl_noOi {d m p pos rp tp av r : UInt64} {s t : SvmState}
    (h : realizeFrontedPnl d m p pos rp tp av s = .ok r t) :
    SymFrame (fun x => Rec d 136 x ∨ NoOiM m x ∨ WSpan (p + PortfolioHeader.capitalOff) 8 x) s t ∧
    StackStep s t 0 := by
  unfold realizeFrontedPnl at h
  svm_symexec +split h
  all_goals noOi_close

private theorem realizeWinnerPnl_noOi {d m p pos r : UInt64} {s t : SvmState}
    (hr : 8 ≤ s.stackSp.toNat) (h : realizeWinnerPnl d m p pos s = .ok r t) :
    SymFrame (fun x => Rec d 136 x ∨ NoOiM m x ∨ WSpan (p + PortfolioHeader.capitalOff) 8 x) s t ∧
    StackStep s t 8 := by
  unfold realizeWinnerPnl at h
  svm_symexec +split h using [realizeFrontedPnl_noOi]
  all_goals noOi_close

private theorem syncLegMargins_noSR {m p i cur : UInt64} {s t : SvmState}
    (hi : i < MAX_LEGS) (hr : 64 ≤ s.stackSp.toNat) (h : syncLegMargins m p i cur s = .ok () t) :
    SymFrame (NoLegSRP p i) s t ∧ StackStep s t 64 := by
  unfold syncLegMargins at h
  svm_symexec +split h using [effQty_foot, computeMarginWithAdlFloor_foot]
  all_goals noOi_close

private theorem settleFirewallLoss_noOiSR {d m p i pos loss : UInt64} {ab : Bool} {r : UInt64 × UInt64}
    {s t : SvmState} (hi : i < MAX_LEGS)
    (h : settleFirewallLoss d m p (legPtrAt p i) pos loss ab s = .ok r t) :
    SymFrame (fun x => Rec d 136 x ∨ NoOiM m x ∨ NoLegSRP p i x) s t ∧ StackStep s t 0 := by
  unfold settleFirewallLoss at h
  cases ab
  all_goals svm_symexec +split h using [@writeOffShortfall_noOi, creditMarketFromLoser_noOi]
  all_goals noOi_close

private theorem creditSatGain_noOi {m pos g r : UInt64} {s t : SvmState}
    (h : creditSatGain m pos g s = .ok r t) :
    SymFrame (NoOiM m) s t ∧ StackStep s t 0 := by
  unfold creditSatGain satAddGain at h
  obtain ⟨top, e⟩ : ∃ top : UInt64, top = 0xFFFFFFFFFFFFFFFF := ⟨_, rfl⟩
  rw [← e] at h
  clear e
  svm_symexec +split h
  all_goals noOi_close

theorem settleAndRefreshLeg_noOiSR {d m p i cur r : UInt64} {ab : Bool} {s t : SvmState}
    (hi : i < MAX_LEGS) (hr : 96 ≤ s.stackSp.toNat)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok r t) :
    SymFrame (fun x => Rec d 136 x ∨ NoOiM m x ∨ NoLegSRP p i x) s t ∧ StackStep s t 96 := by
  unfold settleAndRefreshLeg at h
  svm_symexec +split h using [mulDiv64Sat_foot, mulDiv64CeilSat_foot, creditSatGain_noOi,
    settleFirewallLoss_noOiSR, realizeWinnerPnl_noOi, syncLegMargins_noSR]
  all_goals
    exact ⟨SymFrame.weaken (by assumption) (by
      open Percolator.Verify.PromiseCoreKernelFootprints in
      foot_sub [NoOiM, NoLegSRP]),
      Percolator.Verify.KernelSpecs.stackStep_mono (by assumption) (by decide)⟩

theorem creditLegRaw_noOi {m p i add cur : UInt64} {sd : UInt8} {s t : SvmState}
    (hi : i < MAX_LEGS) (hr : 64 ≤ s.stackSp.toNat) (h : creditLegRaw m p i sd add cur s = .ok () t) :
    SymFrame (fun x => WSpan (m + Market.activeLegsOff) 8 x ∨ Rec p 976 x) s t ∧ StackStep s t 64 := by
  unfold creditLegRaw at h
  svm_symexec +split h using [syncLegMargins_foot]
  all_goals noOi_close

theorem debitLegRaw_noOi {m p i sub cur : UInt64} {s t : SvmState}
    (hi : i < MAX_LEGS) (hr : 64 ≤ s.stackSp.toNat) (h : debitLegRaw m p i sub cur s = .ok () t) :
    SymFrame (fun x => WSpan (m + Market.activeLegsOff) 8 x ∨ Rec p 976 x) s t ∧ StackStep s t 64 := by
  unfold debitLegRaw at h
  svm_symexec +split h using [syncLegMargins_foot]
  all_goals noOi_close

@[irreducible] private def NoMmP (p : Ptr) (i : UInt64) (x : Ptr) : Prop :=
  ¬ (144 + 104 * i.toNat + 72 ≤ (x - p).toNat ∧ (x - p).toNat < 144 + 104 * i.toNat + 80)

private theorem syncLegMargins_tail_keeps_mm {m p i cur newMm newIm : UInt64} {s t : SvmState}
    (hi : i < MAX_LEGS)
    (h : (do
      let lp := legPtrAt p i
      Leg.set_cachedIm lp newIm
      Leg.set_lastRefreshSlot lp cur
      Leg.set_bankruptMark lp 0
      let postOrac : UInt8 := if (← Market.get_lastOracleSlot m) == cur then 1 else 0
      Leg.set_postOracle lp postOrac
      let oldLock ← Leg.get_lockedMm lp
      if oldLock > newMm then
        let rel := oldLock - newMm
        Leg.set_lockedMm lp newMm
        let _ ← PortfolioHeader.sub_totalLockedMm p rel
        let _ ← PortfolioHeader.add_capital p rel
      else if newMm > oldLock then
        let need := newMm - oldLock
        let freeCap ← PortfolioHeader.get_capital p
        let topUp := if need < freeCap then need else freeCap
        if topUp > 0 then
          PortfolioHeader.set_capital p (freeCap - topUp)
          let _ ← PortfolioHeader.add_totalLockedMm p topUp
          Leg.set_lockedMm lp (oldLock + topUp)) s = .ok () t) :
    SymFrame (NoMmP p i) s t := by
  svm_symexec +split h
  all_goals
    try svm_symexec +split hc_3
    all_goals
      first
      | exact SymFrame.weaken hframe (by
          open Percolator.Verify.PromiseCoreKernelFootprints in
          foot_sub [NoMmP])
      | exact (show _ = _ from by assumption) ▸ SymFrame.weaken hframe (by
          open Percolator.Verify.PromiseCoreKernelFootprints in
          foot_sub [NoMmP])

theorem legPtrAt_toNat {p i : UInt64} (hVp : SpanValid p PflOff.size) (hi : i < MAX_LEGS) :
    (legPtrAt p i).toNat = p.toNat + 144 + i.toNat * 104 := by
  have h2 := hVp.2
  have hPfl : PflOff.size.toNat = 976 := by decide
  have hi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have hMul : (i * Leg.size).toNat = i.toNat * 104 := by
    rw [UInt64.toNat_mul, Specs.c_leg, Nat.mod_eq_of_lt (by
      change _ < 2 ^ 64
      omega)]
  have hAdd1 : (p + PortfolioHeader.size).toNat = p.toNat + 144 :=
    u64_add_toNat_noWrap (by
      have := Specs.c_hdr
      omega)
  change (p + PortfolioHeader.size + i * Leg.size).toNat = _
  rw [u64_add_toNat_noWrap (by omega), hAdd1, hMul]

theorem legSpanValid {p i : UInt64} (hVp : SpanValid p PflOff.size) (hi : i < MAX_LEGS) :
    SpanValid (legPtrAt p i) Leg.size := by
  have h1 := hVp.1
  have h2 := hVp.2
  have hPfl : PflOff.size.toNat = 976 := by decide
  have hLeg : Leg.size.toNat = 104 := by decide
  have hi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have hLp := legPtrAt_toNat hVp hi
  exact ⟨by omega, by omega⟩

theorem inSpan_to_wspan {a x : Ptr} {k : Nat} (hFit : a.toNat + k < 2 ^ 64)
    (hx : inSpanNat a k x) : WSpan a k x := by
  unfold WSpan
  unfold inSpanNat at hx
  have := x.toNat_lt
  omega

theorem readU8_writeU64_disj (s : SvmState) (a b v : UInt64)
    (hA : a.toNat + 8 ≤ 2 ^ 64) (hDisj : b.toNat < a.toNat ∨ a.toNat + 8 ≤ b.toNat) :
    (s.writeU64 a v).readU8 b = s.readU8 b := by
  have hNe (k : Nat) (hk : k < 8) : b ≠ a + UInt64.ofNat k := fun hEq => by
    have hAdd : (a + UInt64.ofNat k).toNat = a.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
    have hTo := congrArg UInt64.toNat hEq
    omega
  have h0 : b ≠ a := fun h => by
    subst h
    omega
  have h1 : b ≠ a + 1 := hNe 1 (by decide)
  have h2 : b ≠ a + 2 := hNe 2 (by decide)
  have h3 : b ≠ a + 2 + 1 := by
    rw [UInt64.add_assoc]
    exact hNe 3 (by decide)
  have h4 : b ≠ a + 4 := hNe 4 (by decide)
  have h5 : b ≠ a + 4 + 1 := by
    rw [UInt64.add_assoc]
    exact hNe 5 (by decide)
  have h6 : b ≠ a + 4 + 2 := by
    rw [UInt64.add_assoc]
    exact hNe 6 (by decide)
  have h7 : b ≠ a + 4 + 2 + 1 := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    exact hNe 7 (by decide)
  simp [SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    h0, h1, h2, h3, h4, h5, h6, h7]

theorem readU64_writeU8_disj (s : SvmState) (a b : UInt64) (v : UInt8)
    (hB : b.toNat + 8 ≤ 2 ^ 64) (hDisj : a.toNat < b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU8 a v).readU64 b = s.readU64 b :=
  readU64_eq_of_mem_agree hB fun x hx => by
    unfold inSpanNat at hx
    have hNe : x ≠ a := fun hEq => by
      subst hEq
      omega
    simp [SvmState.writeU8, hNe]

private theorem syncLegMargins_minMm {m p i cur : UInt64} {s t : SvmState}
    (hi : i < MAX_LEGS) (hr : 64 ≤ s.stackSp.toNat)
    (hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hVm : SpanValid m Market.size) (hVp : SpanValid p PflOff.size)
    (hSide : s.readU8 (legPtrAt p i + Leg.sideOff) ≠ SIDE_FLAT)
    (hRaw : 0 < s.readU64 (legPtrAt p i + Leg.rawBasisOff))
    (h : syncLegMargins m p i cur s = .ok () t) :
    s.readU64 (m + Market.minMmOff) ≤ t.readU64 (legPtrAt p i + Leg.cachedMmOff) := by
  have hVl : SpanValid (legPtrAt p i) Leg.size := legSpanValid hVp hi
  have hSpanMm : SpanValid (legPtrAt p i + Leg.cachedMmOff) 8 := sub_span_valid hVl (by decide)
  have hSpanMin : SpanValid (m + Market.minMmOff) 8 := sub_span_valid hVm (by decide)
  have hAct : (s.readU8 (legPtrAt p i + Leg.sideOff) != SIDE_FLAT &&
      decide (s.readU64 (legPtrAt p i + Leg.rawBasisOff) > 0)) = true := by
    simp [bne_iff_ne, hSide, hRaw]
  unfold syncLegMargins at h
  svm_symexec h 19 using [effQty_foot, computeMarginWithAdlFloor_foot]
  have hMinS : s₁.readU64 (m + Market.minMmOff) = s.readU64 (m + Market.minMmOff) :=
    rd64_of_mso hSpanMin (hF₁.mem.to_memStackOr hTop) fun _ _ hx => hx
  generalize hNewMm : (if ((s.readU8 (legPtrAt p i + Leg.sideOff) != SIDE_FLAT &&
      decide (s.readU64 (legPtrAt p i + Leg.rawBasisOff) > 0)) &&
      decide (newMm0 < s₁.readU64 (m + Market.minMmOff))) = true then
    s₁.readU64 (m + Market.minMmOff) else newMm0) = newMm at h
  generalize (if ((s.readU8 (legPtrAt p i + Leg.sideOff) != SIDE_FLAT &&
      decide (s.readU64 (legPtrAt p i + Leg.rawBasisOff) > 0)) &&
      decide (newIm0 < s₁.readU64 (m + Market.minMmOff))) = true then
    s₁.readU64 (m + Market.minMmOff) else newIm0) = newIm at h
  obtain ⟨_, sMm, hSetMm, hTail⟩ := (bind_ok_iff ..).mp h
  have hSetMm' := (storeU64_ok_iff ..).mp hSetMm
  have hSpMm : sMm.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSetMm']
    exact Nat.le_trans hstack.2 hTop
  have hRestFrame := syncLegMargins_tail_keeps_mm hi hTail
  have hRead : t.readU64 (legPtrAt p i + Leg.cachedMmOff) =
      sMm.readU64 (legPtrAt p i + Leg.cachedMmOff) :=
    rd64_of_mso hSpanMm (hRestFrame.mem.to_memStackOr hSpMm) fun x hx hNo => by
      have hW := (wspan_leg (p := p) (i := i) (c := Leg.cachedMmOff) (k := 8) hi (by decide)).mp
        (inSpan_to_wspan hSpanMm.2 hx)
      simp only [NoMmP] at hNo
      exact hNo ⟨hW.2.1, hW.2.2⟩
  have hMm19 : sMm.readU64 (legPtrAt p i + Leg.cachedMmOff) = newMm := by
    rw [hSetMm']
    exact SvmState.readU64_writeU64_same ..
  rw [hRead, hMm19, ← hNewMm, hAct, hMinS]
  split
  · exact UInt64.le_refl _
  · rename_i hN
    simp only [Bool.true_and, decide_eq_true_eq] at hN
    exact UInt64.not_lt.mp hN

theorem debitLegRaw_post {m p i sub cur : UInt64} {s t : SvmState}
    (hi : i < MAX_LEGS) (hr : 64 ≤ s.stackSp.toNat)
    (hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hVm : SpanValid m Market.size) (hVp : SpanValid p PflOff.size)
    (hDisjMP : spansDisjoint m Market.size p PflOff.size)
    (h : debitLegRaw m p i sub cur s = .ok () t) :
    SymFrame (fun x => WSpan (m + Market.activeLegsOff) 8 x ∨ Rec p 976 x) s t ∧
    StackStep s t 64 ∧
    t.readU64 (legPtrAt p i + Leg.rawBasisOff) = s.readU64 (legPtrAt p i + Leg.rawBasisOff) - sub ∧
    (0 < t.readU64 (legPtrAt p i + Leg.rawBasisOff) →
      s.readU8 (legPtrAt p i + Leg.sideOff) ≠ SIDE_FLAT →
      s.readU64 (m + Market.minMmOff) ≤ t.readU64 (legPtrAt p i + Leg.cachedMmOff)) := by
  have hFoot := debitLegRaw_noOi hi hr h
  refine ⟨hFoot.1, hFoot.2, ?_⟩
  have hHi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have hVl : SpanValid (legPtrAt p i) Leg.size := legSpanValid hVp hi
  have hSpanRaw : SpanValid (legPtrAt p i + Leg.rawBasisOff) 8 := sub_span_valid hVl (by decide)
  have hSpanMin : SpanValid (m + Market.minMmOff) 8 := sub_span_valid hVm (by decide)
  unfold debitLegRaw at h
  obtain ⟨r0, s1, h1, ha⟩ := (bind_ok_iff ..).mp h
  clear h
  obtain ⟨hR0, hS1⟩ := (loadU64_ok_iff ..).mp h1
  subst r0
  subst s1
  obtain ⟨_, s2, h2, hb⟩ := (bind_ok_iff ..).mp ha
  clear ha
  have hS2 := (storeU64_ok_iff ..).mp h2
  subst s2
  have hRawS2 : (s.writeU64 (legPtrAt p i + Leg.rawBasisOff)
      (s.readU64 (legPtrAt p i + Leg.rawBasisOff) - sub)).readU64 (legPtrAt p i + Leg.rawBasisOff) =
      s.readU64 (legPtrAt p i + Leg.rawBasisOff) - sub :=
    SvmState.readU64_writeU64_same ..
  have hNoRaw (x : Ptr) (hx : inSpan (legPtrAt p i + Leg.rawBasisOff) 8 x) (hW : NoLegSRP p i x) : False := by
    have hR := (wspan_leg (p := p) (i := i) (c := Leg.rawBasisOff) (k := 8) hi (by decide)).mp
      (inSpan_to_wspan hSpanRaw.2 hx)
    simp only [NoLegSRP] at hW
    exact hW.2.2 ⟨hR.2.1, hR.2.2⟩
  by_cases hZ : (s.readU64 (legPtrAt p i + Leg.rawBasisOff) - sub == 0) = true
  · simp only [hZ, ↓reduceIte] at hb
    have hr0 : s.readU64 (legPtrAt p i + Leg.rawBasisOff) - sub = 0 := beq_iff_eq.mp hZ
    obtain ⟨_, s3, h3, hc⟩ := (bind_ok_iff ..).mp hb
    clear hb
    have hS3 := (storeU8_ok_iff ..).mp h3
    subst s3
    obtain ⟨_, s4, h4, hSync⟩ := (bind_ok_iff ..).mp hc
    clear hc
    obtain ⟨_, _, _, hS4⟩ := (subU64At_ok_iff ..).mp h4
    subst s4
    obtain ⟨hFs, _⟩ := syncLegMargins_noSR hi (by simpa using hr) hSync
    have hRawT : t.readU64 (legPtrAt p i + Leg.rawBasisOff) =
        s.readU64 (legPtrAt p i + Leg.rawBasisOff) - sub := by
      have h1' := rd64_of_mso hSpanRaw (hFs.mem.to_memStackOr (by simpa using hTop)) hNoRaw
      rw [h1']
      have hDisjAM : (legPtrAt p i + Leg.rawBasisOff).toNat + 8 ≤ (m + Market.activeLegsOff).toNat ∨
          (m + Market.activeLegsOff).toNat + 8 ≤ (legPtrAt p i + Leg.rawBasisOff).toNat := by
        have hM := hVm.2
        have hP := hVp.2
        have hD := hDisjMP
        have hL := legPtrAt_toNat hVp hi
        have hPfl : PflOff.size.toNat = 976 := by decide
        have hMkt : Market.size.toNat = 464 := by decide
        have h48 : Leg.rawBasisOff.toNat = 48 := rfl
        have h288 : Market.activeLegsOff.toNat = 288 := rfl
        have hA1 : (legPtrAt p i + Leg.rawBasisOff).toNat = (legPtrAt p i).toNat + 48 :=
          u64_add_toNat_noWrap (by omega)
        have hA2 : (m + Market.activeLegsOff).toNat = m.toNat + 288 :=
          u64_add_toNat_noWrap (by omega)
        unfold spansDisjoint at hD
        omega
      have hDisjRS : (legPtrAt p i + Leg.sideOff).toNat < (legPtrAt p i + Leg.rawBasisOff).toNat ∨
          (legPtrAt p i + Leg.rawBasisOff).toNat + 8 ≤ (legPtrAt p i + Leg.sideOff).toNat := by
        have hD := off_disj Leg.rawBasisOff 8 Leg.sideOff 1 hVl (by decide) (by decide) (by decide)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega
      have hSpanAct : SpanValid (m + Market.activeLegsOff) 8 := sub_span_valid hVm (by decide)
      rw [readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpanAct.2) (Nat.le_of_lt hSpanRaw.2) hDisjAM.symm,
        readU64_writeU8_disj _ _ _ _ (Nat.le_of_lt hSpanRaw.2) hDisjRS, hRawS2]
    refine ⟨hRawT, fun hPos _ => ?_⟩
    have hLt := UInt64.lt_iff_toNat_lt.mp hPos
    rw [hRawT, hr0] at hLt
    omega
  · simp only [hZ] at hb
    obtain ⟨hFs, _⟩ := syncLegMargins_noSR hi (by simpa using hr) hb
    have hRawT : t.readU64 (legPtrAt p i + Leg.rawBasisOff) =
        s.readU64 (legPtrAt p i + Leg.rawBasisOff) - sub :=
      (rd64_of_mso hSpanRaw (hFs.mem.to_memStackOr (by simpa using hTop)) hNoRaw).trans hRawS2
    refine ⟨hRawT, fun hPos hSideNe => ?_⟩
    have hSideS2 : (s.writeU64 (legPtrAt p i + Leg.rawBasisOff)
        (s.readU64 (legPtrAt p i + Leg.rawBasisOff) - sub)).readU8 (legPtrAt p i + Leg.sideOff) ≠ SIDE_FLAT := by
      have hDisjSR : (legPtrAt p i + Leg.sideOff).toNat < (legPtrAt p i + Leg.rawBasisOff).toNat ∨
          (legPtrAt p i + Leg.rawBasisOff).toNat + 8 ≤ (legPtrAt p i + Leg.sideOff).toNat := by
        have hD := off_disj Leg.sideOff 1 Leg.rawBasisOff 8 hVl (by decide) (by decide) (by decide)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega
      rw [readU8_writeU64_disj _ _ _ _ (Nat.le_of_lt hSpanRaw.2) hDisjSR]
      exact hSideNe
    have hMinS2 : (s.writeU64 (legPtrAt p i + Leg.rawBasisOff)
        (s.readU64 (legPtrAt p i + Leg.rawBasisOff) - sub)).readU64 (m + Market.minMmOff) =
        s.readU64 (m + Market.minMmOff) := by
      have hDisjMR : (m + Market.minMmOff).toNat + 8 ≤ (legPtrAt p i + Leg.rawBasisOff).toNat ∨
          (legPtrAt p i + Leg.rawBasisOff).toNat + 8 ≤ (m + Market.minMmOff).toNat := by
        have hM := hVm.2
        have hP := hVp.2
        have hD := hDisjMP
        have hL := legPtrAt_toNat hVp hi
        have hPfl : PflOff.size.toNat = 976 := by decide
        have hMkt : Market.size.toNat = 464 := by decide
        have h48 : Leg.rawBasisOff.toNat = 48 := rfl
        have h296 : Market.minMmOff.toNat = 296 := rfl
        have hA1 : (legPtrAt p i + Leg.rawBasisOff).toNat = (legPtrAt p i).toNat + 48 :=
          u64_add_toNat_noWrap (by omega)
        have hA2 : (m + Market.minMmOff).toNat = m.toNat + 296 :=
          u64_add_toNat_noWrap (by omega)
        unfold spansDisjoint at hD
        omega
      exact readU64_writeU64_disjoint_span _ _ _ _ (Nat.le_of_lt hSpanRaw.2) (Nat.le_of_lt hSpanMin.2) hDisjMR.symm
    rw [← hMinS2]
    exact syncLegMargins_minMm hi (by simpa using hr) (by simpa using hTop) hVm hVp hSideS2
      (hRawS2.symm ▸ hRawT ▸ hPos) hb

theorem requirePortfolioIm_im_le {p fc cur : UInt64} {s t : SvmState}
    (hr : 384 ≤ s.stackSp.toNat)
    (h : requirePortfolioIm p fc cur s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 384 ∧
    (PortfolioHeader.read t p).totalIm.toNat ≤
      (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat := by
  have hFoot := requirePortfolioIm_foot hr h
  refine ⟨hFoot.1, hFoot.2, ?_⟩
  unfold requirePortfolioIm at h
  obtain ⟨_, s1, hLoop, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hFl, _⟩ := checkAllLegsFreshLoop_foot _ _ _ _ _ _ _ (by simpa using hr) hLoop
  svm_symexec h
  subst_vars
  have hCap := UInt64.le_iff_toNat_le.mp hreq
  have hAdd : (s1.readU64 (p + PortfolioHeader.capitalOff) + s1.readU64 (p + PortfolioHeader.totalLockedMmOff)).toNat =
      (s1.readU64 (p + PortfolioHeader.capitalOff)).toNat +
        (s1.readU64 (p + PortfolioHeader.totalLockedMmOff)).toNat :=
    u64_add_toNat_noWrap hadd
  change (s1.readU64 (p + PortfolioHeader.totalImOff)).toNat ≤
    (s1.readU64 (p + PortfolioHeader.capitalOff)).toNat +
      (s1.readU64 (p + PortfolioHeader.totalLockedMmOff)).toNat
  omega

end Percolator.Core.Proofs.LiqHelpers

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.LiqHelpers."
