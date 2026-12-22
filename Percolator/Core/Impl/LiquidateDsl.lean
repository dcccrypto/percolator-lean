import Percolator.Core.Impl.Withdraw

/-!
# Percolator.Core.Impl.LiquidateDsl

Declarative `#128` DSL wiring and zero-allocation certified lowering of Op 12
(`IxOp.liquidate`), exercising:
- `DslGenericEntry` (`withPrefixFlat 7` + `unroll_entry_flat`),
- declarative `Query` prefix validators (`liqStateQuery`, `liqCustodyQuery`,
  `checkLiqStateDsl`, `checkLiqCustodyDsl`),
- PDA-signed SPL `TransferChecked` fee CPI (`runLiqFeeCpi`),
- `DslLedger` (`dexLiabilityLedger` 5-bucket DEX solvency footprint spec).
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Svm.Decl
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslGenericEntry
open Percolator Percolator.Core.Kernels

/-! ### 1. Wire-Order Account Slots & Declarative Base `Query` Validators -/

/-- Canonical 7-account base prefix for Op 12 (`IxOp.liquidate`). -/
abbrev LiqSlot := Fin 7

abbrev LIQ_DEX     : LiqSlot := ⟨0, by decide⟩
abbrev LIQ_MKT     : LiqSlot := ⟨1, by decide⟩
abbrev LIQ_PFL     : LiqSlot := ⟨2, by decide⟩
abbrev LIQ_TOK     : LiqSlot := ⟨3, by decide⟩
abbrev LIQ_MINT    : LiqSlot := ⟨4, by decide⟩
abbrev LIQ_VAULT   : LiqSlot := ⟨5, by decide⟩
abbrev LIQ_TOKPROG : LiqSlot := ⟨6, by decide⟩

/-- Declarative `(dex, mkt, pfl)` state & linkage `Query` for Op 12 (`IxOp.liquidate`). -/
@[inline] def liqStateQuery : Query (Fin 3) 0 UInt64 := do
  Query.check (← Query.writable ⟨0, by decide⟩) Err.invalidAccountData
  Query.check (← Query.writable ⟨1, by decide⟩) Err.invalidAccountData
  Query.check (← Query.writable ⟨2, by decide⟩) Err.invalidAccountData
  Query.check (← Query.same (.owner ⟨0, by decide⟩) .program) Err.illegalOwner
  Query.check ((← Query.size ⟨0, by decide⟩) == Dex.size) Err.invalidAccountData
  Query.check ((← Query.tag ⟨0, by decide⟩ Dex.magicOff) == MAGIC_DEX) PErr.invalidMagic
  Query.check (← Query.same (.owner ⟨1, by decide⟩) .program) Err.illegalOwner
  Query.check ((← Query.size ⟨1, by decide⟩) == Market.size) Err.invalidAccountData
  Query.check ((← Query.tag ⟨1, by decide⟩ Market.magicOff) == MAGIC_MARKET) PErr.invalidMagic
  Query.check (← Query.same (.owner ⟨2, by decide⟩) .program) Err.illegalOwner
  Query.check ((← Query.size ⟨2, by decide⟩) == PflOff.size) Err.invalidAccountData
  Query.check ((← Query.tag ⟨2, by decide⟩ PortfolioHeader.magicOff) == MAGIC_PORTFOLIO) PErr.invalidMagic
  Query.check (!(← Query.same (.account ⟨0, by decide⟩) (.account ⟨1, by decide⟩))) PErr.aliasedAccounts
  Query.check (!(← Query.same (.account ⟨0, by decide⟩) (.account ⟨2, by decide⟩))) PErr.aliasedAccounts
  Query.check (!(← Query.same (.account ⟨1, by decide⟩) (.account ⟨2, by decide⟩))) PErr.aliasedAccounts
  Query.check (← Query.same (.field ⟨1, by decide⟩ Market.dexOff) (.account ⟨0, by decide⟩)) PErr.dexMismatch
  Query.check (← Query.same (.field ⟨2, by decide⟩ PortfolioHeader.dexOff) (.account ⟨0, by decide⟩)) PErr.dexMismatch
  Query.check ((← Query.byte ⟨1, by decide⟩ Market.statusOff) == STATUS_ACTIVE) PErr.invalidStatus
  Query.word ⟨1, by decide⟩ Market.marketIdOff

/-- Declarative `(dex, liqTok, mint, vault, tokProg)` custody `Query` for Op 12 (`IxOp.liquidate`). -/
@[inline] def liqCustodyQuery : Query (Fin 5) 0 Unit := do
  checkTokenProgQuery ⟨4, by decide⟩
  Query.check (← Query.same (.field ⟨0, by decide⟩ Dex.quoteMintOff) (.account ⟨2, by decide⟩)) PErr.mintMismatch
  Query.check (← Query.same (.field ⟨0, by decide⟩ Dex.vaultPdaOff) (.account ⟨3, by decide⟩)) PErr.vaultMismatch
  Query.check (← Query.same (.owner ⟨2, by decide⟩) (.account ⟨4, by decide⟩)) PErr.invalidTokenProg
  Query.check (← Query.same (.owner ⟨3, by decide⟩) (.account ⟨4, by decide⟩)) PErr.invalidTokenProg
  Query.check (!(← Query.same (.account ⟨1, by decide⟩) (.account ⟨3, by decide⟩))) PErr.aliasedAccounts

/-! ### 2. Strictly-Certifiable Zero-Allocation Lowering (`DslGenericEntry` + SPL Fee CPI) -/

/-- 4-arg (`<= 5` sBPF regs) unrolled state & linkage validator (`verifiedBody_eq`). -/
@[noinline] def checkLiqStateDsl (dex mkt pfl : AccountView) (pid : Ptr) : SolanaM UInt64 :=
  unroll_entry_flat [liqStateQuery, slot3]
    (liqStateQuery.run ⟨slot3 dex mkt pfl, ⟨0, 0⟩, pid⟩ : SolanaM UInt64)

/-- 5-arg (`<= 5` sBPF regs) unrolled vault & mint custody validator (`verifiedBody_eq`). -/
@[noinline] def checkLiqCustodyDsl (dex liqTok mint vault tokProg : AccountView) : SolanaM Unit :=
  unroll_entry_flat [liqCustodyQuery, checkTokenProgQuery, slot5]
    (liqCustodyQuery.run ⟨slot5 dex liqTok mint vault tokProg, ⟨0, 0⟩, 0⟩ : SolanaM Unit)

/-- Zero-allocation SPL `TransferChecked` payout (`vaultPda` → `liqTok`). -/
@[inline] def runLiqFeeCpi (dex liqTok mint vault tokProg : AccountView)
    (dec bump : UInt8) (fee : UInt64) : SolanaM Unit :=
  tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
    TAG_DEX_VAULT (AccountView.keyPtr dex) bump

abbrev Liq7Tuple :=
  AccountView × AccountView × AccountView × AccountView ×
    AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr

/-- Zero-allocation unrolled `DslGenericEntry.withPrefixFlat 7` prefix unpacker (`verifiedBody_eq`). -/
@[inline] def unpackLiq7Flat (input : Ptr) : SolanaM Liq7Tuple :=
  unroll_entry_flat
    (withPrefixFlat 7 input PErr.aliasedAccounts (fun cur =>
      Pure.pure (cur.slot LIQ_DEX, cur.slot LIQ_MKT, cur.slot LIQ_PFL,
        cur.slot LIQ_TOK, cur.slot LIQ_MINT, cur.slot LIQ_VAULT,
        cur.slot LIQ_TOKPROG, cur.ix, cur.pid)) : SolanaM Liq7Tuple)

/-- Compiled Op 12 (`IxOp.liquidate`) handler using `DslGenericEntry.withPrefixFlat 7`,
    declarative `Query` validators (`checkLiqStateDsl`, `checkLiqCustodyDsl`), and
    `runLiqFeeCpi`. -/
def handleLiquidateDsl (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, pfl, liqTok, mint, vault, tokProg, ix, pid) ← unpackLiq7Flat input
  let n ← Input.numAccounts input
  let mode ← loadOptU8 ix.ptr ix.len 1
  SolanaM.require (mode <= 1) PErr.invalidParams
  let reqQty ← loadOptU64 ix.ptr ix.len 2
  let mid ← checkLiqStateDsl dex mkt pfl pid
  checkLiqCustodyDsl dex liqTok mint vault tokProg
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  let curSlot ← Kernels.getClockSlot
  checkOracleFresh mData curSlot
  let slotIdx ← findLegLoop fData mid 0
  SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
  let lp := legPtrAt fData slotIdx
  Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch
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
  storeU64 mktArr 0 mkt
  let (trailStart, trailCnt) ← if mode == 1 then do
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let lpTmp ← AccountView.nextCursor tokProg
      let loTmp ← AccountView.nextCursor lpTmp
      let tc := if n > 9 then n - 9 else 0
      let ts ← if tc > 0 then AccountView.nextCursor loTmp else Pure.pure 0
      Pure.pure (ts, tc)
    else do
      let tc := if n > 7 then n - 7 else 0
      let ts ← if tc > 0 then AccountView.nextCursor tokProg else Pure.pure 0
      Pure.pure (ts, tc)
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pid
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
    runLiqFeeCpi dex liqTok mint vault tokProg dec bump liqFee
  if mode == 1 then
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let liqPfl ← AccountView.nextCursor tokProg
    let liqOwner ← AccountView.nextCursor liqPfl
    AccountView.requireNonDup liqPfl PErr.aliasedAccounts
    AccountView.requireNonDup liqOwner PErr.aliasedAccounts
    AccountView.requireSigner liqOwner
    AccountView.requireWritable liqPfl
    requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
    checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
    let lData := AccountView.dataPtr liqPfl
    PortfolioHeader.require_dex lData (AccountView.keyPtr dex) PErr.dexMismatch
    PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
    let oiSide ← if side == SIDE_LONG then Market.get_oiLong mData else Market.get_oiShort mData
    SolanaM.require (oiSide > 0) PErr.adlHaircutActive
    let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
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
  freeLegIfEmpty fData slotIdx

/-! ### 3. Canonical Transaction Builders & `DslLedger` Footprint Spec -/

/-- Canonical account list for Op 12 (`IxOp.liquidate`) in Mode 0 or Mode 1. -/
def liquidateMetas (dex mkt pfl liqTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId)
    (mode1 : Option (Pubkey × Pubkey) := none)
    (trail : List Pubkey := []) : List TxAccMeta :=
  let base :=
    [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩, ⟨liqTok, true⟩
    , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]
  let extra := match mode1 with
    | some (liqPfl, liqOwner) => [⟨liqPfl, true⟩, ⟨liqOwner, false⟩]
    | none => []
  base ++ extra ++ trail.map fun k => ⟨k, false⟩

/-- Canonical 10-byte instruction data `[12, mode:u8, reqQty:u64 LE]`. -/
def liquidateIx (mode : UInt8) (reqQty : UInt64 := 0) : ByteArray :=
  ⟨⟨[IxOp.liquidate, mode] ++ u64ToLeBytes reqQty⟩⟩

/-- `DslLedger.LedgerSpec` tracking a DEX's 5-bucket liabilities (`C + I + R + F + B`). -/
def dexLiabilityLedger (dexKey : Pubkey) : LedgerSpec where
  keys := [dexKey]
  nodup := by simp
  contrib := fun _ oa => match oa with
    | some a =>
      let d := Dex.readBytes a.data
      d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
        d.totalRewards.toNat + d.totalBuffer.toNat
    | none => 0

end Percolator.Core.Impl
