import Percolator.Core.Impl.Core
import Percolator.Core.Kernels

/-!
# Percolator.Core.Impl.TradeDsl

Declarative `#128` DSL implementations for REAL compiled `Percolator.Core.dispatch`:
- Op 10 (`IxOp.refreshLeg`, `handleRefreshLegDsl`): `DslGenericEntry.withPrefixFlat 3` +
  declarative `AccountSpec` / `Query` validation + `DslLoop.SlotTable` 8-leg lookup +
  explicit `optFlag == 2` (`probeBankrupt` via `DslArith` + `SlotTable.writeSlotAt` with zero
  DEX/market mutation) vs `optFlag == 0` (`Kernels.settleAndRefreshLeg` + `freeLegIfEmpty`) +
  `unroll_entry_flat`.
- Op 11 (`IxOp.trade`, `handleTradeDsl`): `DslTrailAndMatcher.withPrefixWithDup` (`ownerS = dupOf 3`)
  + declarative `AccountSpec` / `Query` header & `execPrice <= MAX_PRICE` validation + trailing
  market cursor wired into `Kernels.tradeCore` / `Kernels.tradeNettedCore` + `unroll_trail_matcher`.
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent LeanSVM.Verify.DslLoop
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslTrailAndMatcher
open Percolator

/-! ### Shared Specs & 8-Leg `SlotTable` (`DslLoop`) -/

/-- Shared `AccountSpec` for a writable program-owned `Dex` account. -/
@[inline] def dexSpec {ι : Type} : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := Dex.size
    tag      := some (Dex.magicOff, MAGIC_DEX)
    errTag   := PErr.invalidMagic }

/-- Declarative 8-leg `SlotTable` inside portfolio account slot `pfl` (`144 + 8 * 104 = 976`). -/
@[inline] def pflLegsTable {ι : Type} (pfl : ι) : SlotTable ι :=
  SlotTable.mk' pfl 144 104 8

/-- Match an active leg slot whose `marketId == mid`. -/
@[inline] def matchLegMarket {ι : Type} {l : Nat} (t : SlotTable ι) (mid : UInt64)
    (i : Fin t.count) : Query ι l Bool :=
  Query.bind (t.byte i Leg.activeOff.toNat) fun act =>
    Query.branch (act.toUInt64 == 0) (Query.pure false)
      (Query.bind (t.word i Leg.marketIdOff.toNat) fun lmid => Query.pure (lmid == mid))

/-- Overflow-immune saturating `⌈a * b / d⌉` (`Scalar`), matching `Kernels.mulDiv64CeilSat`. -/
@[inline] def mulDivCeilSatScalar (a b d : UInt64) : Scalar UInt64 :=
  Scalar.ite (Kernels.mulHi64 a b >= d)
    (Pure.pure 0xFFFFFFFFFFFFFFFF)
    (do
      let q ← Scalar.mulDiv a b d
      Pure.pure <|
        if q == 0xFFFFFFFFFFFFFFFF then 0xFFFFFFFFFFFFFFFF
        else if (a ||| b) <= 0xFFFFFFFF then
          if (a * b) % d == 0 then q else q + 1
        else
          if q * d == a * b then q else q + 1)

/-! ### Op 10 (`IxOp.refreshLeg`): `DslLoop.SlotTable` + `probeBankrupt` / `settleAndRefresh` -/

/-- 8-leg `SlotTable` for Op 10 (`Fin 3`: `0=dex`, `1=mkt`, `2=pfl`). -/
@[inline] def refreshLegsTable : SlotTable (Fin 3) := pflLegsTable 2

/-- Account spec table for Op 10 (`RefreshLeg`). -/
@[inline] def refreshPrefixSpecs : List (Fin 3 × AccountSpec (Fin 3)) :=
  [(0, dexSpec), (1, marketSpec), (2, portfolioSpec)]

/-- Declarative `Query` validating Op 10 (`dex`, `mkt`, `pfl`) accounts, exact sizes, DEX linkage,
    non-resolved status (`STATUS_ACTIVE` or `STATUS_WINDDOWN`), 8-leg `SlotTable` lookup, and
    `leg.market == mkt`, returning the matched leg index `slotIdx : UInt64`. -/
@[inline] def refreshHeaderQuery : Query (Fin 3) 1 UInt64 :=
  guardedRead refreshPrefixSpecs PErr.aliasedAccounts [(0, 1), (0, 2), (1, 2)] do
    Query.check ((← Query.size 0) == Dex.size) Err.invalidAccountData
    Query.check ((← Query.size 1) == Market.size) Err.invalidAccountData
    Query.check ((← Query.size 2) == PflOff.size) Err.invalidAccountData
    Query.check (← Query.same (.field 1 Market.dexOff) (.account 0)) PErr.dexMismatch
    Query.check (← Query.same (.field 2 PortfolioHeader.dexOff) (.account 0)) PErr.dexMismatch
    let mktW0 ← Query.word 1 0
    let st := (mktW0 >>> 32) &&& 0xFF
    Query.check (st == STATUS_ACTIVE.toUInt64 || st == STATUS_WINDDOWN.toUInt64) PErr.invalidStatus
    let mid ← Query.word 1 Market.marketIdOff
    let slotIdx ← refreshLegsTable.findSlotIdxOrFail (matchLegMarket refreshLegsTable mid) PErr.legNotFound
    Query.check (← Query.same (.field 2 (refreshLegsTable.fieldOffAt slotIdx Leg.marketOff.toNat))
      (.account 1)) PErr.marketMismatch
    return slotIdx

/-- Decoded inputs for Op 10 `optFlag == 2` (`probeBankrupt`) on matched leg `slotIdx`. -/
structure RefreshProbeRead where
  legW0   : UInt64
  rawB    : UInt64
  entryK  : UInt64
  kSide   : UInt64
  posPnl  : UInt64
  freeCap : UInt64
  oldLock : UInt64

/-- Declarative `Query` reading only the 7 words needed by `probeBankrupt` (`optFlag == 2`). -/
@[inline] def refreshProbeRead (slotIdx : UInt64) : Query (Fin 3) 1 RefreshProbeRead := do
  let legW0 ← Query.word 2 (refreshLegsTable.fieldOffAt slotIdx 0)
  let isLong := ((legW0 >>> 8) &&& 0xFF) == SIDE_LONG.toUInt64
  let rawB ← Query.word 2 (refreshLegsTable.fieldOffAt slotIdx Leg.rawBasisOff.toNat)
  let entryK ← Query.word 2 (refreshLegsTable.fieldOffAt slotIdx Leg.entryKOff.toNat)
  let kSide ← Query.word 1 (if isLong then Market.kLongOff else Market.kShortOff)
  let posPnl ← Query.word 2 (refreshLegsTable.fieldOffAt slotIdx Leg.posPnlOff.toNat)
  let freeCap ← Query.word 2 PortfolioHeader.capitalOff
  let oldLock ← Query.word 2 (refreshLegsTable.fieldOffAt slotIdx Leg.lockedMmOff.toNat)
  return ⟨legW0, rawB, entryK, kSide, posPnl, freeCap, oldLock⟩

/-- Pure `Scalar` probe-bankrupt verification (`optFlag == 2`): confirms `side != FLAT ∧ rawB > 0`,
    `entryK > kSide`, and `loss > posPnl + freeCap + lockedMm`, returning updated `legW0` with
    `bankruptMark = 1` (zero mutation to `dex` or `mkt`). -/
@[inline] def refreshProbeCompute (r : RefreshProbeRead) : Scalar UInt64 := do
  let side := (r.legW0 >>> 8) &&& 0xFF
  Scalar.require (side != SIDE_FLAT.toUInt64 && r.rawB > 0) PErr.positionHealthy
  Scalar.require (r.entryK > r.kSide) PErr.positionHealthy
  let loss ← mulDivCeilSatScalar r.rawB (r.entryK - r.kSide) (POS_SCALE * K_SCALE)
  let avail1 ← Scalar.add r.posPnl r.freeCap
  let availTot ← Scalar.add avail1 r.oldLock
  Scalar.require (loss > availTot) PErr.positionHealthy
  return (r.legW0 &&& ~~~((0xFF : UInt64) <<< 16)) ||| ((1 : UInt64) <<< 16)

/-- Write batch for `probeBankrupt` (`optFlag == 2`): stamps ONLY `leg[slotIdx]` word 0
    (`bankruptMark = 1`) and `lastRefreshSlot = curSlot`. -/
@[inline] def refreshProbeWrites (slotIdx curSlot legW0' : UInt64) : LeanSVM.Writes :=
  refreshLegsTable.writeSlotAt slotIdx
    [(0, legW0'), (Leg.lastRefreshSlotOff.toNat, curSlot)]

/-- Declarative `optFlag == 2` (`probeBankrupt`) single-target handler (`dex` & `mkt` untouched). -/
@[inline] def refreshProbeBranch (slotIdx curSlot : UInt64) (cur : Query.Cursor (Fin 3)) :
    SolanaM Unit := do
  let r ← (refreshProbeRead slotIdx).run cur
  let legW0' ← (refreshProbeCompute r).run
  (refreshProbeWrites slotIdx curSlot legW0').emit (AccountView.dataPtr (cur.slot 2)) (Pure.pure ())

/-- Canonical `withPrefixFlat`-based Op 10 specification (`probeBankrupt` vs `settleAndRefresh`). -/
@[inline] def refreshLegSpec (input : Ptr) : SolanaM Unit :=
  withPrefixFlat 3 input PErr.aliasedAccounts fun cur => do
    SolanaM.require (cur.ix.len >= 1) Err.invalidInstructionData
    let slotIdx ← refreshHeaderQuery.run cur
    let curSlot ← Kernels.getClockSlot
    let optFlag ←
      if cur.ix.len >= 2 then do
        let b ← loadU8 cur.ix.ptr 1
        Pure.pure b.toUInt64
      else Pure.pure 0
    if optFlag == 2 then
      refreshProbeBranch slotIdx curSlot cur
    else do
      SolanaM.require (optFlag == 0) PErr.invalidParams
      let _ ← Kernels.settleAndRefreshLeg (AccountView.dataPtr (cur.slot 0))
        (AccountView.dataPtr (cur.slot 1)) (AccountView.dataPtr (cur.slot 2)) slotIdx curSlot false
      Kernels.freeLegIfEmpty (AccountView.dataPtr (cur.slot 2)) slotIdx

/-- Deployed zero-allocation Op 10 (`RefreshLeg`) entrypoint anchored to `refreshLegSpec`
    by kernel `rfl` via `unroll_entry_flat`. -/
def handleRefreshLegDsl (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat
    [refreshLegSpec, refreshHeaderQuery, refreshPrefixSpecs, refreshLegsTable, pflLegsTable,
     matchLegMarket, dexSpec, marketSpec, portfolioSpec, refreshProbeBranch, refreshProbeRead,
     refreshProbeCompute, refreshProbeWrites, mulDivCeilSatScalar,
     Query.Scalar.ite, Query.Scalar.mulDiv]
    (refreshLegSpec input)

/-! ### Op 11 (`IxOp.trade`): `DslTrailAndMatcher` (`dup_of`) + Declarative Header + Trade Core -/

/-- Six prefix roles for Op 11 (`Trade`): `0=dex`, `1=mkt`, `2=pflL`, `3=ownerL`, `4=pflS`,
    `5=ownerS (dupOf 3)` allowing same-owner self-account transfers across distinct portfolios. -/
@[inline] def trade6Roles (i : Fin 6) : DupRole :=
  match i.val with
  | 5 => .dupOf 3
  | _ => .distinct

/-- Declarative `AccountSpec` table for Op 11 (`Trade`) in ABI validation order. -/
@[inline] def tradePrefixSpecs : List (Fin 6 × AccountSpec (Fin 6)) :=
  [(3, signerSpec), (5, signerSpec), (0, dexSpec), (1, marketSpec),
   (2, portfolioSpec), (4, portfolioSpec)]

/-- Declarative `Query` validating Op 11 (`Trade`) signatures, writables, ownership, exact sizes,
    magic tags, distinct portfolios, DEX/owner linkage, `qty`, and `execPrice <= MAX_PRICE`. -/
@[inline] def tradeHeaderQuery : Query (Fin 6) 10 (UInt64 × UInt64) :=
  guardedRead tradePrefixSpecs PErr.aliasedAccounts [(2, 4)] do
    Query.check ((← Query.size 0) == Dex.size) Err.invalidAccountData
    Query.check ((← Query.size 1) == Market.size) Err.invalidAccountData
    Query.check ((← Query.size 2) == PflOff.size) Err.invalidAccountData
    Query.check ((← Query.size 4) == PflOff.size) Err.invalidAccountData
    Query.check (← Query.same (.field 1 Market.dexOff) (.account 0)) PErr.dexMismatch
    Query.check (← Query.same (.field 2 PortfolioHeader.dexOff) (.account 0)) PErr.dexMismatch
    Query.check (← Query.same (.field 4 PortfolioHeader.dexOff) (.account 0)) PErr.dexMismatch
    Query.check (← Query.same (.field 2 PortfolioHeader.ownerOff) (.account 3)) PErr.ownerMismatch
    Query.check (← Query.same (.field 4 PortfolioHeader.ownerOff) (.account 5)) PErr.ownerMismatch
    let qty ← Query.arg 2
    let ixLen ← Query.ixLen
    let execPrice ← Query.branch (ixLen >= 18) (Query.argAt 10) (Query.pure 0)
    Query.check (execPrice <= MAX_PRICE) PErr.invalidParams
    return (qty, execPrice)

/-- Canonical Op 11 (`Trade`) specification combining `withPrefixWithDup` (`ownerS = dupOf 3`),
    declarative `tradeHeaderQuery`, trailing market cursor, and `Kernels.tradeCore` /
    `Kernels.tradeNettedCore`. -/
@[inline] def tradeSpec (input : Ptr) : SolanaM Unit :=
  withPrefixWithDup 6 trade6Roles input PErr.aliasedAccounts
    fun accs trailStart trailCnt ix pid => do
      SolanaM.require (ix.len >= 10) Err.invalidInstructionData
      let (qty, execPrice) ← tradeHeaderQuery.run ⟨accs, ix, pid⟩
      let mode ← loadU8 ix.ptr 1
      let dex := accs 0
      let mkt := accs 1
      let pflL := accs 2
      let pflS := accs 4
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pid
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 (if trailCnt > 0 then trailStart else 0)
      storeU64 freshCtx 32 trailCnt
      let args ← stackAlloc 40
      storeU64 args 0 (AccountView.keyPtr mkt)
      storeU64 args 8 mode.toUInt64
      storeU8 args 9 1
      storeU64 args 16 qty
      storeU64 args 24 execPrice
      storeU64 args 32 freshCtx
      if mode == 4 then
        Kernels.tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args
      else
        Kernels.tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args

/-- Deployed zero-allocation Op 11 (`Trade`) entrypoint anchored to `tradeSpec` by kernel `rfl`
    via `unroll_trail_matcher`. -/
def handleTradeDsl (input : Ptr) : SolanaM Unit :=
  unroll_trail_matcher
    [tradeSpec, trade6Roles, tradeHeaderQuery, tradePrefixSpecs,
     dexSpec, marketSpec, portfolioSpec, signerSpec]
    (tradeSpec input)

end Percolator.Core.Impl
