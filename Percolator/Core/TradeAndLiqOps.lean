/-
  Percolator.Core.TradeAndLiqOps
  Typed DSL migration of the 6 complex trading, liquidation, and resolution handlers
  (`Op 10, 11, 12, 13, 17, 23`) from `Percolator.Program`:
    - `handleRefreshLeg` (Op 10)
    - `handleTrade` (Op 11)
    - `handleLiquidate` (Op 12)
    - `handleClearDeadLeg` (Op 13)
    - `handleClaimResolved` (Op 17)
    - `handleTradeWithMatcher` (Op 23)

  Preserves 100% identical on-chain runtime semantics, error codes, account checks,
  exact arithmetic, and zero-allocation sBPF compilation.
-/
import LeanSVM.Verify.TypedTrail
import Percolator.TypedAccounts
import Percolator.Core.Kernels
import Percolator.Core.Impl.LiquidateDsl
import Percolator.Core.Impl.AdminOpsDsl

namespace Percolator.Core.TradeAndLiqOps

open LeanSVM hiding getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify (checkOwnedMagic isNonDupAcc)
open Percolator
open Kernels

/-!
These bundles validate slot order and aliases. The handlers validate account
attributes in ABI order so that instruction, signature, and state errors retain
their original precedence.
-/
svm_accounts DexMarketPortfolioAccs (dupErr := PErr.aliasedAccounts) where
  | dex : readOnly
  | mkt : readOnly
  | pfl : readOnly

svm_accounts TradePrefixAccs (dupErr := PErr.aliasedAccounts) where
  | dex    : readOnly
  | mkt    : readOnly
  | pflL   : readOnly
  | ownerL : readOnly
  | pflS   : readOnly
  | ownerS : readOnly, dup_of 3

svm_accounts LiquidateBaseAccs (dupErr := PErr.aliasedAccounts) where
  | dex      : readOnly
  | mkt      : readOnly
  | pfl      : readOnly
  | liqTok   : readOnly
  | mint     : readOnly
  | vaultPda : readOnly
  | tokProg  : readOnly

svm_accounts TradeWithMatcherPrefixAccs (dupErr := PErr.aliasedAccounts) where
  | dex         : readOnly
  | takerPfl    : readOnly
  | takerOwner  : readOnly
  | lpPfl       : readOnly
  | matcherProg : readOnly
  | matcherCtx  : readOnly

@[inline] private def checkDexMarketPortfolio (dex mkt pfl : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  requireWritable dex
  requireWritable mkt
  requireWritable pfl
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

/-! ### Op 10 (`RefreshLeg`): Permissionless Single-Leg Refresh & Bankrupt Probe -/

def handleRefreshLeg (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, pfl, ix, progId) ← DexMarketPortfolioAccs.unpack input
  checkDexMarketPortfolio dex mkt pfl progId
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex fData (AccountView.keyPtr dex) PErr.dexMismatch

  let st ← Market.get_status mData
  SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
  let curSlot ← getClockSlot
  -- NOTE: Do NOT call `checkOracleFresh` in `handleRefreshLeg`!
  -- A stale/abandoned market has frozen `markPrice` (`dK = 0`), so refreshing it settles 0 new PnL
  -- while keeping its full `cachedMm`/`cachedIm` locked — preventing an adversarial permissionless
  -- market from stalling its oracle to DoS-freeze `Liquidate` or `Withdraw` on other legs!

  let mid ← Market.get_marketId mData
  let slotIdx ← findLegLoop fData mid 0
  SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
  let lp := legPtrAt fData slotIdx
  Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch

  -- Permissionless `optFlag == 2` (`probeBankrupt`): verifies this leg is genuinely bankrupt
  -- (`loss > posPnl + freeCap + lockedMm`) WITHOUT mutating balances/`entryK`, stamping
  -- `(bankruptMark = 1, lastRefreshSlot = curSlot)` so 2-bankrupt-leg portfolios NEVER deadlock
  -- `handleLiquidate` while healthy/winning cross-margin legs can NEVER be bypassed!
  let optFlag ← if ix.len >= 2 then loadU8 ix.ptr 1 else pure 0
  if optFlag == 2 then
    let side ← Leg.get_side lp
    let rawB ← Leg.get_rawBasis lp
    SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
    let kSide  ← if side == SIDE_LONG then Market.get_kLong mData else Market.get_kShort mData
    let entryK ← Leg.get_entryK lp
    SolanaM.require (entryK > kSide) PErr.positionHealthy
    let loss     ← mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
    let avail1   ← checkedAdd64 (← Leg.get_posPnl lp) (← PortfolioHeader.get_capital fData)
    let availTot ← checkedAdd64 avail1 (← Leg.get_lockedMm lp)
    SolanaM.require (loss > availTot) PErr.positionHealthy
    Leg.set_bankruptMark lp 1
    Leg.set_lastRefreshSlot lp curSlot
  else
    SolanaM.require (optFlag == 0) PErr.invalidParams
    let _ ← settleAndRefreshLeg dData mData fData slotIdx curSlot false
    freeLegIfEmpty fData slotIdx

/-! ### Op 11 (`Trade`): Bilateral Signed Trade & Auto-Netted Flip -/

def handleTrade (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, pflL, ownerL, pflS, ownerS, ix, progId) ← TradePrefixAccs.unpack input
  SolanaM.require (ix.len >= 10) Err.invalidInstructionData
  requireSigner ownerL
  requireSigner ownerS
  requireWritable dex
  requireWritable mkt
  requireWritable pflL
  requireWritable pflS
  requireKeyNe (AccountView.keyPtr pflL) (AccountView.keyPtr pflS) PErr.aliasedAccounts
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  checkOwnedMagic pflL progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  checkOwnedMagic pflS progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

  let dData  := AccountView.dataPtr dex
  let mData  := AccountView.dataPtr mkt
  let fLData := AccountView.dataPtr pflL
  let fSData := AccountView.dataPtr pflS
  Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex fLData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex fSData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_owner fLData (AccountView.keyPtr ownerL) PErr.ownerMismatch
  PortfolioHeader.require_owner fSData (AccountView.keyPtr ownerS) PErr.ownerMismatch

  let mode      ← loadU8  ix.ptr 1
  let qty       ← loadU64 ix.ptr 2
  let execPrice ← if ix.len >= 18 then loadU64 ix.ptr 10 else pure 0
  SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
  let nAccs ← numAccounts input
  let trailCnt := if nAccs > 6 then nAccs - 6 else 0
  let trailStart ← if trailCnt > 0 then do
      -- Slot 5 (`ownerS`) may be a duplicate stub; advance from non-dup slot 4 (`pflS`).
      let ownerSRaw ← AccountView.nextCursor pflS
      AccountView.nextCursor ownerSRaw
    else pure 0
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 mkt
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0  progId
  storeU64 freshCtx 8  mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 trailStart
  storeU64 freshCtx 32 trailCnt
  let args ← stackAlloc 40
  storeU64 args 0  (AccountView.keyPtr mkt)
  storeU64 args 8  mode.toUInt64
  storeU8  args 9  1
  storeU64 args 16 qty
  storeU64 args 24 execPrice
  storeU64 args 32 freshCtx
  if mode == 4 then
    tradeNettedCore dData mData fLData fSData args
  else
    tradeCore dData mData fLData fSData args

/-! ### Op 12 (`Liquidate`) & Op 13 (`ClearDeadLeg`): Shared Single-Leg Side Reduction -/

/-- Fair, transparent $O(1)$ liquidation supporting:
    - Partial OR full liquidation (`reqQty = 0` → full leg; `reqQty > 0` → partial `min(reqQty, rawB)`),
    - Flat capped fee (`min(maxFee, freeCap + legLock)`, inside target leg's firewall, `0` on bankruptcy),
    - `mode = 1`: Transparent Percolator Vault / counterparty position takeover (9 accs, **ZERO ADL!**),
    - `mode = 0`: Bad-debt `buffer` charge (in settle) + proportional OI-reduction & ADL/wind-down (`0` `I_m` draw). -/
def handleLiquidate (input : Ptr) : SolanaM Unit :=
  Impl.handleLiquidateDsl input

def handleClearDeadLeg (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, pfl, ix, progId) ← DexMarketPortfolioAccs.unpack input
  checkDexMarketPortfolio dex mkt pfl progId
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex fData (AccountView.keyPtr dex) PErr.dexMismatch

  let st ← Market.get_status mData
  SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
  let curSlot ← getClockSlot
  let mid ← Market.get_marketId mData
  let slotIdx ← findLegLoop fData mid 0
  SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
  let lp := legPtrAt fData slotIdx
  Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch

  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
  let sf ← settleAndRefreshLeg dData mData fData slotIdx curSlot
  if sf > 0 then
    let n ← numAccounts input
    let mktArr ← stackAlloc 8
    storeU64 mktArr 0 mkt
    let tc := if n > 3 then n - 3 else 0
    let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
    let freshCtx ← stackAlloc 40
    storeU64 freshCtx 0  progId
    storeU64 freshCtx 8  mktArr
    storeU64 freshCtx 16 1
    storeU64 freshCtx 24 ts
    storeU64 freshCtx 32 tc
    checkAllLegsFreshLoop fData freshCtx curSlot 0 false

  unroll_branch
    [Impl.clearDeadLegCloseHandler, Impl.clearCloseCompute, Impl.matchLegAt2, Impl.findLegIdx2,
      LeanSVM.Verify.DslLoop.findMapList, LeanSVM.Verify.DslLoop.queryFail,
      LeanSVM.Verify.Query.branch,
      LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.run,
      LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.toUpdateNEv,
      LeanSVM.Verify.DslMultiWrite.UpdateNEv.run,
      LeanSVM.Verify.DslMultiWrite.wordStoresN]
    (Impl.clearDeadLegCloseHandler.run (pure st.toUInt64)
      ⟨LeanSVM.Verify.DslEvent.slot2 mkt pfl, ix, progId⟩)
  syncLegMargins mData fData slotIdx curSlot
  freeLegIfEmpty fData slotIdx

/-! ### Op 17 (`ClaimResolved`): Settle Resolved Market PnL into Portfolio Capital -/

def handleClaimResolved (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, pfl, ix, progId) ← LeanSVM.Verify.unpack3 input PErr.aliasedAccounts
  unroll_branch
    [Impl.claimPayoutHandler, Impl.claimCompute, Impl.adminDexSpec, Impl.marketSpec,
      Impl.portfolioSpec, Impl.matchLegAt, Impl.findLegIdx3,
      LeanSVM.Verify.DslLoop.findMapList, LeanSVM.Verify.DslLoop.queryFail,
      LeanSVM.Verify.Query.branch,
      LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.run,
      LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.toUpdateNEv,
      LeanSVM.Verify.DslMultiWrite.UpdateNEv.run,
      LeanSVM.Verify.DslMultiWrite.wordStoresN]
    (Impl.claimPayoutHandler.run (pure 0) ⟨LeanSVM.Verify.DslEvent.slot3 dex mkt pfl, ix, progId⟩)
  let mid ← Market.get_marketId (AccountView.dataPtr mkt)
  let slotIdx ← findLegLoop (AccountView.dataPtr pfl) mid 0
  freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
  sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt)

/-! ### Op 23 (`TradeWithMatcher`): 0-Signer CPI-Out PropAMM Multi-Market Trade -/

/-- Pure, verifiable adversarial PropAMM header check (Refinement #25a).
    Validates `MatcherReturn` header at `mcData[0..16]` after a 0-signer CPI-Out call:
    - `magic == MAGIC_MRET` (`"MRET"`), `status == 0`
    - `seq == reqSeq` (blocks `noop.so` and stale quote replay, since `reqSeq = preSeq + 1 != preSeq`!). -/
def validateMatcherHeader (mcData reqSeq : UInt64) : SolanaM Unit := do
  let retMagic  ← MatcherRetHeader.get_magic mcData
  let retStatus ← MatcherRetHeader.get_status mcData
  let retSeq    ← MatcherRetHeader.get_seq mcData
  SolanaM.require (retMagic == MAGIC_MRET && retStatus == 0 && retSeq == reqSeq) PErr.invalidMatcher

/-- Pure, verifiable per-leg adversarial PropAMM quote check (Refinement #25b).
    Validates `(execPrice, fillQty)` at `legRetPtr[0..16]`:
    - `0 < execPrice <= MAX_PRICE` and `0 < fillQty <= maxQty` (blocks over-fill & zero-fill!)
    - Enforces taker's `limitPrice` inside core `percolator` using true economic buy/sell direction:
      * `takerIsBuying != 0` (open Long OR reduce Short): `execPrice <= limitPrice`
      * `takerIsBuying == 0` (open Short OR reduce Long): `execPrice >= limitPrice`. -/
def validateMatcherLeg (legRetPtr maxQty limitPrice : UInt64) (takerIsBuying : UInt8) :
    SolanaM (UInt64 × UInt64) := do
  let execPrice ← loadU64 legRetPtr 0
  let fillQty   ← loadU64 legRetPtr 8
  SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE && fillQty > 0 && fillQty <= maxQty) PErr.invalidMatcher
  if limitPrice != 0 then
    if takerIsBuying != 0 then
      SolanaM.require (execPrice <= limitPrice) PErr.execPriceClamp
    else
      SolanaM.require (execPrice >= limitPrice) PErr.execPriceClamp
  return (execPrice, fillQty)

/-- Outlined 0-signer CPI-Out into ANY untrusted external PropAMM / LimitMatcher / OracleAmmMatcher.
    `packedMeta` packs `(reqLen << 8) | nInfos` (`nInfos ∈ {1, 2, 3}`).
    Passes ONLY `[matcherCtx (W=1, S=0)]`, optional `[extraAcc (W=0, S=0)]`, and optional `[lpPfl (W=0, S=0)]`.
    ZERO signer privileges (`seedsLen = 0`), ZERO writable core accounts exposed → re-entrancy & signer theft
    are structurally impossible, while stateless Oracle AMMs can read live `lpPfl` inventory directly! -/
@[noinline] def cpiCallMatcher (matcherProg matcherCtx extraAcc lpPfl reqPtr : Ptr) (packedMeta : UInt64) : SolanaM Unit := do
  let nInfos := packedMeta &&& 3
  let reqLen := packedMeta >>> 8
  let buf   ← stackAlloc 256
  let metas := buf + 40
  let infos := buf + 88
  writeMeta metas matcherCtx 1 0
  writeAccountInfo infos matcherCtx
  if nInfos >= 2 then
    writeMeta (metas + 16) extraAcc 0 0
    writeAccountInfo (infos + 56) extraAcc
  if nInfos == 3 then
    writeMeta (metas + 32) lpPfl 0 0
    writeAccountInfo (infos + 112) lpPfl
  writeInstruction buf (AccountView.keyPtr matcherProg) metas nInfos reqPtr reqLen
  let rc ← sysInvokeSignedC buf infos nInfos 0 0
  SolanaM.require (rc == 0) rc

/-- Verify `mid` does not duplicate any previously validated market `0..j-1` in `mktArr`. -/
def checkDistinctMarketIdLoop (mktArr : Ptr) (mid j count : UInt64) : SolanaM Unit := do
  if h : j < count then
    let prevMkt ← loadU64 mktArr (j * 8)
    let prevMid ← Market.get_marketId (AccountView.dataPtr prevMkt)
    SolanaM.require (prevMid != mid) PErr.aliasedAccounts
    checkDistinctMarketIdLoop mktArr mid (j + 1) count
  else
    return ()
termination_by (count.toNat - j.toNat)
decreasing_by
  have hlt : j.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

/-- Validate `k` distinct market accounts & serialize all `k` offers into `reqBuf` in one pass
    so `matcherProg` sees ALL `k` offers simultaneously in ONE CPI (zero tx introspection!).
    `ctxBuf` holds `[dexKeyPtr, progId, ixPtr, mktArr, reqBuf, k, curSlot]`. Returns cursor after `mkt_{k-1}`.
    Offer byte `2` carries the market flags (bit 0 stale/wind-down, bit 1 ADL active, bit 2 same-slot oracle). -/
def prepMatcherOffersLoop (curMkt ctxBuf : Ptr) (i : UInt64) : SolanaM Ptr := do
  if h : i < MAX_LEGS then
    let k ← loadU64 ctxBuf 40
    if i < k then
      let dexKeyPtr ← loadU64 ctxBuf 0
      let progId    ← loadU64 ctxBuf 8
      let ixPtr     ← loadU64 ctxBuf 16
      let mktArr    ← loadU64 ctxBuf 24
      let reqBuf    ← loadU64 ctxBuf 32
      SolanaM.require (← isNonDupAcc curMkt) PErr.aliasedAccounts
      requireWritable curMkt
      checkOwnedMagic curMkt progId MktOff.size MAGIC_MARKET PErr.invalidMagic
      let mData := AccountView.dataPtr curMkt
      Market.require_dex mData dexKeyPtr PErr.dexMismatch
      let mid ← Market.get_marketId mData
      _root_.Percolator.Core.TradeAndLiqOps.checkDistinctMarketIdLoop mktArr mid 0 i
      storeU64 mktArr (i * 8) curMkt

      let ixOff := 2 + i * 18
      let mode        ← loadU8  ixPtr ixOff
      let takerIsLong ← loadU8  ixPtr (ixOff + 1)
      let maxQty      ← loadU64 ixPtr (ixOff + 2)
      let limitPrice  ← loadU64 ixPtr (ixOff + 10)
      SolanaM.require ((mode == 0 || mode == 1 || mode == 4) && maxQty > 0) PErr.invalidParams

      let rOff := reqBuf + 32 + i * 48
      let adlL     ← Market.get_adlLong mData
      let adlS     ← Market.get_adlShort mData
      let adlActive : Bool := adlL < ADL_ONE || adlS < ADL_ONE
      -- #56 #8: `rOff[2]` market flags: bit 0 = stale oracle or not `STATUS_ACTIVE`, bit 1 = ADL active
      -- (unchanged), bit 2 = oracle updated in `curSlot` (so matchers can see same-slot oracle moves).
      let curSlot  ← loadU64 ctxBuf 48
      let st       ← Market.get_status mData
      let lastSlot ← Market.get_lastOracleSlot mData
      let maxStale ← Market.get_maxStaleness mData
      let staleOrWindDown : Bool :=
        st != STATUS_ACTIVE || (curSlot >= lastSlot && curSlot - lastSlot > maxStale)
      let sameSlotOracle : Bool := lastSlot == curSlot
      let mktFlags : UInt8 := (if staleOrWindDown then 1 else 0) ||| (if adlActive then 2 else 0) |||
        (if sameSlotOracle then 4 else 0)
      storeU8  rOff 0  mode
      storeU8  rOff 1  takerIsLong
      storeU8  rOff 2  mktFlags
      storeU64 rOff 8  mid
      storeU64 rOff 16 maxQty
      storeU64 rOff 24 limitPrice
      storeU64 rOff 32 (← Market.get_markPrice mData)
      let imBps ← Market.get_imBps mData
      let mmBps ← Market.get_mmBps mData
      storeU64 rOff 40 (imBps - mmBps)

      let nxt ← AccountView.nextCursor curMkt
      prepMatcherOffersLoop nxt ctxBuf (i + 1)
    else
      return curMkt
  else
    return curMkt
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Validate & settle all `k` PropAMM quotes atomically via shared `tradeCore`. -/
def settleMatcherOffersLoop (dData takerData lpData ctxBuf : Ptr) (i : UInt64) : SolanaM Unit := do
  if _h : i < MAX_LEGS then
    let k ← loadU64 ctxBuf 24
    if i < k then
      let ixPtr   ← loadU64 ctxBuf 0
      let mktArr  ← loadU64 ctxBuf 8
      let mcData  ← loadU64 ctxBuf 16
      let argsBuf ← loadU64 ctxBuf 32
      let mkt     ← loadU64 mktArr (i * 8)
      let ixOff := 2 + i * 18
      let mode        ← loadU8  ixPtr ixOff
      let takerIsLong ← loadU8  ixPtr (ixOff + 1)
      let maxQty      ← loadU64 ixPtr (ixOff + 2)
      let limitPrice  ← loadU64 ixPtr (ixOff + 10)
      let takerIsBuying : UInt8 :=
        if (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0) then 1 else 0
      let (execPrice, fillQty) ← _root_.Percolator.Core.TradeAndLiqOps.validateMatcherLeg
        (mcData + 16 + i * 16) maxQty limitPrice takerIsBuying
      let fLData := if takerIsLong != 0 then takerData else lpData
      let fSData := if takerIsLong != 0 then lpData    else takerData
      storeU64 argsBuf 0  (AccountView.keyPtr mkt)
      storeU64 argsBuf 8  mode.toUInt64
      storeU8  argsBuf 9  (if limitPrice != 0 then 1 else 0)
      storeU64 argsBuf 16 fillQty
      storeU64 argsBuf 24 execPrice
      if mode == 4 then
        tradeNettedCore dData (AccountView.dataPtr mkt) fLData fSData argsBuf
      else
        tradeCore dData (AccountView.dataPtr mkt) fLData fSData argsBuf
      settleMatcherOffersLoop dData takerData lpData ctxBuf (i + 1)
    else
      return ()
  else
    return ()
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp _h
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Op 23 (`TradeWithMatcher`): Unified Single- OR Multi-Market (`k ∈ [1..8]`)
    0-Signer CPI-Out Trade against ANY untrusted/closed-source external PropAMM!
    ALL `k` market offers are passed in ONE single CPI call so the PropAMM sees the full basket
    without tx introspection (e.g. tight correlated pair spreads on Long BTC + Short ETH!).
    Accounts (`n >= 6 + k`, optional readonly non-signer `extraAcc` at index `6 + k`):
      0. `dex` (W), 1. `takerPfl` (W), 2. `takerOwner` (S — NEVER passed to matcher!),
      3. `lpPfl` (W, MUST have `lpPfl.matcherCtx == matcherCtx.key`),
      4. `matcherProg` (executable, `!= progId`),
      5. `matcherCtx` (W, `owner == matcherProg`, `dataLen >= 16 + 16 * k`),
      6..6+k-1. `mkt_0 .. mkt_{k-1}` (all W, distinct markets belonging to `dex`),
      6+k. *(optional)* `extraAcc` (R, non-signer).
    Ix data (`2 + 18 * k` B): `[23:u8, k:u8, (mode:u8, takerIsLong:u8, maxQty:u64, limitPrice:u64) × k]`. -/
def handleTradeWithMatcher (input : Ptr) : SolanaM Unit := do
  let (n, _, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 20) Err.invalidInstructionData
  let k8 ← loadU8 ix.ptr 1
  let k := k8.toUInt64
  SolanaM.require (k >= 1 && k <= MAX_LEGS) PErr.invalidParams
  SolanaM.require (n >= 6 + k) Err.notEnoughAccountKeys
  SolanaM.require (ix.len >= 2 + k * 18) Err.invalidInstructionData

  let (dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, _, _) ←
    TradeWithMatcherPrefixAccs.unpack input
  let mkt0 ← AccountView.nextCursor matcherCtx
  requireSigner takerOwner
  requireWritable dex
  requireWritable takerPfl
  requireWritable lpPfl
  requireWritable matcherCtx
  requireKeyNe (AccountView.keyPtr takerPfl) (AccountView.keyPtr lpPfl) PErr.aliasedAccounts
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic takerPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  checkOwnedMagic lpPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

  let dData     := AccountView.dataPtr dex
  let takerData := AccountView.dataPtr takerPfl
  let lpData    := AccountView.dataPtr lpPfl
  PortfolioHeader.require_dex takerData (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_dex lpData    (AccountView.keyPtr dex) PErr.dexMismatch
  PortfolioHeader.require_owner takerData (AccountView.keyPtr takerOwner) PErr.ownerMismatch

  -- Pin LP-authorized `matcherCtx` owned by executable external `matcherProg != progId`!
  SolanaM.require (!(← pubkeyIsZero (PortfolioHeader.ptr_matcherCtx lpData))) PErr.invalidMatcher
  PortfolioHeader.require_matcherCtx lpData (AccountView.keyPtr matcherCtx) PErr.invalidMatcher
  SolanaM.require (← AccountView.isExecutable matcherProg) PErr.invalidMatcher
  requireKeyNe (AccountView.keyPtr matcherProg) progId PErr.invalidMatcher
  requireKeyEq (AccountView.ownerPtr matcherCtx) (AccountView.keyPtr matcherProg) PErr.invalidMatcher
  SolanaM.require ((← AccountView.dataLen matcherCtx) >= 16 + k * 16) PErr.invalidMatcher

  let mcData  := AccountView.dataPtr matcherCtx
  let preSeq  ← MatcherRetHeader.get_seq mcData
  let reqSeq  := preSeq + 1
  let curSlot ← getClockSlot

  let mktArr  ← stackAlloc 64
  let reqBuf  ← stackAlloc 416
  let ctxBuf  ← stackAlloc 56
  storeU8  reqBuf 0  2
  storeU8  reqBuf 1  k8
  storeU64 reqBuf 8  (← PortfolioHeader.get_capital lpData)
  storeU64 reqBuf 16 curSlot
  storeU64 reqBuf 24 reqSeq
  storeU64 ctxBuf 0  (AccountView.keyPtr dex)
  storeU64 ctxBuf 8  progId
  storeU64 ctxBuf 16 ix.ptr
  storeU64 ctxBuf 24 mktArr
  storeU64 ctxBuf 32 reqBuf
  storeU64 ctxBuf 40 k
  storeU64 ctxBuf 48 curSlot

  let afterMkts ← _root_.Percolator.Core.TradeAndLiqOps.prepMatcherOffersLoop mkt0 ctxBuf 0
  let reqLen := 32 + k * 48
  if n >= 7 + k then
    -- Reject duplicate account markers (blocks stub-overread AND aliasing core/signer accounts as extraAcc!)
    SolanaM.require (← isNonDupAcc afterMkts) PErr.aliasedAccounts
    _root_.Percolator.Core.TradeAndLiqOps.cpiCallMatcher matcherProg matcherCtx afterMkts lpPfl reqBuf ((reqLen <<< 8) ||| 3)
  else
    _root_.Percolator.Core.TradeAndLiqOps.cpiCallMatcher matcherProg matcherCtx 0 0 reqBuf ((reqLen <<< 8) ||| 1)

  _root_.Percolator.Core.TradeAndLiqOps.validateMatcherHeader mcData reqSeq

  let trailCnt := if n > 6 + k then n - (6 + k) else 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0  progId
  storeU64 freshCtx 8  mktArr
  storeU64 freshCtx 16 k
  storeU64 freshCtx 24 afterMkts
  storeU64 freshCtx 32 trailCnt
  let argsBuf ← stackAlloc 40
  storeU64 argsBuf 32 freshCtx
  storeU64 ctxBuf 0  ix.ptr
  storeU64 ctxBuf 8  mktArr
  storeU64 ctxBuf 16 mcData
  storeU64 ctxBuf 24 k
  storeU64 ctxBuf 32 argsBuf
  _root_.Percolator.Core.TradeAndLiqOps.settleMatcherOffersLoop dData takerData lpData ctxBuf 0

end Percolator.Core.TradeAndLiqOps
