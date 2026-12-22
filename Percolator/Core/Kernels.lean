/-
  Percolator.Core.Kernels
  Core risk, leg-array, waterfall, settlement and trade kernels migrated from
  `Percolator.Program` onto the zero-overhead typed DSL (`Percolator.Layout`'s
  `svm_struct` `Dex` / `Market` / `PortfolioHeader` / `Leg`, `portfolioLayout`, and
  `LeanSVM.Verify.TypedArray` / `TypedArrayExt`).

  Function names, parameter / return types, error codes and arithmetic are IDENTICAL to
  `Percolator.Program`; only raw `loadU64 p XxxOff.f` / `storeU64` / `addU64At` / `subU64At`
  are replaced by the inline `Struct.get_f` / `set_f` / `add_f` / `sub_f` accessors and
  `slotAddr`-based leg addressing. Runtime code stays zero-allocation: only `SolanaM`,
  `UInt8..64`, `Ptr`, `AccountView` and inline accessors (the lone closure is the inline
  predicate handed to `findFirstSlotEarly`).
-/
import LeanSVM.Math
import LeanSVM.Token2022
import Percolator.Layout

namespace Percolator.Core.Kernels

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify
open Percolator

/-! ### Typed Scratch Layouts (stack-allocated; no heap) -/

/-- `freshCtx = [progId, mktArr, nArr, trailStart, trailCnt]` (40 bytes). -/
svm_struct FreshCtx where
  progId     : u64 @ 0
  mktArr     : u64 @ 8
  nArr       : u64 @ 16
  trailStart : u64 @ 24
  trailCnt   : u64 @ 32

/-- `argsPtr = [mktKey:u64, mode:u8, allowWideClose:u8, qty:u64, execPrice:u64, freshCtx:u64]` (40 bytes). -/
svm_struct TradeArgs where
  mktKey         : u64 @ 0
  mode           : u8  @ 8
  allowWideClose : u8  @ 9
  qty            : u64 @ 16
  execPrice      : u64 @ 24
  freshCtx       : u64 @ 32

/-! ### Account, instruction, and state helpers -/

def pubkeyIsZero (p : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 p 0
  let w1 ← loadU64 p 8
  let w2 ← loadU64 p 16
  let w3 ← loadU64 p 24
  return (w0 ||| w1 ||| w2 ||| w3) == 0

/-- Pin every SPL Token / Token-2022 CPI strictly to canonical `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`
    or `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`. -/
def checkTokenProg (tokProg : AccountView) : SolanaM Unit :=
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg

/-- Pin SystemProgram CPIs strictly to canonical `11111111111111111111111111111111` (all zeros). -/
def checkSysProg (sysProg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyIsZero (AccountView.keyPtr sysProg)) PErr.invalidSysProg

@[inline] def checkDexVaultAndMint (dexData : Ptr)
    (mint vaultPda tokProg : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup tokProg PErr.aliasedAccounts
  AccountView.requireNonDup mint PErr.aliasedAccounts
  AccountView.requireNonDup vaultPda PErr.aliasedAccounts
  checkTokenProg tokProg
  requireKeyEq (AccountView.keyPtr mint) (Dex.ptr_quoteMint dexData) PErr.mintMismatch
  requireKeyEq (AccountView.keyPtr vaultPda) (Dex.ptr_vaultPda dexData) PErr.vaultMismatch
  requireKeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg) PErr.invalidTokenProg
  requireKeyEq (AccountView.ownerPtr vaultPda) (AccountView.keyPtr tokProg) PErr.invalidTokenProg

def loadOptU8 (ixPtr ixLen off : UInt64) : SolanaM UInt8 := do
  if ixLen > off then loadU8 ixPtr off else return 0

def loadOptU64 (ixPtr ixLen off : UInt64) : SolanaM UInt64 := do
  if ixLen >= off + 8 then loadU64 ixPtr off else return 0

/-- Validate immutable packed `fundingCfg` (`0` = disabled; non-zero = external-oracle funding
    strictly capped at `maxFund8hBps = (fundingCfg >>> 32) &&& 0xFFFF` in `[1, MAX_FUND_8H_BPS]`). -/
@[inline] def checkFundingCfg (fundingCfg : UInt64) : SolanaM Unit := do
  if fundingCfg != 0 then
    let maxFundBps := (fundingCfg >>> 32) &&& 0xFFFF
    SolanaM.require (maxFundBps >= 1 && maxFundBps <= MAX_FUND_8H_BPS) PErr.invalidParams

def getClockSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Zero `nWords` consecutive 8-byte words starting at `base + off`. -/
def zeroWordsLoop (base off nWords : UInt64) : SolanaM Unit := do
  if h : nWords == 0 then
    return ()
  else
    storeU64 base off 0
    zeroWordsLoop base (off + 8) (nWords - 1)
termination_by nWords.toNat
decreasing_by
  have hne : nWords.toNat ≠ 0 := by
    intro hz
    have h0 : nWords = 0 := UInt64.toNat_inj.mp (by rw [hz]; rfl)
    exact h (by rw [h0]; rfl)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (nWords - 1).toNat < nWords.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

def checkOracleFresh (mData : Ptr) (curSlot : UInt64) : SolanaM Unit := do
  let lastSlot ← Market.get_lastOracleSlot mData
  let maxStale ← Market.get_maxStaleness mData
  let age := if curSlot >= lastSlot then curSlot - lastSlot else 0
  SolanaM.require (age <= maxStale) PErr.oracleStale

/-- Sweep floor-division dust from `m.realizedPool` once `m.totalPosPnl == 0` (see `Percolator.Program`). -/
def sweepResolvedDust (dData mData : Ptr) : SolanaM Unit := do
  if (← Market.get_totalPosPnl mData) == 0 then
    let hasInsAuth := !(← pubkeyIsZero (Market.ptr_insuranceAuth mData))
    let hasRewRec  := !(← pubkeyIsZero (Market.ptr_rewardRecipient mData))
    let dust ← Market.get_realizedPool mData
    if dust > 0 then
      Market.set_realizedPool mData 0
      let _ ← Dex.sub_totalResidual dData dust
      if hasInsAuth then
        let _ ← Market.add_insurance mData dust
        let _ ← Dex.add_totalInsurance dData dust
      else if hasRewRec then
        let _ ← Market.add_rewardAccrued mData dust
        let _ ← Dex.add_totalRewards dData dust
      else
        let _ ← Market.add_insurance mData dust
        let _ ← Dex.add_totalInsurance dData dust
    if (← Market.get_status mData) == STATUS_RESOLVED then
      Market.set_insFronted mData 0
      if !hasInsAuth && hasRewRec then
        let orphanIns ← Market.get_insurance mData
        if orphanIns > 0 then
          Market.set_insurance mData 0
          let _ ← Dex.sub_totalInsurance dData orphanIns
          let _ ← Market.add_rewardAccrued mData orphanIns
          let _ ← Dex.add_totalRewards dData orphanIns
      let hasBufAuth := !(← pubkeyIsZero (Market.ptr_bufferAuth mData))
      if !hasBufAuth then
        let orphanBuf ← Market.get_buffer mData
        if orphanBuf > 0 then
          if hasRewRec then
            Market.set_buffer mData 0
            let _ ← Dex.sub_totalBuffer dData orphanBuf
            let _ ← Market.add_rewardAccrued mData orphanBuf
            let _ ← Dex.add_totalRewards dData orphanBuf
          else if hasInsAuth then
            Market.set_buffer mData 0
            let _ ← Dex.sub_totalBuffer dData orphanBuf
            let _ ← Market.add_insurance mData orphanBuf
            let _ ← Dex.add_totalInsurance dData orphanBuf

/-! ### Portfolio Multi-Leg Slot Helpers (`slotAddr` over `portfolioLayout`'s `Leg` array) -/

/-- Address of leg slot `idx`: `pflData + PortfolioHeader.size + idx * Leg.size`. -/
@[inline] def legPtrAt (pflData idx : UInt64) : Ptr :=
  slotAddr (pflData + PortfolioHeader.size) idx Leg.size

/-- First active leg with `marketId == mid` at index `>= idx` (true early exit), else `MAX_LEGS`.
    First-order recursion (same shape as `LeanSVM.Verify.findFirstSlotEarly`) because the sBPF
    compiler cannot map that combinator's closure parameter `pred` to fixed registers. -/
def findLegLoop (pflData mid idx : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_LEGS then
    return MAX_LEGS
  else
    let lp := legPtrAt pflData idx
    let act ← Leg.get_active lp
    if act != 0 then
      let lmid ← Leg.get_marketId lp
      if lmid == mid then return idx
    findLegLoop pflData mid (idx + 1)
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- First empty leg slot at index `>= idx` (true early exit), else `MAX_LEGS`. -/
def findEmptySlotLoop (pflData idx : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_LEGS then
    return MAX_LEGS
  else
    if (← Leg.get_active (legPtrAt pflData idx)) == 0 then return idx
    findEmptySlotLoop pflData (idx + 1)
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- Pure high 64 bits of unsigned 64×64 multiplication (`⌊a * b / 2^64⌋`, zero stack/mem). -/
@[inline] def mulHi64 (a b : UInt64) : UInt64 :=
  let m : UInt64 := 0xFFFFFFFF
  let aLo := a &&& m; let aHi := a >>> 32
  let bLo := b &&& m; let bHi := b >>> 32
  let p0 := aLo * bLo; let p1 := aLo * bHi; let p2 := aHi * bLo; let p3 := aHi * bHi
  let mid := (p0 >>> 32) + (p1 &&& m) + (p2 &&& m)
  p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

/-- Overflow-immune saturating `⌈a * b / denom⌉` (`denom > 0`): returns `u64::MAX` on `≥ 2^64`,
    preventing self-made market overflow DoS (`#110`) in `settleAndRefreshLeg` & live bankrupt checks. -/
def mulDiv64CeilSat (a b denom : UInt64) : SolanaM UInt64 := do
  if mulHi64 a b >= denom then return 0xFFFFFFFFFFFFFFFF
  let q ← mulDiv64 a b denom
  if q == 0xFFFFFFFFFFFFFFFF then return 0xFFFFFFFFFFFFFFFF
  if (a ||| b) <= 0xFFFFFFFF then
    if (a * b) % denom == 0 then return q else return q + 1
  else
    if q * denom == a * b then return q else return q + 1

/-- Exact effective quantity `⌈rawB · oi / raw⌉` of a leg with raw basis `rawB` on a side with
    `(oi, raw)` (`oi ≥ raw` ⇒ `rawB`). Never under-states the true notional (no floored-`adl` truncation);
    result `≤ rawB` whenever `oi ≤ raw`, so `mulDiv64Ceil` cannot overflow. -/
@[inline] def effQtyCeil (rawB oi raw : UInt64) : SolanaM UInt64 := do
  if raw == 0 then return 0
  else if oi >= raw then return rawB
  else mulDiv64Ceil rawB oi raw

/-- Exact closeable quantity `⌊rawB · oi / raw⌋` (the `Trade` close cap of a leg). The `> 0` gates on the
    post-trade remainder use this (NOT `effQtyCeil`) so no 1-raw dust leg with floor-cap `0` (unclosable
    through `Trade`) can ever be left behind, while margin always uses `effQtyCeil`. -/
@[inline] def legCloseCap (rawB oi raw : UInt64) : SolanaM UInt64 := do
  if raw == 0 then return 0
  else if oi >= raw then return rawB
  else mulDiv64 rawB oi raw

/-- `legCloseCap` for a leg of `side` with `rawB` against the live `Market` data `mData`. -/
@[inline] def sideCloseCap (mData : Ptr) (side : UInt8) (rawB : UInt64) : SolanaM UInt64 := do
  let isLong := side == SIDE_LONG
  let oi  ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
  let raw ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
  legCloseCap rawB oi raw

/-- `effQtyCeil` for a leg of `side` with `rawB` against the live `Market` data `mData`. -/
@[inline] def sideEffQty (mData : Ptr) (side : UInt8) (rawB : UInt64) : SolanaM UInt64 := do
  let isLong := side == SIDE_LONG
  let oi  ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
  let raw ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
  effQtyCeil rawB oi raw

/-- Post-ADL 5-move keeper rounding cushion: `0` on unreduced sides (`oi >= raw`),
    `⌈eff / 2_000_000⌉` on ADL-reduced sides (`oi < raw`), covering the worst-case
    `5 * rawB / (POS_SCALE * K_SCALE)` loser ceiling dust (`rawB ≤ 1000 * eff`)
    unconditionally for ALL `p0 ≥ 1` and ALL `liqFeeBps ≥ 0`. -/
@[inline] def adlDustMargin (eff oi raw : UInt64) : UInt64 :=
  if raw == 0 || oi >= raw || eff == 0 then 0
  else (eff - 1) / 2_000_000 + 1

def computeMarginReq (effQty markPrice bps : UInt64) : SolanaM UInt64 := do
  if effQty == 0 then return 0
  mulDiv64Ceil (← mulDiv64Ceil effQty markPrice POS_SCALE) bps BPS_DEN

def computeMarginWithFloor (effQty markPrice bps floor : UInt64) : SolanaM UInt64 := do
  if effQty == 0 then return 0
  let r ← computeMarginReq effQty markPrice bps
  return if r < floor then floor else r

def computeMarginWithAdlFloor (effQty oi raw markPrice bps floor : UInt64) : SolanaM UInt64 := do
  if effQty == 0 then return 0
  let r0 ← computeMarginReq effQty markPrice bps
  let r  ← checkedAdd64 r0 (adlDustMargin effQty oi raw)
  return if r < floor then floor else r

/-- Live same-slot 5-dimension coherent verification of open leg `lp` against its real `Market` account `mkt`:
    - Normal leg (`bankruptMark == 0` or `requireLocked == true`): enforces `bankruptMark == 0`,
      exact `leg.entryK == mkt.kSide` (price & funding), `(mkt.lastOracleSlot != curSlot || leg.postOracle == 1)`
      (same-slot pre-oracle staleness & zero-`dK` cancellation), AND live ADL/margin coherence
      (`leg.cachedMm == computeMarginWithFloor(effQtyCeil rawB oiSide rawSide, markP, mmBps, minMm)`),
      plus, when `requireLocked`, the same exact live coherence for `leg.cachedIm` at `imBps` (`#56 #9`).
    - Bankrupt-probed leg (`bankruptMark == 1`, allowed ONLY in `Liquidate` when `requireLocked == false`):
      re-verifies LIVE against `mkt` that `leg.entryK > mkt.kSide` and `loss > posPnl + freeCap + lockedMm`,
      defeating pre-oracle `probeBankrupt → positive UpdateOracle → Liquidate`! -/
def verifyLegFreshAgainstMkt (pflData lp mkt progId curSlot : UInt64) (requireLocked : Bool) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr mkt) progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == Market.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← Market.get_magic mData) == MAGIC_MARKET) PErr.invalidMagic
  let side   ← Leg.get_side lp
  let kSide  ← loadU64 mData (if side == SIDE_LONG then Market.kLongOff else Market.kShortOff)
  let entryK ← Leg.get_entryK lp
  let bk     ← Leg.get_bankruptMark lp
  if bk == 0 || requireLocked then
    SolanaM.require (bk == 0) PErr.insufficientMargin
    SolanaM.require (entryK == kSide) PErr.stalePortfolioLeg
    let lastOrac ← Market.get_lastOracleSlot mData
    SolanaM.require (lastOrac != curSlot || (← Leg.get_postOracle lp) == 1) PErr.stalePortfolioLeg
    let rawB    ← Leg.get_rawBasis lp
    let isLong  := side == SIDE_LONG
    let oiSide  ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
    let rawSide ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
    let markP   ← Market.get_markPrice mData
    let mmBps   ← Market.get_mmBps mData
    let minMm   ← Market.get_minMm mData
    let imBps   ← Market.get_imBps mData
    let effRaw  ← effQtyCeil rawB oiSide rawSide
    let expMm0  ← computeMarginWithAdlFloor effRaw oiSide rawSide markP mmBps minMm
    let expMm   := if rawB > 0 && expMm0 < minMm then minMm else expMm0
    SolanaM.require ((← Leg.get_cachedMm lp) == expMm) PErr.stalePortfolioLeg
    -- #56 #9: IM paths (`requireLocked`) also pin `cachedIm` to the exact live `syncLegMargins` formula, so a
    -- same-slot partial-ADL snap that raises `expIm` while `expMm` stays at `minMm` cannot pass with stale `totalIm`.
    if requireLocked then
      let expIm0 ← computeMarginWithAdlFloor effRaw oiSide rawSide markP imBps minMm
      let expIm  := if rawB > 0 && expIm0 < minMm then minMm else expIm0
      SolanaM.require ((← Leg.get_cachedIm lp) == expIm) PErr.stalePortfolioLeg
  else
    SolanaM.require (entryK > kSide) PErr.stalePortfolioLeg
    let rawB ← Leg.get_rawBasis lp
    let loss ← mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
    let avail1 ← checkedAdd64 (← Leg.get_posPnl lp) (← PortfolioHeader.get_capital pflData)
    let availTot ← checkedAdd64 avail1 (← Leg.get_lockedMm lp)
    SolanaM.require (loss > availTot) PErr.stalePortfolioLeg

def findMktInArrLoop (mktArr lpKey i count : UInt64) : SolanaM UInt64 := do
  if h : i < count then
    let m ← loadU64 mktArr (i * 8)
    if (← pubkeyEq (AccountView.keyPtr m) lpKey) then return m
    findMktInArrLoop mktArr lpKey (i + 1) count
  else
    return 0
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

def findMktInTrailLoop (cur lpKey rem : UInt64) : SolanaM UInt64 := do
  if h : rem > 0 then
    if (← rawLoadU8 cur) == ABI.nonDupMarker then
      if (← pubkeyEq (AccountView.keyPtr cur) lpKey) then return cur
    let nxt ← AccountView.nextCursor cur
    findMktInTrailLoop nxt lpKey (rem - 1)
  else
    return 0
termination_by rem.toNat
decreasing_by
  have hpos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

/-- Resolve the `Market` account matching `lp.market` from `freshCtx = [progId, mktArr, nArr, trailStart, trailCnt]`
    and verify live same-slot post-oracle `entryK == kSide` (or live bankruptcy for `bankruptMark == 1`). -/
@[noinline] def verifyLegMktFresh (pflData lp freshCtx curSlot : UInt64) (requireLocked : Bool) : SolanaM Unit := do
  let progId     ← FreshCtx.get_progId freshCtx
  let mktArr     ← FreshCtx.get_mktArr freshCtx
  let nArr       ← FreshCtx.get_nArr freshCtx
  let trailStart ← FreshCtx.get_trailStart freshCtx
  let trailCnt   ← FreshCtx.get_trailCnt freshCtx
  let lpKey := lp + Leg.marketOff
  let m1 ← if nArr > 0 then findMktInArrLoop mktArr lpKey 0 nArr else pure 0
  let mFound ← if m1 != 0 then pure m1
    else if trailCnt > 0 then findMktInTrailLoop trailStart lpKey trailCnt
    else pure 0
  SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
  verifyLegFreshAgainstMkt pflData lp mFound progId curSlot requireLocked

/-- Verify every active open leg in `pflData` was refreshed in `curSlot` (and when `requireLocked`,
    holds `bankruptMark == 0 ∧ lockedMm >= cachedMm`), AND when `freshCtx != 0` matches its live
    `Market` account (`entryK == kSide` & post-oracle flag, defeating same-slot pre-oracle staleness!). -/
def checkAllLegsFreshLoop (pflData freshCtx curSlot idx : UInt64) (requireLocked : Bool) : SolanaM Unit := do
  if h : idx >= MAX_LEGS then
    return ()
  else
    let lp := legPtrAt pflData idx
    let act ← Leg.get_active lp
    if act != 0 then
      let side ← Leg.get_side lp
      if side != SIDE_FLAT then
        let rSlot ← Leg.get_lastRefreshSlot lp
        SolanaM.require (rSlot == curSlot) PErr.stalePortfolioLeg
        if requireLocked then
          SolanaM.require ((← Leg.get_bankruptMark lp) == 0 &&
                           (← Leg.get_lockedMm lp) >= (← Leg.get_cachedMm lp)) PErr.insufficientMargin
        if freshCtx != 0 then
          verifyLegMktFresh pflData lp freshCtx curSlot requireLocked
    checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) requireLocked
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- Saturating `UInt64` addition (clamps at `u64::MAX` on overflow). -/
@[inline] def satAdd64 (a b : UInt64) : UInt64 :=
  if a > 0xFFFFFFFFFFFFFFFF - b then 0xFFFFFFFFFFFFFFFF else a + b

/-- Resolve and validate the live `Market` account matching `lp.market` from
    `freshCtx = [progId, mktArr, nArr, trailStart, trailCnt]`. -/
@[noinline] def resolveLegMkt (lp freshCtx : UInt64) : SolanaM UInt64 := do
  let progId     ← FreshCtx.get_progId freshCtx
  let mktArr     ← FreshCtx.get_mktArr freshCtx
  let nArr       ← FreshCtx.get_nArr freshCtx
  let trailStart ← FreshCtx.get_trailStart freshCtx
  let trailCnt   ← FreshCtx.get_trailCnt freshCtx
  let lpKey := lp + Leg.marketOff
  let m1 ← if nArr > 0 then findMktInArrLoop mktArr lpKey 0 nArr else pure 0
  let mFound ← if m1 != 0 then pure m1
    else if trailCnt > 0 then findMktInTrailLoop trailStart lpKey trailCnt
    else pure 0
  SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
  requireKeyEq (AccountView.ownerPtr mFound) progId Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mFound) == Market.size) Err.invalidAccountData
  SolanaM.require ((← Market.get_magic (AccountView.dataPtr mFound)) == MAGIC_MARKET) PErr.invalidMagic
  return mFound

/-- Compute the credited portion of a leg's `posPnl` against its live `Market` `mData`:
    - If `m.status == STATUS_ACTIVE` and oracle is fresh (`age <= m.maxStaleness`):
      full `posPnl` (immune to attacker `P+` inflation via unrefreshed self-trade losers, while any
      insolvent market can be flipped to `STATUS_WINDDOWN` via permissionless Mode 0 liquidation).
    - Otherwise (`STATUS_WINDDOWN`, `STATUS_RESOLVED`, or stale oracle):
      `0` (conservative: no stale-oracle credit, no wind-down credit, and no resolved-market
      haircut divergence; resolved winners can claim into free `capital`). -/
@[noinline] def creditedLegPnl (mData : Ptr) (posPnl curSlot : UInt64) : SolanaM UInt64 := do
  if posPnl == 0 then return 0
  let st ← Market.get_status mData
  let lastOrac ← Market.get_lastOracleSlot mData
  let maxStale ← Market.get_maxStaleness mData
  let age := if curSlot >= lastOrac then curSlot - lastOrac else 0
  if st == STATUS_ACTIVE && age <= maxStale then
    return posPnl
  return 0

/-- Sum `cachedMm` across all active non-flat legs in `pflData` (pure read-only, exact checked sum). -/
def sumPortfolioMmLoop (pflData idx acc : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_LEGS then
    return acc
  else
    let lp := legPtrAt pflData idx
    let act ← Leg.get_active lp
    let acc' ←
      if act != 0 then
        let side ← Leg.get_side lp
        if side != SIDE_FLAT then
          checkedAdd64 acc (← Leg.get_cachedMm lp)
        else pure acc
      else pure acc
    sumPortfolioMmLoop pflData (idx + 1) acc'
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- Sum saturating portfolio equity starting from `acc` (`freeCap`), adding for each active leg:
    - open non-bankrupt leg (`side != SIDE_FLAT ∧ bankruptMark == 0`): `lockedMm + creditedLegPnl`
    - open bankrupt-probed leg (`side != SIDE_FLAT ∧ bankruptMark != 0`): `0`
    - flat leg with pending gain (`side == SIDE_FLAT ∧ posPnl > 0`): `creditedLegPnl`. -/
def sumPortfolioEqLoop (pflData freshCtx curSlot idx acc : UInt64) : SolanaM UInt64 := do
  if h : idx >= MAX_LEGS then
    return acc
  else
    let lp := legPtrAt pflData idx
    let act ← Leg.get_active lp
    let acc' ←
      if act != 0 then
        let side ← Leg.get_side lp
        if side != SIDE_FLAT then
          let bk ← Leg.get_bankruptMark lp
          if bk == 0 then
            let acc1 := satAdd64 acc (← Leg.get_lockedMm lp)
            let pnl ← Leg.get_posPnl lp
            if pnl > 0 then
              let mFound ← resolveLegMkt lp freshCtx
              let cPnl ← creditedLegPnl (AccountView.dataPtr mFound) pnl curSlot
              pure (satAdd64 acc1 cPnl)
            else pure acc1
          else pure acc
        else
          let pnl ← Leg.get_posPnl lp
          if pnl > 0 then
            let mFound ← resolveLegMkt lp freshCtx
            let cPnl ← creditedLegPnl (AccountView.dataPtr mFound) pnl curSlot
            pure (satAdd64 acc cPnl)
          else pure acc
      else pure acc
    sumPortfolioEqLoop pflData freshCtx curSlot (idx + 1) acc'
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- Require all open legs to be fresh in `curSlot` (post-oracle verified via `freshCtx`),
    fully locked (`lockedMm >= cachedMm`), and total portfolio capital `>= totalIm`. -/
def requirePortfolioIm (pflData freshCtx : Ptr) (curSlot : UInt64) : SolanaM Unit := do
  checkAllLegsFreshLoop pflData freshCtx curSlot 0 true
  let totCap ← checkedAdd64 (← PortfolioHeader.get_capital pflData) (← PortfolioHeader.get_totalLockedMm pflData)
  SolanaM.require (totCap >= (← PortfolioHeader.get_totalIm pflData)) PErr.insufficientMargin

def findOrAllocLegSlot (pflData mktKey : Ptr) (mid : UInt64) : SolanaM UInt64 := do
  let existing ← findLegLoop pflData mid 0
  if existing < MAX_LEGS then
    Leg.require_market (legPtrAt pflData existing) mktKey PErr.marketMismatch
    return existing
  -- Truly permissionless 8-leg cross-margin: any market sharing this DEX's base collateral mint
  -- may occupy any of the portfolio's 8 leg slots (zero special market 0, zero admin whitelist).
  -- Cross-market solvency is enforced by per-leg `lockedMm` firewalls, per-market K+1=5 compounded
  -- clamps, and `R_m + bounded I_m`-backed realization into `freeCapital`.
  let empty ← findEmptySlotLoop pflData 0
  SolanaM.require (empty < MAX_LEGS) PErr.portfolioFull
  let lp := legPtrAt pflData empty
  Leg.set_active lp 1
  Leg.set_side lp SIDE_FLAT
  Leg.set_marketId lp mid
  pubkeyCopy (lp + Leg.marketOff) mktKey
  Leg.set_rawBasis lp 0
  Leg.set_entryK lp K_ZERO
  Leg.set_posPnl lp 0
  Leg.set_cachedMm lp 0
  Leg.set_cachedIm lp 0
  Leg.set_lastRefreshSlot lp 0
  Leg.set_lockedMm lp 0
  return empty

def freeLegIfEmpty (pflData slotIdx : UInt64) : SolanaM Unit := do
  let lp := legPtrAt pflData slotIdx
  let act ← Leg.get_active lp
  if act != 0 then
    let side ← Leg.get_side lp
    let rawB ← Leg.get_rawBasis lp
    let pnl  ← Leg.get_posPnl lp
    let lock ← Leg.get_lockedMm lp
    if side == SIDE_FLAT && rawB == 0 && pnl == 0 && lock == 0 then
      zeroWordsLoop lp 0 (Leg.size >>> 3)

def checkAllLegsFlatLoop (pflData idx : UInt64) : SolanaM Unit := do
  if h : idx >= MAX_LEGS then
    return ()
  else
    let lp := legPtrAt pflData idx
    SolanaM.require ((← Leg.get_active lp) == 0 &&
                     (← Leg.get_side lp) == SIDE_FLAT) PErr.nonzeroState
    checkAllLegsFlatLoop pflData (idx + 1)
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-! ### Exact Verified Economic Kernels (Matching `Percolator.Spec` & `Percolator.Proofs`) -/

def deriveAdlU64 (oi rawBasis : UInt64) : SolanaM UInt64 := do
  if rawBasis == 0 || oi >= rawBasis then return ADL_ONE
  mulDiv64 ADL_ONE oi rawBasis

/-- Single-leg side update for `handleClearDeadLeg` (`Op 13`) and wind-down `handleLiquidate` (`Op 12`):
    - `isWindDown == false` (`STATUS_ACTIVE`): requires `oiSide == 0 || legCloseCap rawB oiSide r == 0`,
      keeps `oiSide` unchanged, subtracts `rawB` from `rawSide`, and stores `deriveAdlU64 oi r'`.
    - `isWindDown == true` (`STATUS_WINDDOWN`): reduces `oiSide` by `⌊rawB * oiSide / r⌋`
      (snapping to `oiSide` when `rawB == r`), subtracts `rawB` from `rawSide`, and
      stores `deriveAdlU64 oi' r'`. -/
def closeSingleLegSide (mData : Ptr) (oiOff rawOff adlOff rawB : UInt64) (isWindDown : Bool) : SolanaM Unit := do
  let oi ← loadU64 mData oiOff
  let r  ← loadU64 mData rawOff
  if !isWindDown then
    let cap ← legCloseCap rawB oi r
    SolanaM.require (oi == 0 || cap == 0) PErr.nonzeroOi
    let r' ← checkedSub64 r rawB
    storeU64 mData rawOff r'
    storeU64 mData adlOff (← deriveAdlU64 oi r')
  else
    let r' ← checkedSub64 r rawB
    let oiRed ←
      if oi == 0 || r == 0 then pure 0
      else if rawB == r then pure oi
      else mulDiv64 rawB oi r
    let oi' ← checkedSub64 oi oiRed
    storeU64 mData oiOff oi'
    storeU64 mData rawOff r'
    storeU64 mData adlOff (← deriveAdlU64 oi' r')

def proportionalRawRedU64 (qty rawLeg rawSide oiSide : UInt64) : SolanaM UInt64 := do
  if oiSide == 0 || rawSide == 0 then return rawLeg
  if oiSide == rawSide then
    return if qty < rawLeg then qty else rawLeg
  let ceilR ← mulDiv64Ceil qty rawSide oiSide
  let r1 := if ceilR == 0 then 1 else ceilR
  return if r1 < rawLeg then r1 else rawLeg

/-- Raw-basis minted when opening `qty` effective OI on a side with `(oiSide, rawSide)`.
    Rejects 100%-wiped-out sides (`oiSide == 0 && rawSide > 0`); on healthy sides returns `qty`;
    on partially-ADL'd sides (`0 < oiSide < rawSide`) returns `floor(qty * rawSide / oiSide)` so
    `rawAdd >= qty` (preserving `oi' <= raw'`) AND `rawAdd * oiSide <= qty * rawSide`
    (`(oi + qty) / (raw + rawAdd) >= oi / raw` -> ZERO post-ADL dilution on opens!). -/
def postAdlRawAddU64 (qty oiSide rawSide : UInt64) : SolanaM UInt64 := do
  if rawSide == 0 then return qty
  SolanaM.require (oiSide > 0) PErr.adlHaircutActive
  if oiSide == rawSide then return qty
  SolanaM.require (oiSide < rawSide) PErr.invalidParams
  let r ← mulDiv64 qty rawSide oiSide
  return if r < qty then qty else r

/-- Ceiling proportional OI removal for liquidating `rawClose` rawBasis on `(oiSide, rawSide)`.
    Guarantees `oiSide - eff <= rawSide - rawClose` ALWAYS (even for 1-atom post-ADL dust!). -/
def proportionalOiForRawU64 (rawClose oiSide rawSide : UInt64) : SolanaM UInt64 := do
  if oiSide == 0 || rawSide == 0 then return 0
  if oiSide == rawSide then
    return if rawClose < oiSide then rawClose else oiSide
  let c ← mulDiv64Ceil rawClose oiSide rawSide
  let c1 := if c == 0 then 1 else c
  return if c1 < oiSide then c1 else oiSide

@[inline] def activeEffQty (isActivePos : Bool) (rawB oi raw : UInt64) : SolanaM UInt64 :=
  if isActivePos then effQtyCeil rawB oi raw else pure 0

def legEffectiveQty (mktData lp : Ptr) : SolanaM UInt64 := do
  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  if side == SIDE_FLAT || rawB == 0 then return 0
  sideEffQty mktData side rawB

/-- Refresh `cachedMm` / `cachedIm` on `slotIdx`, maintain exact `pfl.totalMm` / `pfl.totalIm`,
    and rebalance this leg's isolated `lockedMm` firewall against `pfl.capital` (`freeCapital`)
    (zero-sum internal transfer: `pfl.capital + pfl.totalLockedMm` and `DexOff.totalCapital`
    are BIT-FOR-BIT INVARIANT, excess is released immediately back to `freeCapital`, and NO other
    leg's `lockedMm` is ever touched!). -/
def syncLegMargins (mktData pflData : Ptr) (slotIdx curSlot : UInt64) : SolanaM Unit := do
  let lp := legPtrAt pflData slotIdx
  let oldMm ← Leg.get_cachedMm lp
  let oldIm ← Leg.get_cachedIm lp
  let side  ← Leg.get_side lp
  let rawB  ← Leg.get_rawBasis lp
  let isActivePos := side != SIDE_FLAT && rawB > 0
  let isLong := side == SIDE_LONG
  let oiSide  ← loadU64 mktData (if isLong then Market.oiLongOff else Market.oiShortOff)
  let rawSide ← loadU64 mktData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
  let eff ← activeEffQty isActivePos rawB oiSide rawSide
  let markP ← Market.get_markPrice mktData
  let minMm ← Market.get_minMm mktData
  let newMm0 ← computeMarginWithAdlFloor eff oiSide rawSide markP (← Market.get_mmBps mktData) minMm
  let newIm0 ← computeMarginWithAdlFloor eff oiSide rawSide markP (← Market.get_imBps mktData) minMm
  let newMm := if isActivePos && newMm0 < minMm then minMm else newMm0
  let newIm := if isActivePos && newIm0 < minMm then minMm else newIm0
  let totMm ← PortfolioHeader.get_totalMm pflData
  let totIm ← PortfolioHeader.get_totalIm pflData
  let baseMm := if totMm >= oldMm then totMm - oldMm else 0
  let baseIm := if totIm >= oldIm then totIm - oldIm else 0
  let newTotMm ← checkedAdd64 baseMm newMm
  let newTotIm ← checkedAdd64 baseIm newIm
  PortfolioHeader.set_totalMm pflData newTotMm
  PortfolioHeader.set_totalIm pflData newTotIm
  Leg.set_cachedMm lp        newMm
  Leg.set_cachedIm lp        newIm
  Leg.set_lastRefreshSlot lp curSlot
  Leg.set_bankruptMark lp    0
  let postOrac : UInt8 := if (← Market.get_lastOracleSlot mktData) == curSlot then 1 else 0
  Leg.set_postOracle lp      postOrac
  -- Rebalance isolated per-leg `lockedMm` against shared `freeCapital` (`PflOff.capital`):
  let oldLock ← Leg.get_lockedMm lp
  if oldLock > newMm then
    let rel := oldLock - newMm
    Leg.set_lockedMm lp newMm
    let _ ← PortfolioHeader.sub_totalLockedMm pflData rel
    let _ ← PortfolioHeader.add_capital pflData rel
  else if newMm > oldLock then
    let need := newMm - oldLock
    let freeCap ← PortfolioHeader.get_capital pflData
    let topUp := if need < freeCap then need else freeCap
    if topUp > 0 then
      PortfolioHeader.set_capital pflData (freeCap - topUp)
      let _ ← PortfolioHeader.add_totalLockedMm pflData topUp
      Leg.set_lockedMm lp (oldLock + topUp)

/-- Route a loser's (or buffer charge's) `capDeb` USD payment into market `m`, repaying `Mkt.insFronted` senior
    to `Mkt.insurance` (`I_m`) FIRST (and advancing monotonic wrapping `cumRepaid`), then crediting any
    remainder into `Mkt.realizedPool` (`R_m`).
    Exact conservation: caller already debited `capDeb` from `C` or `B`, and this adds `repay` to `I`
    and `capDeb - repay` to `R`, so `I + R` increases by exact `capDeb`. -/
def creditMarketFromLoser (dData mData : Ptr) (capDeb : UInt64) : SolanaM Unit := do
  let fronted ← Market.get_insFronted mData
  let repay := if capDeb < fronted then capDeb else fronted
  if repay > 0 then
    let _ ← Market.sub_insFronted mData repay
    let _ ← Market.add_insurance mData repay
    let _ ← Dex.add_totalInsurance dData repay
    Market.set_cumRepaid mData ((← Market.get_cumRepaid mData) + repay)
  let toR := capDeb - repay
  if toR > 0 then
    let _ ← Market.add_realizedPool mData toR
    let _ ← Dex.add_totalResidual dData toR

/-- Helper: execute `I_m`-contained fronted realization once `availIns` is computed. -/
def realizeFrontedPnl (dData mData fData : Ptr) (posPnl rPool totPnl availIns : UInt64) :
    SolanaM UInt64 := do
  let totAvail ← checkedAdd64 rPool availIns
  if totAvail >= totPnl && posPnl <= totPnl then
    let fromR := if posPnl < rPool then posPnl else rPool
    let fromIns := posPnl - fromR
    if fromR > 0 then
      let _ ← Market.sub_realizedPool mData fromR
      let _ ← Dex.sub_totalResidual dData fromR
    if fromIns > 0 then
      let _ ← Market.sub_insurance mData fromIns
      let _ ← Dex.sub_totalInsurance dData fromIns
      let _ ← Market.add_insFronted mData fromIns
      Market.set_cumFronted mData ((← Market.get_cumFronted mData) + fromIns)
    let _ ← PortfolioHeader.add_capital fData posPnl
    let _ ← Dex.add_totalCapital dData posPnl
    let _ ← Market.sub_totalPosPnl mData posPnl
    return 0
  return posPnl

/-- Realize `posPnl` into shared cross-margin `pfl.capital` strictly within `R_m + availIns`:
    1. If `status != STATUS_ACTIVE`: defer payout to `ResolveMarket` + `ClaimResolved` (single canonical wind-down path).
    2. Else if `R_m >= P^+_m && P^+_m > 0`: realize 1:1 from `R_m` into `pfl.capital` (`0` fronting).
    3. Else if `maxFrontBps > 0 && P^+_m > 0` (active market):
       compute `availIns` bounded by cumulative `maxFrontBps` of `I_m + insFronted` (saturating at `u64::MAX`)
       and call `realizeFrontedPnl`.
    4. Otherwise leave `posPnl` pending until losers settle into `R_m`.
    Strictly contained to market `m`'s own `R_m + I_m` (zero cross-market contagion, exact
    `V == C + I + R + F + B`, and `Pfl.capital' >= Pfl.capital` unconditionally)! -/
def realizeWinnerPnl (dData mData fData : Ptr) (posPnl : UInt64) :
    SolanaM UInt64 := do
  if posPnl == 0 then return 0
  let rPool  ← Market.get_realizedPool mData
  let totPnl ← Market.get_totalPosPnl mData
  let st     ← Market.get_status mData
  if st != STATUS_ACTIVE then
    return posPnl
  if rPool >= totPnl && totPnl > 0 then
    let _ ← Market.sub_realizedPool mData posPnl
    let _ ← Dex.sub_totalResidual dData posPnl
    let _ ← PortfolioHeader.add_capital fData posPnl
    let _ ← Dex.add_totalCapital dData posPnl
    let _ ← Market.sub_totalPosPnl mData posPnl
    return 0
  else
    let maxFrontBps ← Market.get_maxFrontBps mData
    if maxFrontBps > 0 && totPnl > 0 then
      let ins     ← Market.get_insurance mData
      let fronted ← Market.get_insFronted mData
      -- #56 #15: saturate (`insFronted` lies outside the 5-bucket `vaultBalance` sum, so `ins + fronted` may
      -- exceed `u64::MAX` on high-supply quote mints; a checked add would DoS every fronted realization).
      let nav := if ins > 0xFFFFFFFFFFFFFFFF - fronted then 0xFFFFFFFFFFFFFFFF else ins + fronted
      let capIns  ←
        if maxFrontBps.toUInt64 == BPS_DEN then pure nav
        else mulDiv64 nav maxFrontBps.toUInt64 BPS_DEN
      let availIns :=
        if capIns > fronted then
          let remCap := capIns - fronted
          if remCap < ins then remCap else ins
        else 0
      realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns
    else
      return posPnl

/-- Uncollectible bad-debt buffer charge & shortfall handler:
    - When `allowBankrupt = false` (non-bankruptcy callers `RefreshLeg`, `Trade`, `TradeWithMatcher`,
      and `Liquidate mode == 1`), ANY nonzero bad debt (`sf > 0`) is rejected with `PErr.insufficientMargin`
      BEFORE advancing `entryK` or charging `buffer` (`#109`).
    - When `allowBankrupt = true` (`Liquidate mode == 0`, `ClearDeadLeg`), charges
      `c = min(sf, m.buffer)` from `m.buffer` and `d.totalBuffer`, advances monotonic wrapping
      `m.cumBadDebtPaid += c`, routes `c` through `creditMarketFromLoser` (repaying `insFronted`
      senior before `realizedPool`), and returns gross `sf`. -/
def writeOffShortfall (dexData mktData : Ptr) (sf : UInt64) (allowBankrupt : Bool := true) : SolanaM UInt64 := do
  if sf == 0 then return 0
  if !allowBankrupt then SolanaM.fail PErr.insufficientMargin
  let buf ← Market.get_buffer mktData
  let c := if sf < buf then sf else buf
  if c > 0 then
    let _ ← Market.sub_buffer mktData c
    let _ ← Dex.sub_totalBuffer dexData c
    Market.set_cumBadDebtPaid mktData ((← Market.get_cumBadDebtPaid mktData) + c)
    creditMarketFromLoser dexData mktData c
  return sf

/-- Overflow-immune saturating `⌊a * b / denom⌋` (`denom > 0`): returns `u64::MAX` on `≥ 2^64`,
    preventing self-made market overflow DoS (`#110`) in `settleAndRefreshLeg`. -/
def mulDiv64Sat (a b denom : UInt64) : SolanaM UInt64 := do
  if mulHi64 a b >= denom then return 0xFFFFFFFFFFFFFFFF
  mulDiv64 a b denom

/-- Saturating gain cap so `posPnl + gain ≤ u64::MAX` and `totalPosPnl + gain ≤ u64::MAX`
    (prevents winning-leg overflow DoS on self-made markets, `#110`). -/
@[inline] def satAddGain (rawGain posPnl curTotPnl : UInt64) : UInt64 :=
  let roomPos := 0xFFFFFFFFFFFFFFFF - posPnl
  let roomTot := 0xFFFFFFFFFFFFFFFF - curTotPnl
  let room := if roomPos < roomTot then roomPos else roomTot
  if rawGain < room then rawGain else room

/-- Saturating gain credit into `MktOff.totalPosPnl` and `posPnl` (`#110` overflow-immune). -/
def creditSatGain (mktData : Ptr) (posPnl rawGain : UInt64) : SolanaM UInt64 := do
  let curTotPnl ← Market.get_totalPosPnl mktData
  let gain := satAddGain rawGain posPnl curTotPnl
  Market.set_totalPosPnl mktData (curTotPnl + gain)
  return posPnl + gain

/-- Move toward the biased sample by a fraction of the distance, rounded toward the prior premium. -/
@[inline] def blendPremium (cur sample weight : UInt64) : UInt64 :=
  if sample >= cur then cur + (sample - cur) * weight / POS_SCALE
  else cur - (cur - sample) * weight / POS_SCALE

/-- Clamp the sample and weight independently before blending. Legacy markets encode neutral as zero. -/
@[inline] def fillPremium (above : Bool) (stored cap raw rawWeight : UInt64) : UInt64 :=
  let cur := if stored == 0 then PREM_ZERO else stored
  let mag := if raw < cap then raw else cap
  let sample := if above then PREM_ZERO + mag else PREM_ZERO - mag
  let weight := if rawWeight < MAX_PREM_WEIGHT_E6 then rawWeight else MAX_PREM_WEIGHT_E6
  blendPremium cur sample weight

/-- Called after charging a fill fee. MAX_PRICE and MAX_OI times POS_SCALE each fit in u64.
    Both biased endpoints are within 150,000 of neutral, so the weighted distance fits too. -/
@[noinline] def updatePremiumEwma (mData : Ptr) (qty execPrice markP oiRef : UInt64) : SolanaM Unit := do
  if execPrice == 0 || markP == 0 || oiRef == 0 then return ()
  let cfg ← Market.get_fundingCfg mData
  if cfg == 0 then return ()
  let diff := if execPrice >= markP then execPrice - markP else markP - execPrice
  let raw := diff * POS_SCALE / markP
  let cap := (← Market.get_maxMoveBps mData) * 100
  let stored ← Market.get_premiumEwma mData
  Market.set_premiumEwma mData (fillPremium (execPrice >= markP) stored cap raw (qty * POS_SCALE / oiRef))

/-- Per-leg `lockedMm` firewall loss settlement + `writeOffShortfall`:
    1. Burns `lp.posPnl` first,
    2. Debits shared `freeCapital` (`PflOff.capital`) second,
    3. Debits ONLY this leg's isolated `lp.lockedMm` third — **NEVER** any other leg's `lockedMm`!
    Returns `(posPnl', shortfall)`. -/
def settleFirewallLoss (dexData mktData pflData lp : Ptr) (posPnl loss : UInt64)
    (allowBankrupt : Bool) : SolanaM (UInt64 × UInt64) := do
  let pnlBurned := if loss < posPnl then loss else posPnl
  let posPnl1 := posPnl - pnlBurned
  if pnlBurned > 0 then do let _ ← Market.sub_totalPosPnl mktData pnlBurned
  let rem1 := loss - pnlBurned
  let freeCap ← PortfolioHeader.get_capital pflData
  let freeDeb := if rem1 < freeCap then rem1 else freeCap
  if freeDeb > 0 then
    PortfolioHeader.set_capital pflData (freeCap - freeDeb)
  let rem2 := rem1 - freeDeb
  let legLock ← Leg.get_lockedMm lp
  let lockDeb := if rem2 < legLock then rem2 else legLock
  if lockDeb > 0 then
    Leg.set_lockedMm lp (legLock - lockDeb)
    let _ ← PortfolioHeader.sub_totalLockedMm pflData lockDeb
  let sf ← writeOffShortfall dexData mktData (rem2 - lockDeb) allowBankrupt
  let capDeb := freeDeb + lockDeb
  if capDeb > 0 then
    let _ ← Dex.sub_totalCapital dexData capDeb
    creditMarketFromLoser dexData mktData capDeb
  return (posPnl1, sf)

/-- Settle `entryK → kSide` with the per-leg `lockedMm` firewall:
    1. Burns `lp.posPnl` first,
    2. Debits shared `freeCapital` (`PflOff.capital`) second,
    3. Debits ONLY this leg's isolated `lp.lockedMm` third — **NEVER** any other leg's `lockedMm`!
    Guarantees BOTH:
    - **Zero Cross-Market Contagion**: no market `M_atk` can EVER reduce `M_real.lockedMm`, AND
    - **Zero Bug 1B Shielding**: `shortfall > 0 ⇒ freeCapital' == 0 ∧ lp.lockedMm' == 0` ALWAYS!
    Charges market `m`'s own bad-debt `buffer` on shortfall; if that charge leaves `buffer == 0`
    while `STATUS_ACTIVE`, flips the market to `STATUS_WINDDOWN` immediately in this instruction.
    Realizes backed `posPnl` from `R_m` (+ bounded `I_m` fronting) into `freeCapital`, and syncs margins. -/
def settleAndRefreshLeg (dexData mktData pflData : Ptr) (slotIdx curSlot : UInt64)
    (allowBankrupt : Bool := true) : SolanaM UInt64 := do
  let lp := legPtrAt pflData slotIdx
  let side ← Leg.get_side lp
  let rawB ← Leg.get_rawBasis lp
  let mut posPnl ← Leg.get_posPnl lp
  let mut shortfall : UInt64 := 0

  if side != SIDE_FLAT && rawB > 0 then
    let kSide ← loadU64 mktData (if side == SIDE_LONG then Market.kLongOff else Market.kShortOff)
    let entryK ← Leg.get_entryK lp
    if kSide > entryK then
      let rawGain ← mulDiv64Sat rawB (kSide - entryK) (POS_SCALE * K_SCALE)
      posPnl ← creditSatGain mktData posPnl rawGain
    else if entryK > kSide then
      let loss ← mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
      let (pp', sf') ← settleFirewallLoss dexData mktData pflData lp posPnl loss allowBankrupt
      if sf' > 0 then
        if (← Market.get_status mktData) == STATUS_ACTIVE &&
           (← Market.get_buffer mktData) == 0 then
          Market.set_status mktData STATUS_WINDDOWN
      posPnl := pp'
      shortfall := sf'
    Leg.set_entryK lp kSide

  posPnl ← realizeWinnerPnl dexData mktData pflData posPnl

  Leg.set_posPnl lp posPnl
  syncLegMargins mktData pflData slotIdx curSlot
  return shortfall

/-- Apply optional `execPrice` spread transfer directly between Long & Short `capital`.
    Preserves `C_tot` identically and allows external CLOB/AMM/matcher CPIs with real spreads!
    - `clampSpread = true` (`mode = 0`, `mode = 2/3`, or `limitPrice == 0` matcher closes):
      enforces `|execPrice - markP| <= imBps - mmBps` (preserves IM→MM sandwich safety).
    - `clampSpread = false` (bilateral signed `mode = 1` closes & limit-guarded `TradeWithMatcher` closes):
      allows users to reprice and exit OI immediately at the real price during oracle catch-up ramps! -/
def applyExecSpread (mData fLData fSData : Ptr) (qty execPrice : UInt64)
    (clampSpread : Bool := true) : SolanaM Unit := do
  if execPrice == 0 then return ()
  let markP ← Market.get_markPrice mData
  if execPrice == markP then return ()
  let diff := if execPrice > markP then execPrice - markP else markP - execPrice
  if clampSpread then
    let imBps ← Market.get_imBps mData
    let mmBps ← Market.get_mmBps mData
    let maxSlip ← mulDiv64 markP (imBps - mmBps) BPS_DEN
    SolanaM.require (diff <= maxSlip) PErr.execPriceClamp
  let spread ← mulDiv64Ceil qty diff POS_SCALE
  if spread > 0 then
    if execPrice > markP then
      let cL ← PortfolioHeader.get_capital fLData
      SolanaM.require (cL >= spread) PErr.insufficientFunds
      PortfolioHeader.set_capital fLData (cL - spread)
      let _ ← PortfolioHeader.add_capital fSData spread
    else
      let cS ← PortfolioHeader.get_capital fSData
      SolanaM.require (cS >= spread) PErr.insufficientFunds
      PortfolioHeader.set_capital fSData (cS - spread)
      let _ ← PortfolioHeader.add_capital fLData spread

/-- Route 100% of `totalFee` (already debited from `totalCapital`) directly to `m.rewardAccrued`
    (`DexOff.totalRewards`) — shared identically by `mode = 0` and `mode = 2/3`!
    Zero trade fees ever route to `Market.insurance` or the DEX; 100% 4-bucket conserved (`C + I + R + F = V`)! -/
def creditTradeFee (dData mData : Ptr) (totalFee : UInt64) : SolanaM Unit := do
  let _ ← Dex.sub_totalCapital dData totalFee
  let _ ← Market.add_rewardAccrued mData totalFee
  let _ ← Dex.add_totalRewards dData totalFee

/-- Credit `rawAdd` rawBasis to `slotIdx` on `targetSide` (initializing `side`, `entryK`, and
    incrementing `activeLegs` if currently `SIDE_FLAT`) and resync leg margins. -/
def creditLegRaw (mData fData : Ptr) (slotIdx : UInt64) (targetSide : UInt8)
    (rawAdd curSlot : UInt64) : SolanaM Unit := do
  let lp := legPtrAt fData slotIdx
  let curSide ← Leg.get_side lp
  if curSide == SIDE_FLAT then
    Leg.set_side lp targetSide
    Leg.set_entryK lp (← loadU64 mData (if targetSide == SIDE_LONG then Market.kLongOff else Market.kShortOff))
    let _ ← Market.add_activeLegs mData 1
  let _ ← Leg.add_rawBasis lp rawAdd
  syncLegMargins mData fData slotIdx curSlot

/-- Debit `rawSub` rawBasis from `slotIdx` (flattening `side := SIDE_FLAT` and decrementing
    `activeLegs` when `rawBasis` hits 0) and resync leg margins. -/
def debitLegRaw (mData fData : Ptr) (slotIdx : UInt64) (rawSub curSlot : UInt64) : SolanaM Unit := do
  let lp := legPtrAt fData slotIdx
  let rRem := (← Leg.get_rawBasis lp) - rawSub
  Leg.set_rawBasis lp rRem
  if rRem == 0 then
    Leg.set_side lp SIDE_FLAT
    let _ ← Market.sub_activeLegs mData 1
  syncLegMargins mData fData slotIdx curSlot

/-- Floor effective close cap & proportional rawBasis reduction with exact full-close snap (`red := rLeg` on `qty == cap`).
    Guarantees `qty <= cap`, `0 < red <= rLeg`, and `qty * rMktSide <= red * oiSide` (`adl' >= adl`). -/
def sideCapAndRedU64 (oiSide rMktSide rLeg qty : UInt64) : SolanaM UInt64 := do
  SolanaM.require (qty <= oiSide && rLeg > 0 && rMktSide > 0) PErr.invalidParams
  let cap ←
    if oiSide == rMktSide then pure (if rLeg < oiSide then rLeg else oiSide)
    else do let q ← mulDiv64 rLeg oiSide rMktSide; pure (if q < oiSide then q else oiSide)
  SolanaM.require (qty <= cap) PErr.invalidParams
  let red0 ← proportionalRawRedU64 qty rLeg rMktSide oiSide
  let red := if qty == cap then rLeg else red0
  SolanaM.require (red > 0 && rLeg >= red && rMktSide >= red) PErr.invalidParams
  return red

/-- Shared bilateral OI + rawBasis + derived-ADL reduction for `tradeCore` (`mode = 1`).
    When `requirePosRemEff = true` and one side closes in full leaving the counterparty with
    a 0-cap residual (`legCloseCap rem' oi' rMkt' == 0`), auto-clears that dead residual in
    the same instruction (Op 13 ACTIVE-path accounting) so `freeLegIfEmpty` frees the slot (#237). -/
def bilateralReduceCore (mData fLData fSData : Ptr) (slotL slotS qty redL redS curSlot : UInt64)
    (requirePosRemEff : Bool) : SolanaM Unit := do
  let oiL ← Market.get_oiLong mData
  let oiS ← Market.get_oiShort mData
  let rMktL ← Market.get_rawBasisLong mData
  let rMktS ← Market.get_rawBasisShort mData
  SolanaM.require (qty <= oiL && qty <= oiS && redL > 0 && redS > 0 &&
                   rMktL >= redL && rMktS >= redS) PErr.invalidParams
  let lpL := legPtrAt fLData slotL
  let lpS := legPtrAt fSData slotS
  let rLegL ← Leg.get_rawBasis lpL
  let rLegS ← Leg.get_rawBasis lpS
  SolanaM.require (rLegL >= redL && rLegS >= redS && rMktL >= rLegL && rMktS >= rLegS) PErr.invalidParams
  let oiL' := oiL - qty
  let oiS' := oiS - qty
  let rMktL0 := rMktL - redL
  let rMktS0 := rMktS - redS
  SolanaM.require (oiL' <= rMktL0 && oiS' <= rMktS0) PErr.invalidParams
  let rLegL' := rLegL - redL
  let rLegS' := rLegS - redS
  let redL' ←
    if requirePosRemEff && rLegL' > 0 then
      let capL ← legCloseCap rLegL' oiL' rMktL0
      if rLegS' > 0 then
        SolanaM.require (capL > 0) PErr.invalidParams
        pure redL
      else if capL == 0 then
        pure rLegL
      else
        pure redL
    else
      pure redL
  let redS' ←
    if requirePosRemEff && rLegS' > 0 then
      let capS ← legCloseCap rLegS' oiS' rMktS0
      if rLegL' > 0 then
        SolanaM.require (capS > 0) PErr.invalidParams
        pure redS
      else if capS == 0 then
        pure rLegS
      else
        pure redS
    else
      pure redS
  let rMktL' := rMktL - redL'
  let rMktS' := rMktS - redS'
  SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
  let adlL' ← deriveAdlU64 oiL' rMktL'
  let adlS' ← deriveAdlU64 oiS' rMktS'
  Market.set_oiLong mData oiL'
  Market.set_oiShort mData oiS'
  Market.set_rawBasisLong mData rMktL'
  Market.set_rawBasisShort mData rMktS'
  Market.set_adlLong mData adlL'
  Market.set_adlShort mData adlS'
  debitLegRaw mData fLData slotL redL' curSlot
  debitLegRaw mData fSData slotS redS' curSlot

/-- Shared core bilateral trade execution (used identically by `Trade` and CPI-Out `TradeWithMatcher`).
    Takes 5 pointer args (`argsPtr` = `[mktKeyPtr:u64, mode:u64, qty:u64, execPrice:u64]`) so both
    paths share 100% identical conservation, `maxMoveBps` spread clamping, fee splitting, and margin checks. -/
@[noinline] def tradeCore (dData mData fLData fSData argsPtr : Ptr) : SolanaM Unit := do
  let mktKeyPtr      ← TradeArgs.get_mktKey argsPtr
  let mode           ← TradeArgs.get_mode argsPtr
  let allowWideClose ← TradeArgs.get_allowWideClose argsPtr
  let qty            ← TradeArgs.get_qty argsPtr
  let execPrice      ← TradeArgs.get_execPrice argsPtr
  let freshCtx       ← TradeArgs.get_freshCtx argsPtr
  SolanaM.require (qty > 0) PErr.invalidParams

  let st ← Market.get_status mData
  let curSlot ← getClockSlot
  let mid ← Market.get_marketId mData

  if mode == 0 then
    -- Open / Increase bilateral trade (allowed on any active market, including after a buffer-covered bankruptcy!)
    SolanaM.require (st == STATUS_ACTIVE) PErr.invalidStatus
    checkOracleFresh mData curSlot

    let slotL ← findOrAllocLegSlot fLData mktKeyPtr mid
    let slotS ← findOrAllocLegSlot fSData mktKeyPtr mid
    let lpL := legPtrAt fLData slotL
    let lpS := legPtrAt fSData slotS
    let sL ← Leg.get_side lpL
    let sS ← Leg.get_side lpS
    SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG)  PErr.invalidSide
    SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide

    let _ ← settleAndRefreshLeg dData mData fLData slotL curSlot false
    let _ ← settleAndRefreshLeg dData mData fSData slotS curSlot false
    applyExecSpread mData fLData fSData qty execPrice

    let oiL ← Market.get_oiLong mData
    let oiS ← Market.get_oiShort mData
    let rL  ← Market.get_rawBasisLong mData
    let rS  ← Market.get_rawBasisShort mData
    let maxOi ← Market.get_maxOi mData
    let oiL' ← checkedAdd64 oiL qty
    let oiS' ← checkedAdd64 oiS qty
    SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
    let markP ← Market.get_markPrice mData
    let maxOi' := if oiL' > oiS' then oiL' else oiS'
    let openNot ← mulDiv64Ceil maxOi' markP POS_SCALE
    SolanaM.require (openNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded

    let rawAddL ← postAdlRawAddU64 qty oiL rL
    let rawAddS ← postAdlRawAddU64 qty oiS rS
    let rL' ← checkedAdd64 rL rawAddL
    let rS' ← checkedAdd64 rS rawAddS
    SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
    let adlL' ← deriveAdlU64 oiL' rL'
    let adlS' ← deriveAdlU64 oiS' rS'
    let newRawL ← checkedAdd64 (← Leg.get_rawBasis lpL) rawAddL
    let newRawS ← checkedAdd64 (← Leg.get_rawBasis lpS) rawAddS
    SolanaM.require ((← legCloseCap newRawL oiL' rL') > 0 &&
                     (← legCloseCap newRawS oiS' rS') > 0) PErr.invalidParams

    let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps mData)
    if fee > 0 then
      let cL ← PortfolioHeader.get_capital fLData
      let cS ← PortfolioHeader.get_capital fSData
      SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
      PortfolioHeader.set_capital fLData (cL - fee)
      PortfolioHeader.set_capital fSData (cS - fee)
      creditTradeFee dData mData (← checkedAdd64 fee fee)
      updatePremiumEwma mData qty execPrice markP maxOi'

    Market.set_oiLong mData oiL'
    Market.set_oiShort mData oiS'
    Market.set_rawBasisLong mData  rL'
    Market.set_rawBasisShort mData rS'
    Market.set_adlLong mData  adlL'
    Market.set_adlShort mData adlS'

    creditLegRaw mData fLData slotL SIDE_LONG  rawAddL curSlot
    creditLegRaw mData fSData slotS SIDE_SHORT rawAddS curSlot

    -- Enforce same-slot post-oracle freshness, full per-leg `lockedMm >= cachedMm`, and `totalCap >= totalIm`!
    requirePortfolioIm fLData freshCtx curSlot
    requirePortfolioIm fSData freshCtx curSlot
  else if mode == 1 then
    -- Mode 1: Bilateral risk-reducing close (works in Active & WindDown, post-ADL proportional,
    -- AND even if the oracle is stale! Pure OI reduction never creates new risk, so consenting
    -- Long & Short can always voluntarily trade out at the real price without killing the market!)
    SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus

    let slotL ← findLegLoop fLData mid 0
    let slotS ← findLegLoop fSData mid 0
    SolanaM.require (slotL < MAX_LEGS && slotS < MAX_LEGS) PErr.legNotFound
    let lpL := legPtrAt fLData slotL
    let lpS := legPtrAt fSData slotS
    Leg.require_market (lpL) mktKeyPtr PErr.marketMismatch
    Leg.require_market (lpS) mktKeyPtr PErr.marketMismatch
    SolanaM.require ((← Leg.get_side lpL) == SIDE_LONG && (← Leg.get_side lpS) == SIDE_SHORT) PErr.invalidSide

    let _ ← settleAndRefreshLeg dData mData fLData slotL curSlot false
    let _ ← settleAndRefreshLeg dData mData fSData slotS curSlot false

    let oiL ← Market.get_oiLong mData
    let oiS ← Market.get_oiShort mData
    let rLegL ← Leg.get_rawBasis lpL
    let rLegS ← Leg.get_rawBasis lpS
    let rMktL ← Market.get_rawBasisLong mData
    let rMktS ← Market.get_rawBasisShort mData
    let redL ← sideCapAndRedU64 oiL rMktL rLegL qty
    let redS ← sideCapAndRedU64 oiS rMktS rLegS qty

    -- Reduce bilateral OI/rawBasis & release freed `lockedMm` back to `freeCapital` FIRST, THEN apply
    -- spread strictly from `freeCapital` (so spread payment on `mode = 1` NEVER touches any other leg's `lockedMm` firewall!).
    bilateralReduceCore mData fLData fSData slotL slotS qty redL redS curSlot true
    -- Mode 1 reduce: `fL` is SELLING to close its Long and `fS` is BUYING to close its Short!
    --   * Ask (`execPrice > markP`): buyer `fS` pays spread to seller `fL`
    --   * Bid (`execPrice < markP`): seller `fL` pays spread to buyer `fS`
    -- Unclamped when `allowWideClose != 0` (bilateral signed `Trade` or explicit `limitPrice > 0`
    -- matcher close): lets users trade out OI immediately at the real price during outage ramps!
    applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
    let markP ← Market.get_markPrice mData
    if execPrice != 0 && execPrice != markP then
      if execPrice > markP then
        requirePortfolioIm fSData freshCtx curSlot
      else
        requirePortfolioIm fLData freshCtx curSlot
    freeLegIfEmpty fLData slotL
    freeLegIfEmpty fSData slotS
  else if mode == 2 || mode == 3 then
    -- Mode 2 (Long→Long) / Mode 3 (Short→Short): Position Hand-Off (`pflL` seller → `pflS` buyer).
    -- Leaves `oiLong`, `oiShort`, `rawBasisLong`, `rawBasisShort`, `adlLong`, `adlShort` BIT-FOR-BIT INVARIANT!
    -- Charges buyer `tradeFeeBps` (closing zero-fee hand-off bypass while keeping seller close 0-fee!).
    SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
    if st == STATUS_ACTIVE then checkOracleFresh mData curSlot
    let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
    let oiSide ← loadU64 mData (if mode == 2 then Market.oiLongOff else Market.oiShortOff)
    let rMktSide ← loadU64 mData (if mode == 2 then Market.rawBasisLongOff else Market.rawBasisShortOff)
    SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams

    let slotSell ← findLegLoop fLData mid 0
    SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
    let lpSell := legPtrAt fLData slotSell
    Leg.require_market (lpSell) mktKeyPtr PErr.marketMismatch
    SolanaM.require ((← Leg.get_side lpSell) == targetSide) PErr.invalidSide

    let slotBuy ← findOrAllocLegSlot fSData mktKeyPtr mid
    let lpBuy := legPtrAt fSData slotBuy
    let sBuy ← Leg.get_side lpBuy
    SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide

    let _ ← settleAndRefreshLeg dData mData fLData slotSell curSlot false
    let _ ← settleAndRefreshLeg dData mData fSData slotBuy  curSlot false

    let rSell ← Leg.get_rawBasis lpSell
    let rawXfer ← sideCapAndRedU64 oiSide rMktSide rSell qty

    -- Reduce seller & release freed `lockedMm` to seller's `freeCapital` BEFORE spread transfer!
    let rSell' := rSell - rawXfer
    if rSell' > 0 then
      SolanaM.require ((← legCloseCap rSell' oiSide rMktSide) > 0) PErr.invalidParams
    debitLegRaw mData fLData slotSell rawXfer curSlot

    if mode == 2 then
      applyExecSpread mData fSData fLData qty execPrice
    else
      applyExecSpread mData fLData fSData qty execPrice

    -- Charge opening buyer (`fSData`) `tradeFeeBps` from `freeCapital` (closes zero-fee hand-off bypass!).
    let markP ← Market.get_markPrice mData
    let fee ← computeMarginReq qty markP (← Market.get_tradeFeeBps mData)
    if fee > 0 then
      let cBuy ← PortfolioHeader.get_capital fSData
      SolanaM.require (cBuy >= fee) PErr.insufficientFunds
      PortfolioHeader.set_capital fSData (cBuy - fee)
      creditTradeFee dData mData fee
      updatePremiumEwma mData qty execPrice markP oiSide

    creditLegRaw mData fSData slotBuy targetSide rawXfer curSlot

    -- Buyer MUST satisfy full fresh/locked IM!
    requirePortfolioIm fSData freshCtx curSlot
    -- If seller paid an `execPrice` spread, seller MUST satisfy full fresh/locked IM on remaining open legs
    -- (prevents stripping IM buffer below `totalIm` via partial hand-offs while keeping full close `totalIm = 0` always open!).
    if execPrice != 0 && execPrice != markP then
      let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
      if sellerPaid then
        requirePortfolioIm fLData freshCtx curSlot
    freeLegIfEmpty fLData slotSell
  else
    SolanaM.fail PErr.invalidParams

/-- Exact effective close-out quantity for `pflData`'s leg on `mid` if it holds `targetSide`:
    returns `0` if flat/absent/opposite side, else `min oiSide (floor(rLeg * oiSide / rawSide))`
    matching `tradeCore`'s `capL`/`capS`/`capSell` (full close snaps `red := rLeg` cleanly with `adl' >= adl`)! -/
def legCloseCapU64 (mData pflData : Ptr) (mid : UInt64) (targetSide : UInt8) : SolanaM UInt64 := do
  let slot ← findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return 0
  let lp := legPtrAt pflData slot
  if (← Leg.get_side lp) != targetSide then return 0
  let rLeg ← Leg.get_rawBasis lp
  if rLeg == 0 then return 0
  let oiSide  ← loadU64 mData (if targetSide == SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
  let rawSide ← loadU64 mData (if targetSide == SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)
  if oiSide == 0 || rawSide == 0 then return 0
  if oiSide == rawSide then return (if rLeg < oiSide then rLeg else oiSide)
  let q ← mulDiv64 rLeg oiSide rawSide
  return (if q < oiSide then q else oiSide)

/-- Mode 4 (`Trade` & `TradeWithMatcher`): Atomic Auto-Netted Buy/Sell + Position Flip!
    `fBuyer` buys `qty` from `fSeller` at `execPrice` regardless of either side's existing position
    (supports Open, Partial/Full Reduce against ANY counterparty, AND Long↔Short Atomic Flip!):
      1. `cBoth = min(qty, min(closeB, closeS))` -> `tradeCore(mode=1, fSeller, fBuyer, cBoth)`
      2. Remaining opposite leg on either side -> `tradeCore(mode=2/3, ...)` (OI-invariant hand-off!)
      3. Any remaining net quantity -> `tradeCore(mode=0, fBuyer, fSeller, rem2)` (fresh OI!)
    Every sub-step invokes the exact same verified `tradeCore` with identical spread direction
    (`applyExecSpread mData fBuyer fSeller`), preserving 5-bucket conservation `C+I+R+S+F=V`,
    per-market isolation, WindDown safety, and cross-margin IM/MM bounds! -/
@[noinline] def tradeNettedCore (dData mData fBuyer fSeller argsPtr : Ptr) : SolanaM Unit := do
  let mktKeyPtr      ← TradeArgs.get_mktKey argsPtr
  let allowWideClose ← TradeArgs.get_allowWideClose argsPtr
  let qty            ← TradeArgs.get_qty argsPtr
  let execPrice      ← TradeArgs.get_execPrice argsPtr
  let freshCtx       ← TradeArgs.get_freshCtx argsPtr
  SolanaM.require (qty > 0) PErr.invalidParams
  let mid ← Market.get_marketId mData
  let closeB ← legCloseCapU64 mData fBuyer  mid SIDE_SHORT
  let closeS ← legCloseCapU64 mData fSeller mid SIDE_LONG
  let minCS  := if closeB < closeS then closeB else closeS
  let cBoth  := if qty < minCS then qty else minCS
  let subArgs ← stackAlloc TradeArgs.size
  TradeArgs.set_mktKey subArgs mktKeyPtr
  TradeArgs.set_execPrice subArgs execPrice
  TradeArgs.set_freshCtx subArgs freshCtx
  if cBoth > 0 then
    TradeArgs.set_mode subArgs 1
    TradeArgs.set_allowWideClose subArgs allowWideClose
    TradeArgs.set_qty subArgs cBoth
    tradeCore dData mData fSeller fBuyer subArgs
  let rem1 := qty - cBoth
  let mut rem2 := rem1
  if rem1 > 0 then
    let remS ← legCloseCapU64 mData fSeller mid SIDE_LONG
    let remB ← legCloseCapU64 mData fBuyer  mid SIDE_SHORT
    if remS > 0 then
      let cHo := if rem1 < remS then rem1 else remS
      TradeArgs.set_mode subArgs 2
      TradeArgs.set_qty subArgs cHo
      tradeCore dData mData fSeller fBuyer subArgs
      rem2 := rem1 - cHo
    else if remB > 0 then
      let cHo := if rem1 < remB then rem1 else remB
      TradeArgs.set_mode subArgs 3
      TradeArgs.set_qty subArgs cHo
      tradeCore dData mData fBuyer fSeller subArgs
      rem2 := rem1 - cHo
  if rem2 > 0 then
    TradeArgs.set_mode subArgs 0
    TradeArgs.set_qty subArgs rem2
    tradeCore dData mData fBuyer fSeller subArgs

end Percolator.Core.Kernels
