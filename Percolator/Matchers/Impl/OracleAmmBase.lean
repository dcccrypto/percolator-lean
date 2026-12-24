import LeanSVM.Math
import Percolator.Layout
import Percolator.OracleAdapter

/-!
# Percolator.Matchers.Impl.OracleAmmBase

Error codes, constants, zero-copy layout and runtime helpers of the oracle AMM matcher, shared by
the declarative handlers in `Percolator.Matchers.Impl.OracleAmmDsl`, the `InitOracleAmm` handler in
`Percolator.OracleAmmMatcher` and the reference bodies used by the proofs.
-/


namespace Percolator.OracleAmmMatcher

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Percolator.OracleAdapter

namespace AErr
  def paused          : UInt64 := 600
  def marketMismatch  : UInt64 := 601
  def invCapExceeded  : UInt64 := 602
  def utilCapExceeded : UInt64 := 603
  def oracleDiverged  : UInt64 := 604
  def badPortfolio    : UInt64 := 605
  def stalePortfolio  : UInt64 := 606
  def exitAlreadyPending : UInt64 := 607
  def exitNotPending     : UInt64 := 608
  def imCapExceeded      : UInt64 := 609
end AErr

/-- `volEwmaBps` is stored at `x100_000` sub-bps scale in its `u32` (max `10_000 * 100_000 < 2^32`). -/
def VOL_SUB_SCALE : UInt64 := 100_000
def FLOW_ZERO : UInt64 := 1_000_000
def FLOW_MAX  : UInt64 := 2_000_000
def MAX_AMM_COOLDOWN : UInt64 := 1_512_000 -- ~7d at 400ms/slot (pre-set exit / pause cooldown cap)

/-- Saturating `UInt64` addition (monotonic reward counters never wrap). -/
@[inline] def ammSatAdd64 (a b : UInt64) : UInt64 :=
  if a <= 0xFFFFFFFFFFFFFFFF - b then a + b else 0xFFFFFFFFFFFFFFFF

/-! Exact 1,792-byte zero-copy multi-market EV+ `OracleAmmCtx` layout (8-byte aligned, zero AMM owner!). -/
namespace AmmOff
  def size              : UInt64 := 1856 -- 384 + 8 * 184
  def magic             : UInt64 := 0    -- u32 ("MRET")
  def status            : UInt64 := 4    -- u32 (0 = ok)
  def seq               : UInt64 := 8    -- u64
  def quotesBase        : UInt64 := 16   -- 1 × 16B `(execPrice:u64, fillQty:u64)` (`k == 1` enforced!)
  def lpPfl             : UInt64 := 80   -- Pubkey (32B IMMUTABLE pinned LP Portfolio, blocks Op 22 binding hijack!)
  def dex               : UInt64 := 112  -- Pubkey (32B IMMUTABLE `Dex` from `mkt_0.dex`, blocks cross-DEX id collision)
  def baseSpreadBps     : UInt64 := 144  -- u64 (half-spread when increasing AMM inventory)
  def reduceSpreadBps   : UInt64 := 152  -- u64 (tighter spread when reducing AMM inventory)
  def maxSkewBps        : UInt64 := 160  -- u64 (max Avellaneda-Stoikov skew)
  def paused            : UInt64 := 168  -- u8  (0 = live, 1 = inventory-increasing fills paused)
  def allowedCount      : UInt64 := 169  -- u8  (1..8, IMMUTABLE pinned market count!)
  def crossBetaBps      : UInt64 := 170  -- u16 (max cross-asset skew/discount, maxSkew + crossBeta <= base + reduce!)
  def toxicFlowMaxBps   : UInt64 := 172  -- u16 (max Glosten-Milgrom VPIN + vol additive surcharge)
  def basisSurchargeBps : UInt64 := 174  -- u16 (multiplier in bps on |markP - feedP|/feedP lag)
  def allowedMarkets    : UInt64 := 176  -- 8 × u64 (IMMUTABLE pinned marketIds!)
  def impactBps         : UInt64 := 240  -- u64 (linear impact at |postInv| == maxInvQty)
  def confMultBps       : UInt64 := 248  -- u64 (oracle confidence multiplier in bps, e.g. 20000 = 2.0x)
  def maxUtilBps        : UInt64 := 256  -- u64 (total portfolio notional/equity cap in bps, 0 = off)
  def quadImpactBps     : UInt64 := 264  -- u16 (quadratic GLFT tail impact at |postInv| == maxInvQty)
  def volMultBps        : UInt64 := 266  -- u16 (realized-vol EWMA multiplier in bps)
  def ewmaDecaySlots    : UInt64 := 268  -- u16 (slot decay horizon for vol & toxic-flow EWMAs, 0 = off)
  -- bytes 270..271: pad
  def percolatorProg    : UInt64 := 272  -- Pubkey (32B IMMUTABLE pinned Percolator program ID for `lpPfl.owner`!)
  def cooldownSlots     : UInt64 := 304  -- u64 (IMMUTABLE pre-set exit/pause cooldown in slots, 0 = instant)
  def startSlot         : UInt64 := 312  -- u64 (slot quoting started, set at Init, reset on `CancelAmmExit`)
  def exitRequestSlot   : UInt64 := 320  -- u64 (slot `lpPfl.owner` requested exit, 0 = active, else counters frozen)
  def exitUnlockSlot    : UInt64 := 328  -- u64 (`exitRequestSlot + cooldownSlots`, opens fail `paused` from then on)
  def totalFillCount    : UInt64 := 336  -- u64 (saturating count of authenticated fills while active)
  def totalVolumeQty    : UInt64 := 344  -- u64 (saturating cumulative authenticated fill qty while active)
  def totalVolumeNotional : UInt64 := 352 -- u64 (saturating cumulative authenticated notional while active)
  def cumActiveSlots    : UInt64 := 360  -- u64 (saturating active quoting slots accrued across authenticated fills)
  def lastRewardSlot    : UInt64 := 368  -- u64 (slot of last reward counter update)
  def minEquity         : UInt64 := 376  -- u64 (SMALLEST `lpPfl` equity observed, never grows)
  def slotsBase         : UInt64 := 384  -- 8 × 184B per-market `AmmSlotOff` table
  def slotStride        : UInt64 := 184
end AmmOff

namespace AmmSlotOff
  def feedType       : UInt64 := 0   -- u8  (0=Custom, 1=PythV2, 2=Chainlink, 3=Switchboard, IMMUTABLE)
  def flags          : UInt64 := 1   -- u8  (bit 0 = pinFeedId, IMMUTABLE)
  def corrGroup      : UInt64 := 2   -- u8  (0 = independent, 1..255 = correlated beta group, IMMUTABLE)
  -- byte 3: pad
  def tradeFeeBps    : UInt64 := 4   -- u16 (IMMUTABLE, read automatically from on-chain `Market.tradeFeeBps` at Init!)
  def imBps          : UInt64 := 6   -- u16 (IMMUTABLE, read from birth-frozen on-chain `Market.imBps` at Init, #59)
  def maxInvQty      : UInt64 := 8   -- u64 (per-market hard cap on |netInv|)
  def maxFillQty     : UInt64 := 16  -- u64 (per-market max fill per tx)
  def maxFeedAge     : UInt64 := 24  -- u64 (slots for Custom/CL/SB, seconds for PythV2, IMMUTABLE)
  def maxConfBps     : UInt64 := 32  -- u64 (max oracle conf/price bps, IMMUTABLE)
  def feedAccount    : UInt64 := 40  -- Pubkey (32B IMMUTABLE pinned oracle feed account)
  def feedOwner      : UInt64 := 72  -- Pubkey (32B IMMUTABLE pinned oracle feed owner)
  def feedId         : UInt64 := 104 -- [u8, 32] optional IMMUTABLE pinned Pyth feed_id
  -- Adaptive EV+ state (40 B, updated strictly from pinned feeds & authenticated `lpPfl` inventory delta!)
  def lastFeedPrice  : UInt64 := 136 -- u64 (previous live oracle price for realized-vol EWMA)
  def lastQuoteSlot  : UInt64 := 144 -- u64 (slot of previous quote for linear slot decay)
  def volEwmaBps     : UInt64 := 152 -- u32 (decayed realized-vol EWMA in sub-bps, `bps * VOL_SUB_SCALE`, ≤ 10^9)
  def flowEwmaBiased : UInt64 := 156 -- u32 (signed Glosten-Milgrom flow EWMA biased by FLOW_ZERO = 1_000_000)
  def lastAmmInv     : UInt64 := 160 -- u64 (last observed real `lpPfl` rawBasis on this market — anti-spoof VPIN!)
  def lastAmmSide    : UInt64 := 168 -- u8  (last observed real `lpPfl` side on this market, bytes 169..175 pad)
  def minMm          : UInt64 := 176 -- u64 (IMMUTABLE, read from birth-frozen on-chain `Market.minMm` at Init, #59)
end AmmSlotOff


/-! ### Runtime Helpers & 4 Minimal Instructions -/

/-- Cryptographically verify that `adpAcc` is a genuine adminless single-leg `OracleAdapter`
    whose exact Solana PDA `SHA-256("orac" || adpAcc.key || pdaBump || adpAcc.owner || "ProgramDerivedAddress")`
    matches `mkt.oracleAuth` (via `LeanSVM.sysSha256`)!
    Closes fake-owner `DISC_PYTH_V2` spoofing & wrong-asset Pyth feed binding on `InitOracleAmm`!
    Rejects adapters whose mark differs from the raw feed: `FLAG_HAS_QUOTE`, hybrid after-hours
    (`FLAG_HYBRID_AH`, #375) and EWMA (`ewmaAlphaBps != 0`), since open-vault exits require
    `markPrice == feedP` (#372). -/
@[noinline] def verifyOracleAdapterPda (adpAcc : AccountView) (mData : Ptr) : SolanaM Unit := do
  SolanaM.require (validAdapterSize (← AccountView.dataLen adpAcc)) Err.invalidAccountData
  let aData := AccountView.dataPtr adpAcc
  SolanaM.require ((← loadU32 aData AdpOff.magic) == MAGIC_ADAPTER) PErr.invalidMagic
  SolanaM.require (((← loadU8 aData AdpOff.flags) &&& (FLAG_HAS_QUOTE ||| FLAG_HYBRID_AH)) == 0) OErr.feedMismatch
  SolanaM.require ((← loadU64 aData AdpOff.ewmaAlphaBps) == 0) OErr.feedMismatch
  let pdaBump ← loadU8 aData AdpOff.pdaBump
  -- Compute exact 32-byte Solana PDA via `sol_sha256` over 5 slices:
  -- ["orac"(4B), adpAcc.key(32B), pdaBump(1B), adpAcc.owner(32B), "ProgramDerivedAddress"(21B)]
  let buf ← stackAlloc 144
  storeU32 buf 0  TAG_ORAC_AUTH
  storeU8  buf 4  pdaBump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf
  storeU64 vec 8  4
  storeU64 vec 16 (AccountView.keyPtr adpAcc)
  storeU64 vec 24 32
  storeU64 vec 32 (buf + 4)
  storeU64 vec 40 1
  storeU64 vec 48 (AccountView.ownerPtr adpAcc)
  storeU64 vec 56 32
  storeU64 vec 64 (buf + 8)
  storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr (mData + MktOff.oracleAuth)) OErr.feedMismatch

/-- Scan `lpPfl`'s 8 legs to find the active leg slot on `mid` (`MAX_LEGS` if absent). -/
def findPflLegSlotLoop (fData mid idx : UInt64) : SolanaM UInt64 := do
  if h : idx < MAX_LEGS then
    let lp := fData + PflOff.headerSize + idx * PflOff.legStride
    if (← loadU8 lp LegOff.active) != 0 && (← loadU64 lp LegOff.marketId) == mid then
      return idx
    findPflLegSlotLoop fData mid (idx + 1)
  else
    return MAX_LEGS
termination_by (MAX_LEGS.toNat - idx.toNat)
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Scan `OracleAmmCtx.allowedMarkets[0..count-1]` for `mid` (`MAX_LEGS` if absent). -/
def findAmmMarketSlotLoop (d mid idx count : UInt64) : SolanaM UInt64 := do
  if h : idx < count then
    if (← loadU64 d (AmmOff.allowedMarkets + idx * 8)) == mid then
      return idx
    findAmmMarketSlotLoop d mid (idx + 1) count
  else
    return MAX_LEGS
termination_by (count.toNat - idx.toNat)
decreasing_by
  have hlt : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    have hBound := count.toNat_lt
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Sum `LegOff.lockedMm` for `targetSide` across all OTHER markets in `corrGroup` on `lpPfl`
    (zero extra accounts! Uses `LegOff.lockedMm` which is already denominated in quote USD!). -/
def sumCorrGroupMmSideLoop (d fData : Ptr) (mSlot nAllowed : UInt64) (grp targetSide : UInt8)
    (idx acc : UInt64) : SolanaM UInt64 := do
  if h : idx < nAllowed then
    let mut nextAcc := acc
    if idx != mSlot then
      let sPtr := d + AmmOff.slotsBase + idx * AmmOff.slotStride
      if (← loadU8 sPtr AmmSlotOff.corrGroup) == grp then
        let othMid ← loadU64 d (AmmOff.allowedMarkets + idx * 8)
        let pflSlot ← findPflLegSlotLoop fData othMid 0
        if pflSlot < MAX_LEGS then
          let lp := fData + PflOff.headerSize + pflSlot * PflOff.legStride
          if (← loadU8 lp LegOff.side) == targetSide then
            let lmm ← loadU64 lp LegOff.lockedMm
            nextAcc ← checkedAdd64 acc lmm
    sumCorrGroupMmSideLoop d fData mSlot nAllowed grp targetSide (idx + 1) nextAcc
  else
    return acc
termination_by (nAllowed.toNat - idx.toNat)
decreasing_by
  have hlt : idx.toNat < nAllowed.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    have hBound := nAllowed.toNat_lt
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Reject duplicate `marketId` entries across slots `0..idx-1` during `InitOracleAmm`. -/
def checkNoDupMarketLoop (d mid j idx : UInt64) : SolanaM Unit := do
  if h : j < idx then
    SolanaM.require ((← loadU64 d (AmmOff.allowedMarkets + j * 8)) != mid) PErr.invalidParams
    checkNoDupMarketLoop d mid (j + 1) idx
termination_by (idx.toNat - j.toNat)
decreasing_by
  have hlt : j.toNat < idx.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (j + 1).toNat = j.toNat + 1 := by
    have hBound := idx.toNat_lt
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Pure authenticated taker-flow magnitude derived strictly from `lpPfl`'s on-chain inventory transition
    `(prevSide, prevInv) -> (curSide, curInv)`. Any spoofed direct `Op 2` call with 0 real fill has
    `prevSide == curSide && prevInv == curInv` and returns exact `0`! -/
@[inline] def ammAuthFlowMag (prevSide curSide : UInt8) (prevInv curInv : UInt64) : UInt64 :=
  if prevSide == curSide && prevInv == curInv then 0
  else if prevSide == SIDE_LONG && curSide == SIDE_LONG then
    if curInv < prevInv then prevInv - curInv else curInv - prevInv
  else if prevSide == SIDE_SHORT && curSide == SIDE_SHORT then
    if curInv > prevInv then curInv - prevInv else prevInv - curInv
  else if curSide == SIDE_SHORT then
    if prevSide == SIDE_LONG then
      if prevInv <= 0xFFFFFFFFFFFFFFFF - curInv then prevInv + curInv else 0xFFFFFFFFFFFFFFFF
    else curInv
  else if curSide == SIDE_LONG then
    if prevSide == SIDE_SHORT then
      if prevInv <= 0xFFFFFFFFFFFFFFFF - curInv then prevInv + curInv else 0xFFFFFFFFFFFFFFFF
    else curInv
  else
    if prevSide == SIDE_LONG || prevSide == SIDE_SHORT then prevInv else 0

/-- Pure authenticated taker-flow direction (`true` = takers bought from AMM, `false` = takers sold). -/
@[inline] def ammAuthFlowIsBuy (prevSide curSide : UInt8) (prevInv curInv : UInt64) : Bool :=
  if prevSide == curSide && prevInv == curInv then false
  else if prevSide == SIDE_LONG && curSide == SIDE_LONG then curInv < prevInv
  else if prevSide == SIDE_SHORT && curSide == SIDE_SHORT then curInv > prevInv
  else if curSide == SIDE_SHORT then true
  else if curSide == SIDE_LONG then false
  else prevSide == SIDE_LONG

/-- Initialize `nMkts` (`1..8`) immutable per-market feed, `corrGroup`, `tradeFeeBps` (read directly
    from Percolator-owned `mkt_i`!) & cap slots in `InitOracleAmm`, cryptographically pinning each
    slot's `(feedType, feedAccount, feedOwner, feedId)` to the market's live `OracleAdapter` PDA!
    Accounts from `curAcc`: triples `(feed_i, mkt_i, adp_i)` for `i = 0..nMkts-1`. -/
def initAmmMarketsLoop (d ixPtr percProgKey : Ptr) (curAcc : AccountView) (idx nMkts : UInt64) : SolanaM Unit := do
  if h : idx < nMkts then
    SolanaM.require ((← rawLoadU8 curAcc) == ABI.nonDupMarker) PErr.aliasedAccounts
    let mktAcc ← AccountView.nextCursor curAcc
    SolanaM.require ((← rawLoadU8 mktAcc) == ABI.nonDupMarker) PErr.aliasedAccounts
    let adpAcc ← AccountView.nextCursor mktAcc
    SolanaM.require ((← rawLoadU8 adpAcc) == ABI.nonDupMarker) PErr.aliasedAccounts
    let descPtr    := ixPtr + 64 + idx * 80
    let feedType   ← loadU8  descPtr 0
    let flags      ← loadU8  descPtr 1
    let corrGroup  ← loadU8  descPtr 2
    let marketId   ← loadU64 descPtr 8
    let maxInvQty  ← loadU64 descPtr 16
    let maxFillQty ← loadU64 descPtr 24
    let maxFeedAge ← loadU64 descPtr 32
    let maxConfBps ← loadU64 descPtr 40
    SolanaM.require (feedType <= FEED_SWITCHBOARD) OErr.badFeedFormat
    SolanaM.require (marketId > 0 && maxInvQty > 0 && maxFillQty > 0 &&
                     maxFeedAge >= 1 && maxFeedAge <= 300 && maxConfBps <= 500) PErr.invalidParams
    -- Verify genuine Percolator `mkt_i` & read its IMMUTABLE `tradeFeeBps` automatically!
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr mktAcc) percProgKey) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen mktAcc) == MktOff.size) Err.invalidAccountData
    let mData := AccountView.dataPtr mktAcc
    SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
    SolanaM.require ((← loadU64 mData MktOff.marketId) == marketId) AErr.marketMismatch
    if idx == 0 then
      pubkeyCopy (d + AmmOff.dex) (mData + MktOff.dex)
    else
      SolanaM.require (← pubkeyEq (mData + MktOff.dex) (d + AmmOff.dex)) PErr.dexMismatch
    let mktTradeFee ← loadU64 mData MktOff.tradeFeeBps
    -- Issue #59: pin the market's birth-frozen `imBps` and `minMm` floor so risk-increasing fills are capped
    -- in the IM terms Core settles (`syncLegMargins`: `max(linearIm, minMm)` per active leg).
    let mktImBps ← loadU64 mData MktOff.imBps
    let mktMinMm ← loadU64 mData MktOff.minMm
    SolanaM.require (mktTradeFee <= 1_000 && mktImBps <= BPS_DEN) PErr.invalidParams

    -- Cryptographically pin `(feed_i, feedType, feedOwner, feedId)` to `mkt_i.oracleAuth` via `adp_i` PDA!
    verifyOracleAdapterPda adpAcc mData
    let aData := AccountView.dataPtr adpAcc
    SolanaM.require (← pubkeyEq (aData + AdpOff.percProg) percProgKey) OErr.progMismatch
    SolanaM.require (← pubkeyEq (aData + AdpOff.market) (AccountView.keyPtr mktAcc)) AErr.marketMismatch
    SolanaM.require (feedType == (← loadU8 aData AdpOff.feedType)) OErr.feedMismatch
    SolanaM.require (← pubkeyEq (AccountView.keyPtr curAcc) (aData + AdpOff.feedAccount)) OErr.feedMismatch
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr curAcc) (aData + AdpOff.feedOwner)) OErr.feedMismatch
    SolanaM.require ((← AccountView.lamports curAcc) != 0) Err.accountNotRentExempt
    let adpFlags ← loadU8 aData AdpOff.flags
    if (adpFlags &&& FLAG_PIN_FID) != 0 then
      SolanaM.require ((flags &&& 1) != 0) OErr.badFeedId
      SolanaM.require (← pubkeyEq (descPtr + 48) (aData + AdpOff.feedId)) OErr.badFeedId

    checkNoDupMarketLoop d marketId 0 idx
    storeU64 d (AmmOff.allowedMarkets + idx * 8) marketId
    let sPtr := d + AmmOff.slotsBase + idx * AmmOff.slotStride
    storeU8  sPtr AmmSlotOff.feedType    feedType
    storeU8  sPtr AmmSlotOff.flags       (flags &&& 1)
    storeU8  sPtr AmmSlotOff.corrGroup   corrGroup
    storeU16 sPtr AmmSlotOff.tradeFeeBps mktTradeFee.toUInt16
    storeU16 sPtr AmmSlotOff.imBps       mktImBps.toUInt16
    storeU64 sPtr AmmSlotOff.minMm       mktMinMm
    storeU64 sPtr AmmSlotOff.maxInvQty   maxInvQty
    storeU64 sPtr AmmSlotOff.maxFillQty  maxFillQty
    storeU64 sPtr AmmSlotOff.maxFeedAge  maxFeedAge
    storeU64 sPtr AmmSlotOff.maxConfBps  maxConfBps
    pubkeyCopy (sPtr + AmmSlotOff.feedAccount) (AccountView.keyPtr curAcc)
    pubkeyCopy (sPtr + AmmSlotOff.feedOwner)   (AccountView.ownerPtr curAcc)
    if (flags &&& 1) != 0 then
      pubkeyCopy (sPtr + AmmSlotOff.feedId) (descPtr + 48)
    storeU32 sPtr AmmSlotOff.flowEwmaBiased FLOW_ZERO.toUInt32
    -- F-05 / C-6: seed `lastFeedPrice` from the oracle-synced `mkt_i.markPrice` (the feed account may not be
    -- parseable at Init) so Trade #1/#2 never see `prevP == 0`.
    storeU64 sPtr AmmSlotOff.lastFeedPrice (← loadU64 mData MktOff.markPrice)
    let nextAcc ← if idx + 1 < nMkts then AccountView.nextCursor adpAcc else pure 0
    initAmmMarketsLoop d ixPtr percProgKey nextAcc (idx + 1) nMkts
termination_by (nMkts.toNat - idx.toNat)
decreasing_by
  have hlt : idx.toNat < nMkts.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    have hBound := nMkts.toNat_lt
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

def ammPubkeyIsZero (p : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 p 0
  let w1 ← loadU64 p 8
  let w2 ← loadU64 p 16
  let w3 ← loadU64 p 24
  return (w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0)

/-- Optional trailing `u64` ix field: `ix[off..off+8)` when `ix.len >= minLen`, else `0` (backward-compatible). -/
@[inline] def ammOptIxU64 (ix : LeanSVM.ByteSlice) (minLen off : UInt64) : SolanaM UInt64 :=
  if ix.len >= minLen then loadU64 ix.ptr off else pure 0

/-- Seed `minEquity := capital + totalLockedMm` when `lpPflAcc` is already an initialized Percolator `Portfolio`. -/
@[noinline] def seedAmmMinEquity (d : Ptr) (lpPflAcc percProg : AccountView) : SolanaM Unit := do
  if (← pubkeyEq (AccountView.ownerPtr lpPflAcc) (AccountView.keyPtr percProg)) &&
     (← AccountView.dataLen lpPflAcc) == PflOff.size then
    let fData := AccountView.dataPtr lpPflAcc
    if (← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO then
      let eq := ammSatAdd64 (← loadU64 fData PflOff.capital) (← loadU64 fData PflOff.totalLockedMm)
      storeU64 d AmmOff.minEquity eq

/-- External-reward counters: tracks the SMALLEST `lpPfl` equity ever observed (`minEquity`, never grows), and
    — strictly for authenticated real fills (`authMag > 0`) while no exit is pending — the fill count, volume
    qty, notional and active slots. Writes ONLY offsets `336..384`, disjoint from `magic`/`status`/`seq`/
    `quotesBase`/`slotsBase`. -/
@[noinline] def updateAmmRewardCounters (d : Ptr) (authMag feedP lpEquity curSlot : UInt64) : SolanaM Unit := do
  if lpEquity > 0 then
    let oldMin ← loadU64 d AmmOff.minEquity
    if oldMin == 0 || lpEquity < oldMin then storeU64 d AmmOff.minEquity lpEquity
  if authMag > 0 then
    if (← loadU64 d AmmOff.exitRequestSlot) == 0 then
      let oldFills ← loadU64 d AmmOff.totalFillCount
      let oldVol   ← loadU64 d AmmOff.totalVolumeQty
      let oldNot   ← loadU64 d AmmOff.totalVolumeNotional
      let oldSlots ← loadU64 d AmmOff.cumActiveSlots
      let lastRew  ← loadU64 d AmmOff.lastRewardSlot
      let notional ← mulDiv64 authMag feedP POS_SCALE
      let dtRew := if curSlot > lastRew then curSlot - lastRew else 0
      storeU64 d AmmOff.totalFillCount (ammSatAdd64 oldFills 1)
      storeU64 d AmmOff.totalVolumeQty (ammSatAdd64 oldVol authMag)
      storeU64 d AmmOff.totalVolumeNotional (ammSatAdd64 oldNot notional)
      storeU64 d AmmOff.cumActiveSlots (ammSatAdd64 oldSlots dtRew)
      storeU64 d AmmOff.lastRewardSlot curSlot

/-- Pre-set exit cooldown gate: once an exit was requested, inventory-increasing quotes fail `paused`
    from `exitUnlockSlot` on. -/
@[noinline] def requireAmmExitOpen (d : Ptr) (curSlot : UInt64) : SolanaM Unit := do
  let exitReq ← loadU64 d AmmOff.exitRequestSlot
  if exitReq != 0 then
    let exitUnl ← loadU64 d AmmOff.exitUnlockSlot
    SolanaM.require (curSlot < exitUnl) AErr.paused

/-- Issue #59 ENTRY cap for risk-increasing fills. `lpIm`, `imBps` and `minMm` are the LP Portfolio's `totalIm`
    and the slot's pinned `Market.imBps` / `Market.minMm`, all read at quote entry. The IM this fill adds is
    charged as Core settles it (`syncLegMargins`): `max(linearIm, minMm)`, where `linearIm` is the fill notional at
    `refNotP = max(markP, feedP)` times `imBps`, both rounded up. `lpIm + addIm` must stay `<= lpEquity / 10`.
    `PercolatorVault.WithdrawVault` exits at `totalIm <= equity / 5`. Never called for inventory-reducing fills. -/
@[noinline] def requireAmmImEntryCap (lpIm imBps minMm fillQty refNotP lpEquity : UInt64) : SolanaM Unit := do
  let fillNot ← mulDiv64Ceil fillQty refNotP POS_SCALE
  let linIm ← mulDiv64Ceil fillNot imBps BPS_DEN
  let postIm ← checkedAdd64 lpIm (if linIm < minMm then minMm else linIm)
  SolanaM.require (postIm <= lpEquity / 10) AErr.imCapExceeded

/-- Legacy `ewmaDecaySlots == 0` AMMs: persist ONLY `lastAmmInv`/`lastAmmSide` on an authenticated fill
    (`authMag > 0`), so reward counters accrue once per real inventory change (the `decay > 0` branch of the
    quote body persists them together with the vol/flow state). -/
@[noinline] def persistAmmInvLegacy (sPtr : Ptr) (decaySlots authMag ammInv : UInt64) (ammSide : UInt8) :
    SolanaM Unit := do
  if decaySlots == 0 && authMag > 0 then
    storeU64 sPtr AmmSlotOff.lastAmmInv  ammInv
    storeU8  sPtr AmmSlotOff.lastAmmSide ammSide

end Percolator.OracleAmmMatcher
