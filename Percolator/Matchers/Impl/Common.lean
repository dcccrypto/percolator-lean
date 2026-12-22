import LeanSVM.Svm.Decl
import Percolator.Layout
import Percolator.Matcher
import Percolator.LimitMatcher
import Percolator.OracleAmmMatcher

/-!
# Percolator.Matchers.Impl.Common

Shared execution wrappers and byte-level readback views over the REAL compiled companion
matcher programs (`Percolator.Matcher`, `Percolator.LimitMatcher`, `Percolator.OracleAmmMatcher`).

All three companion matchers are zero-custody, zero-CPI programs: they never invoke external
programs and only mutate their own program-owned context account (`ctx`).
Zero transitive imports of `Percolator.Core.*`.
-/
namespace Percolator.Matchers.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator

/-! ### Direct Execution Wrappers on REAL Compiled Matcher Dispatchers -/

abbrev runMatcher (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.Matcher.dispatch ms sg ix

abbrev matcherOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.Matcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev runLimitMatcher (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.LimitMatcher.dispatch ms sg ix

abbrev limitMatcherOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.LimitMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev runOracleAmm (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.OracleAmmMatcher.dispatch ms sg ix

abbrev oracleAmmOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.OracleAmmMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

/-- All writable transaction accounts are rent-funded (non-zero lamports) so `commitTx`
    preserves live accounts rather than garbage-collecting zero-lamport accounts. -/
abbrev Live (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

/-! ### Shared `MatcherReturn` Header & Quote-Slot Views -/

structure MatcherReturnView where
  magic  : UInt32
  status : UInt32
  seq    : UInt64
  deriving DecidableEq, Repr

def readMatcherReturn (b : ByteArray) : MatcherReturnView where
  magic  := byteArrayReadU32 b 0
  status := byteArrayReadU32 b 4
  seq    := byteArrayReadU64 b 8

def readQuotePrice (b : ByteArray) (j : Nat) : UInt64 :=
  byteArrayReadU64 b (16 + j * 16)

def readQuoteQty (b : ByteArray) (j : Nat) : UInt64 :=
  byteArrayReadU64 b (16 + j * 16 + 8)

/-! ### `Percolator.Matcher` (`PropCtx`, 272 B) View -/

structure PropCtxView where
  ret           : MatcherReturnView
  owner         : Pubkey
  halfSpreadBps : UInt64
  impactBps     : UInt64
  maxFillQty    : UInt64
  paused        : UInt8
  allowedCount  : UInt8
  deriving DecidableEq, Repr

def readPropCtx (b : ByteArray) : PropCtxView where
  ret           := readMatcherReturn b
  owner         := byteArrayReadPubkey b Matcher.PropOff.owner.toNat
  halfSpreadBps := byteArrayReadU64 b Matcher.PropOff.halfSpreadBps.toNat
  impactBps     := byteArrayReadU64 b Matcher.PropOff.impactBps.toNat
  maxFillQty    := byteArrayReadU64 b Matcher.PropOff.maxFillQty.toNat
  paused        := byteArrayRead b Matcher.PropOff.paused.toNat
  allowedCount  := byteArrayRead b Matcher.PropOff.allowedCount.toNat

def readPropAllowed (b : ByteArray) (i : Nat) : UInt64 :=
  byteArrayReadU64 b (Matcher.PropOff.allowedMarkets.toNat + i * 8)

/-! ### `Percolator.LimitMatcher` (`LimitBookCtx`, 896 B) Views -/

structure LimitBookView where
  ret            : MatcherReturnView
  owner          : Pubkey
  percolatorProg : Pubkey
  dex            : Pubkey
  paused         : UInt8
  deriving DecidableEq, Repr

def readLimitBook (b : ByteArray) : LimitBookView where
  ret            := readMatcherReturn b
  owner          := byteArrayReadPubkey b LimitMatcher.BookOff.owner.toNat
  percolatorProg := byteArrayReadPubkey b LimitMatcher.BookOff.percolatorProg.toNat
  dex            := byteArrayReadPubkey b LimitMatcher.BookOff.dex.toNat
  paused         := byteArrayRead b LimitMatcher.BookOff.paused.toNat

structure OrderSlotView where
  active       : UInt8
  orderType    : UInt8
  makerIsBuy   : UInt8
  flags        : UInt8
  ocoLink      : UInt8
  marketId     : UInt64
  limitPrice   : UInt64
  triggerPrice : UInt64
  remainingQty : UInt64
  expirySlot   : UInt64
  paramA       : UInt64
  lastFillSlot : UInt64
  deriving DecidableEq, Repr

def readOrderSlot (b : ByteArray) (slot : Nat) : OrderSlotView :=
  let base := LimitMatcher.BookOff.ordersBase.toNat + slot * LimitMatcher.BookOff.orderStride.toNat
  { active       := byteArrayRead b (base + LimitMatcher.OrdOff.active.toNat)
    orderType    := byteArrayRead b (base + LimitMatcher.OrdOff.orderType.toNat)
    makerIsBuy   := byteArrayRead b (base + LimitMatcher.OrdOff.makerIsBuy.toNat)
    flags        := byteArrayRead b (base + LimitMatcher.OrdOff.flags.toNat)
    ocoLink      := byteArrayRead b (base + LimitMatcher.OrdOff.ocoLink.toNat)
    marketId     := byteArrayReadU64 b (base + LimitMatcher.OrdOff.marketId.toNat)
    limitPrice   := byteArrayReadU64 b (base + LimitMatcher.OrdOff.limitPrice.toNat)
    triggerPrice := byteArrayReadU64 b (base + LimitMatcher.OrdOff.triggerPrice.toNat)
    remainingQty := byteArrayReadU64 b (base + LimitMatcher.OrdOff.remainingQty.toNat)
    expirySlot   := byteArrayReadU64 b (base + LimitMatcher.OrdOff.expirySlot.toNat)
    paramA       := byteArrayReadU64 b (base + LimitMatcher.OrdOff.paramA.toNat)
    lastFillSlot := byteArrayReadU64 b (base + LimitMatcher.OrdOff.lastFillSlot.toNat) }

def sysvarIxPubkey : Pubkey :=
  ⟨LimitMatcher.SYSVAR_IX_W0, LimitMatcher.SYSVAR_IX_W1,
   LimitMatcher.SYSVAR_IX_W2, LimitMatcher.SYSVAR_IX_W3⟩

/-! ### `Percolator.OracleAmmMatcher` (`OracleAmmCtx`, 1856 B) Views -/

structure AmmCtxView where
  ret             : MatcherReturnView
  lpPfl           : Pubkey
  dex             : Pubkey
  baseSpreadBps   : UInt64
  reduceSpreadBps : UInt64
  maxSkewBps      : UInt64
  paused          : UInt8
  allowedCount    : UInt8
  crossBetaBps    : UInt16
  confMultBps     : UInt64
  maxUtilBps      : UInt64
  percolatorProg  : Pubkey
  cooldownSlots   : UInt64
  startSlot       : UInt64
  exitRequestSlot : UInt64
  exitUnlockSlot  : UInt64
  cumActiveSlots  : UInt64
  lastRewardSlot  : UInt64
  deriving DecidableEq, Repr

def readAmmCtx (b : ByteArray) : AmmCtxView where
  ret             := readMatcherReturn b
  lpPfl           := byteArrayReadPubkey b OracleAmmMatcher.AmmOff.lpPfl.toNat
  dex             := byteArrayReadPubkey b OracleAmmMatcher.AmmOff.dex.toNat
  baseSpreadBps   := byteArrayReadU64 b OracleAmmMatcher.AmmOff.baseSpreadBps.toNat
  reduceSpreadBps := byteArrayReadU64 b OracleAmmMatcher.AmmOff.reduceSpreadBps.toNat
  maxSkewBps      := byteArrayReadU64 b OracleAmmMatcher.AmmOff.maxSkewBps.toNat
  paused          := byteArrayRead b OracleAmmMatcher.AmmOff.paused.toNat
  allowedCount    := byteArrayRead b OracleAmmMatcher.AmmOff.allowedCount.toNat
  crossBetaBps    := byteArrayReadU16 b OracleAmmMatcher.AmmOff.crossBetaBps.toNat
  confMultBps     := byteArrayReadU64 b OracleAmmMatcher.AmmOff.confMultBps.toNat
  maxUtilBps      := byteArrayReadU64 b OracleAmmMatcher.AmmOff.maxUtilBps.toNat
  percolatorProg  := byteArrayReadPubkey b OracleAmmMatcher.AmmOff.percolatorProg.toNat
  cooldownSlots   := byteArrayReadU64 b OracleAmmMatcher.AmmOff.cooldownSlots.toNat
  startSlot       := byteArrayReadU64 b OracleAmmMatcher.AmmOff.startSlot.toNat
  exitRequestSlot := byteArrayReadU64 b OracleAmmMatcher.AmmOff.exitRequestSlot.toNat
  exitUnlockSlot  := byteArrayReadU64 b OracleAmmMatcher.AmmOff.exitUnlockSlot.toNat
  cumActiveSlots  := byteArrayReadU64 b OracleAmmMatcher.AmmOff.cumActiveSlots.toNat
  lastRewardSlot  := byteArrayReadU64 b OracleAmmMatcher.AmmOff.lastRewardSlot.toNat

def readAmmAllowed (b : ByteArray) (i : Nat) : UInt64 :=
  byteArrayReadU64 b (OracleAmmMatcher.AmmOff.allowedMarkets.toNat + i * 8)

structure AmmSlotView where
  feedType    : UInt8
  flags       : UInt8
  imBps       : UInt16
  maxInvQty   : UInt64
  maxFillQty  : UInt64
  maxFeedAge  : UInt64
  maxConfBps  : UInt64
  feedAccount : Pubkey
  feedOwner   : Pubkey
  feedId      : Pubkey
  minMm       : UInt64
  deriving DecidableEq, Repr

def readAmmSlot (b : ByteArray) (slot : Nat) : AmmSlotView :=
  let base := OracleAmmMatcher.AmmOff.slotsBase.toNat + slot * OracleAmmMatcher.AmmOff.slotStride.toNat
  { feedType    := byteArrayRead b (base + OracleAmmMatcher.AmmSlotOff.feedType.toNat)
    flags       := byteArrayRead b (base + OracleAmmMatcher.AmmSlotOff.flags.toNat)
    imBps       := byteArrayReadU16 b (base + OracleAmmMatcher.AmmSlotOff.imBps.toNat)
    maxInvQty   := byteArrayReadU64 b (base + OracleAmmMatcher.AmmSlotOff.maxInvQty.toNat)
    maxFillQty  := byteArrayReadU64 b (base + OracleAmmMatcher.AmmSlotOff.maxFillQty.toNat)
    maxFeedAge  := byteArrayReadU64 b (base + OracleAmmMatcher.AmmSlotOff.maxFeedAge.toNat)
    maxConfBps  := byteArrayReadU64 b (base + OracleAmmMatcher.AmmSlotOff.maxConfBps.toNat)
    feedAccount := byteArrayReadPubkey b (base + OracleAmmMatcher.AmmSlotOff.feedAccount.toNat)
    feedOwner   := byteArrayReadPubkey b (base + OracleAmmMatcher.AmmSlotOff.feedOwner.toNat)
    feedId      := byteArrayReadPubkey b (base + OracleAmmMatcher.AmmSlotOff.feedId.toNat)
    minMm       := byteArrayReadU64 b (base + OracleAmmMatcher.AmmSlotOff.minMm.toNat) }

def readAmmSlotMaxFill (b : ByteArray) (slot : Nat) : UInt64 :=
  (readAmmSlot b slot).maxFillQty

def readAmmSlotFeedAccount (b : ByteArray) (slot : Nat) : Pubkey :=
  (readAmmSlot b slot).feedAccount

def readAmmSlotFeedOwner (b : ByteArray) (slot : Nat) : Pubkey :=
  (readAmmSlot b slot).feedOwner

structure PflLegView where
  active          : UInt8
  side            : UInt8
  bankruptMark    : UInt8
  postOracle      : UInt8
  marketId        : UInt64
  rawBasis        : UInt64
  lastRefreshSlot : UInt64
  deriving DecidableEq, Repr

def readPflLeg (b : ByteArray) (slot : Nat) : PflLegView :=
  let base := PflOff.headerSize.toNat + slot * PflOff.legStride.toNat
  { active          := byteArrayRead b (base + LegOff.active.toNat)
    side            := byteArrayRead b (base + LegOff.side.toNat)
    bankruptMark    := byteArrayRead b (base + LegOff.bankruptMark.toNat)
    postOracle      := byteArrayRead b (base + LegOff.postOracle.toNat)
    marketId        := byteArrayReadU64 b (base + LegOff.marketId.toNat)
    rawBasis        := byteArrayReadU64 b (base + LegOff.rawBasis.toNat)
    lastRefreshSlot := byteArrayReadU64 b (base + LegOff.lastRefreshSlot.toNat) }

def findPflLegIdxLoop (b : ByteArray) (mid : UInt64) : Nat → Nat
  | i =>
    if h : i < MAX_LEGS.toNat then
      let leg := readPflLeg b i
      if leg.active ≠ 0 && leg.marketId == mid then i
      else findPflLegIdxLoop b mid (i + 1)
    else MAX_LEGS.toNat
termination_by i => MAX_LEGS.toNat - i

def findPflLegIdx (b : ByteArray) (mid : UInt64) : Nat :=
  findPflLegIdxLoop b mid 0

/-- Decoded freshness & header validity of a pinned oracle feed account (`allowStale = false`)
    across all 4 supported formats (`FEED_CUSTOM`, `FEED_PYTH_V2`, `FEED_CHAINLINK`, `FEED_SWITCHBOARD`). -/
def FeedFreshOk (feedData : ByteArray) (feedType : UInt8) (pinFid : Bool) (expectedFid : Pubkey)
    (maxAge curSlot curTs : UInt64) : Prop :=
  if feedType = OracleAdapter.FEED_CUSTOM then
    OracleAdapter.FeedOff.size.toNat ≤ feedData.size ∧
    byteArrayReadU32 feedData OracleAdapter.FeedOff.magic.toNat = OracleAdapter.MAGIC_FEED ∧
    let pubSlot := byteArrayReadU64 feedData OracleAdapter.FeedOff.publishSlot.toNat
    pubSlot ≤ curSlot ∧ curSlot - pubSlot ≤ maxAge
  else if feedType = OracleAdapter.FEED_PYTH_V2 then
    OracleAdapter.PythOff.minSize.toNat ≤ feedData.size ∧
    byteArrayReadU64 feedData 0 = OracleAdapter.DISC_PYTH_V2 ∧
    byteArrayRead feedData OracleAdapter.PythOff.verLevel.toNat = 1 ∧
    (pinFid = true → byteArrayReadPubkey feedData OracleAdapter.PythOff.feedId.toNat = expectedFid) ∧
    let pubTime := byteArrayReadU64 feedData OracleAdapter.PythOff.publishTime.toNat
    let postSlot := byteArrayReadU64 feedData OracleAdapter.PythOff.postedSlot.toNat
    pubTime >>> 63 = 0 ∧ curTs >>> 63 = 0 ∧
    ((pubTime ≤ curTs ∧ curTs - pubTime ≤ maxAge) ∨
     (curTs < pubTime ∧ pubTime - curTs ≤ 30)) ∧
    postSlot ≤ curSlot
  else if feedType = OracleAdapter.FEED_CHAINLINK then
    OracleAdapter.ChainlinkOff.headerTotal.toNat + OracleAdapter.ChainlinkOff.entrySize.toNat ≤ feedData.size ∧
    byteArrayReadU64 feedData 0 = OracleAdapter.DISC_CHAINLINK ∧
    byteArrayRead feedData OracleAdapter.ChainlinkOff.version.toNat = 2 ∧
    let roundId := (byteArrayReadU32 feedData OracleAdapter.ChainlinkOff.latestRoundId.toNat).toUInt64
    let liveLen := (byteArrayReadU32 feedData OracleAdapter.ChainlinkOff.liveLength.toNat).toUInt64
    let liveCur := (byteArrayReadU32 feedData OracleAdapter.ChainlinkOff.liveCursor.toNat).toUInt64
    0 < roundId ∧ 0 < liveLen ∧
    let idx := (liveCur + liveLen - 1) % liveLen
    let entryOff := OracleAdapter.ChainlinkOff.headerTotal + idx * OracleAdapter.ChainlinkOff.entrySize
    entryOff.toNat + OracleAdapter.ChainlinkOff.entrySize.toNat ≤ feedData.size ∧
    let slot := byteArrayReadU64 feedData (entryOff.toNat + OracleAdapter.ChainlinkOff.entrySlot.toNat)
    slot ≤ curSlot ∧ curSlot - slot ≤ maxAge
  else if feedType = OracleAdapter.FEED_SWITCHBOARD then
    OracleAdapter.SwitchboardOff.minSize.toNat ≤ feedData.size ∧
    byteArrayReadU64 feedData 0 = OracleAdapter.DISC_SWITCHBOARD ∧
    1 ≤ byteArrayRead feedData OracleAdapter.SwitchboardOff.numSamples.toNat ∧
    let resSlot := byteArrayReadU64 feedData OracleAdapter.SwitchboardOff.resSlot.toNat
    0 < resSlot ∧ resSlot ≤ curSlot ∧ curSlot - resSlot ≤ maxAge
  else False

/-- Pure arithmetic mirror of `OracleAdapter.divU128By64` (state-independent). -/
def divU128By64Pure (hi lo denom : UInt64) : Option UInt64 :=
  match OracleAdapter.divU128By64 hi lo denom { mem := fun _ => 0 } with
  | .ok q _ => some q
  | .err _ _ => none

/-- Pure arithmetic mirror of `OracleAdapter.divU128By64Ceil`. -/
def divU128By64CeilPure (hi lo denom : UInt64) : Option UInt64 :=
  match divU128By64Pure hi lo denom with
  | none => none
  | some q =>
    if q * denom == lo then some q
    else if q != 0xFFFFFFFFFFFFFFFF then some (q + 1)
    else none

/-- Pure arithmetic mirror of `OracleAdapter.scaleU64ToE6`. -/
def scaleU64ToE6Pure (val negExp : UInt64) : Option UInt64 :=
  if negExp ≤ 18 then
    if negExp == 6 then some val
    else if negExp > 6 then some (val / OracleAdapter.pow10Loop 1 (negExp - 6))
    else
      let mult := OracleAdapter.pow10Loop 1 (6 - negExp)
      let res := val * mult
      if res / mult == val then some res else none
  else none

/-- Pure arithmetic mirror of `OracleAdapter.scaleU64ToE6Ceil`. -/
def scaleU64ToE6CeilPure (val negExp : UInt64) : Option UInt64 :=
  if negExp ≤ 18 then
    if negExp > 6 then
      let div := OracleAdapter.pow10Loop 1 (negExp - 6)
      some (val / div + (if val % div != 0 then 1 else 0))
    else scaleU64ToE6Pure val negExp
  else none

/-- Pure arithmetic mirror of `OracleAdapter.scaleU128ToE6`. -/
def scaleU128ToE6Pure (hi lo dec : UInt64) : Option UInt64 :=
  if dec ≤ 18 then
    if dec ≥ 6 then
      if dec == 6 then if hi == 0 then some lo else none
      else divU128By64Pure hi lo (OracleAdapter.pow10Loop 1 (dec - 6))
    else if hi == 0 then scaleU64ToE6Pure lo dec else none
  else none

/-- Pure deterministic byte-level decoder of `(feedP, feedC)` from a pinned oracle feed account
    across all 4 supported formats (`FEED_CUSTOM`, `FEED_PYTH_V2`, `FEED_CHAINLINK`,
    `FEED_SWITCHBOARD`), binding `feedP` and `feedC` directly to `feedData`. -/
def decodeFeedQuote (feedData : ByteArray) (feedType : UInt8) : Option (UInt64 × UInt64) :=
  if feedType = OracleAdapter.FEED_CUSTOM then
    some (byteArrayReadU64 feedData OracleAdapter.FeedOff.price.toNat,
          byteArrayReadU64 feedData OracleAdapter.FeedOff.conf.toNat)
  else if feedType = OracleAdapter.FEED_PYTH_V2 then
    let rawPrice := byteArrayReadU64 feedData OracleAdapter.PythOff.price.toNat
    let rawConf := byteArrayReadU64 feedData OracleAdapter.PythOff.conf.toNat
    let rawExpo := byteArrayReadU32 feedData OracleAdapter.PythOff.expo.toNat
    if rawPrice > 0 && (rawPrice >>> 63) == 0 then
      if (rawExpo &&& 0x80000000) != 0 then
        let negExp := (0 - rawExpo).toUInt64
        match scaleU64ToE6Pure rawPrice negExp, scaleU64ToE6CeilPure rawConf negExp with
        | some pE6, some cE6 => some (pE6, cE6)
        | _, _ => none
      else
        let posExp := rawExpo.toUInt64
        if posExp ≤ 6 then
          let mult := OracleAdapter.pow10Loop 1 (posExp + 6)
          let pE6 := rawPrice * mult
          let cE6 := rawConf * mult
          if pE6 / mult == rawPrice && (rawConf == 0 || cE6 / mult == rawConf) then
            some (pE6, cE6)
          else none
        else none
    else none
  else if feedType = OracleAdapter.FEED_CHAINLINK then
    let dec := (byteArrayRead feedData OracleAdapter.ChainlinkOff.decimals.toNat).toUInt64
    let liveLen := (byteArrayReadU32 feedData OracleAdapter.ChainlinkOff.liveLength.toNat).toUInt64
    let liveCur := (byteArrayReadU32 feedData OracleAdapter.ChainlinkOff.liveCursor.toNat).toUInt64
    if liveLen > 0 then
      let idx := (liveCur + liveLen - 1) % liveLen
      let entryOff := OracleAdapter.ChainlinkOff.headerTotal + idx * OracleAdapter.ChainlinkOff.entrySize
      let ansLo := byteArrayReadU64 feedData (entryOff.toNat + OracleAdapter.ChainlinkOff.entryAnswerLo.toNat)
      let ansHi := byteArrayReadU64 feedData (entryOff.toNat + OracleAdapter.ChainlinkOff.entryAnswerHi.toNat)
      if (ansHi >>> 63) == 0 && (ansHi != 0 || ansLo != 0) then
        match scaleU128ToE6Pure ansHi ansLo dec with
        | some pE6 => some (pE6, 0)
        | none => none
      else none
    else none
  else if feedType = OracleAdapter.FEED_SWITCHBOARD then
    let valLo := byteArrayReadU64 feedData OracleAdapter.SwitchboardOff.resValLo.toNat
    let valHi := byteArrayReadU64 feedData OracleAdapter.SwitchboardOff.resValHi.toNat
    let stdLo := byteArrayReadU64 feedData OracleAdapter.SwitchboardOff.resStdLo.toNat
    let stdHi := byteArrayReadU64 feedData OracleAdapter.SwitchboardOff.resStdHi.toNat
    if (valHi >>> 63) == 0 && (valHi != 0 || valLo != 0) && (stdHi >>> 63) == 0 then
      match divU128By64Pure valHi valLo OracleAdapter.SwitchboardOff.scaleToE6,
            divU128By64CeilPure stdHi stdLo OracleAdapter.SwitchboardOff.scaleToE6 with
      | some pE6, some cE6 => some (pE6, cE6)
      | _, _ => none
    else none
  else none

end Percolator.Matchers.Impl
