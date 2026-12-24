import LeanSVM.Math
import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.TransactionHandler
import Percolator.Oracle.Records
import Percolator.Records
import Percolator.Oracle.Impl.Feed
import Percolator.Layout
import Percolator.Oracle.Impl.Formats

/-!
# Percolator.Oracle.Impl.Ewma

`ewma_oracle.so` layout, constants and the three opcode handlers on the `LeanSVM.Svm` declarative
DSL. Static account guards are `Query` programs. Every write to `EwmaOracleCfg` state is the
commit of a `VerifiedPostStage`, run after an imperative prefix (clock, feed parser, PDA hash,
CPI).
-/

set_option autoImplicit false

namespace Percolator.EwmaOracle

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Svm.Decl
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslPostStage LeanSVM.Verify.DslBranch LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslIxSysvar (queryU16)
open Percolator
open Percolator.OracleAdapter
open Percolator.Oracle

/-! ### Constants, Modes, State Enum & Error Codes -/

def MAGIC_EWMA_ORACLE : UInt32 := 0x4F415745 -- "EWAO"

def MODE_AFTER_HOURS : UInt8 := 0
def MODE_TERMINAL    : UInt8 := 1

def STATE_LIVE       : UInt8 := 0
def STATE_SETTLING   : UInt8 := 1
def STATE_TERMINATED : UInt8 := 2

def FLAG_PIN_LIVE_FID   : UInt8 := 1
def FLAG_PIN_SETTLE_FID : UInt8 := 2

/-- "ewma", the first signer seed. -/
def TAG_EWMA_AUTH : UInt32 := 0x616D7765

def MAX_MARK_HORIZON_SLOTS : UInt64 := 10_000_000 -- ~46 days at 400ms/slot (overflow-free birth check!)

namespace EErr
  def terminated      : UInt64 := 700
  def alreadySettling : UInt64 := 701
  def notExpired      : UInt64 := 702
  def badSettlePrice  : UInt64 := 703
  def badFeeBudget    : UInt64 := 704
  def badPda          : UInt64 := 705
  def notTerminalMode : UInt64 := 706
end EErr

/-! ### Pure Step & Birth-Check Specifications (shared by runtime & formal proofs!) -/

/-- Exact integer EV≤0 birth-check predicate (zero overflow in `UInt64` when
    `maxMoveBps ≤ BPS_DEN`, `maxFundBps ≤ MAX_FUND_8H_BPS`, `decaySlots ≤ 65535`,
    `irrecFeeBps ≤ BPS_DEN`, `markHorizonSlots ≤ MAX_MARK_HORIZON_SLOTS`):
    `2 * max(maxFundBps, maxMoveBps) * decaySlots * (markHorizonSlots + 72_000)
       ≤ irrecFeeBps * 72_000 * markHorizonSlots`. -/
@[inline] def evBudgetOkU64
    (maxMoveBps maxFundBps decaySlots irrecFeeBps markHorizonSlots : UInt64) : Bool :=
  let effRate := if maxFundBps > maxMoveBps then maxFundBps else maxMoveBps
  let lhs := 2 * effRate * decaySlots * (markHorizonSlots + SLOTS_PER_8H)
  let rhs := irrecFeeBps * SLOTS_PER_8H * markHorizonSlots
  lhs <= rhs

/-- Pure clamp-safe monotonic step from `curMark` toward `target` bounded by `maxStep`
    (with instant snap when `isEmpty = true`). -/
@[inline] def computeSettleStepU64
    (curMark target maxStep : UInt64) (isEmpty : Bool) : UInt64 :=
  if isEmpty then target
  else if target >= curMark then
    let d := target - curMark
    let s := if d < maxStep then d else maxStep
    curMark + s
  else
    let d := curMark - target
    let s := if d < maxStep then d else maxStep
    curMark - s

/-! ### Declarative state commits -/

/-- Replace the `state` byte (offset 4) inside word 0 of `EwmaOracleCfg`. -/
@[inline] def patchStateWord0 (w0 : UInt64) (st : UInt8) : UInt64 :=
  (w0 &&& (0xFFFFFF00FFFFFFFF : UInt64)) ||| (st.toUInt64 <<< 32)

/-! ### Op 1 (`Crank`)

One declared handler. The second instruction byte names how the price is read, and the handler
checks that the config says the same. Accounts: `0: cfg (W)`, `1: mkt (W)`, `2: liveFeed`,
`3: ewoPda`, `4: percProg`. -/

/-- The config words a crank uses. -/
structure CrankCfg where
  settled  : UInt64
  lastLive : UInt64
  decay    : UInt64
  horizon  : UInt64
  maxConf  : UInt64
  maxAge   : UInt64
  band     : UInt16
  feedKind : UInt8
  flags    : UInt8
  bump     : UInt8

/-- The market words a crank uses. -/
structure CrankMkt where
  mark     : UInt64
  lastSlot : UInt64
  maxMove  : UInt64
  empty    : Bool
  premium  : UInt64

/-- A feed reading. `price` and `conf` count only when `fresh`. -/
structure Quote where
  fresh : Bool
  price : UInt64
  conf  : UInt64

/-- Everything the price decision of a crank depends on. -/
structure CrankIn where
  state : UInt8
  cfg   : CrankCfg
  mkt   : CrankMkt
  slot  : UInt64
  feed  : Quote

/-- The result: the pushed mark, whether it came from a fresh quote, the new `lastLivePrice`, and
whether settlement is complete. -/
structure CrankOut where
  mark     : UInt64
  fresh    : Bool
  lastLive : UInt64
  done     : Bool

/-- `lastLive + d` and `lastLive - d`, kept inside `[BPS_DEN, MAX_PRICE]`, stop the mark. A mark
already past the edge in the direction of the push stays where it is. -/
@[inline] def clampToBand (mark cand lastLive d : UInt64) (up : Bool) : UInt64 :=
  if up then
    let hi := if d <= MAX_PRICE && lastLive <= MAX_PRICE - d then lastLive + d else MAX_PRICE
    if mark >= hi then mark else if cand <= hi then cand else hi
  else
    let lo := if lastLive > d && lastLive - d > BPS_DEN then lastLive - d else BPS_DEN
    if mark <= lo then mark else if cand >= lo then cand else lo

/-- The price decision of Op 1. Straight-line: every case is computed, then one is chosen. -/
@[inline] def crankPlan (i : CrankIn) : Query.Scalar CrankOut := do
  let m := i.mkt
  -- A mark of 0 is a market without a price yet.
  Query.Scalar.require ((m.mark == 0 || m.mark >= BPS_DEN) && m.mark <= MAX_PRICE &&
    m.maxMove >= 2 && m.maxMove <= BPS_DEN) PErr.invalidParams
  -- Without a price yet: only an empty market, and never a first price below $0.01.
  Query.Scalar.require (m.mark != 0 || (m.empty && (i.state == STATE_SETTLING || i.feed.price >= BPS_DEN)))
    PErr.invalidParams
  -- One step per slot.
  Query.Scalar.require (i.slot > m.lastSlot) OErr.feedStale
  let allowed ← Query.Scalar.mulDiv m.mark
    (if i.slot == m.lastSlot + 1 then m.maxMove >>> 1 else m.maxMove) BPS_DEN
  let limit ← Query.Scalar.mulDiv i.feed.price i.cfg.maxConf BPS_DEN
  let settling := i.state == STATE_SETTLING
  let usable := !settling && i.feed.fresh && i.feed.price > 0 && i.feed.conf <= limit
  let straight := settling || usable
  let target := if settling then i.cfg.settled
    else if i.feed.price < BPS_DEN then BPS_DEN else i.feed.price
  -- The drift with the feed down: the premium, at most `maxMove` percent of it, over `horizon`.
  let up := m.premium > PREM_ZERO
  let mag := if m.premium == 0 then 0 else
    if up then m.premium - PREM_ZERO else PREM_ZERO - m.premium
  let cap := m.maxMove * 100
  let prem := if mag < cap then mag else cap
  let since := i.slot - m.lastSlot
  let dt := if since < i.cfg.decay then since else i.cfg.decay
  let perHorizon ← Query.Scalar.mulDiv m.mark prem POS_SCALE
  let raw ← Query.Scalar.mulDiv perHorizon dt i.cfg.horizon
  let nudge := if raw < allowed then raw else allowed
  let cand := if up then
      (if nudge <= MAX_PRICE - m.mark then m.mark + nudge else MAX_PRICE)
    else
      (if m.mark > nudge && m.mark - nudge > BPS_DEN then m.mark - nudge else BPS_DEN)
  let d ← Query.Scalar.mulDiv i.cfg.lastLive i.cfg.band.toUInt64 BPS_DEN
  let drift := clampToBand m.mark cand i.cfg.lastLive d up
  -- C-1: with the feed down, a repeat of the same price would keep `lastOracleSlot` fresh forever.
  Query.Scalar.require
    (straight || (!m.empty && i.cfg.lastLive != 0 && drift != m.mark)) OErr.feedStale
  let next := if straight then computeSettleStepU64 m.mark target allowed m.empty else drift
  return ⟨next, usable, if usable then target else i.cfg.lastLive,
    settling && next == i.cfg.settled⟩

/-- What the checks of one crank read. `word0` holds the state byte. -/
structure CrankView where
  word0 : UInt64
  state : UInt8
  cfg   : CrankCfg
  mkt   : CrankMkt
  feed  : Quote

variable {ι : Type} {l : Nat}

@[inline] def crankCfgQ : Query (Fin 5) l CrankCfg := do
  let settled ← Query.word 0 Rec.Oracle.settledPriceOff
  let lastLive ← Query.word 0 Rec.Oracle.lastLivePriceOff
  let decay ← Query.word 0 Rec.Oracle.decaySlotsOff
  let horizon ← Query.word 0 Rec.Oracle.markHorizonSlotsOff
  let maxConf ← Query.word 0 Rec.Oracle.maxConfBpsOff
  let maxAge ← Query.word 0 Rec.Oracle.maxFeedAgeOff
  let band ← queryU16 0 Rec.Oracle.ahBandBpsOff
  let feedKind ← Query.byte 0 Rec.Oracle.feedKindOff
  let flags ← Query.byte 0 Rec.Oracle.flagsOff
  let bump ← Query.byte 0 Rec.Oracle.pdaBumpOff
  return { settled, lastLive, decay, horizon, maxConf, maxAge, band, feedKind, flags, bump }

@[inline] def crankMktQ : Query (Fin 5) l CrankMkt := do
  let mark ← Query.word 1 Percolator.Rec.Market.markPriceOff
  let lastSlot ← Query.word 1 Percolator.Rec.Market.lastOracleSlotOff
  let maxMove ← Query.word 1 Percolator.Rec.Market.maxMoveBpsOff
  let oiL ← Query.word 1 Percolator.Rec.Market.oiLongOff
  let oiS ← Query.word 1 Percolator.Rec.Market.oiShortOff
  let rL ← Query.word 1 Percolator.Rec.Market.rawBasisLongOff
  let rS ← Query.word 1 Percolator.Rec.Market.rawBasisShortOff
  let premium ← Query.word 1 Percolator.Rec.Market.premiumEwmaOff
  return { mark, lastSlot, maxMove, empty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0, premium }

/-- The state the instruction is for, and the config's program and market. -/
@[inline] def crankStateQ (st : UInt8) : Query (Fin 5) l Unit := do
  Query.check ((← Query.byte 0 Rec.Oracle.stateOff) == st) EErr.terminated
  Query.check (← Query.same (.account 4) (.field 0 Rec.Oracle.percProgOff)) OErr.progMismatch
  Query.check (← Query.same (.account 1) (.field 0 Rec.Oracle.marketOff)) PErr.marketMismatch
  -- the same market as at Init: an address can get a new market after the old one is closed, and another
  -- DEX counts its own numbers
  Query.check (← Query.same (.field 1 Percolator.Rec.Market.dexOff) (.field 0 Rec.Oracle.dexOff)) PErr.marketMismatch
  Query.check ((← Query.word 1 Percolator.Rec.Market.marketIdOff) == (← Query.word 0 Rec.Oracle.marketIdOff))
    PErr.marketMismatch

/-- The live feed: the account and owner fixed at Init, in the format `kind`. -/
@[inline] def liveFeedQ (kind : UInt8) : Query (Fin 5) l Unit := do
  Query.check ((← Query.byte 0 Rec.Oracle.feedKindOff) == kind) OErr.badFeedFormat
  Query.check (← Query.same (.account 2) (.field 0 Rec.Oracle.liveFeedOff)) OErr.feedMismatch
  Query.check (← Query.same (.owner 2) (.field 0 Rec.Oracle.liveFeedOwnerOff)) Err.illegalOwner

@[inline] def crankViewQ (st : UInt8) (quote : CrankCfg → Query (Fin 5) 2 Quote) :
    Query (Fin 5) 2 CrankView := do
  crankStateQ st
  let word0 ← Query.word 0 0
  let cfg ← crankCfgQ
  let mkt ← crankMktQ
  let feed ← quote cfg
  return ⟨word0, st, cfg, mkt, feed⟩

/-- What a feed says, against an age limit. `see` is the reader of its format: the account must be a
publication of that format, and it is fresh if it is not dated in the future and young enough. A fresh
price is positive and at most `MAX_PRICE`. -/
@[inline] def quoteOf (pyth : Bool) (now : Now) (maxAge : UInt64) (see : Now → Query ι l Seen) :
    Query ι l Quote := do
  let s ← see now
  Query.check s.formed OErr.badFeedFormat
  let fresh := s.dated && freshAt pyth now s.time maxAge
  Query.check (!fresh || (s.price > 0 && s.price <= MAX_PRICE)) PErr.invalidParams
  return ⟨fresh, s.price, s.conf⟩

@[inline] def customRead (now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ STATE_LIVE fun c => do
    liveFeedQ FEED_CUSTOM
    quoteOf false ⟨now, 0⟩ c.maxAge (seeCustom (2 : Fin 5))

@[inline] def chainlinkRead (now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ STATE_LIVE fun c => do
    liveFeedQ FEED_CHAINLINK
    quoteOf false ⟨now, 0⟩ c.maxAge (seeChainlink (2 : Fin 5))

@[inline] def switchboardRead (now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ STATE_LIVE fun c => do
    liveFeedQ FEED_SWITCHBOARD
    quoteOf false ⟨now, 0⟩ c.maxAge (seeSwitchboard (2 : Fin 5))

/-- Pyth ages are in seconds, so the read takes the unix time. A feed id given at Init must match. -/
@[inline] def pythRead (ts now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ STATE_LIVE fun c => do
    liveFeedQ FEED_PYTH_V2
    let flags ← Query.byte 0 Rec.Oracle.flagsOff
    let pin := (flags &&& FLAG_PIN_LIVE_FID) != 0
    quoteOf true ⟨now, ts⟩ c.maxAge (seePyth (2 : Fin 5) · pin (.field 0 Rec.Oracle.liveFeedIdOff))

/-- Settling reads no feed. -/
@[inline] def settlingRead (_now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ STATE_SETTLING fun _ => Query.pure ⟨false, 0, 0⟩

/-- `percolator::UpdateOracle(mkt, ewoPda, price, 0, 0)`, signed by `["ewma", cfg, bump]`. -/
@[inline] def updateOracleCall : BoundCpiSpecExt (Fin 5) CrankView CrankOut :=
  .signed (.field 0 Rec.Oracle.percProgOff) 4 184 24
    (fun _ _ o => IxBytes.u8 IxOp.updateOracle
      (IxBytes.u64 o.mark (IxBytes.u8 0 (IxBytes.u64 0 IxBytes.nil))))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 3 false true BoundEntries.nil))
    (fun a _ _ => { tag := TAG_EWMA_AUTH, seed1 := some (.account 0), bump := a.cfg.bump })

/-- The call in its own function: the compiler otherwise passes a stack size through a join. -/
@[noinline] def callUpdateOracle (cfg mkt ewoPda percProg : AccountView) (price : UInt64) (bump : UInt8) :
    SolanaM Unit :=
  let p : Query.Cursor (Fin 5) :=
    LeanSVM.Verify.Query.Cursor.fixed (slot5 cfg mkt mkt ewoPda percProg) ⟨0, 0⟩ 0
  unroll_handler [invokeBoundExt, CallSigner.write, PdaSpecN.write, keyPtrExt, slot5]
    (invokeBoundExt (.field (0 : Fin 5) Rec.Oracle.percProgOff) 184 24 (p.slot 4)
      (IxBytes.u8 IxOp.updateOracle
        (IxBytes.u64 price (IxBytes.u8 0 (IxBytes.u64 0 IxBytes.nil))))
      (BoundEntries.cons 1 true false (BoundEntries.cons 3 false true BoundEntries.nil))
      (some (.seeds { tag := TAG_EWMA_AUTH, seed1 := some (.account 0), bump })) p Err.incorrectProgramId)

/-- The crank over one way of reading the price. -/
@[inline] def crank (read : UInt64 → Query (Fin 5) 2 CrankView) (now : UInt64) :
    Handler 1 (Fin 5) 2 CrankView CrankOut where
  targets := fun _ => 0
  specs :=
    [(0, { writable := true, owner := .program, minSize := Rec.Oracle.size,
           exactSize := some Rec.Oracle.size, tag := some (0, MAGIC_EWMA_ORACLE) }),
     (1, { owner := .account 4, minSize := Percolator.Rec.Market.size, exactSize := some Percolator.Rec.Market.size,
           tag := some ((0 : UInt64), MAGIC_MARKET) })]
  errAlias := PErr.aliasedAccounts
  read := read now
  compute := fun a slot => crankPlan ⟨a.state, a.cfg, a.mkt, slot, a.feed⟩
  fields := fun _ a slot o =>
    Writes.nil
      |>.put Rec.Oracle.lastCrankSlotOff slot
      |>.put Rec.Oracle.ewmaPriceOff o.mark
      |>.put Rec.Oracle.lastLivePriceOff o.lastLive
      |>.put 0 (patchStateWord0 a.word0 (if o.done then STATE_TERMINATED else a.state))
  event := fun _ slot o => ⟨1, o.mark, slot, o.lastLive, 0⟩
  after := fun a _ o p => callUpdateOracle (p.slot 0) (p.slot 1) (p.slot 3) (p.slot 4) o.mark a.cfg.bump

def crankCustom (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write,
      keyPtrExt] (Handler.entry (crank customRead) getClockSlot PErr.aliasedAccounts input)

def crankSettling (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write,
      keyPtrExt] (Handler.entry (crank settlingRead) getClockSlot PErr.aliasedAccounts input)

def crankChainlink (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write,
      keyPtrExt] (Handler.entry (crank chainlinkRead) getClockSlot PErr.aliasedAccounts input)

def crankSwitchboard (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write,
      keyPtrExt] (Handler.entry (crank switchboardRead) getClockSlot PErr.aliasedAccounts input)

def crankPyth (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt] (Handler.entryTimed
    (fun now => crank (pythRead now.unixTime) now.slot) Handler.getClockNow PErr.aliasedAccounts input)

/-- The second instruction byte of a crank that reads no feed. -/
def KIND_SETTLING : UInt8 := 4

/-- Op 1 (`Crank`, permissionless). Instruction: `[1, kind]`. -/
@[inline] def handleCrank (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [(FEED_CUSTOM, crankCustom), (FEED_PYTH_V2, crankPyth), (FEED_CHAINLINK, crankChainlink),
     (FEED_SWITCHBOARD, crankSwitchboard),
     (KIND_SETTLING, crankSettling)] OErr.badFeedFormat kind input)

/-! ### Op 2 (`TriggerSettle`)

One declared handler per settle feed format, as for the crank: the second instruction byte names
the format and the config must say the same. Accounts: `0: cfg (W)`, `1: mkt`, `2: settleFeed`,
`3: percProg`. -/

/-- What the checks of one settlement read. -/
structure SettleView where
  word0   : UInt64
  quote   : Quote
  maxConf : UInt64
  minP    : UInt64
  maxP    : UInt64
  mark    : UInt64

/-- The config is live and terminal, the market and program are the ones it names, and it has expired. -/
@[inline] def settleStateQ (slot : UInt64) : Query (Fin 4) l UInt64 := do
  Query.check ((← Query.byte 0 Rec.Oracle.modeOff) == MODE_TERMINAL) EErr.notTerminalMode
  Query.check ((← Query.byte 0 Rec.Oracle.stateOff) == STATE_LIVE) EErr.alreadySettling
  Query.check (← Query.same (.account 3) (.field 0 Rec.Oracle.percProgOff)) OErr.progMismatch
  Query.check (← Query.same (.account 1) (.field 0 Rec.Oracle.marketOff)) PErr.marketMismatch
  -- the same market as at Init: an address can get a new market after the old one is closed, and another
  -- DEX counts its own numbers
  Query.check (← Query.same (.field 1 Percolator.Rec.Market.dexOff) (.field 0 Rec.Oracle.dexOff)) PErr.marketMismatch
  Query.check ((← Query.word 1 Percolator.Rec.Market.marketIdOff) == (← Query.word 0 Rec.Oracle.marketIdOff))
    PErr.marketMismatch
  Query.check ((← Query.byte 1 Percolator.Rec.Market.statusOff) == STATUS_ACTIVE) PErr.invalidStatus
  let expiry ← Query.word 0 Rec.Oracle.expirySlotOff
  Query.check (slot >= expiry) EErr.notExpired
  return expiry

/-- The settle feed fixed at Init, in the format `kind`; returns the age limit for it. A settle feed
of the live feed's format is also held to `maxFeedAge`: across formats the units differ. -/
@[inline] def settleFeedQ (kind : UInt8) : Query (Fin 4) l UInt64 := do
  Query.check ((← Query.byte 0 Rec.Oracle.settleFeedKindOff) == kind) OErr.badFeedFormat
  Query.check (← Query.same (.account 2) (.field 0 Rec.Oracle.settleFeedOff)) OErr.feedMismatch
  Query.check (← Query.same (.owner 2) (.field 0 Rec.Oracle.settleFeedOwnerOff)) Err.illegalOwner
  let settleAge ← Query.word 0 Rec.Oracle.settleMaxAgeOff
  let liveAge ← Query.word 0 Rec.Oracle.maxFeedAgeOff
  let liveKind ← Query.byte 0 Rec.Oracle.feedKindOff
  return if kind != liveKind || settleAge < liveAge then settleAge else liveAge

/-- For feeds dated by slot, "published at or after expiry" is one more age limit. -/
@[inline] def sinceExpiry (age slot expiry : UInt64) : UInt64 :=
  if age < slot - expiry then age else slot - expiry

@[inline] def settleTailQ (word0 : UInt64) (q : Quote) : Query (Fin 4) l SettleView := do
  Query.check q.fresh OErr.feedStale
  let maxConf ← Query.word 0 Rec.Oracle.settleMaxConfBpsOff
  let minP ← Query.word 0 Rec.Oracle.minSettlePriceOff
  let maxP ← Query.word 0 Rec.Oracle.maxSettlePriceOff
  let mark ← Query.word 1 Percolator.Rec.Market.markPriceOff
  return ⟨word0, q, maxConf, minP, maxP, mark⟩

@[inline] def settleCustomRead (now : UInt64) : Query (Fin 4) 2 SettleView := do
  let expiry ← settleStateQ now
  let age ← settleFeedQ FEED_CUSTOM
  let word0 ← Query.word 0 0
  let q ← quoteOf false ⟨now, 0⟩ (sinceExpiry age now expiry) (seeCustom (2 : Fin 4))
  settleTailQ word0 q

@[inline] def settleChainlinkRead (now : UInt64) : Query (Fin 4) 2 SettleView := do
  let expiry ← settleStateQ now
  let age ← settleFeedQ FEED_CHAINLINK
  let word0 ← Query.word 0 0
  let q ← quoteOf false ⟨now, 0⟩ (sinceExpiry age now expiry) (seeChainlink (2 : Fin 4))
  settleTailQ word0 q

@[inline] def settleSwitchboardRead (now : UInt64) : Query (Fin 4) 2 SettleView := do
  let expiry ← settleStateQ now
  let age ← settleFeedQ FEED_SWITCHBOARD
  let word0 ← Query.word 0 0
  let q ← quoteOf false ⟨now, 0⟩ (sinceExpiry age now expiry) (seeSwitchboard (2 : Fin 4))
  settleTailQ word0 q

/-- Pyth: the post slot is chosen by whoever posts, so the publish time must also be no older than
the time since expiry, at three slots to a second or fewer. -/
@[inline] def settlePythRead (ts now : UInt64) : Query (Fin 4) 2 SettleView := do
  let expiry ← settleStateQ now
  let age ← settleFeedQ FEED_PYTH_V2
  let word0 ← Query.word 0 0
  let flags ← Query.byte 0 Rec.Oracle.flagsOff
  let pin := (flags &&& FLAG_PIN_SETTLE_FID) != 0
  let q ← quoteOf true ⟨now, ts⟩ age (seePyth (2 : Fin 4) · pin (.field 0 Rec.Oracle.settleFeedIdOff))
  Query.check q.fresh OErr.feedStale
  let posted ← Query.word 2 PythOff.postedSlot
  let published ← Query.word 2 PythOff.publishTime
  Query.check (posted >= expiry) EErr.notExpired
  Query.check (published > ts || ts - published <= (now - expiry) / 3) EErr.notExpired
  settleTailQ word0 q

/-- The quote's confidence and price are within the limits of the config. Returns whether the market
is already at the price. -/
@[inline] def settlePlan (v : SettleView) : Query.Scalar Bool := do
  let widest ← Query.Scalar.mulDiv v.quote.price v.maxConf BPS_DEN
  Query.Scalar.require (v.quote.conf <= widest) OErr.feedWideConf
  Query.Scalar.require (v.quote.price >= v.minP && v.quote.price <= v.maxP) EErr.badSettlePrice
  return v.quote.price == v.mark

/-- One settlement: store the price once, then settle, or terminate if the market is there. -/
@[inline] def settle (read : UInt64 → Query (Fin 4) 2 SettleView) (now : UInt64) :
    Handler 1 (Fin 4) 2 SettleView Bool where
  targets := fun _ => 0
  specs :=
    [(0, { writable := true, owner := .program, minSize := Rec.Oracle.size,
           exactSize := some Rec.Oracle.size, tag := some (0, MAGIC_EWMA_ORACLE) }),
     (1, { owner := .account 3, minSize := Percolator.Rec.Market.size, exactSize := some Percolator.Rec.Market.size,
           tag := some ((0 : UInt64), MAGIC_MARKET) })]
  errAlias := PErr.aliasedAccounts
  read := read now
  compute := fun v _ => settlePlan v
  fields := fun _ v _ done =>
    Writes.nil
      |>.put Rec.Oracle.settledPriceOff v.quote.price
      |>.put 0 (patchStateWord0 v.word0 (if done then STATE_TERMINATED else STATE_SETTLING))
  event := fun v slot _ => ⟨2, v.quote.price, slot, v.mark, 0⟩

def settleCustom (input : Ptr) : SolanaM Unit := do
  unroll_entry [] (Handler.entry (settle settleCustomRead) getClockSlot PErr.aliasedAccounts input)

def settleChainlink (input : Ptr) : SolanaM Unit := do
  unroll_entry [] (Handler.entry (settle settleChainlinkRead) getClockSlot PErr.aliasedAccounts input)

def settleSwitchboard (input : Ptr) : SolanaM Unit := do
  unroll_entry [] (Handler.entry (settle settleSwitchboardRead) getClockSlot PErr.aliasedAccounts input)

def settlePyth (input : Ptr) : SolanaM Unit := do
  unroll_entry [] (Handler.entryTimed
    (fun now => settle (settlePythRead now.unixTime) now.slot) Handler.getClockNow PErr.aliasedAccounts input)

/-- Op 2 (`TriggerSettle`, permissionless). Instruction: `[2, kind]`. -/
@[inline] def handleTriggerSettle (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [(FEED_CUSTOM, settleCustom), (FEED_PYTH_V2, settlePyth), (FEED_CHAINLINK, settleChainlink),
     (FEED_SWITCHBOARD, settleSwitchboard)]
    OErr.badFeedFormat kind input)

end Percolator.EwmaOracle
