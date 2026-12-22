/-
  Percolator.EwmaOracle
  Zero-Key Standalone Feed-Agnostic EWMA & Terminal-Resolution Oracle (`ewma_oracle.so`)
  for `percolator-lean` v2.

  Zero core ABI changes (`Percolator.Program` and `Percolator.OracleAdapter` are 100% untouched!).
  Zero persistent admin/owner/pause/upgrade keys from birth.
  Feed-agnostic: supports all standard feed kinds pinned at birth via `feedKind` / `settleFeedKind`
  (`0 = Custom`, `1 = Pyth PriceUpdateV2`, `2 = Chainlink OCR2`, `3 = Switchboard 128b`).

  Two birth-immutable modes (`EwoOff.mode`):
    - `MODE_AFTER_HOURS (0)`:
        * Live birth-pinned feed drives `markPrice` whenever fresh & within `maxConfBps`.
        * Whenever the live feed is stale or wide-conf (after-hours / weekend / outage),
          the EV≤0 `Market.premiumEwma` EWMA seamlessly takes over:
          `Δmark = floor(floor(curMark * premClamped / 10^6) * min(dt, decaySlots) / markHorizonSlots)`
          clamped inside `maxAllowed`, and hands back smoothly when the live feed resumes.
        * Never terminates (`Op 2 TriggerSettle` unconditionally fails `EErr.notTerminalMode`).
    - `MODE_TERMINAL (1)`:
        * Same EV≤0 `premiumEwma` EWMA runs in `STATE_LIVE (0)` (tracking live feed when fresh &
          tight-conf, or pure EWMA pre-settlement when the live feed is stale / not yet live).
        * Once `curSlot >= expirySlot` AND the birth-pinned terminating feed (`Pyth`, `Chainlink`,
          `Switchboard`, or `Custom`) publishes a fresh, tight-conf final price inside
          `[minSettlePrice, maxSettlePrice]`, permissionless `Op 2 TriggerSettle` irreversibly
          latches `settledPrice` (`STATE_LIVE → STATE_SETTLING`, or directly `STATE_TERMINATED`
          if `curMark == settledPrice`).
        * In `STATE_SETTLING (1)`, `Op 1 Crank` ignores both live feed and `premiumEwma`, steps
          `curMark` monotonically toward `settledPrice` within `maxAllowed` (guaranteed ≥ 1 since
          `curMark ≥ BPS_DEN` & `rawMaxMove ≥ 2`), CPIs `UpdateOracle`, and transitions irreversibly
          to `STATE_TERMINATED (2)` once `nextMark == settledPrice`.
        * In `STATE_TERMINATED (2)`, `Op 1 Crank` and `Op 2 TriggerSettle` unconditionally fail
          (`EErr.terminated`), emitting ZERO further `UpdateOracle` CPIs so Percolator's permissionless
          `StartWindDown → ForceClosePair → ResolveMarket` settles all positions at `settledPrice`
          after `mkt.maxStaleness + 1` slots.
-/
import LeanSVM.Math
import Percolator.Layout
import Percolator.OracleAdapter

namespace Percolator.EwmaOracle

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Percolator.OracleAdapter

/-! ### Constants, Modes, State Enum & Error Codes -/

def MAGIC_EWMA_ORACLE : UInt32 := 0x4F415745 -- "EWAO"

def MODE_AFTER_HOURS : UInt8 := 0
def MODE_TERMINAL    : UInt8 := 1

def STATE_LIVE       : UInt8 := 0
def STATE_SETTLING   : UInt8 := 1
def STATE_TERMINATED : UInt8 := 2

def FLAG_PIN_LIVE_FID   : UInt8 := 1
def FLAG_PIN_SETTLE_FID : UInt8 := 2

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

/-! ### Exact Zero-Copy Byte Layout: `EwmaOracleCfg` (376 bytes, 0 admin/owner/pause keys!) -/

namespace EwoOff
  def size             : UInt64 := 376
  def magic            : UInt64 := 0   -- u32 ("EWAO")
  def state            : UInt64 := 4   -- u8  (0=LIVE, 1=SETTLING, 2=TERMINATED)
  def pdaBump          : UInt64 := 5   -- u8
  def feedKind         : UInt64 := 6   -- u8  (0=Custom, 1=PythV2, 2=Chainlink, 3=Switchboard)
  def settleFeedKind   : UInt64 := 7   -- u8  (0=Custom, 1=PythV2, 2=Chainlink, 3=Switchboard)
  def flags            : UInt64 := 8   -- u8  (bit 0 = pinLiveFid, bit 1 = pinSettleFid)
  def mode             : UInt64 := 9   -- u8  (0=MODE_AFTER_HOURS, 1=MODE_TERMINAL; IMMUTABLE!)
  def ahBandBps        : UInt64 := 10  -- u16 immutable optional after-hours ±band around lastLivePrice (0=off)
  -- bytes 12..15: zero padding
  def percProg         : UInt64 := 16  -- Pubkey (32B immutable)
  def market           : UInt64 := 48  -- Pubkey (32B immutable)
  def liveFeed         : UInt64 := 80  -- Pubkey (32B immutable)
  def liveFeedOwner    : UInt64 := 112 -- Pubkey (32B immutable)
  def liveFeedId       : UInt64 := 144 -- [u8; 32] immutable
  def settleFeed       : UInt64 := 176 -- Pubkey (32B immutable)
  def settleFeedOwner  : UInt64 := 208 -- Pubkey (32B immutable)
  def settleFeedId     : UInt64 := 240 -- [u8; 32] immutable
  def maxFeedAge       : UInt64 := 272 -- u64 immutable
  def maxConfBps       : UInt64 := 280 -- u64 immutable
  def markHorizonSlots : UInt64 := 288 -- u64 immutable
  def expirySlot       : UInt64 := 296 -- u64 immutable
  def minSettlePrice   : UInt64 := 304 -- u64 immutable (>= BPS_DEN in MODE_TERMINAL)
  def maxSettlePrice   : UInt64 := 312 -- u64 immutable (<= MAX_PRICE in MODE_TERMINAL)
  def settleMaxAge     : UInt64 := 320 -- u64 immutable
  def settleMaxConfBps : UInt64 := 328 -- u64 immutable
  -- Mutable state-machine fields:
  def ewmaPrice        : UInt64 := 336 -- u64
  def settledPrice     : UInt64 := 344 -- u64 (0 while LIVE; latched once in TriggerSettle)
  def lastCrankSlot    : UInt64 := 352 -- u64
  def decaySlots       : UInt64 := 360 -- u64 (cached immutable from mkt.fundingCfg >>> 48)
  def lastLivePrice    : UInt64 := 368 -- u64 (last fresh live feed price, initialized to initMark)
end EwoOff

theorem ewmaOracle_layout_sizes_valid :
    EwoOff.lastLivePrice + 8 == EwoOff.size ∧
    EwoOff.size % 8 == 0 ∧
    EwoOff.ahBandBps % 2 == 0 ∧
    EwoOff.ahBandBps + 2 <= EwoOff.percProg ∧
    EwoOff.percProg % 8 == 0 ∧
    EwoOff.ewmaPrice % 8 == 0 ∧
    EwoOff.settledPrice % 8 == 0 ∧
    EwoOff.lastCrankSlot % 8 == 0 ∧
    EwoOff.lastLivePrice % 8 == 0 := by
  decide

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

/-- Pure clamp of an after-hours candidate mark against `lastLive ± bandDelta` (intersected with
    `[BPS_DEN, MAX_PRICE]`). When `ahBandBps == 0` or `lastLive == 0`, returns `cand` unchanged.
    Once `curMark` reaches the boundary in the push direction, returns `curMark` so `handleCrank`
    rejects the no-op (`OErr.feedStale`) without refreshing `lastOracleSlot`. -/
@[inline] def clampAfterHoursBandU64
    (curMark cand lastLive bandDelta : UInt64) (ahBandBps : UInt16) (premUp : Bool) : UInt64 :=
  if ahBandBps == 0 || lastLive == 0 then cand
  else
    let bandLo := if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN
    let bandHi := if lastLive <= MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE
    if premUp then
      if curMark >= bandHi then curMark
      else if cand <= bandHi then cand else bandHi
    else
      if curMark <= bandLo then curMark
      else if cand >= bandLo then cand else bandLo

/-! ### Cryptographic PDA Verification & CPI Helpers -/

/-- Cryptographically verify `ewoPda` is the exact Solana PDA
    `SHA-256("ewo" || cfg.key || pdaBump || progId || "ProgramDerivedAddress")`
    AND `!(isSigner ewoPda)` (blocks EOA signer-hijack on `invoke_signed`!). -/
@[noinline] def verifyEwoPda (cfg ewoPda : AccountView) (pdaBump : UInt8) (progId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner ewoPda)) EErr.badPda
  let buf ← stackAlloc 144
  storeU8  buf 0  0x65               -- 'e'
  storeU8  buf 1  0x77               -- 'w'
  storeU8  buf 2  0x6F               -- 'o'
  storeU8  buf 4  pdaBump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;                       storeU64 vec 8  3
  storeU64 vec 16 (AccountView.keyPtr cfg);  storeU64 vec 24 32
  storeU64 vec 32 (buf + 4);                 storeU64 vec 40 1
  storeU64 vec 48 progId;                    storeU64 vec 56 32
  storeU64 vec 64 (buf + 8);                 storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr (AccountView.keyPtr ewoPda)) EErr.badPda

/-- Write CPI signer seeds `["ewo"(3B), cfg.key(32B), pdaBump(1B)]` into `sbuf` (72 B). -/
@[inline] def writeEwoPdaSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU8  sbuf 0 0x65 -- 'e'
  storeU8  sbuf 1 0x77 -- 'w'
  storeU8  sbuf 2 0x6F -- 'o'
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  3
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- CPI `percolator::UpdateOracle(mkt[W], ewoPda[S], newPrice, 0, 0)` signed by PDA `["ewo", cfg.key, bump]`. -/
@[noinline] def cpiUpdateOracle
    (cfg mkt ewoPda percProg : AccountView) (newPrice : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 280
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 208
  storeU8  data 0  IxOp.updateOracle
  storeU64 data 1  newPrice
  storeU8  data 9  0
  storeU64 data 10 0
  writeMeta metas        mkt    1 0
  writeMeta (metas + 16) ewoPda 0 1
  writeAccountInfo infos        mkt
  writeAccountInfo (infos + 56) ewoPda
  writeInstruction buf (AccountView.keyPtr percProg) metas 2 data 18
  let signersArr ← writeEwoPdaSeeds sbuf (AccountView.keyPtr cfg) bump
  let rc ← sysInvokeSignedC buf infos 2 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### 3 Minimal Zero-Key Instructions (`Op 0 Init`, `Op 1 Crank`, `Op 2 TriggerSettle`) -/

/-- Op 0 (`InitEwmaOracle`): Zero-key initialization binding `(mode, percProg, market, liveFeed[, settleFeed])`.
    Accounts (5 or 6):
      `0. cfg (W, S)` — fresh `376 B` account (`magic == 0`, zeroed via `zeroWords`)
      `1. ewoPda (R)` — non-signer SHA-256 PDA `["ewo", cfg.key, pdaBump]` matching `mkt.oracleAuth`
      `2. percProg (R, executable)` — Percolator core program ID (`!= progId`)
      `3. mkt (R)` — active Percolator `Market` (`fundingCfg != 0`, `rawMaxMove >= 2`, `markPrice >= BPS_DEN`)
      `4. liveFeed (R)` — immutable live oracle feed account (`Custom` / `PythV2` / `Chainlink` / `Switchboard`)
      `5. settleFeed (R, optional)` — immutable terminating settlement feed (defaults to `liveFeed` if `n == 5`)
    Instruction data (`>= 72 B`, optional `+32 B` `liveFeedId` @ 72, optional `+32 B` `settleFeedId` @ 104):
      `[0:op, 1:pdaBump, 2:mode, 3:feedKind, 4:settleFeedKind, 5..7:ahBandBps(u16, 0=off), 7:pad,
        8..16:maxFeedAge, 16..24:maxConfBps, 24..32:markHorizonSlots, 32..40:expirySlot,
        40..48:minSettlePrice, 48..56:maxSettlePrice, 56..64:settleMaxAge, 64..72:settleMaxConfBps]` -/
def handleInitEwmaOracle (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  SolanaM.require (ix.len >= 72) Err.invalidInstructionData
  let ewoPda   ← AccountView.nextCursor cfg
  let percProg ← AccountView.nextCursor ewoPda
  let mkt      ← AccountView.nextCursor percProg
  let liveFeed ← AccountView.nextCursor mkt

  SolanaM.require ((← rawLoadU8 cfg) == ABI.nonDupMarker &&
                   (← rawLoadU8 ewoPda) == ABI.nonDupMarker &&
                   (← rawLoadU8 percProg) == ABI.nonDupMarker &&
                   (← rawLoadU8 mkt) == ABI.nonDupMarker &&
                   (← rawLoadU8 liveFeed) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == EwoOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) EwoOff.magic) == 0) Err.accountAlreadyInitialized

  SolanaM.require (← AccountView.isExecutable percProg) PErr.invalidParams
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) PErr.invalidParams

  let pdaBump          ← loadU8  ix.ptr 1
  let mode             ← loadU8  ix.ptr 2
  let feedKind         ← loadU8  ix.ptr 3
  let settleFeedKind   ← loadU8  ix.ptr 4
  let ahBandBps        ← loadU16 ix.ptr 5
  let maxFeedAge       ← loadU64 ix.ptr 8
  let maxConfBps       ← loadU64 ix.ptr 16
  let markHorizonSlots ← loadU64 ix.ptr 24
  let expirySlot       ← loadU64 ix.ptr 32
  let minSettlePrice   ← loadU64 ix.ptr 40
  let maxSettlePrice   ← loadU64 ix.ptr 48
  let settleMaxAge     ← loadU64 ix.ptr 56
  let settleMaxConfBps ← loadU64 ix.ptr 64
  -- Grok R18 M2: cap ages at `OracleAdapter`'s `MAX_ORACLE_STALENESS` (blocks `u64::MAX` forever-fresh).
  SolanaM.require (maxFeedAge <= 9000) PErr.invalidParams
  SolanaM.require (settleMaxAge <= 9000) PErr.invalidParams
  SolanaM.require (ahBandBps.toUInt64 <= BPS_DEN) PErr.invalidParams

  -- Verify `ewoPda` is non-signer SHA-256 PDA `["ewo", cfg.key, pdaBump]`!
  verifyEwoPda cfg ewoPda pdaBump progId

  -- Verify `mkt` is an active Percolator market owned by `percProg` with `mkt.oracleAuth == ewoPda`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  SolanaM.require ((← loadU8  mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
  SolanaM.require (← pubkeyEq (mData + MktOff.oracleAuth) (AccountView.keyPtr ewoPda)) PErr.unauthorized

  -- Validate mode, feed kinds & bounds!
  SolanaM.require (mode == MODE_AFTER_HOURS || mode == MODE_TERMINAL) PErr.invalidParams
  SolanaM.require (feedKind <= FEED_SWITCHBOARD) OErr.badFeedFormat
  SolanaM.require (maxFeedAge >= 1 && maxConfBps <= BPS_DEN &&
                   markHorizonSlots >= 1 && markHorizonSlots <= MAX_MARK_HORIZON_SLOTS) PErr.invalidParams
  if mode == MODE_TERMINAL then
    SolanaM.require (settleFeedKind <= FEED_SWITCHBOARD) OErr.badFeedFormat
    SolanaM.require (settleMaxAge >= 1 && settleMaxConfBps <= BPS_DEN &&
                     minSettlePrice >= BPS_DEN && minSettlePrice <= maxSettlePrice &&
                     maxSettlePrice <= MAX_PRICE) PErr.invalidParams

  -- EV≤0 after-hours fee-budget enforcement directly from `Market`!
  let initMark    ← loadU64 mData MktOff.markPrice
  let rawMaxMove  ← loadU64 mData MktOff.maxMoveBps
  let tradeFeeBps ← loadU64 mData MktOff.tradeFeeBps
  let fundingCfg  ← loadU64 mData MktOff.fundingCfg
  SolanaM.require (initMark >= BPS_DEN && initMark <= MAX_PRICE &&
                   rawMaxMove >= 2 && rawMaxMove <= BPS_DEN &&
                   tradeFeeBps <= BPS_DEN &&
                   fundingCfg != 0) PErr.invalidParams
  let maxFundBps  := (fundingCfg >>> 32) &&& 0xFFFF
  let decaySlots  := (fundingCfg >>> 48) &&& 0xFFFF
  SolanaM.require (tradeFeeBps > 0 && decaySlots >= 1 && maxFundBps <= MAX_FUND_8H_BPS) EErr.badFeeBudget
  SolanaM.require (evBudgetOkU64 rawMaxMove maxFundBps decaySlots tradeFeeBps markHorizonSlots) EErr.badFeeBudget

  let settleFeed ← if n >= 6 then do
      let sf ← AccountView.nextCursor liveFeed
      SolanaM.require ((← rawLoadU8 sf) == ABI.nonDupMarker) PErr.aliasedAccounts
      pure sf
    else pure liveFeed

  let (curSlot, _) ← getClockSlotAndTs
  let d := AccountView.dataPtr cfg
  zeroWords d 0 (EwoOff.size >>> 3)
  let mut flags : UInt8 := 0
  if ix.len >= 104 then
    let f0 ← loadU64 ix.ptr 72
    let f1 ← loadU64 ix.ptr 80
    let f2 ← loadU64 ix.ptr 88
    let f3 ← loadU64 ix.ptr 96
    if (f0 ||| f1 ||| f2 ||| f3) != 0 then
      pubkeyCopy (d + EwoOff.liveFeedId) (ix.ptr + 72)
      flags := flags ||| FLAG_PIN_LIVE_FID
  if ix.len >= 136 then
    let s0 ← loadU64 ix.ptr 104
    let s1 ← loadU64 ix.ptr 112
    let s2 ← loadU64 ix.ptr 120
    let s3 ← loadU64 ix.ptr 128
    if (s0 ||| s1 ||| s2 ||| s3) != 0 then
      pubkeyCopy (d + EwoOff.settleFeedId) (ix.ptr + 104)
      flags := flags ||| FLAG_PIN_SETTLE_FID

  storeU32 d EwoOff.magic            MAGIC_EWMA_ORACLE
  storeU8  d EwoOff.state            STATE_LIVE
  storeU8  d EwoOff.pdaBump          pdaBump
  storeU8  d EwoOff.feedKind         feedKind
  storeU8  d EwoOff.settleFeedKind   settleFeedKind
  storeU8  d EwoOff.flags            flags
  storeU8  d EwoOff.mode             mode
  storeU16 d EwoOff.ahBandBps        ahBandBps
  pubkeyCopy (d + EwoOff.percProg)        (AccountView.keyPtr percProg)
  pubkeyCopy (d + EwoOff.market)          (AccountView.keyPtr mkt)
  pubkeyCopy (d + EwoOff.liveFeed)        (AccountView.keyPtr liveFeed)
  pubkeyCopy (d + EwoOff.liveFeedOwner)   (AccountView.ownerPtr liveFeed)
  pubkeyCopy (d + EwoOff.settleFeed)      (AccountView.keyPtr settleFeed)
  pubkeyCopy (d + EwoOff.settleFeedOwner) (AccountView.ownerPtr settleFeed)
  storeU64 d EwoOff.maxFeedAge       maxFeedAge
  storeU64 d EwoOff.maxConfBps       maxConfBps
  storeU64 d EwoOff.markHorizonSlots markHorizonSlots
  storeU64 d EwoOff.expirySlot       expirySlot
  storeU64 d EwoOff.minSettlePrice   minSettlePrice
  storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
  storeU64 d EwoOff.settleMaxAge     settleMaxAge
  storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps
  storeU64 d EwoOff.ewmaPrice        initMark
  storeU64 d EwoOff.settledPrice     0
  storeU64 d EwoOff.lastCrankSlot    curSlot
  storeU64 d EwoOff.decaySlots       decaySlots
  storeU64 d EwoOff.lastLivePrice    initMark

/-- Op 1 (`Crank`, 100% permissionless):
    - `STATE_TERMINATED (2)`: unconditionally fails `EErr.terminated` (zero further `UpdateOracle` CPIs!).
    - `STATE_SETTLING (1)`: ignores live feed & `premiumEwma`; steps `curMark` monotonically toward
      immutable `settledPrice` within `maxAllowed`, CPIs `UpdateOracle`, and latches `STATE_TERMINATED`
      once `nextMark == settledPrice`!
    - `STATE_LIVE (0)`: uses live birth-pinned feed (`PythV2`/`Chainlink`/`Switchboard`/`Custom`) when
      fresh & tight-conf (clamped inside `maxAllowed`); otherwise takes over via EV≤0 after-hours
      `premiumEwma` drift over `markHorizonSlots`!
    Accounts (5): `0. cfg (W)`, `1. mkt (W)`, `2. liveFeed (R)`, `3. ewoPda (R)`, `4. percProg (R)`. -/
def handleCrank (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let mkt      ← AccountView.nextCursor cfg
  let liveFeed ← AccountView.nextCursor mkt
  let ewoPda   ← AccountView.nextCursor liveFeed
  let percProg ← AccountView.nextCursor ewoPda

  SolanaM.require ((← rawLoadU8 cfg) == ABI.nonDupMarker &&
                   (← rawLoadU8 mkt) == ABI.nonDupMarker &&
                   (← rawLoadU8 liveFeed) == ABI.nonDupMarker &&
                   (← rawLoadU8 ewoPda) == ABI.nonDupMarker &&
                   (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == EwoOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr cfg
  SolanaM.require ((← loadU32 d EwoOff.magic) == MAGIC_EWMA_ORACLE) PErr.invalidMagic
  let st ← loadU8 d EwoOff.state
  SolanaM.require (st == STATE_LIVE || st == STATE_SETTLING) EErr.terminated

  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (d + EwoOff.percProg)) OErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (d + EwoOff.market)) PErr.marketMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic

  let (curSlot, curTs) ← getClockSlotAndTs
  let curMark    ← loadU64 mData MktOff.markPrice
  let lastSlot   ← loadU64 mData MktOff.lastOracleSlot
  let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
  let oiL        ← loadU64 mData MktOff.oiLong
  let oiS        ← loadU64 mData MktOff.oiShort
  let rL         ← loadU64 mData MktOff.rawBasisLong
  let rS         ← loadU64 mData MktOff.rawBasisShort
  let isEmpty    := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  let effMaxMove := if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
  let maxAllowed ← mulDiv64 curMark effMaxMove BPS_DEN
  let bump       ← loadU8 d EwoOff.pdaBump

  if st == STATE_SETTLING then
    let target ← loadU64 d EwoOff.settledPrice
    let nextMark := computeSettleStepU64 curMark target maxAllowed isEmpty
    cpiUpdateOracle cfg mkt ewoPda percProg nextMark bump
    storeU64 d EwoOff.ewmaPrice     nextMark
    storeU64 d EwoOff.lastCrankSlot curSlot
    if nextMark == target then
      storeU8 d EwoOff.state STATE_TERMINATED
  else
    -- `STATE_LIVE (0)`: check live birth-pinned feed first; fall back to EV≤0 after-hours EWMA drift!
    let feedKind   ← loadU8  d EwoOff.feedKind
    let flags      ← loadU8  d EwoOff.flags
    let maxAge     ← loadU64 d EwoOff.maxFeedAge
    let maxConfBps ← loadU64 d EwoOff.maxConfBps
    let (rawP, rawC) ← parseOracleFeed liveFeed
      (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner) (d + EwoOff.liveFeedId)
      feedKind ((flags &&& FLAG_PIN_LIVE_FID) != 0) true maxAge curSlot curTs
    let liveConfOk : Bool ← if rawP > 0 then do
        let maxC ← mulDiv64 rawP maxConfBps BPS_DEN
        pure (rawC <= maxC)
      else pure false
    let nextMark ← if rawP > 0 && liveConfOk then do
        let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
        pure (computeSettleStepU64 curMark flooredP maxAllowed isEmpty)
      else if isEmpty then
        SolanaM.fail OErr.feedStale
      else do
        -- After-hours EWMA takeover from `mkt.premiumEwma`!
        let premBiased ← loadU64 mData MktOff.premiumEwma
        if premBiased == 0 || premBiased == PREM_ZERO then
          pure curMark
        else
          let premUp  := premBiased > PREM_ZERO
          let premMag := if premUp then premBiased - PREM_ZERO else PREM_ZERO - premBiased
          let maxPremE6 := rawMaxMove * 100
          let premClamped := if premMag < maxPremE6 then premMag else maxPremE6
          let decaySlots  ← loadU64 d EwoOff.decaySlots
          let horizon     ← loadU64 d EwoOff.markHorizonSlots
          let dtRaw := if curSlot > lastSlot then curSlot - lastSlot else 0
          let dt    := if dtRaw < decaySlots then dtRaw else decaySlots
          let step1    ← mulDiv64 curMark premClamped POS_SCALE
          let rawNudge ← mulDiv64 step1 dt horizon
          let nudge    := if rawNudge < maxAllowed then rawNudge else maxAllowed
          let cand     := if premUp then
              let up := curMark + nudge
              if up <= MAX_PRICE then up else MAX_PRICE
            else
              if curMark > nudge + BPS_DEN then curMark - nudge else BPS_DEN
          let ahBandBps ← loadU16 d EwoOff.ahBandBps
          if ahBandBps == 0 then
            pure cand
          else
            let lastLive ← loadU64 d EwoOff.lastLivePrice
            let bandDelta ← mulDiv64 lastLive ahBandBps.toUInt64 BPS_DEN
            pure (clampAfterHoursBandU64 curMark cand lastLive bandDelta ahBandBps premUp)
    -- C-1 fix: a dead / wide-conf feed with a zero-drift step must NOT CPI a no-op `UpdateOracle`
    -- (it would refresh `lastOracleSlot` forever and permanently block `Op 14 StartWindDown`).
    if !(rawP > 0 && liveConfOk) && !isEmpty then
      SolanaM.require (nextMark != curMark) OErr.feedStale
    cpiUpdateOracle cfg mkt ewoPda percProg nextMark bump
    storeU64 d EwoOff.ewmaPrice     nextMark
    storeU64 d EwoOff.lastCrankSlot curSlot
    if rawP > 0 && liveConfOk then
      let flooredP := if rawP < BPS_DEN then BPS_DEN else rawP
      storeU64 d EwoOff.lastLivePrice flooredP

/-- Op 2 (`TriggerSettle`, 100% permissionless in `MODE_TERMINAL` once settlement feed finalizes):
    - In `MODE_AFTER_HOURS (0)`: unconditionally fails `EErr.notTerminalMode` (never terminates!).
    - In `MODE_TERMINAL (1)`: requires `state == STATE_LIVE (0)`, `curSlot >= expirySlot`, and a
      fresh tight-conf final price from the immutable birth-pinned `settleFeed` (`PythV2`/`Chainlink`/
      `Switchboard`/`Custom`) inside `[minSettlePrice, maxSettlePrice]`. Latches `settledPrice` ONCE
      and transitions irreversibly to `STATE_SETTLING (1)` (or `STATE_TERMINATED (2)` if already equal!).
    Accounts (4): `0. cfg (W)`, `1. mkt (R)`, `2. settleFeed (R)`, `3. percProg (R)`. -/
def handleTriggerSettle (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let mkt        ← AccountView.nextCursor cfg
  let settleFeed ← AccountView.nextCursor mkt
  let percProg   ← AccountView.nextCursor settleFeed

  SolanaM.require ((← rawLoadU8 cfg) == ABI.nonDupMarker &&
                   (← rawLoadU8 mkt) == ABI.nonDupMarker &&
                   (← rawLoadU8 settleFeed) == ABI.nonDupMarker &&
                   (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == EwoOff.size) Err.invalidAccountData
  let d := AccountView.dataPtr cfg
  SolanaM.require ((← loadU32 d EwoOff.magic) == MAGIC_EWMA_ORACLE) PErr.invalidMagic
  SolanaM.require ((← loadU8  d EwoOff.mode) == MODE_TERMINAL) EErr.notTerminalMode
  SolanaM.require ((← loadU8  d EwoOff.state) == STATE_LIVE) EErr.alreadySettling

  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (d + EwoOff.percProg)) OErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt) (d + EwoOff.market)) PErr.marketMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  -- F2: only an ACTIVE market may latch settlement (blocks `WINDDOWN` / `RESOLVED`).
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus

  let (curSlot, curTs) ← getClockSlotAndTs
  let expirySlot ← loadU64 d EwoOff.expirySlot
  SolanaM.require (curSlot >= expirySlot) EErr.notExpired

  let sFeedKind  ← loadU8  d EwoOff.settleFeedKind
  let flags      ← loadU8  d EwoOff.flags
  let sMaxAgeCfg ← loadU64 d EwoOff.settleMaxAge
  let maxFeedAge ← loadU64 d EwoOff.maxFeedAge
  let liveKind   ← loadU8  d EwoOff.feedKind
  -- F1: when both feeds share a kind (same age unit) freshness is bounded by BOTH `settleMaxAge`
  -- and `maxFeedAge`; across kinds (Pyth seconds vs Chainlink/Switchboard slots) `min` would mix
  -- units, so the settle feed uses its own `settleMaxAge` only (#56 #17).
  let sMaxAge    := if sFeedKind != liveKind || sMaxAgeCfg < maxFeedAge then sMaxAgeCfg else maxFeedAge
  let sMaxConf   ← loadU64 d EwoOff.settleMaxConfBps
  let (sPrice, sConf) ← parseOracleFeed settleFeed
    (d + EwoOff.settleFeed) (d + EwoOff.settleFeedOwner) (d + EwoOff.settleFeedId)
    sFeedKind ((flags &&& FLAG_PIN_SETTLE_FID) != 0) false sMaxAge curSlot curTs
  -- Require the terminating feed's on-chain publish/posted slot to be `>= expirySlot`
  -- (prevents settling at `expirySlot` using a stale pre-expiry quote still inside `sMaxAge`!).
  let sfData := AccountView.dataPtr settleFeed
  let pubSlot ←
    if sFeedKind == FEED_CUSTOM then loadU64 sfData FeedOff.publishSlot
    else if sFeedKind == FEED_PYTH_V2 then loadU64 sfData PythOff.postedSlot
    else if sFeedKind == FEED_CHAINLINK then do
      let liveLen := (← loadU32 sfData ChainlinkOff.liveLength).toUInt64
      let liveCur := (← loadU32 sfData ChainlinkOff.liveCursor).toUInt64
      let idx := (liveCur + liveLen - 1) % liveLen
      let entryOff := ChainlinkOff.headerTotal + idx * ChainlinkOff.entrySize
      loadU64 sfData (entryOff + ChainlinkOff.entrySlot)
    else loadU64 sfData SwitchboardOff.resSlot
  SolanaM.require (pubSlot >= expirySlot) EErr.notExpired
  -- #50 #1: `postedSlot` is keeper-chosen, so also bound the Pyth `publishTime` age by the slots
  -- elapsed since expiry (<= 3 slots/s): the quote was published at/after `expirySlot`.
  -- (A future-dated `publishTime` within the parser's 30s tolerance is age 0.)
  if sFeedKind == FEED_PYTH_V2 then
    let pubTime ← loadU64 sfData PythOff.publishTime
    SolanaM.require (pubTime > curTs || curTs - pubTime <= (curSlot - expirySlot) / 3) EErr.notExpired
  let maxSC ← mulDiv64 sPrice sMaxConf BPS_DEN
  SolanaM.require (sConf <= maxSC) OErr.feedWideConf

  let minP ← loadU64 d EwoOff.minSettlePrice
  let maxP ← loadU64 d EwoOff.maxSettlePrice
  SolanaM.require (sPrice >= minP && sPrice <= maxP) EErr.badSettlePrice

  let curMark ← loadU64 mData MktOff.markPrice
  storeU64 d EwoOff.settledPrice sPrice
  if curMark == sPrice then
    storeU8 d EwoOff.state STATE_TERMINATED
  else
    storeU8 d EwoOff.state STATE_SETTLING

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitEwmaOracle input
  else if op == 1 then handleCrank input
  else if op == 2 then handleTriggerSettle input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.EwmaOracle
