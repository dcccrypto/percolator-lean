import Percolator.EwmaOracle
import Percolator.Oracles.Audit.OracleAdapter

/-!
# Percolator.Oracles.Audit.EwmaOracle

User-facing audit promises over REAL compiled `Percolator.EwmaOracle.dispatch` under
`AgaveTxBounds`, paired with concrete outer-existential `*NV` witnesses:
- Op 0 (`handleInitEwmaOracle`): signer auth, SHA-256 PDA, active market, `evBudgetOkU64`, frame.
- Op 1 (`handleCrank`): Custom & Pyth V2 validity/price binding, after-hours fallback, CPI
  target/metas/signer binding, `STATE_SETTLING` irreversibility + frame, pre-CPI rejections.
- Op 2 (`handleTriggerSettle`): terminal post-expiry Custom & Pyth V2 (`#50`) latch + frame.
- Dispatch surface: unknown (`op ≥ 3`) or empty opcodes reject pre-CPI.

## Named Trust Assumptions
- **`ClockSysvar`:** Runtime Clock sysvar supplies `c.slot` and `unixTimestamp`.
- **`CoreOracleCpi`:** Op 1 invokes `UpdateOracle` via PDA `["ewo", cfg, bump]` over
  arbitrary `cpiH : VerifyCpiHandler`.
-/
namespace Percolator.Oracles.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle

/-! ### Direct Execution Wrappers on REAL `Percolator.EwmaOracle.dispatch` -/

abbrev runEwma (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.EwmaOracle.dispatch ms sg ix

abbrev ewmaOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.EwmaOracle.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev ewmaDispatchWith (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler) : SvmStep Unit :=
  Percolator.EwmaOracle.dispatch ACC_MEM_LO
    { serializeTx c ms sg ix pid with cpiHandler := cpiH }

abbrev EwmaLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

/-! ### Decoded View & Canonical Builders -/

/-- Decoded core fields of an `EwmaOracleCfg` account (`EwoOff`, 376 bytes, all 29 fields). -/
structure EwmaView where
  magic            : UInt32
  state            : UInt8
  pdaBump          : UInt8
  feedKind         : UInt8
  settleFeedKind   : UInt8
  flags            : UInt8
  mode             : UInt8
  ahBandBps        : UInt16
  percProg         : Pubkey
  market           : Pubkey
  liveFeed         : Pubkey
  liveFeedOwner    : Pubkey
  liveFeedId       : Pubkey
  settleFeed       : Pubkey
  settleFeedOwner  : Pubkey
  settleFeedId     : Pubkey
  maxFeedAge       : UInt64
  maxConfBps       : UInt64
  markHorizonSlots : UInt64
  expirySlot       : UInt64
  minSettlePrice   : UInt64
  maxSettlePrice   : UInt64
  settleMaxAge     : UInt64
  settleMaxConfBps : UInt64
  ewmaPrice        : UInt64
  settledPrice     : UInt64
  lastCrankSlot    : UInt64
  decaySlots       : UInt64
  lastLivePrice    : UInt64
  deriving DecidableEq, Repr

/-- Little-endian `UInt16` read from a `ByteArray`. -/
def byteArrayReadU16 (data : ByteArray) (off : Nat) : UInt16 :=
  (byteArrayRead data off).toUInt16 ||| ((byteArrayRead data (off + 1)).toUInt16 <<< 8)

def readEwma (data : ByteArray) : EwmaView :=
  { magic            := byteArrayReadU32 data EwoOff.magic.toNat
  , state            := byteArrayRead data EwoOff.state.toNat
  , pdaBump          := byteArrayRead data EwoOff.pdaBump.toNat
  , feedKind         := byteArrayRead data EwoOff.feedKind.toNat
  , settleFeedKind   := byteArrayRead data EwoOff.settleFeedKind.toNat
  , flags            := byteArrayRead data EwoOff.flags.toNat
  , mode             := byteArrayRead data EwoOff.mode.toNat
  , ahBandBps        := byteArrayReadU16 data EwoOff.ahBandBps.toNat
  , percProg         := byteArrayReadPubkey data EwoOff.percProg.toNat
  , market           := byteArrayReadPubkey data EwoOff.market.toNat
  , liveFeed         := byteArrayReadPubkey data EwoOff.liveFeed.toNat
  , liveFeedOwner    := byteArrayReadPubkey data EwoOff.liveFeedOwner.toNat
  , liveFeedId       := byteArrayReadPubkey data EwoOff.liveFeedId.toNat
  , settleFeed       := byteArrayReadPubkey data EwoOff.settleFeed.toNat
  , settleFeedOwner  := byteArrayReadPubkey data EwoOff.settleFeedOwner.toNat
  , settleFeedId     := byteArrayReadPubkey data EwoOff.settleFeedId.toNat
  , maxFeedAge       := byteArrayReadU64 data EwoOff.maxFeedAge.toNat
  , maxConfBps       := byteArrayReadU64 data EwoOff.maxConfBps.toNat
  , markHorizonSlots := byteArrayReadU64 data EwoOff.markHorizonSlots.toNat
  , expirySlot       := byteArrayReadU64 data EwoOff.expirySlot.toNat
  , minSettlePrice   := byteArrayReadU64 data EwoOff.minSettlePrice.toNat
  , maxSettlePrice   := byteArrayReadU64 data EwoOff.maxSettlePrice.toNat
  , settleMaxAge     := byteArrayReadU64 data EwoOff.settleMaxAge.toNat
  , settleMaxConfBps := byteArrayReadU64 data EwoOff.settleMaxConfBps.toNat
  , ewmaPrice        := byteArrayReadU64 data EwoOff.ewmaPrice.toNat
  , settledPrice     := byteArrayReadU64 data EwoOff.settledPrice.toNat
  , lastCrankSlot    := byteArrayReadU64 data EwoOff.lastCrankSlot.toNat
  , decaySlots       := byteArrayReadU64 data EwoOff.decaySlots.toNat
  , lastLivePrice    := byteArrayReadU64 data EwoOff.lastLivePrice.toNat }

/-- All 24 birth-immutable `EwmaOracleCfg` fields match between two views. -/
def EwmaImmutableEq (v1 v0 : EwmaView) : Prop :=
  v1.magic = v0.magic ∧ v1.pdaBump = v0.pdaBump ∧ v1.feedKind = v0.feedKind ∧
  v1.settleFeedKind = v0.settleFeedKind ∧ v1.flags = v0.flags ∧ v1.mode = v0.mode ∧
  v1.ahBandBps = v0.ahBandBps ∧ v1.percProg = v0.percProg ∧ v1.market = v0.market ∧
  v1.liveFeed = v0.liveFeed ∧ v1.liveFeedOwner = v0.liveFeedOwner ∧
  v1.liveFeedId = v0.liveFeedId ∧
  v1.settleFeed = v0.settleFeed ∧ v1.settleFeedOwner = v0.settleFeedOwner ∧
  v1.settleFeedId = v0.settleFeedId ∧
  v1.maxFeedAge = v0.maxFeedAge ∧ v1.maxConfBps = v0.maxConfBps ∧
  v1.markHorizonSlots = v0.markHorizonSlots ∧ v1.expirySlot = v0.expirySlot ∧
  v1.minSettlePrice = v0.minSettlePrice ∧ v1.maxSettlePrice = v0.maxSettlePrice ∧
  v1.settleMaxAge = v0.settleMaxAge ∧ v1.settleMaxConfBps = v0.settleMaxConfBps ∧
  v1.decaySlots = v0.decaySlots

/-- Direct `cpiNewP` price binding for a fresh live feed in `EwmaOracle.handleCrank`. -/
def ewmaLiveStepBound (curMark maxAllowedNat : Nat) (feedP cpiNewP : UInt64)
    (isEmpty : Bool) : Prop :=
  let flooredP := if feedP < BPS_DEN then BPS_DEN else feedP
  (isEmpty = true → cpiNewP = flooredP) ∧
  (isEmpty = false →
    min curMark flooredP.toNat ≤ cpiNewP.toNat ∧
    cpiNewP.toNat ≤ max curMark flooredP.toNat ∧
    (if curMark ≤ cpiNewP.toNat then cpiNewP.toNat - curMark ≤ maxAllowedNat
     else curMark - cpiNewP.toNat ≤ maxAllowedNat))

abbrev initEwmaMetas (cfg ewoPda percProg mkt liveFeed : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨ewoPda, false⟩, ⟨percProg, false⟩, ⟨mkt, false⟩, ⟨liveFeed, false⟩ ]

abbrev crankEwmaMetas (cfg mkt liveFeed ewoPda percProg : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨mkt, true⟩, ⟨liveFeed, false⟩, ⟨ewoPda, false⟩, ⟨percProg, false⟩ ]

abbrev triggerSettleMetas (cfg mkt settleFeed percProg : Pubkey) : List TxAccMeta :=
  [ ⟨cfg, true⟩, ⟨mkt, false⟩, ⟨settleFeed, false⟩, ⟨percProg, false⟩ ]

/-! ### Universal Security Promises (7 Promises over Real `EwmaOracle.dispatch`) -/

/-- **Promise 1 (`EwmaInitAuthAndBudget`):** Op 0 enforces signer, SHA-256 PDA, active market,
    staleness/band/mode/horizon caps, `evBudgetOkU64`, commits all 29 `EwoOff` fields, and frame. -/
def EwmaInitAuthAndBudget : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    AgaveTxBounds c ms sg ix → EwmaLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 → ewmaOk c pid ms sg ix = true →
    ∃ cfg ewoPda percProg mkt liveFeed rest a',
      ms = cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest ∧ 72 ≤ ix.size ∧
      cfg.key ∈ sg ∧ metaIsWritable ms cfg.key = true ∧
      (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      (readEwma (c.acctOrEmpty cfg.key).data).magic = 0 ∧
      (c.acctOrEmpty percProg.key).executable = true ∧ percProg.key ≠ pid ∧ ewoPda.key ∉ sg ∧
      Sha256.hash ([0x65, 0x77, 0x6F] ++ pubkeyToBytes cfg.key ++ [byteArrayRead ix 1] ++
        pubkeyToBytes pid ++ pdaMarkerBytes) = pubkeyToBytes ewoPda.key ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat = MAGIC_MARKET ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat = STATUS_ACTIVE ∧
      byteArrayReadPubkey (c.acctOrEmpty mkt.key).data MktOff.oracleAuth.toNat = ewoPda.key ∧
      (byteArrayRead ix 2 = MODE_AFTER_HOURS ∨ byteArrayRead ix 2 = MODE_TERMINAL) ∧
      byteArrayRead ix 3 ≤ FEED_SWITCHBOARD ∧
      (byteArrayReadU16 ix 5).toUInt64 ≤ BPS_DEN ∧
      1 ≤ byteArrayReadU64 ix 8 ∧ byteArrayReadU64 ix 8 ≤ 9000 ∧
      byteArrayReadU64 ix 56 ≤ 9000 ∧
      1 ≤ byteArrayReadU64 ix 24 ∧ byteArrayReadU64 ix 24 ≤ MAX_MARK_HORIZON_SLOTS ∧
      let mData := (c.acctOrEmpty mkt.key).data
      let rawMaxMove := byteArrayReadU64 mData MktOff.maxMoveBps.toNat
      let tradeFeeBps := byteArrayReadU64 mData MktOff.tradeFeeBps.toNat
      let fCfg := byteArrayReadU64 mData MktOff.fundingCfg.toNat
      let maxFundBps := (fCfg >>> 32) &&& 0xFFFF
      let decaySlots := (fCfg >>> 48) &&& 0xFFFF
      evBudgetOkU64 rawMaxMove maxFundBps decaySlots tradeFeeBps (byteArrayReadU64 ix 24) = true ∧
      (runEwma c pid ms sg ix).accts cfg.key = some a' ∧
      let e' := readEwma a'.data
      let sfKey := match rest with | sf :: _ => sf.key | [] => liveFeed.key
      let pinLive : Bool := decide (104 ≤ ix.size) && (byteArrayReadPubkey ix 72 != Pubkey.zero)
      let pinSettle : Bool := decide (136 ≤ ix.size) && (byteArrayReadPubkey ix 104 != Pubkey.zero)
      e'.magic = MAGIC_EWMA_ORACLE ∧ e'.state = STATE_LIVE ∧
      e'.pdaBump = byteArrayRead ix 1 ∧ e'.mode = byteArrayRead ix 2 ∧
      e'.feedKind = byteArrayRead ix 3 ∧ e'.settleFeedKind = byteArrayRead ix 4 ∧
      e'.flags = ((if pinLive then FLAG_PIN_LIVE_FID else 0) |||
        (if pinSettle then FLAG_PIN_SETTLE_FID else 0)) ∧
      e'.ahBandBps = byteArrayReadU16 ix 5 ∧
      e'.percProg = percProg.key ∧ e'.market = mkt.key ∧
      e'.liveFeed = liveFeed.key ∧ e'.liveFeedOwner = (c.acctOrEmpty liveFeed.key).owner ∧
      e'.liveFeedId = (if pinLive then byteArrayReadPubkey ix 72 else Pubkey.zero) ∧
      e'.settleFeed = sfKey ∧ e'.settleFeedOwner = (c.acctOrEmpty sfKey).owner ∧
      e'.settleFeedId = (if pinSettle then byteArrayReadPubkey ix 104 else Pubkey.zero) ∧
      e'.maxFeedAge = byteArrayReadU64 ix 8 ∧ e'.maxConfBps = byteArrayReadU64 ix 16 ∧
      e'.markHorizonSlots = byteArrayReadU64 ix 24 ∧ e'.expirySlot = byteArrayReadU64 ix 32 ∧
      e'.minSettlePrice = byteArrayReadU64 ix 40 ∧ e'.maxSettlePrice = byteArrayReadU64 ix 48 ∧
      e'.settleMaxAge = byteArrayReadU64 ix 56 ∧ e'.settleMaxConfBps = byteArrayReadU64 ix 64 ∧
      e'.settledPrice = 0 ∧
      e'.ewmaPrice = byteArrayReadU64 mData MktOff.markPrice.toNat ∧
      e'.lastLivePrice = byteArrayReadU64 mData MktOff.markPrice.toNat ∧
      e'.lastCrankSlot = c.slot ∧ e'.decaySlots = decaySlots ∧
      (∀ k, k ≠ cfg.key → (runEwma c pid ms sg ix).accts k = c.accts k)

/-- **Promise 2 (`EwmaInitRejectsBadAuthOrBudget`):** Op 0 unconditionally rejects with zero
    state mutation whenever `cfg` is unsigned, already initialized, `maxFeedAge > 9000`,
    `mode ≥ 2`, or the EV<=0 fee-budget check `evBudgetOkU64` fails. -/
def EwmaInitRejectsBadAuthOrBudget : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (cfg ewoPda percProg mkt liveFeed : TxAccMeta)
    (rest : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    let ms := cfg :: ewoPda :: percProg :: mkt :: liveFeed :: rest
    AgaveTxBounds c ms sg ix →
    72 ≤ ix.size →
    byteArrayRead ix 0 = 0 →
    (cfg.key ∉ sg ∨
     (readEwma (c.acctOrEmpty cfg.key).data).magic ≠ 0 ∨
     9000 < byteArrayReadU64 ix 8 ∨
     (byteArrayRead ix 2 ≠ MODE_AFTER_HOURS ∧ byteArrayRead ix 2 ≠ MODE_TERMINAL) ∨
     let mData := (c.acctOrEmpty mkt.key).data
     let rawMaxMove := byteArrayReadU64 mData MktOff.maxMoveBps.toNat
     let tradeFeeBps := byteArrayReadU64 mData MktOff.tradeFeeBps.toNat
     let fCfg := byteArrayReadU64 mData MktOff.fundingCfg.toNat
     evBudgetOkU64 rawMaxMove ((fCfg >>> 32) &&& 0xFFFF) ((fCfg >>> 48) &&& 0xFFFF)
       tradeFeeBps (byteArrayReadU64 ix 24) = false) →
    ewmaOk c pid ms sg ix = false ∧
    (runEwma c pid ms sg ix).accts = c.accts

/-- **Promise 3 (`EwmaCrankGuardAndBounds`):** Op 1 over arbitrary `cpiH` enforces config/market
    guards, binds `UpdateOracle` CPI target/metas/signer seeds, proves Custom & Pyth V2 validity
    and `ewmaLiveStepBound` or non-empty after-hours band safety, and proves post-state/frame
    (incl. `STATE_SETTLING` irreversibility). -/
def EwmaCrankGuardAndBounds : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpiH : VerifyCpiHandler) (post : SvmState),
    AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 1 →
    ewmaDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ cfg mkt liveFeed ewoPda percProg rest inv,
      ms = cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest ∧
      metaIsWritable ms cfg.key = true ∧ (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      let e0 := readEwma (c.acctOrEmpty cfg.key).data
      let mData := (c.acctOrEmpty mkt.key).data
      let curMark := byteArrayReadU64 mData MktOff.markPrice.toNat
      let lastSlot := byteArrayReadU64 mData MktOff.lastOracleSlot.toNat
      let rawMaxMove := byteArrayReadU64 mData MktOff.maxMoveBps.toNat
      let isEmpty :=
        byteArrayReadU64 mData MktOff.oiLong.toNat == 0 &&
        byteArrayReadU64 mData MktOff.oiShort.toNat == 0 &&
        byteArrayReadU64 mData MktOff.rawBasisLong.toNat == 0 &&
        byteArrayReadU64 mData MktOff.rawBasisShort.toNat == 0
      let effMaxMove :=
        if c.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
      let maxAllowedNat := curMark.toNat * effMaxMove.toNat / BPS_DEN.toNat
      e0.magic = MAGIC_EWMA_ORACLE ∧
      (e0.state = STATE_LIVE ∨ e0.state = STATE_SETTLING) ∧
      percProg.key = e0.percProg ∧
      mkt.key = e0.market ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      mData.size = MktOff.size.toNat ∧
      byteArrayReadU32 mData MktOff.magic.toNat = MAGIC_MARKET ∧
      UpdateOracleCpiBound post inv percProg.key mkt.key ewoPda.key cfg.key
        [0x65, 0x77, 0x6F] e0.pdaBump ∧
      post.readU8 (inv.dataPtr + 9) = 0 ∧
      post.readU64 (inv.dataPtr + 10) = 0 ∧
      let cpiNewP := post.readU64 (inv.dataPtr + 1)
      let lData := (c.acctOrEmpty liveFeed.key).data
      (e0.state = STATE_SETTLING →
        (isEmpty = true → cpiNewP = e0.settledPrice) ∧
        (isEmpty = false →
          min curMark.toNat e0.settledPrice.toNat ≤ cpiNewP.toNat ∧
          cpiNewP.toNat ≤ max curMark.toNat e0.settledPrice.toNat ∧
          (if curMark ≤ e0.settledPrice then cpiNewP.toNat - curMark.toNat ≤ maxAllowedNat
           else curMark.toNat - cpiNewP.toNat ≤ maxAllowedNat))) ∧
      (e0.state = STATE_LIVE →
        liveFeed.key = e0.liveFeed ∧
        (c.acctOrEmpty liveFeed.key).owner = e0.liveFeedOwner ∧
        (e0.feedKind = FEED_PYTH_V2 → (e0.flags &&& FLAG_PIN_LIVE_FID) ≠ 0 →
          (readPythV2 lData).feedId = e0.liveFeedId) ∧
        ((e0.feedKind ≤ FEED_SWITCHBOARD ∧
          (isEmpty = true → BPS_DEN ≤ cpiNewP ∧ cpiNewP ≤ MAX_PRICE) ∧
          (isEmpty = false →
            (if curMark ≤ cpiNewP then cpiNewP.toNat - curMark.toNat ≤ maxAllowedNat
             else curMark.toNat - cpiNewP.toNat ≤ maxAllowedNat)) ∧
          (e0.feedKind = FEED_CUSTOM →
            ∃ feedP feedC,
              customValidQuote lData c.slot e0.maxFeedAge e0.maxConfBps feedP feedC ∧
              ewmaLiveStepBound curMark.toNat maxAllowedNat feedP cpiNewP isEmpty) ∧
          (e0.feedKind = FEED_PYTH_V2 →
            ∃ feedP feedC,
              pythValidQuote lData c.slot c.unixTimestamp e0.maxFeedAge e0.maxConfBps feedP feedC ∧
              ewmaLiveStepBound curMark.toNat maxAllowedNat feedP cpiNewP isEmpty)) ∨
         ((e0.feedKind = FEED_CUSTOM →
            ¬ ∃ feedP feedC, customValidQuote lData c.slot e0.maxFeedAge e0.maxConfBps feedP feedC) ∧
          (e0.feedKind = FEED_PYTH_V2 →
            ¬ ∃ feedP feedC,
              pythValidQuote lData c.slot c.unixTimestamp e0.maxFeedAge e0.maxConfBps feedP feedC) ∧
          isEmpty = false ∧ cpiNewP ≠ curMark ∧
          let premBiased := byteArrayReadU64 mData MktOff.premiumEwma.toNat
          premBiased ≠ 0 ∧ premBiased ≠ PREM_ZERO ∧
          (BPS_DEN ≤ curMark → curMark ≤ MAX_PRICE → rawMaxMove ≤ BPS_DEN →
            (if curMark ≤ cpiNewP then cpiNewP.toNat - curMark.toNat ≤ maxAllowedNat
             else curMark.toNat - cpiNewP.toNat ≤ maxAllowedNat)) ∧
          (e0.ahBandBps ≠ 0 → e0.lastLivePrice ≠ 0 →
            let bandDelta :=
              UInt64.ofNat (e0.lastLivePrice.toNat * e0.ahBandBps.toNat / BPS_DEN.toNat)
            let bandLo := if e0.lastLivePrice > bandDelta + BPS_DEN
                          then e0.lastLivePrice - bandDelta else BPS_DEN
            let bandHi := if e0.lastLivePrice ≤ MAX_PRICE - bandDelta
                          then e0.lastLivePrice + bandDelta else MAX_PRICE
            (PREM_ZERO < premBiased → curMark < bandHi ∧ cpiNewP ≤ bandHi) ∧
            (premBiased < PREM_ZERO → bandLo < curMark ∧ bandLo ≤ cpiNewP))))) ∧
      (EwmaLive c ms →
        ∃ a', (commitTx c ms sg post).accts cfg.key = some a' ∧
          let e1 := readEwma a'.data
          EwmaImmutableEq e1 e0 ∧
          e1.ewmaPrice = cpiNewP ∧ e1.lastCrankSlot = c.slot ∧
          (e0.state = STATE_SETTLING →
            e1.settledPrice = e0.settledPrice ∧ e1.lastLivePrice = e0.lastLivePrice ∧
            e1.state = (if cpiNewP == e0.settledPrice then STATE_TERMINATED else STATE_SETTLING)) ∧
          (e0.state = STATE_LIVE → e1.state = STATE_LIVE ∧ e1.settledPrice = e0.settledPrice) ∧
          (∀ k, k ≠ cfg.key → k ≠ mkt.key → (commitTx c ms sg post).accts k = c.accts k))

/-- **Promise 4 (`EwmaCrankRejectsTerminatedOrSpoofed`):** Op 1 fails BEFORE any CPI
    (`t.cpiTrace = []`) over arbitrary `cpiH` whenever `state ∉ {STATE_LIVE, STATE_SETTLING}`,
    `percProg`/`mkt` mismatches config, OR in `STATE_LIVE` when `liveFeed`/`liveFeedOwner`
    mismatches config or an empty / zero-drift (`C-1`) market hits an invalid, stale, or
    wide-conf Custom or Pyth V2 feed. -/
def EwmaCrankRejectsTerminatedOrSpoofed : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (cfg mkt liveFeed ewoPda percProg : TxAccMeta)
    (rest : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler),
    let ms := cfg :: mkt :: liveFeed :: ewoPda :: percProg :: rest
    AgaveTxBounds c ms sg ix →
    0 < ix.size →
    byteArrayRead ix 0 = 1 →
    (let e0 := readEwma (c.acctOrEmpty cfg.key).data
     let mData := (c.acctOrEmpty mkt.key).data
     let lData := (c.acctOrEmpty liveFeed.key).data
     let isEmpty :=
       byteArrayReadU64 mData MktOff.oiLong.toNat == 0 &&
       byteArrayReadU64 mData MktOff.oiShort.toNat == 0 &&
       byteArrayReadU64 mData MktOff.rawBasisLong.toNat == 0 &&
       byteArrayReadU64 mData MktOff.rawBasisShort.toNat == 0
     let premBiased := byteArrayReadU64 mData MktOff.premiumEwma.toNat
     let noDrift := isEmpty = true ∨ premBiased = 0 ∨ premBiased = PREM_ZERO
     let f0 := readCustomFeed lData
     let p0 := readPythV2 lData
     (e0.state ≠ STATE_LIVE ∧ e0.state ≠ STATE_SETTLING) ∨
     percProg.key ≠ e0.percProg ∨
     mkt.key ≠ e0.market ∨
     (e0.state = STATE_LIVE ∧
       (liveFeed.key ≠ e0.liveFeed ∨
        (c.acctOrEmpty liveFeed.key).owner ≠ e0.liveFeedOwner ∨
        (noDrift ∧ e0.feedKind = FEED_CUSTOM ∧
          (lData.size < FeedOff.size.toNat ∨ f0.magic ≠ MAGIC_FEED ∨
           c.slot < f0.publishSlot ∨ e0.maxFeedAge < c.slot - f0.publishSlot ∨
           f0.price = 0 ∨ MAX_PRICE < f0.price ∨
           f0.price.toNat * e0.maxConfBps.toNat / BPS_DEN.toNat < f0.conf.toNat)) ∨
        (noDrift ∧ e0.feedKind = FEED_PYTH_V2 ∧
          (lData.size < PythOff.minSize.toNat ∨ p0.disc ≠ DISC_PYTH_V2 ∨ p0.verLevel ≠ 1 ∨
           ((e0.flags &&& FLAG_PIN_LIVE_FID) ≠ 0 ∧ p0.feedId ≠ e0.liveFeedId) ∨
           p0.rawPrice = 0 ∨ (p0.rawPrice >>> 63) ≠ 0 ∨
           ¬ pythFreshOk p0 c.slot c.unixTimestamp e0.maxFeedAge ∨
           ∃ pE6 cE6, pythScaleOk p0.rawPrice p0.rawConf p0.rawExpo pE6 cE6 ∧
             pE6.toNat * e0.maxConfBps.toNat / BPS_DEN.toNat < cE6.toNat))))) →
    (∃ e t, ewmaDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    ewmaOk c pid ms sg ix = false ∧
    (runEwma c pid ms sg ix).accts = c.accts

/-- **Promise 5 (`EwmaTriggerSettleMonotonicAndFrame`):** Op 2 enforces `MODE_TERMINAL`,
    `STATE_LIVE`, active market, `expirySlot ≤ c.slot`, Custom & Pyth V2 (`#50`, `FLAG_PIN_SETTLE_FID`)
    validity/bounds, latches `settledPrice` + `STATE_SETTLING`/`STATE_TERMINATED`, and frame. -/
def EwmaTriggerSettleMonotonicAndFrame : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    AgaveTxBounds c ms sg ix → EwmaLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 2 → ewmaOk c pid ms sg ix = true →
    ∃ cfg mkt settleFeed percProg rest a',
      ms = cfg :: mkt :: settleFeed :: percProg :: rest ∧
      metaIsWritable ms cfg.key = true ∧ (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = EwoOff.size.toNat ∧
      let e0 := readEwma (c.acctOrEmpty cfg.key).data
      let sData := (c.acctOrEmpty settleFeed.key).data
      let effMaxAge :=
        if e0.settleFeedKind != e0.feedKind || e0.settleMaxAge < e0.maxFeedAge
        then e0.settleMaxAge else e0.maxFeedAge
      e0.magic = MAGIC_EWMA_ORACLE ∧
      e0.mode = MODE_TERMINAL ∧
      e0.state = STATE_LIVE ∧
      percProg.key = e0.percProg ∧
      mkt.key = e0.market ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat = STATUS_ACTIVE ∧
      e0.expirySlot ≤ c.slot ∧
      settleFeed.key = e0.settleFeed ∧
      (c.acctOrEmpty settleFeed.key).owner = e0.settleFeedOwner ∧
      (runEwma c pid ms sg ix).accts cfg.key = some a' ∧
      let e1 := readEwma a'.data
      EwmaImmutableEq e1 e0 ∧
      e1.ewmaPrice = e0.ewmaPrice ∧
      e1.lastCrankSlot = e0.lastCrankSlot ∧
      e1.lastLivePrice = e0.lastLivePrice ∧
      (e1.state = STATE_SETTLING ∨ e1.state = STATE_TERMINATED) ∧
      e0.minSettlePrice ≤ e1.settledPrice ∧
      e1.settledPrice ≤ e0.maxSettlePrice ∧
      (e0.settleFeedKind = FEED_CUSTOM →
        let f0 := readCustomFeed sData
        e0.expirySlot ≤ f0.publishSlot ∧
        customValidQuote sData c.slot effMaxAge e0.settleMaxConfBps f0.price f0.conf ∧
        e1.settledPrice = f0.price ∧
        e1.state = (if byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat == f0.price
                    then STATE_TERMINATED else STATE_SETTLING)) ∧
      (e0.settleFeedKind = FEED_PYTH_V2 →
        let p0 := readPythV2 sData
        ((e0.flags &&& FLAG_PIN_SETTLE_FID) ≠ 0 → p0.feedId = e0.settleFeedId) ∧
        e0.expirySlot ≤ p0.postedSlot ∧
        (c.unixTimestamp < p0.publishTime ∨
          c.unixTimestamp - p0.publishTime ≤ (c.slot - e0.expirySlot) / 3) ∧
        ∃ feedP feedC,
          pythValidQuote sData c.slot c.unixTimestamp effMaxAge e0.settleMaxConfBps feedP feedC ∧
          e1.settledPrice = feedP ∧
          e1.state = (if byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat == feedP
                      then STATE_TERMINATED else STATE_SETTLING)) ∧
      (∀ k, k ≠ cfg.key → (runEwma c pid ms sg ix).accts k = c.accts k)

/-- **Promise 6 (`EwmaTriggerSettleRejectsAfterHoursOrPremature`):** Op 2 unconditionally
    rejects with zero state change whenever `mode ≠ MODE_TERMINAL`, `state ≠ STATE_LIVE`,
    `c.slot < expirySlot`, or a Custom or Pyth V2 settle feed fails format, pinned `feedId`,
    freshness, post-expiry (`postedSlot` / `#50` `publishTime`), or settle price bounds. -/
def EwmaTriggerSettleRejectsAfterHoursOrPremature : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (cfg mkt settleFeed percProg : TxAccMeta)
    (rest : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    let ms := cfg :: mkt :: settleFeed :: percProg :: rest
    AgaveTxBounds c ms sg ix →
    0 < ix.size →
    byteArrayRead ix 0 = 2 →
    (let e0 := readEwma (c.acctOrEmpty cfg.key).data
     let sData := (c.acctOrEmpty settleFeed.key).data
     let effMaxAge :=
       if e0.settleFeedKind != e0.feedKind || e0.settleMaxAge < e0.maxFeedAge
       then e0.settleMaxAge else e0.maxFeedAge
     e0.mode ≠ MODE_TERMINAL ∨
     e0.state ≠ STATE_LIVE ∨
     c.slot < e0.expirySlot ∨
     (e0.settleFeedKind = FEED_CUSTOM ∧
       let f0 := readCustomFeed sData
       (f0.publishSlot < e0.expirySlot ∨
        f0.price < e0.minSettlePrice ∨
        e0.maxSettlePrice < f0.price)) ∨
     (e0.settleFeedKind = FEED_PYTH_V2 ∧
       let p0 := readPythV2 sData
       (sData.size < PythOff.minSize.toNat ∨ p0.disc ≠ DISC_PYTH_V2 ∨ p0.verLevel ≠ 1 ∨
        ((e0.flags &&& FLAG_PIN_SETTLE_FID) ≠ 0 ∧ p0.feedId ≠ e0.settleFeedId) ∨
        p0.rawPrice = 0 ∨ (p0.rawPrice >>> 63) ≠ 0 ∨
        ¬ pythFreshOk p0 c.slot c.unixTimestamp effMaxAge ∨
        p0.postedSlot < e0.expirySlot ∨
        (p0.publishTime ≤ c.unixTimestamp ∧
          (c.slot - e0.expirySlot) / 3 < c.unixTimestamp - p0.publishTime) ∨
        ∃ pE6 cE6, pythScaleOk p0.rawPrice p0.rawConf p0.rawExpo pE6 cE6 ∧
          (pE6 < e0.minSettlePrice ∨ e0.maxSettlePrice < pE6)))) →
    ewmaOk c pid ms sg ix = false ∧
    (runEwma c pid ms sg ix).accts = c.accts

/-- **Promise 7 (`EwmaUnknownOpRejects`):** Empty instruction data or any opcode `≥ 3`
    fails pre-CPI with zero account state change. -/
def EwmaUnknownOpRejects : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpiH : VerifyCpiHandler),
    AgaveTxBounds c ms sg ix →
    (ix.size = 0 ∨ 3 ≤ byteArrayRead ix 0) →
    (∃ e t, ewmaDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    ewmaOk c pid ms sg ix = false ∧
    (runEwma c pid ms sg ix).accts = c.accts

/-! ### 1-to-1 Concrete Non-Vacuity Witnesses (`*NV`) -/

def EwmaInitAuthAndBudgetNV : Prop :=
  ∃ (c : Chain) (pid cfg ewoPda percProg mkt liveFeed : Pubkey) (ix : ByteArray) (a' : ChainAcct),
    let ms := initEwmaMetas cfg ewoPda percProg mkt liveFeed
    AgaveTxBounds c ms [cfg] ix ∧ EwmaLive c ms ∧ 136 ≤ ix.size ∧ byteArrayRead ix 0 = 0 ∧
    (readEwma (c.acctOrEmpty cfg).data).magic = 0 ∧ ewmaOk c pid ms [cfg] ix = true ∧
    (runEwma c pid ms [cfg] ix).accts cfg = some a' ∧
    (readEwma a'.data).magic = MAGIC_EWMA_ORACLE ∧
    (readEwma a'.data).state = STATE_LIVE ∧ (readEwma a'.data).market = mkt ∧
    (readEwma a'.data).flags = (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) ∧
    (readEwma a'.data).liveFeedId ≠ Pubkey.zero ∧
    (readEwma a'.data).settleFeedId ≠ Pubkey.zero

def EwmaInitRejectsBadAuthOrBudgetNV : Prop :=
  ∃ (c : Chain) (pid cfg ewoPda percProg mkt liveFeed : Pubkey) (ix : ByteArray),
    let ms := initEwmaMetas cfg ewoPda percProg mkt liveFeed
    AgaveTxBounds c ms [] ix ∧ AgaveTxBounds c ms [cfg] ix ∧
    72 ≤ ix.size ∧ byteArrayRead ix 0 = 0 ∧
    ewmaOk c pid ms [] ix = false ∧ (runEwma c pid ms [] ix).accts = c.accts ∧
    ewmaOk c pid ms [cfg] ix = true

def EwmaCrankGuardAndBoundsNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (post : SvmState),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1]⟩
    AgaveTxBounds c ms [] ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    (readEwma (c.acctOrEmpty cfg).data).state = STATE_LIVE ∧
    ewmaDispatchWith c pid ms [] ix cpiH = .ok () post

def EwmaCrankRejectsTerminatedOrSpoofedNV : Prop :=
  ∃ (cTerm cLive : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (e : UInt64) (t post : SvmState),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1]⟩
    AgaveTxBounds cTerm ms [] ix ∧ AgaveTxBounds cLive ms [] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    (readEwma (cTerm.acctOrEmpty cfg).data).state = STATE_TERMINATED ∧
    (readEwma (cLive.acctOrEmpty cfg).data).state = STATE_LIVE ∧
    ewmaDispatchWith cTerm pid ms [] ix cpiH = .err e t ∧ t.cpiTrace = [] ∧
    ewmaOk cTerm pid ms [] ix = false ∧ (runEwma cTerm pid ms [] ix).accts = cTerm.accts ∧
    ewmaDispatchWith cLive pid ms [] ix cpiH = .ok () post

def EwmaTriggerSettleMonotonicAndFrameNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt settleFeed percProg : Pubkey) (a' : ChainAcct),
    let ms := triggerSettleMetas cfg mkt settleFeed percProg
    let ix : ByteArray := ⟨#[2]⟩
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
    (readEwma (c.acctOrEmpty cfg).data).mode = MODE_TERMINAL ∧
    (readEwma (c.acctOrEmpty cfg).data).state = STATE_LIVE ∧
    ewmaOk c pid ms [] ix = true ∧ (runEwma c pid ms [] ix).accts cfg = some a' ∧
    EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg).data) ∧
    (readEwma a'.data).state = STATE_SETTLING

def EwmaTriggerSettleRejectsAfterHoursOrPrematureNV : Prop :=
  ∃ (cAh cTerm : Chain) (pid cfg mkt settleFeed percProg : Pubkey),
    let ms := triggerSettleMetas cfg mkt settleFeed percProg
    let ix : ByteArray := ⟨#[2]⟩
    AgaveTxBounds cAh ms [] ix ∧ AgaveTxBounds cTerm ms [] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧
    (readEwma (cAh.acctOrEmpty cfg).data).mode = MODE_AFTER_HOURS ∧
    (readEwma (cTerm.acctOrEmpty cfg).data).mode = MODE_TERMINAL ∧
    ewmaOk cAh pid ms [] ix = false ∧ (runEwma cAh pid ms [] ix).accts = cAh.accts ∧
    ewmaOk cTerm pid ms [] ix = true

def EwmaCrankPythLoadedNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (post : SvmState) (inv : CpiInvocation),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1]⟩
    let e0 := readEwma (c.acctOrEmpty cfg).data
    let mData := (c.acctOrEmpty mkt).data
    let p0 := readPythV2 (c.acctOrEmpty liveFeed).data
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧
    e0.state = STATE_LIVE ∧ e0.feedKind = FEED_PYTH_V2 ∧
    (e0.flags &&& FLAG_PIN_LIVE_FID) ≠ 0 ∧
    p0.feedId = e0.liveFeedId ∧
    p0.rawExpo = (0 - 8 : UInt32) ∧
    byteArrayReadU64 mData MktOff.oiLong.toNat ≠ 0 ∧
    ewmaDispatchWith c pid ms [] ix cpiH = .ok () post ∧
    post.cpiTrace = [inv] ∧
    post.readU64 (inv.dataPtr + 1) ≠ byteArrayReadU64 mData MktOff.markPrice.toNat

def EwmaCrankSettlingNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (post : SvmState) (inv : CpiInvocation) (a' : ChainAcct),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1]⟩
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧
    (readEwma (c.acctOrEmpty cfg).data).state = STATE_SETTLING ∧
    byteArrayReadU64 (c.acctOrEmpty mkt).data MktOff.oiLong.toNat ≠ 0 ∧
    ewmaDispatchWith c pid ms [] ix cpiH = .ok () post ∧
    post.cpiTrace = [inv] ∧
    (commitTx c ms [] post).accts cfg = some a' ∧
    EwmaImmutableEq (readEwma a'.data) (readEwma (c.acctOrEmpty cfg).data) ∧
    (readEwma a'.data).settledPrice = (readEwma (c.acctOrEmpty cfg).data).settledPrice ∧
    (readEwma a'.data).state = STATE_SETTLING

def EwmaCrankAfterHoursNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt liveFeed ewoPda percProg : Pubkey)
    (cpiH : VerifyCpiHandler) (post : SvmState) (inv : CpiInvocation),
    let ms := crankEwmaMetas cfg mkt liveFeed ewoPda percProg
    let ix : ByteArray := ⟨#[1]⟩
    let e0 := readEwma (c.acctOrEmpty cfg).data
    let mData := (c.acctOrEmpty mkt).data
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧
    e0.mode = MODE_AFTER_HOURS ∧ e0.state = STATE_LIVE ∧ e0.feedKind = FEED_PYTH_V2 ∧
    ¬ pythFreshOk (readPythV2 (c.acctOrEmpty liveFeed).data) c.slot c.unixTimestamp e0.maxFeedAge ∧
    byteArrayReadU64 mData MktOff.oiLong.toNat ≠ 0 ∧
    byteArrayReadU64 mData MktOff.premiumEwma.toNat ≠ PREM_ZERO ∧
    ewmaDispatchWith c pid ms [] ix cpiH = .ok () post ∧
    post.cpiTrace = [inv] ∧
    post.readU64 (inv.dataPtr + 1) ≠ byteArrayReadU64 mData MktOff.markPrice.toNat

def EwmaTriggerSettlePythNV : Prop :=
  ∃ (c : Chain) (pid cfg mkt settleFeed percProg : Pubkey) (a' : ChainAcct),
    let ms := triggerSettleMetas cfg mkt settleFeed percProg
    let ix : ByteArray := ⟨#[2]⟩
    let e0 := readEwma (c.acctOrEmpty cfg).data
    let p0 := readPythV2 (c.acctOrEmpty settleFeed).data
    AgaveTxBounds c ms [] ix ∧ EwmaLive c ms ∧
    e0.mode = MODE_TERMINAL ∧ e0.state = STATE_LIVE ∧ e0.settleFeedKind = FEED_PYTH_V2 ∧
    (e0.flags &&& FLAG_PIN_SETTLE_FID) ≠ 0 ∧ p0.rawExpo = (0 - 8 : UInt32) ∧
    ewmaOk c pid ms [] ix = true ∧
    (runEwma c pid ms [] ix).accts cfg = some a' ∧
    EwmaImmutableEq (readEwma a'.data) e0 ∧
    (readEwma a'.data).state = STATE_SETTLING

def EwmaUnknownOpRejectsNV : Prop :=
  ∃ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (ixBad ixGood : ByteArray)
    (cpiH : VerifyCpiHandler) (e : UInt64) (t post : SvmState),
    AgaveTxBounds c ms [] ixBad ∧
    AgaveTxBounds c ms [] ixGood ∧
    3 ≤ byteArrayRead ixBad 0 ∧
    0 < ixGood.size ∧
    ewmaDispatchWith c pid ms [] ixBad cpiH = .err e t ∧
    t.cpiTrace = [] ∧
    ewmaOk c pid ms [] ixBad = false ∧
    (runEwma c pid ms [] ixBad).accts = c.accts ∧
    ewmaDispatchWith c pid ms [] ixGood cpiH = .ok () post

/-! ### Master `EwmaOracle` Audit Promise Bundle -/

@[irreducible] def EwmaOraclePromises : Prop :=
  EwmaInitAuthAndBudget ∧
  EwmaInitRejectsBadAuthOrBudget ∧
  EwmaCrankGuardAndBounds ∧
  EwmaCrankRejectsTerminatedOrSpoofed ∧
  EwmaTriggerSettleMonotonicAndFrame ∧
  EwmaTriggerSettleRejectsAfterHoursOrPremature ∧
  EwmaUnknownOpRejects ∧
  EwmaInitAuthAndBudgetNV ∧
  EwmaInitRejectsBadAuthOrBudgetNV ∧
  EwmaCrankGuardAndBoundsNV ∧
  EwmaCrankRejectsTerminatedOrSpoofedNV ∧
  EwmaCrankPythLoadedNV ∧
  EwmaCrankSettlingNV ∧
  EwmaCrankAfterHoursNV ∧
  EwmaTriggerSettleMonotonicAndFrameNV ∧
  EwmaTriggerSettlePythNV ∧
  EwmaTriggerSettleRejectsAfterHoursOrPrematureNV ∧
  EwmaUnknownOpRejectsNV

end Percolator.Oracles.Audit
