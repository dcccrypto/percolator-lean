import Percolator.OracleAdapter
import Percolator.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Oracles.Audit.OracleAdapter

User-facing audit promises over REAL compiled `Percolator.OracleAdapter.dispatch` under
`AgaveTxBounds`, paired with concrete outer-existential `*NV` witnesses:
- Op 0 (`handleInitAdapter`): signer auth, pinning, staleness/bps caps, non-adapter frame.
- Op 1 (`handleCrank`): auth/feed/Pyth-V2/Custom/Hybrid guards, CPI target/metas/signer
  binding, direct `cpiNewP` + funding clamp, and crank post-state/frame.
- Dispatch surface: unknown (`≥ 2`) or empty opcodes reject pre-CPI.

## Named Trust Assumptions
- **`ClockSysvar`:** Runtime Clock sysvar supplies `c.slot` and `unixTimestamp`.
- **`CoreOracleCpi`:** Op 1 invokes `UpdateOracle` via PDA `["orac", adp, bump]` over
  arbitrary `cpiH : VerifyCpiHandler`.
-/
namespace Percolator.Oracles.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.OracleAdapter

/-! ### Direct Execution Wrappers on REAL `Percolator.OracleAdapter.dispatch` -/

abbrev runAdapter (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.OracleAdapter.dispatch ms sg ix

abbrev adapterOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.OracleAdapter.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev adapterDispatchWith (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler) : SvmStep Unit :=
  Percolator.OracleAdapter.dispatch ACC_MEM_LO
    { serializeTx c ms sg ix pid with cpiHandler := cpiH }

abbrev AdapterLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

/-! ### Decoded Views & Canonical Builders -/

/-- Decoded core fields of an `OracleAdapter` account (`AdpOff`, 312 or 328 bytes). -/
structure AdapterView where
  magic             : UInt32
  pdaBump           : UInt8
  feedType          : UInt8
  quoteFeedType     : UInt8
  flags             : UInt8
  percProg          : Pubkey
  market            : Pubkey
  feedAccount       : Pubkey
  maxFeedAge        : UInt64
  maxConfBps        : UInt64
  fundingBpsPerStep : UInt64
  feedOwner         : Pubkey
  feedId            : Pubkey
  ewmaAlphaBps      : UInt64
  ewmaPrice         : UInt64
  ewmaMaxDevBps     : UInt64
  lastValidBaseSlot : UInt64
  lastBaseId        : UInt64
  deriving DecidableEq, Repr

def readAdapter (b : ByteArray) : AdapterView where
  magic             := byteArrayReadU32 b AdpOff.magic.toNat
  pdaBump           := byteArrayRead b AdpOff.pdaBump.toNat
  feedType          := byteArrayRead b AdpOff.feedType.toNat
  quoteFeedType     := byteArrayRead b AdpOff.quoteFeedType.toNat
  flags             := byteArrayRead b AdpOff.flags.toNat
  percProg          := byteArrayReadPubkey b AdpOff.percProg.toNat
  market            := byteArrayReadPubkey b AdpOff.market.toNat
  feedAccount       := byteArrayReadPubkey b AdpOff.feedAccount.toNat
  maxFeedAge        := byteArrayReadU64 b AdpOff.maxFeedAge.toNat
  maxConfBps        := byteArrayReadU64 b AdpOff.maxConfBps.toNat
  fundingBpsPerStep := byteArrayReadU64 b AdpOff.fundingBpsPerStep.toNat
  feedOwner         := byteArrayReadPubkey b AdpOff.feedOwner.toNat
  feedId            := byteArrayReadPubkey b AdpOff.feedId.toNat
  ewmaAlphaBps      := byteArrayReadU64 b AdpOff.ewmaAlphaBps.toNat
  ewmaPrice         := byteArrayReadU64 b AdpOff.ewmaPrice.toNat
  ewmaMaxDevBps     := byteArrayReadU64 b AdpOff.ewmaMaxDevBps.toNat
  lastValidBaseSlot := byteArrayReadU64 b AdpOff.lastValidBaseSlot.toNat
  lastBaseId        := byteArrayReadU64 b AdpOff.lastBaseId.toNat

/-- Decoded `FEED` custom oracle record (`FeedOff`, 32 bytes). -/
structure CustomFeedView where
  magic       : UInt32
  price       : UInt64
  conf        : UInt64
  publishSlot : UInt64
  deriving DecidableEq, Repr

def readCustomFeed (b : ByteArray) : CustomFeedView where
  magic       := byteArrayReadU32 b FeedOff.magic.toNat
  price       := byteArrayReadU64 b FeedOff.price.toNat
  conf        := byteArrayReadU64 b FeedOff.conf.toNat
  publishSlot := byteArrayReadU64 b FeedOff.publishSlot.toNat

/-- Decoded Pyth Pull Oracle `PriceUpdateV2` record (`PythOff`, `≥ 133` bytes). -/
structure PythV2View where
  disc        : UInt64
  verLevel    : UInt8
  feedId      : Pubkey
  rawPrice    : UInt64
  rawConf     : UInt64
  rawExpo     : UInt32
  publishTime : UInt64
  postedSlot  : UInt64
  deriving DecidableEq, Repr

def readPythV2 (b : ByteArray) : PythV2View where
  disc        := byteArrayReadU64 b 0
  verLevel    := byteArrayRead b PythOff.verLevel.toNat
  feedId      := byteArrayReadPubkey b PythOff.feedId.toNat
  rawPrice    := byteArrayReadU64 b PythOff.price.toNat
  rawConf     := byteArrayReadU64 b PythOff.conf.toNat
  rawExpo     := byteArrayReadU32 b PythOff.expo.toNat
  publishTime := byteArrayReadU64 b PythOff.publishTime.toNat
  postedSlot  := byteArrayReadU64 b PythOff.postedSlot.toNat

/-- Pure E6 price/confidence scaling predicate matching `OracleAdapter.parseOracleFeed`
    for Pyth V2 across every accepted `i32` exponent (`-18 ≤ expo ≤ 6`, incl. `expo = -8`). -/
def pythScaleOk (rawPrice rawConf : UInt64) (rawExpo : UInt32) (feedP feedC : UInt64) : Prop :=
  if (rawExpo &&& 0x80000000) != 0 then
    let negExp := (0 - rawExpo).toUInt64
    negExp ≤ 18 ∧
    (if negExp == 6 then
      feedP = rawPrice ∧ feedC = rawConf
    else if negExp > 6 then
      let div := pow10Loop 1 (negExp - 6)
      feedP = rawPrice / div ∧
      feedC = rawConf / div + (if rawConf % div != 0 then 1 else 0)
    else
      let mult := pow10Loop 1 (6 - negExp)
      feedP = rawPrice * mult ∧ feedP / mult = rawPrice ∧
      feedC = rawConf * mult ∧ feedC / mult = rawConf) ∧
    0 < feedP ∧ feedP ≤ MAX_PRICE
  else
    let posExp := rawExpo.toUInt64
    let mult := pow10Loop 1 (posExp + 6)
    posExp ≤ 6 ∧
    feedP = rawPrice * mult ∧ feedC = rawConf * mult ∧
    feedP / mult = rawPrice ∧ 0 < feedP ∧ feedP ≤ MAX_PRICE ∧
    (rawConf = 0 ∨ feedC / mult = rawConf)

/-- Pure Pyth V2 freshness check: non-negative timestamps, `publishTime` within `maxAge`
    behind or `≤ 30s` ahead of `curTs`, and `postedSlot ≤ curSlot`. -/
def pythFreshOk (p : PythV2View) (curSlot curTs maxAge : UInt64) : Prop :=
  (p.publishTime >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
  ((p.publishTime ≤ curTs ∧ curTs - p.publishTime ≤ maxAge) ∨
   (curTs < p.publishTime ∧ p.publishTime - curTs ≤ 30)) ∧
  p.postedSlot ≤ curSlot

/-- Full Pyth V2 validity (size, disc, `Full` verLevel, positive price, freshness, E6 scale, conf). -/
def pythValidQuote (b : ByteArray) (curSlot curTs maxAge maxConfBps : UInt64)
    (feedP feedC : UInt64) : Prop :=
  let p := readPythV2 b
  PythOff.minSize.toNat ≤ b.size ∧ p.disc = DISC_PYTH_V2 ∧ p.verLevel = 1 ∧
  0 < p.rawPrice ∧ (p.rawPrice >>> 63) = 0 ∧ pythFreshOk p curSlot curTs maxAge ∧
  pythScaleOk p.rawPrice p.rawConf p.rawExpo feedP feedC ∧
  feedC.toNat ≤ feedP.toNat * maxConfBps.toNat / BPS_DEN.toNat

/-- Full Custom `FEED` validity (size, magic, slot freshness, price bounds, confidence ratio). -/
def customValidQuote (b : ByteArray) (curSlot maxAge maxConfBps : UInt64)
    (feedP feedC : UInt64) : Prop :=
  let f := readCustomFeed b
  FeedOff.size.toNat ≤ b.size ∧ f.magic = MAGIC_FEED ∧
  f.publishSlot ≤ curSlot ∧ (curSlot - f.publishSlot) ≤ maxAge ∧
  0 < f.price ∧ f.price ≤ MAX_PRICE ∧
  f.conf.toNat ≤ f.price.toNat * maxConfBps.toNat / BPS_DEN.toNat ∧
  feedP = f.price ∧ feedC = f.conf

/-- Pure publication identifier matching `OracleAdapter.basePublicationId`. -/
def readBasePubId (b : ByteArray) (feedType : UInt8) : UInt64 :=
  if feedType == FEED_CUSTOM then byteArrayReadU64 b FeedOff.publishSlot.toNat
  else if feedType == FEED_PYTH_V2 then byteArrayReadU64 b PythOff.publishTime.toNat
  else if feedType == FEED_CHAINLINK then (byteArrayReadU32 b ChainlinkOff.latestRoundId.toNat).toUInt64
  else byteArrayReadU64 b SwitchboardOff.resSlot.toNat

/-- Pure clamped crank step price matching `OracleAdapter.computeCrankStep`. -/
def crankStepPriceU64 (oldP targetP maxAllowed : UInt64) (isEmpty : Bool) : UInt64 :=
  if isEmpty then targetP
  else if targetP ≥ oldP then
    let raw := targetP - oldP
    oldP + (if raw < maxAllowed then raw else maxAllowed)
  else
    let raw := oldP - targetP
    let s := if raw < maxAllowed then raw else maxAllowed
    if oldP > s then oldP - s else 1

/-- Pure EWMA outlier-spike clamp matching `OracleAdapter.handleCrank`. -/
def ewmaClampFeedU64 (prevEwma feedP maxDevBps : UInt64) : UInt64 :=
  if maxDevBps > 0 && prevEwma > 0 then
    let maxDev :=
      UInt64.ofNat ((prevEwma.toNat * maxDevBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat)
    if feedP > prevEwma then
      if feedP - prevEwma > maxDev then prevEwma + maxDev else feedP
    else
      if prevEwma - feedP > maxDev then
        if prevEwma > maxDev then prevEwma - maxDev else 1
      else feedP
  else feedP

/-- Single-leg non-hybrid price binding covering all 4 `(ewmaAlphaBps, ewmaPrice, ewmaMaxDevBps)`
    configurations: pass-through (`alpha = 0`), initial EWMA seeding (`alpha > 0, prevEwma = 0`),
    unclamped EWMA (`maxDevBps = 0`), and outlier-clamped EWMA (`maxDevBps > 0`). Funding is served before the price:
    the allowed step is Core's largest step minus the funding sent (`cpiFundK`), rounded up to whole price units. -/
def AdapterSingleLegBound (a0 : AdapterView) (oldP rawMaxMove moveDen feedP cpiNewP cpiFundK : UInt64)
    (isEmpty : Bool) : Prop :=
  let maxAllowed :=
    UInt64.ofNat (oldP.toNat * rawMaxMove.toNat / moveDen.toNat - (cpiFundK.toNat + 9_999) / 10_000)
  (a0.ewmaAlphaBps = 0 →
    cpiNewP = crankStepPriceU64 oldP feedP maxAllowed isEmpty ∧
    (1 ≤ oldP → oldP.toNat + oldP.toNat * rawMaxMove.toNat / moveDen.toNat < 2 ^ 64 →
      min oldP.toNat feedP.toNat ≤ cpiNewP.toNat ∧
      cpiNewP.toNat ≤ max oldP.toNat feedP.toNat)) ∧
  (0 < a0.ewmaAlphaBps →
    let capped := ewmaClampFeedU64 a0.ewmaPrice feedP a0.ewmaMaxDevBps
    let blended := ewmaBlendU64 a0.ewmaPrice capped a0.ewmaAlphaBps
    cpiNewP = crankStepPriceU64 oldP blended maxAllowed isEmpty ∧
    (a0.ewmaPrice = 0 →
      blended = feedP ∧
      cpiNewP = crankStepPriceU64 oldP feedP maxAllowed isEmpty ∧
      (1 ≤ oldP → oldP.toNat + oldP.toNat * rawMaxMove.toNat / moveDen.toNat < 2 ^ 64 →
        min oldP.toNat feedP.toNat ≤ cpiNewP.toNat ∧
        cpiNewP.toNat ≤ max oldP.toNat feedP.toNat)) ∧
    (0 < a0.ewmaPrice → a0.ewmaPrice ≤ MAX_PRICE →
      min a0.ewmaPrice.toNat feedP.toNat ≤ capped.toNat ∧
      capped.toNat ≤ max a0.ewmaPrice.toNat feedP.toNat ∧
      min a0.ewmaPrice.toNat capped.toNat ≤ blended.toNat ∧
      blended.toNat ≤ max a0.ewmaPrice.toNat capped.toNat ∧
      (isEmpty = true →
        min a0.ewmaPrice.toNat feedP.toNat ≤ cpiNewP.toNat ∧
        cpiNewP.toNat ≤ max a0.ewmaPrice.toNat feedP.toNat)))

/-- The funding sent out of the funding `due`, given the market's open interest and raw basis: on a side cut by a bankruptcy (`raw > oi`)
    Core rounds per raw unit, so the payer's charge is cut to a whole number of K units per raw unit, and then the least amount that gives the
    receiver as much as that charge would is sent. On unreduced sides it is `due` itself. -/
def fundingSent (sign : UInt8) (due oiL oiS rL rS : UInt64) : Nat :=
  let sent (oiP rP oiR rR : UInt64) : Nat :=
    let paid := if rP ≤ oiP ∨ oiP = 0 then due.toNat else oiP.toNat * due.toNat / rP.toNat * rP.toNat / oiP.toNat
    if rR ≤ oiR ∨ oiR = 0 then paid else (oiR.toNat * paid / rR.toNat * rR.toNat + oiR.toNat - 1) / oiR.toNat
  if sign = 0 then sent oiL rL oiS rS else sent oiS rS oiL rL

/-- `sent` is exactly what `fundingSent` leaves of `due` in this market, and never more than `due`. -/
def AdapterFundingSent (mData : ByteArray) (sign : UInt8) (due sent : UInt64) : Prop :=
  sent.toNat = fundingSent sign due (byteArrayReadU64 mData MktOff.oiLong.toNat) (byteArrayReadU64 mData MktOff.oiShort.toNat)
    (byteArrayReadU64 mData MktOff.rawBasisLong.toNat) (byteArrayReadU64 mData MktOff.rawBasisShort.toNat) ∧
  sent ≤ due

/-- CPI target (`percProg`), metas (`[mkt(W,¬S), pda(¬W,S)]`), PDA signer seeds
    (`[tagBytes, seedAcct, bump]`), and `UpdateOracle` opcode binding on `post`. -/
def UpdateOracleCpiBound (post : SvmState) (inv : CpiInvocation)
    (percProg mkt pda seedAcct : Pubkey) (tagBytes : List UInt8) (bump : UInt8) : Prop :=
  post.cpiTrace = [inv] ∧
  inv.dataLen = 18 ∧ inv.metasLen = 2 ∧ inv.seedsLen = 1 ∧
  readPubkey post inv.progKeyPtr = percProg ∧
  readPubkey post (post.readU64 inv.metasPtr) = mkt ∧
  post.readU8 (inv.metasPtr + 8) = 1 ∧ post.readU8 (inv.metasPtr + 9) = 0 ∧
  readPubkey post (post.readU64 (inv.metasPtr + 16)) = pda ∧
  post.readU8 (inv.metasPtr + 24) = 0 ∧ post.readU8 (inv.metasPtr + 25) = 1 ∧
  let seedsArr := post.readU64 inv.seedsPtr
  post.readU64 (inv.seedsPtr + 8) = 3 ∧
  let tagPtr := post.readU64 seedsArr
  post.readU64 (seedsArr + 8) = tagBytes.length.toUInt64 ∧
  (∀ i (hi : i < tagBytes.length), post.readU8 (tagPtr + i.toUInt64) = tagBytes[i]'hi) ∧
  readPubkey post (post.readU64 (seedsArr + 16)) = seedAcct ∧
  post.readU64 (seedsArr + 24) = 32 ∧
  post.readU8 (post.readU64 (seedsArr + 32)) = bump ∧
  post.readU64 (seedsArr + 40) = 1 ∧
  post.readU8 inv.dataPtr = IxOp.updateOracle

/-- All birth-immutable `OracleAdapter` configuration fields match between two views. -/
def AdapterImmutableEq (v1 v0 : AdapterView) : Prop :=
  v1.magic = v0.magic ∧ v1.pdaBump = v0.pdaBump ∧ v1.feedType = v0.feedType ∧
  v1.quoteFeedType = v0.quoteFeedType ∧ v1.flags = v0.flags ∧ v1.percProg = v0.percProg ∧
  v1.market = v0.market ∧ v1.feedAccount = v0.feedAccount ∧ v1.maxFeedAge = v0.maxFeedAge ∧
  v1.maxConfBps = v0.maxConfBps ∧ v1.fundingBpsPerStep = v0.fundingBpsPerStep ∧
  v1.feedOwner = v0.feedOwner ∧ v1.feedId = v0.feedId ∧
  v1.ewmaAlphaBps = v0.ewmaAlphaBps ∧ v1.ewmaMaxDevBps = v0.ewmaMaxDevBps

def initAdapterMetas (adp admin percProg mkt feed : Pubkey) : List TxAccMeta :=
  [⟨adp, true⟩, ⟨admin, false⟩, ⟨percProg, false⟩, ⟨mkt, false⟩, ⟨feed, false⟩]

def initAdapterIx (pdaBump feedType qFeedType : UInt8)
    (maxFeedAge maxConfBps fundBpsStep : UInt64) : ByteArray :=
  ⟨⟨[0, pdaBump, feedType, qFeedType] ++
    LeanSVM.Svm.Decl.u64ToLeBytes maxFeedAge ++
    LeanSVM.Svm.Decl.u64ToLeBytes maxConfBps ++
    LeanSVM.Svm.Decl.u64ToLeBytes fundBpsStep⟩⟩

def crankAdapterMetas (adp mkt feed oracPda percProg : Pubkey) : List TxAccMeta :=
  [⟨adp, true⟩, ⟨mkt, true⟩, ⟨feed, false⟩, ⟨oracPda, false⟩, ⟨percProg, false⟩]

def crankAdapterIx : ByteArray := ⟨#[1]⟩

/-! ### Universal Security Promises over `AgaveTxBounds` -/

/-- Promise 1 (Op 0 `InitAdapter`): auth, pinning, param caps, persisted fields, non-adapter frame. -/
def AdapterInitAuthAndPin : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → AdapterLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 →
    adapterOk c pid ms sg ix = true →
    ∃ adp admin percProg mkt feed rest a',
      ms = adp :: admin :: percProg :: mkt :: feed :: rest ∧ 28 ≤ ix.size ∧
      adp.key ∈ sg ∧ metaIsWritable ms adp.key = true ∧
      (c.acctOrEmpty adp.key).owner = pid ∧
      validAdapterSize (c.acctOrEmpty adp.key).data.size.toUInt64 = true ∧
      (readAdapter (c.acctOrEmpty adp.key).data).magic = 0 ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat ∧
      byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat = MAGIC_MARKET ∧
      byteArrayRead (c.acctOrEmpty mkt.key).data MktOff.status.toNat ≠ STATUS_TOMBSTONED ∧
      byteArrayReadPubkey (c.acctOrEmpty mkt.key).data MktOff.oracleAuth.toNat ≠ Pubkey.zero ∧
      let feedType    := byteArrayRead ix 2
      let maxFeedAge  := byteArrayReadU64 ix 4
      let maxConfBps  := byteArrayReadU64 ix 12
      let fundBpsStep := byteArrayReadU64 ix 20
      feedType ≤ FEED_SWITCHBOARD ∧
      1 ≤ maxFeedAge ∧ maxFeedAge ≤ MAX_ORACLE_STALENESS ∧
      maxConfBps ≤ BPS_DEN ∧ fundBpsStep ≤ BPS_DEN ∧
      (60 ≤ ix.size → feedType = FEED_PYTH_V2 → byteArrayReadPubkey ix 28 ≠ Pubkey.zero) ∧
      (runAdapter c pid ms sg ix).accts adp.key = some a' ∧
      let v' := readAdapter a'.data
      v'.magic = MAGIC_ADAPTER ∧ v'.feedType = feedType ∧
      v'.percProg = percProg.key ∧ v'.market = mkt.key ∧
      v'.feedAccount = feed.key ∧ v'.feedOwner = (c.acctOrEmpty feed.key).owner ∧
      v'.maxFeedAge = maxFeedAge ∧ v'.maxConfBps = maxConfBps ∧
      v'.fundingBpsPerStep = fundBpsStep ∧
      (∀ k, k ≠ adp.key → (runAdapter c pid ms sg ix).accts k = c.accts k)

/-- Promise 2 (Op 0 `InitAdapter` Rejection):
    Op 0 rejects with zero state change whenever the adapter is unsigned, already
    initialized, has an out-of-range `maxFeedAge` (`0` or `> MAX_ORACLE_STALENESS`),
    or specifies an invalid `feedType > FEED_SWITCHBOARD`. -/
def AdapterInitRejectsBadAuthOrParams : Prop :=
  ∀ c pid adp admin percProg mkt feed rest sg ix,
    let ms := adp :: admin :: percProg :: mkt :: feed :: rest
    AgaveTxBounds c ms sg ix →
    28 ≤ ix.size → byteArrayRead ix 0 = 0 →
    (adp.key ∉ sg ∨
     (readAdapter (c.acctOrEmpty adp.key).data).magic ≠ 0 ∨
     byteArrayReadU64 ix 4 = 0 ∨
     MAX_ORACLE_STALENESS < byteArrayReadU64 ix 4 ∨
     FEED_SWITCHBOARD < byteArrayRead ix 2) →
    adapterOk c pid ms sg ix = false ∧ (runAdapter c pid ms sg ix).accts = c.accts

/-- Promise 3 (Op 1 `Crank`): Custom & Pyth V2 validity/price binding, non-vacuous Hybrid AH,
    CPI target/metas/signer seeds binding, step+funding clamp, and post-state/frame. -/
def AdapterCrankGuardAndClamp : Prop :=
  ∀ c pid ms sg ix cpiH post,
    AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = 1 →
    adapterDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ adp mkt feed oracPda percProg rest inv,
      ms = adp :: mkt :: feed :: oracPda :: percProg :: rest ∧
      let a0 := readAdapter (c.acctOrEmpty adp.key).data
      let mData := (c.acctOrEmpty mkt.key).data
      let fData := (c.acctOrEmpty feed.key).data
      let cpiNewP := post.readU64 (inv.dataPtr + 1)
      let cpiFundK := post.readU64 (inv.dataPtr + 10)
      let oldP := byteArrayReadU64 mData MktOff.markPrice.toNat
      let lastSlot := byteArrayReadU64 mData MktOff.lastOracleSlot.toNat
      let rawMaxMove := byteArrayReadU64 mData MktOff.maxMoveBps.toNat
      let moveDen :=
        if c.slot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN
      let isEmpty :=
        byteArrayReadU64 mData MktOff.oiLong.toNat == 0 &&
        byteArrayReadU64 mData MktOff.oiShort.toNat == 0 &&
        byteArrayReadU64 mData MktOff.rawBasisLong.toNat == 0 &&
        byteArrayReadU64 mData MktOff.rawBasisShort.toNat == 0
      (c.acctOrEmpty adp.key).owner = pid ∧
      validAdapterSize (c.acctOrEmpty adp.key).data.size.toUInt64 = true ∧
      a0.magic = MAGIC_ADAPTER ∧
      percProg.key = a0.percProg ∧
      mkt.key = a0.market ∧
      feed.key = a0.feedAccount ∧
      (c.acctOrEmpty feed.key).owner = a0.feedOwner ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      mData.size = MktOff.size.toNat ∧
      byteArrayReadU32 mData MktOff.magic.toNat = MAGIC_MARKET ∧
      (a0.feedType = FEED_PYTH_V2 → (a0.flags &&& FLAG_PIN_FID) ≠ 0 →
        (readPythV2 fData).feedId = a0.feedId) ∧
      ((a0.flags &&& FLAG_HYBRID_AH) = 0 →
        (a0.feedType = FEED_CUSTOM →
          ∃ feedP feedC,
            customValidQuote fData c.slot a0.maxFeedAge a0.maxConfBps feedP feedC ∧
            ((a0.flags &&& FLAG_HAS_QUOTE) = 0 →
              ∃ fundDue, AdapterFundingSent mData (post.readU8 (inv.dataPtr + 9)) fundDue cpiFundK ∧
                AdapterSingleLegBound a0 oldP rawMaxMove moveDen feedP cpiNewP fundDue isEmpty)) ∧
        (a0.feedType = FEED_PYTH_V2 →
          ∃ feedP feedC,
            pythValidQuote fData c.slot c.unixTimestamp a0.maxFeedAge a0.maxConfBps feedP feedC ∧
            ((a0.flags &&& FLAG_HAS_QUOTE) = 0 →
              ∃ fundDue, AdapterFundingSent mData (post.readU8 (inv.dataPtr + 9)) fundDue cpiFundK ∧
                AdapterSingleLegBound a0 oldP rawMaxMove moveDen feedP cpiNewP fundDue isEmpty))) ∧
      ((a0.flags &&& FLAG_HYBRID_AH) ≠ 0 →
        (c.acctOrEmpty adp.key).data.size = AdpOff.hybridSize.toNat ∧
        ((let pubId := readBasePubId fData a0.feedType
          pubId ≠ 0xffffffffffffffff ∧ a0.lastBaseId < pubId + 1 ∧
          (a0.feedType = FEED_CUSTOM →
            ∃ feedP feedC, customValidQuote fData c.slot a0.maxFeedAge a0.maxConfBps feedP feedC) ∧
          (a0.feedType = FEED_PYTH_V2 →
            ∃ feedP feedC,
              pythValidQuote fData c.slot c.unixTimestamp a0.maxFeedAge a0.maxConfBps feedP feedC)) ∨
         (a0.lastBaseId ≠ 0 ∧ a0.lastValidBaseSlot ≤ c.slot ∧
          c.slot - a0.lastValidBaseSlot ≤ byteArrayReadU64 mData MktOff.maxStaleness.toNat ∧
          0 < a0.ewmaPrice))) ∧
      UpdateOracleCpiBound post inv percProg.key mkt.key oracPda.key adp.key
        [0x6F, 0x72, 0x61, 0x63] a0.pdaBump ∧
      (isEmpty = true → cpiFundK = 0) ∧
      (isEmpty = false → 1 ≤ oldP →
        oldP.toNat + oldP.toNat * rawMaxMove.toNat / moveDen.toNat < 2 ^ 64 →
        let diff := if cpiNewP ≥ oldP then cpiNewP.toNat - oldP.toNat else oldP.toNat - cpiNewP.toNat
        diff * K_SCALE.toNat + cpiFundK.toNat ≤ oldP.toNat * rawMaxMove.toNat / moveDen.toNat * K_SCALE.toNat) ∧
      (AdapterLive c ms →
        ∃ a', (commitTx c ms sg post).accts adp.key = some a' ∧
          let v' := readAdapter a'.data
          AdapterImmutableEq v' a0 ∧
          (a0.ewmaAlphaBps = 0 → (a0.flags &&& FLAG_HYBRID_AH) = 0 →
            a'.data = (c.acctOrEmpty adp.key).data) ∧
          ((a0.flags &&& FLAG_HYBRID_AH) ≠ 0 →
            (v'.lastValidBaseSlot = c.slot ∧
             v'.lastBaseId = readBasePubId fData a0.feedType + 1 ∧
             a0.lastBaseId < v'.lastBaseId) ∨
            (v'.lastValidBaseSlot = a0.lastValidBaseSlot ∧ v'.lastBaseId = a0.lastBaseId)) ∧
          (∀ k, k ≠ adp.key → k ≠ mkt.key → (commitTx c ms sg post).accts k = c.accts k))

/-- Promise 4 (Op 1 `Crank` Pre-CPI Rejection): rejects pre-CPI on pinned-account mismatch or
    bad/stale/wide-conf non-hybrid Custom or Pyth V2 feed. -/
def AdapterCrankRejectsStaleOrBadFeed : Prop :=
  ∀ c pid adp mkt feed oracPda percProg rest sg ix cpiH,
    let ms := adp :: mkt :: feed :: oracPda :: percProg :: rest
    let a0 := readAdapter (c.acctOrEmpty adp.key).data
    let fd := (c.acctOrEmpty feed.key).data
    let f0 := readCustomFeed fd
    let p0 := readPythV2 fd
    AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = 1 →
    (percProg.key ≠ a0.percProg ∨
     mkt.key ≠ a0.market ∨
     feed.key ≠ a0.feedAccount ∨
     (c.acctOrEmpty feed.key).owner ≠ a0.feedOwner ∨
     (a0.feedType = FEED_CUSTOM ∧ (a0.flags &&& FLAG_HYBRID_AH) = 0 ∧
       (c.slot < f0.publishSlot ∨
        a0.maxFeedAge < c.slot - f0.publishSlot ∨
        f0.price.toNat * a0.maxConfBps.toNat / BPS_DEN.toNat < f0.conf.toNat)) ∨
     (a0.feedType = FEED_PYTH_V2 ∧ (a0.flags &&& FLAG_HYBRID_AH) = 0 ∧
       (fd.size < PythOff.minSize.toNat ∨
        p0.disc ≠ DISC_PYTH_V2 ∨
        p0.verLevel ≠ 1 ∨
        ((a0.flags &&& FLAG_PIN_FID) ≠ 0 ∧ p0.feedId ≠ a0.feedId) ∨
        p0.rawPrice = 0 ∨ (p0.rawPrice >>> 63) ≠ 0 ∨
        ¬ pythFreshOk p0 c.slot c.unixTimestamp a0.maxFeedAge ∨
        ∃ feedP feedC, pythScaleOk p0.rawPrice p0.rawConf p0.rawExpo feedP feedC ∧
          feedP.toNat * a0.maxConfBps.toNat / BPS_DEN.toNat < feedC.toNat))) →
    (∃ e t, adapterDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    adapterOk c pid ms sg ix = false ∧ (runAdapter c pid ms sg ix).accts = c.accts

/-- Promise 5 (Dispatch Surface):
    Empty instruction data or any opcode `≥ 2` unconditionally rejects for any `cpiH`
    with zero CPI calls and unchanged chain state. -/
def AdapterUnknownOpRejects : Prop :=
  ∀ c pid ms sg ix cpiH,
    AgaveTxBounds c ms sg ix →
    (ix.size = 0 ∨ 2 ≤ byteArrayRead ix 0) →
    (∃ e t, adapterDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    adapterOk c pid ms sg ix = false ∧ (runAdapter c pid ms sg ix).accts = c.accts

/-! ### 1-to-1 Concrete Non-Vacuity Witnesses (`*NV`) -/

def AdapterInitAuthAndPinNV : Prop :=
  ∃ c pid adpKey adminKey percKey mktKey feedKey a',
    let ms := initAdapterMetas adpKey adminKey percKey mktKey feedKey
    let ix := initAdapterIx 252 FEED_CUSTOM 0 100 500 50
    AgaveTxBounds c ms [adpKey] ix ∧ AdapterLive c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    (readAdapter (c.acctOrEmpty adpKey).data).magic = 0 ∧
    adapterOk c pid ms [adpKey] ix = true ∧
    (runAdapter c pid ms [adpKey] ix).accts adpKey = some a' ∧
    (readAdapter a'.data).magic = MAGIC_ADAPTER ∧
    (readAdapter a'.data).market = mktKey ∧
    (readAdapter a'.data).feedAccount = feedKey

def AdapterInitRejectsBadAuthOrParamsNV : Prop :=
  ∃ c pid adpKey adminKey percKey mktKey feedKey,
    let ms := initAdapterMetas adpKey adminKey percKey mktKey feedKey
    let ix := initAdapterIx 252 FEED_CUSTOM 0 100 500 50
    AgaveTxBounds c ms [] ix ∧ AgaveTxBounds c ms [adpKey] ix ∧
    28 ≤ ix.size ∧ byteArrayRead ix 0 = 0 ∧
    adapterOk c pid ms [] ix = false ∧
    (runAdapter c pid ms [] ix).accts = c.accts ∧
    adapterOk c pid ms [adpKey] ix = true

def AdapterCrankGuardAndClampNV : Prop :=
  ∃ c pid adpKey mktKey feedKey oracKey percKey cpiH post,
    let ms := crankAdapterMetas adpKey mktKey feedKey oracKey percKey
    let ix := crankAdapterIx
    AgaveTxBounds c ms [] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    (readAdapter (c.acctOrEmpty adpKey).data).magic = MAGIC_ADAPTER ∧
    (readCustomFeed (c.acctOrEmpty feedKey).data).magic = MAGIC_FEED ∧
    adapterDispatchWith c pid ms [] ix cpiH = .ok () post

def AdapterCrankRejectsStaleOrBadFeedNV : Prop :=
  ∃ cBad cGood pid adpKey mktKey feedKey oracKey percKey cpiH e t post,
    let ms := crankAdapterMetas adpKey mktKey feedKey oracKey percKey
    let ix := crankAdapterIx
    AgaveTxBounds cBad ms [] ix ∧ AgaveTxBounds cGood ms [] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    (readAdapter (cBad.acctOrEmpty adpKey).data).feedType = FEED_CUSTOM ∧
    ((readAdapter (cBad.acctOrEmpty adpKey).data).flags &&& FLAG_HYBRID_AH) = 0 ∧
    (readAdapter (cBad.acctOrEmpty adpKey).data).maxFeedAge <
      cBad.slot - (readCustomFeed (cBad.acctOrEmpty feedKey).data).publishSlot ∧
    cGood.slot - (readCustomFeed (cGood.acctOrEmpty feedKey).data).publishSlot ≤
      (readAdapter (cGood.acctOrEmpty adpKey).data).maxFeedAge ∧
    adapterDispatchWith cBad pid ms [] ix cpiH = .err e t ∧ t.cpiTrace = [] ∧
    adapterOk cBad pid ms [] ix = false ∧ (runAdapter cBad pid ms [] ix).accts = cBad.accts ∧
    adapterDispatchWith cGood pid ms [] ix cpiH = .ok () post

def AdapterCrankPythLoadedNV : Prop :=
  ∃ c pid adpKey mktKey feedKey oracKey percKey cpiH post inv,
    let ms := crankAdapterMetas adpKey mktKey feedKey oracKey percKey
    let ix := crankAdapterIx
    let a0 := readAdapter (c.acctOrEmpty adpKey).data
    let mData := (c.acctOrEmpty mktKey).data
    let p0 := readPythV2 (c.acctOrEmpty feedKey).data
    AgaveTxBounds c ms [] ix ∧ AdapterLive c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    a0.feedType = FEED_PYTH_V2 ∧
    (a0.flags &&& FLAG_PIN_FID) ≠ 0 ∧ p0.feedId = a0.feedId ∧
    p0.rawExpo = (0 - 8 : UInt32) ∧
    byteArrayReadU64 mData MktOff.oiLong.toNat ≠ 0 ∧
    byteArrayReadU64 mData MktOff.fundingCfg.toNat ≠ 0 ∧
    adapterDispatchWith c pid ms [] ix cpiH = .ok () post ∧
    post.cpiTrace = [inv] ∧
    post.readU64 (inv.dataPtr + 1) ≠ byteArrayReadU64 mData MktOff.markPrice.toNat ∧
    0 < post.readU64 (inv.dataPtr + 10)

def AdapterCrankHybridNV : Prop :=
  ∃ cFresh cCarry pid adpKey mktKey feedKey oracKey percKey cpiH postF postC aF aC,
    let ms := crankAdapterMetas adpKey mktKey feedKey oracKey percKey
    let ix := crankAdapterIx
    AgaveTxBounds cFresh ms [] ix ∧ AdapterLive cFresh ms ∧
    AgaveTxBounds cCarry ms [] ix ∧ AdapterLive cCarry ms ∧
    ((readAdapter (cFresh.acctOrEmpty adpKey).data).flags &&& FLAG_HYBRID_AH) ≠ 0 ∧
    (readAdapter (cFresh.acctOrEmpty adpKey).data).feedType = FEED_PYTH_V2 ∧
    adapterDispatchWith cFresh pid ms [] ix cpiH = .ok () postF ∧
    (commitTx cFresh ms [] postF).accts adpKey = some aF ∧
    (readAdapter (cFresh.acctOrEmpty adpKey).data).lastBaseId < (readAdapter aF.data).lastBaseId ∧
    ((readAdapter (cCarry.acctOrEmpty adpKey).data).flags &&& FLAG_HYBRID_AH) ≠ 0 ∧
    (readAdapter (cCarry.acctOrEmpty adpKey).data).feedType = FEED_PYTH_V2 ∧
    ¬ pythFreshOk (readPythV2 (cCarry.acctOrEmpty feedKey).data) cCarry.slot cCarry.unixTimestamp
      (readAdapter (cCarry.acctOrEmpty adpKey).data).maxFeedAge ∧
    adapterDispatchWith cCarry pid ms [] ix cpiH = .ok () postC ∧
    (commitTx cCarry ms [] postC).accts adpKey = some aC ∧
    (readAdapter aC.data).lastBaseId = (readAdapter (cCarry.acctOrEmpty adpKey).data).lastBaseId

def AdapterUnknownOpRejectsNV : Prop :=
  ∃ c pid ms ixBad ixGood cpiH e t post,
    AgaveTxBounds c ms [] ixBad ∧ AgaveTxBounds c ms [] ixGood ∧
    0 < ixBad.size ∧ 2 ≤ byteArrayRead ixBad 0 ∧
    adapterDispatchWith c pid ms [] ixBad cpiH = .err e t ∧ t.cpiTrace = [] ∧
    adapterOk c pid ms [] ixBad = false ∧ (runAdapter c pid ms [] ixBad).accts = c.accts ∧
    adapterDispatchWith c pid ms [] ixGood cpiH = .ok () post

/-! ### Master Bundle (`OracleAdapter`) -/

@[irreducible] def OracleAdapterPromises : Prop :=
  AdapterInitAuthAndPin ∧ AdapterInitRejectsBadAuthOrParams ∧
  AdapterCrankGuardAndClamp ∧ AdapterCrankRejectsStaleOrBadFeed ∧
  AdapterUnknownOpRejects ∧
  AdapterInitAuthAndPinNV ∧ AdapterInitRejectsBadAuthOrParamsNV ∧
  AdapterCrankGuardAndClampNV ∧ AdapterCrankRejectsStaleOrBadFeedNV ∧
  AdapterCrankPythLoadedNV ∧ AdapterCrankHybridNV ∧
  AdapterUnknownOpRejectsNV

end Percolator.Oracles.Audit
