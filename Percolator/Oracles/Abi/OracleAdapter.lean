import Percolator.Oracles.Audit.OracleAdapter
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Oracles.Abi.OracleAdapter

Canonical fixtures and executable `#guard` ABI tests directly exercising REAL
compiled `Percolator.OracleAdapter.entrypoint` (and `serializeTx` / `commitTx`):
- Op 0 (`handleInitAdapter`): happy init -> `0` + pinned fields & frame,
  unsigned -> `Err.missingRequiredSignature`, already-init -> `Err.accountAlreadyInitialized`,
  stale cap violation (`maxFeedAge = 9001`) -> `PErr.invalidParams`,
  bad feed type (`4`) -> `OErr.badFeedFormat`.
- Op 1 (`handleCrank`): fresh custom feed -> `0`, stale custom feed -> `OErr.feedStale`,
  wide-conf custom feed -> `OErr.feedWideConf`, spoofed feed owner -> `Err.illegalOwner`,
  EWMA smoothing happy path -> `0` + updated `ewmaPrice`.
- Dispatch surface: unknown op `2` -> `PErr.invalidInstruction`, empty ix -> `Err.invalidInstructionData`.
-/
namespace Percolator.Oracles.Abi

open LeanSVM LeanSVM.Verify LeanSVM.Svm.Decl
open Percolator Percolator.OracleAdapter Percolator.Oracles.Audit

/-! ### Canonical Keys & Account Fixtures -/

abbrev oaPid       : Pubkey := ⟨200, 0, 0, 0⟩
abbrev oaAdpKey    : Pubkey := ⟨201, 0, 0, 0⟩
abbrev oaAdminKey  : Pubkey := ⟨202, 0, 0, 0⟩
abbrev oaPercKey   : Pubkey := ⟨203, 0, 0, 0⟩
abbrev oaMktKey    : Pubkey := ⟨204, 0, 0, 0⟩
abbrev oaFeedKey   : Pubkey := ⟨205, 0, 0, 0⟩
abbrev oaFeedOwn   : Pubkey := ⟨206, 0, 0, 0⟩
abbrev oaOracPda   : Pubkey :=
  ⟨13027919552151334828, 11101195726660324521, 17934828405678959154, 16513472732663258586⟩
abbrev oaOtherKey  : Pubkey := ⟨208, 0, 0, 0⟩

/-- Minimal accepting CPI handler for Op 1 `UpdateOracle` ABI guards & NV witnesses. -/
def acceptOracleCpi : VerifyCpiHandler :=
  fun mem _ => (0, mem)

/-- Build a 312-byte uninitialized (fresh) `OracleAdapter` account. -/
def mkFreshAdapterAcct : ChainAcct :=
  ⟨oaAdpKey, oaPid, 1, mkZeroBytes AdpOff.size.toNat, false⟩

/-- Build an initialized 312-byte `OracleAdapter` account (`AdpOff`). -/
def mkInitAdapterAcct (feedType flags : UInt8) (maxAge maxConf fundBps alphaBps ewmaPrice : UInt64) :
    ChainAcct :=
  let data := patchFieldList AdpOff.size.toNat
    [ (AdpOff.magic.toNat,             u32ToLeBytes MAGIC_ADAPTER)
    , (AdpOff.pdaBump.toNat,           [252])
    , (AdpOff.feedType.toNat,          [feedType])
    , (AdpOff.flags.toNat,             [flags])
    , (AdpOff.percProg.toNat,          pubkeyToBytes oaPercKey)
    , (AdpOff.market.toNat,            pubkeyToBytes oaMktKey)
    , (AdpOff.feedAccount.toNat,       pubkeyToBytes oaFeedKey)
    , (AdpOff.maxFeedAge.toNat,        u64ToLeBytes maxAge)
    , (AdpOff.maxConfBps.toNat,        u64ToLeBytes maxConf)
    , (AdpOff.fundingBpsPerStep.toNat, u64ToLeBytes fundBps)
    , (AdpOff.feedOwner.toNat,         pubkeyToBytes oaFeedOwn)
    , (AdpOff.ewmaAlphaBps.toNat,      u64ToLeBytes alphaBps)
    , (AdpOff.ewmaPrice.toNat,         u64ToLeBytes ewmaPrice) ]
  ⟨oaAdpKey, oaPid, 1, data, false⟩

/-- Build a 32-byte `FEED` custom oracle account (`FeedOff`). -/
def mkCustomFeedAcct (price conf pubSlot : UInt64) (owner : Pubkey := oaFeedOwn) : ChainAcct :=
  let data := patchFieldList FeedOff.size.toNat
    [ (FeedOff.magic.toNat,       u32ToLeBytes MAGIC_FEED)
    , (FeedOff.price.toNat,       u64ToLeBytes price)
    , (FeedOff.conf.toNat,        u64ToLeBytes conf)
    , (FeedOff.publishSlot.toNat, u64ToLeBytes pubSlot) ]
  ⟨oaFeedKey, owner, 1, data, false⟩

/-- Build a 320-byte active Percolator `Market` account (`MktOff`). -/
def mkOracleMarketAcct (markPrice lastSlot maxMoveBps maxStaleness : UInt64)
    (oracleAuth : Pubkey := oaOracPda) (percKey : Pubkey := oaPercKey)
    (mktKey : Pubkey := oaMktKey) (tradeFeeBps fundingCfg : UInt64 := 0) : ChainAcct :=
  let data := patchFieldList MktOff.size.toNat
    [ (MktOff.magic.toNat,          u32ToLeBytes MAGIC_MARKET)
    , (MktOff.status.toNat,         [STATUS_ACTIVE])
    , (MktOff.oracleAuth.toNat,     pubkeyToBytes oracleAuth)
    , (MktOff.markPrice.toNat,      u64ToLeBytes markPrice)
    , (MktOff.lastOracleSlot.toNat, u64ToLeBytes lastSlot)
    , (MktOff.tradeFeeBps.toNat,    u64ToLeBytes tradeFeeBps)
    , (MktOff.maxMoveBps.toNat,     u64ToLeBytes maxMoveBps)
    , (MktOff.maxStaleness.toNat,   u64ToLeBytes maxStaleness)
    , (MktOff.fundingCfg.toNat,     u64ToLeBytes fundingCfg) ]
  ⟨mktKey, percKey, 1, data, false⟩

private def runOaEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.OracleAdapter.entrypoint ACC_MEM_LO (serializeTx c ms sg ix oaPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

private def runOaEntryWith (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpiH : VerifyCpiHandler) : UInt64 × Chain :=
  let s0 := { serializeTx c ms sg ix oaPid with cpiHandler := cpiH }
  let (rc, post) := Percolator.OracleAdapter.entrypoint ACC_MEM_LO s0
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-! ### Canonical Chains & Metas (Reused by `Proofs/OracleAdapterNV.lean`) -/

def oaInitMetas : List TxAccMeta :=
  initAdapterMetas oaAdpKey oaAdminKey oaPercKey oaMktKey oaFeedKey

def oaInitIxHappy : ByteArray :=
  initAdapterIx 252 FEED_CUSTOM 0 100 500 50

def oaInitChain : Chain :=
  WitnessAuto.mkChain 50
    [ mkFreshAdapterAcct
    , ⟨oaAdminKey, Pubkey.zero, 1, ByteArray.empty, false⟩
    , ⟨oaPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩
    , mkOracleMarketAcct 100_000_000 40 500 200
    , mkCustomFeedAcct 100_000_000 100_000 48 ]

def oaCrankMetas : List TxAccMeta :=
  crankAdapterMetas oaAdpKey oaMktKey oaFeedKey oaOracPda oaPercKey

def oaCrankChain (curSlot pubSlot conf alphaBps ewmaPrice : UInt64)
    (feedOwner : Pubkey := oaFeedOwn) : Chain :=
  WitnessAuto.mkChain curSlot
    [ mkInitAdapterAcct FEED_CUSTOM 0 100 500 50 alphaBps ewmaPrice
    , mkOracleMarketAcct 100_000_000 40 500 200
    , mkCustomFeedAcct 102_000_000 conf pubSlot feedOwner
    , ⟨oaOracPda, Pubkey.zero, 1, ByteArray.empty, false⟩
    , ⟨oaPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ]

/-! ### Executable Real-Entrypoint `#guard` Suite -/

-- 1. Op 0 happy init: pins magic, feedType, percProg, market, feedAccount, feedOwner, params
#guard
  let (rc, c') := runOaEntry oaInitChain oaInitMetas [oaAdpKey] oaInitIxHappy
  match c'.accts oaAdpKey with
  | some a =>
    let v := readAdapter a.data
    rc == 0 && v.magic == MAGIC_ADAPTER && v.feedType == FEED_CUSTOM &&
      v.percProg == oaPercKey && v.market == oaMktKey &&
      v.feedAccount == oaFeedKey && v.feedOwner == oaFeedOwn &&
      v.maxFeedAge == 100 && v.maxConfBps == 500 && v.fundingBpsPerStep == 50
  | none => false

-- 2. Op 0 unsigned adapter -> Err.missingRequiredSignature
#guard
  (runOaEntry oaInitChain oaInitMetas [] oaInitIxHappy).1 == Err.missingRequiredSignature

-- 3. Op 0 already initialized -> Err.accountAlreadyInitialized
#guard
  let cAlready := WitnessAuto.mkChain 50
    [ mkInitAdapterAcct FEED_CUSTOM 0 100 500 50 0 0
    , ⟨oaAdminKey, Pubkey.zero, 1, ByteArray.empty, false⟩
    , ⟨oaPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩
    , mkOracleMarketAcct 100_000_000 40 500 200
    , mkCustomFeedAcct 100_000_000 100_000 48 ]
  (runOaEntry cAlready oaInitMetas [oaAdpKey] oaInitIxHappy).1 == Err.accountAlreadyInitialized

-- 4. Op 0 maxFeedAge > MAX_ORACLE_STALENESS (9001) -> PErr.invalidParams
#guard
  let ixBad := initAdapterIx 252 FEED_CUSTOM 0 9001 500 50
  (runOaEntry oaInitChain oaInitMetas [oaAdpKey] ixBad).1 == PErr.invalidParams

-- 5. Op 0 invalid feedType (4) -> OErr.badFeedFormat
#guard
  let ixBad := initAdapterIx 252 4 0 100 500 50
  (runOaEntry oaInitChain oaInitMetas [oaAdpKey] ixBad).1 == OErr.badFeedFormat

-- 6. Op 1 happy crank (fresh tight-conf custom feed) -> 0
#guard
  let c := oaCrankChain 200 150 100_000 0 0
  (runOaEntryWith c oaCrankMetas [] crankAdapterIx acceptOracleCpi).1 == 0

-- 7. Op 1 stale custom feed (curSlot=300, pubSlot=150, age=150 > maxAge=100) -> OErr.feedStale
#guard
  let c := oaCrankChain 300 150 100_000 0 0
  (runOaEntryWith c oaCrankMetas [] crankAdapterIx acceptOracleCpi).1 == OErr.feedStale

-- 8. Op 1 wide-conf custom feed (conf=10_000_000 > 5% of 102_000_000) -> OErr.feedWideConf
#guard
  let c := oaCrankChain 200 150 10_000_000 0 0
  (runOaEntryWith c oaCrankMetas [] crankAdapterIx acceptOracleCpi).1 == OErr.feedWideConf

-- 9. Op 1 spoofed feed owner -> Err.illegalOwner
#guard
  let c := oaCrankChain 200 150 100_000 0 0 oaOtherKey
  (runOaEntryWith c oaCrankMetas [] crankAdapterIx acceptOracleCpi).1 == Err.illegalOwner

-- 10. Op 1 EWMA mode (alpha=2000 bps, prev=100_000_000, spot=102_000_000) -> ewmaPrice=100_400_000
#guard
  let c := oaCrankChain 200 150 100_000 2000 100_000_000
  let (rc, c') := runOaEntryWith c oaCrankMetas [] crankAdapterIx acceptOracleCpi
  match c'.accts oaAdpKey with
  | some a => rc == 0 && (readAdapter a.data).ewmaPrice == 100_400_000
  | none => false

-- 11. Unknown opcode 2 -> PErr.invalidInstruction
#guard
  let c := oaCrankChain 200 150 100_000 0 0
  (runOaEntryWith c oaCrankMetas [] ⟨#[2]⟩ acceptOracleCpi).1 == PErr.invalidInstruction

-- 12. Empty instruction -> Err.invalidInstructionData
#guard
  let c := oaCrankChain 200 150 100_000 0 0
  (runOaEntryWith c oaCrankMetas [] ByteArray.empty acceptOracleCpi).1 == Err.invalidInstructionData

end Percolator.Oracles.Abi
