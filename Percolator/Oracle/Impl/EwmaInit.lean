import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.TypedRecordForm
import Percolator.Oracle.Records
import Percolator.Records
import Percolator.Oracle.Impl.AdapterInit
import Percolator.Oracle.Impl.EwmaInitPlan

/-!
# Percolator.Oracle.Impl.EwmaInit

`InitEwmaOracle`, one declared handler without a settle feed of its own and one with. Accounts:
`0: oracle (S, W)`, `1: authority`, `2: core`, `3: mkt`, `4: feed` and, with its own settle feed,
`5: settleFeed`. `authority` is the one address of `["ewma", oracle]`, which the market names as its
oracle authority.

Data, 141 bytes: `[0, hasSettle, mode, feedKind, settleKind, band@5, maxAge@13, maxConf@21,
horizon@29, expiry@37, minSettle@45, maxSettle@53, settleAge@61, settleConf@69, feedId@77,
settleFeedId@109]`. The numbers are 8 bytes each. An id of zeros pins nothing, which a Pyth feed
(live, or settle in a terminal market) does not allow.
-/

set_option autoImplicit false

namespace Percolator.EwmaOracle

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslPdaExt
open Percolator Percolator.Oracle Percolator.OracleAdapter

/-- What `Init` reads. -/
structure Setup where
  args            : InitArgs
  mkt             : InitMkt
  flags           : UInt8
  core            : Pubkey
  market          : Pubkey
  dex             : Pubkey
  marketId        : UInt64
  liveFeed        : Pubkey
  liveFeedOwner   : Pubkey
  liveFeedId      : Pubkey
  settleFeed      : Pubkey
  settleFeedOwner : Pubkey
  settleFeedId    : Pubkey

/-- The checks on everything but the address and the creator's numbers. `settle` is the settle
feed's account, the live feed itself when there is no other. -/
@[inline] def setup {ι : Type} (auth core mkt feed settle : ι) : Query ι 141 Setup := do
  Query.check ((← Query.ixLen) == 141) Err.invalidInstructionData
  Query.check ((← Query.lamports feed) != 0) Err.accountNotRentExempt
  Query.check ((← Query.lamports settle) != 0) Err.accountNotRentExempt
  Query.check (!(← Query.same (.account core) .program)) PErr.invalidParams
  Query.check ((← Percolator.Rec.Market.q.status mkt) == STATUS_ACTIVE) PErr.invalidStatus
  -- the market takes its prices from this oracle; a market never changes its oracle authority
  Query.check (← Query.same (Percolator.Rec.Market.q.oracleAuth mkt) (.account auth)) PErr.unauthorized
  let band ← Query.arg 5
  Query.check (band <= BPS_DEN) PErr.invalidParams
  let args : InitArgs :=
    { mode := ← Query.argByteAt 2, feedKind := ← Query.argByteAt 3,
      settleKind := ← Query.argByteAt 4, band := band.toUInt16, maxAge := ← Query.arg 13,
      maxConf := ← Query.arg 21, horizon := ← Query.arg 29, expiry := ← Query.arg 37,
      minSettle := ← Query.arg 45, maxSettle := ← Query.arg 53, settleAge := ← Query.arg 61,
      settleConf := ← Query.arg 69 }
  let m : InitMkt :=
    { mark := ← Percolator.Rec.Market.q.markPrice mkt, maxMove := ← Percolator.Rec.Market.q.maxMoveBps mkt,
      imBps := ← Percolator.Rec.Market.q.imBps mkt, mmBps := ← Percolator.Rec.Market.q.mmBps mkt,
      tradeFee := ← Percolator.Rec.Market.q.tradeFeeBps mkt, funding := ← Percolator.Rec.Market.q.fundingCfg mkt }
  let feedId ← argPubkey 77
  let settleId ← argPubkey 109
  -- a Pyth price account can be rewritten to hold another feed: the id is what names the price
  Query.check (args.feedKind != FEED_PYTH_V2 || nonZero feedId) OErr.badFeedId
  Query.check (args.mode != MODE_TERMINAL || args.settleKind != FEED_PYTH_V2 || nonZero settleId)
    OErr.badFeedId
  let flags := (if nonZero feedId then FLAG_PIN_LIVE_FID else 0) |||
    (if nonZero settleId then FLAG_PIN_SETTLE_FID else 0)
  return { args, mkt := m, flags, core := ← readKey core, market := ← readKey mkt,
           dex := ← readDex mkt, marketId := ← Percolator.Rec.Market.q.marketId mkt,
           liveFeed := ← readKey feed, liveFeedOwner := ← readOwner feed, liveFeedId := feedId,
           settleFeed := ← readKey settle, settleFeedOwner := ← readOwner settle,
           settleFeedId := settleId }

/-- The new oracle: live, its price the market's mark (0 for a market without a price yet), nothing
settled, cranked "now". -/
@[inline] def newOracle (s : Setup) (bump : UInt8) (slot decay : UInt64) : Rec.Oracle :=
  { state := STATE_LIVE, pdaBump := bump, feedKind := s.args.feedKind,
    settleFeedKind := s.args.settleKind, flags := s.flags, mode := s.args.mode,
    ahBandBps := s.args.band, reserved := 0, percProg := s.core, market := s.market,
    liveFeed := s.liveFeed, liveFeedOwner := s.liveFeedOwner, liveFeedId := s.liveFeedId,
    settleFeed := s.settleFeed, settleFeedOwner := s.settleFeedOwner,
    settleFeedId := s.settleFeedId, maxFeedAge := s.args.maxAge, maxConfBps := s.args.maxConf,
    markHorizonSlots := s.args.horizon, expirySlot := s.args.expiry,
    minSettlePrice := s.args.minSettle, maxSettlePrice := s.args.maxSettle,
    settleMaxAge := s.args.settleAge, settleMaxConfBps := s.args.settleConf,
    ewmaPrice := s.mkt.mark, settledPrice := 0, lastCrankSlot := slot, decaySlots := decay,
    lastLivePrice := s.mkt.mark, dex := s.dex, marketId := s.marketId }

@[inline] def initHandler {n : Nat} (oracle core mkt : Fin n) (read : Query (Fin n) 141 Setup)
    (signer : PdaSigner (Fin n)) : LeanSVM.Verify.Handler 1 (Fin n) 141 Setup UInt64 where
  targets := fun _ => oracle
  specs :=
    [(oracle, { writable := true, signer := true, owner := .program, minSize := Rec.Oracle.size,
                exactSize := some Rec.Oracle.size, tag := some (0, 0) }),
     (mkt, Percolator.Rec.Market.account { owner := .account core })]
  errAlias := PErr.aliasedAccounts
  read := read
  compute := fun s _ => initPlan s.args s.mkt
  fields := fun _ s slot decay => Rec.Oracle.init (newOracle s signer.bump slot decay)
  event := fun s slot _ => ⟨0, s.args.maxAge, slot, s.mkt.mark, 0⟩

/-- The address that signs for the market: `["ewma", oracle]`, at account 1. -/
def plainAuthority : PdaCheck (Fin 5) where
  tag     := TAG_EWMA_AUTH
  seed1   := .account 0
  account := 1

def settleAuthority : PdaCheck (Fin 6) where
  tag     := TAG_EWMA_AUTH
  seed1   := .account 0
  account := 1

@[inline] def initPlain (signer : PdaSigner (Fin 5)) (_now : UInt64) :=
  initHandler 0 2 3 (setup (1 : Fin 5) 2 3 4 4) signer

@[inline] def initSettle (signer : PdaSigner (Fin 6)) (_now : UInt64) :=
  initHandler 0 2 3 (setup (1 : Fin 6) 2 3 4 5) signer

def initOraclePlain (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly 5 (fun input => do
    unroll_entry (Handler.entryPda plainAuthority initPlain (input := input))) (input := input)

def initOracleSettle (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly 6 (fun input => do
    unroll_entry (Handler.entryPda settleAuthority initSettle (input := input))) (input := input)

end Percolator.EwmaOracle
