import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.TypedRecordForm
import LeanSVM.Verify.TransactionHandler
import Percolator.Oracle.Impl.AdapterCrank
import Percolator.Records

/-!
# Percolator.Oracle.Impl.AdapterInit

`InitAdapter`, one declared handler without a quote side and one with. Accounts:
`0: adapter (S, W)`, `1: oracAuth`, `2: percProg`, `3: mkt`, `4: feed` and, with a quote side,
`5: quoteFeed`. `oracAuth` is the one address of `["orac", adapter]`, which the market names as its
oracle authority.

Data, 109 bytes: `[0, hasQuote, feedType, quoteFeedType, maxFeedAge@4, maxConfBps@12,
fundingBps@20, feedId@28, quoteFeedId@60, hybrid@92, alphaBps@93, maxDevBps@101]`.
An id of zeros pins nothing, which a Pyth feed does not allow; `alphaBps = 0` without `hybrid` means no average.
-/

set_option autoImplicit false

namespace Percolator.Oracle

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslPdaExt
open Percolator Percolator.OracleAdapter

/-- The owner of account `i`, as a value. -/
@[inline] def readOwner {ι : Type} {l : Nat} (i : ι) : Query ι l Pubkey :=
  ⟨fun p => loadPubkeyAt ((Query.Key.owner i).ptr p) 0, fun x => .ok ((Query.Key.owner i).get x),
    fun _ => True, fun h _ => by
      have hk := h.key (.owner i) trivial
      exact (loadPubkeyAt_ok_iff _ 0 _ _ _).mpr
        ⟨by simpa [Key.ptr, Key.get, u64_add_0] using hk.symm, rfl⟩⟩

/-- The DEX that a market was made under, as a value. -/
@[inline] def readDex {ι : Type} {l : Nat} (mkt : ι) : Query ι l Pubkey := do
  let off := Percolator.Rec.Market.dexOff
  return ⟨← Query.word mkt off, ← Query.word mkt (off + 8), ← Query.word mkt (off + 16),
    ← Query.word mkt (off + 24)⟩

/-- What `InitAdapter` reads: the record it is about to write, without its bump and state words. -/
structure AdapterSetup where
  feedType       : UInt8
  quoteFeedType  : UInt8
  flags          : UInt8
  percProg       : Pubkey
  market         : Pubkey
  dex            : Pubkey
  marketId       : UInt64
  feedAccount    : Pubkey
  maxFeedAge     : UInt64
  maxConfBps     : UInt64
  fundingBps     : UInt64
  feedOwner      : Pubkey
  feedId         : Pubkey
  quoteFeed      : Pubkey
  quoteFeedOwner : Pubkey
  quoteFeedId    : Pubkey
  alpha          : UInt64
  maxDev         : UInt64

structure QuotePins where
  account : Pubkey
  owner   : Pubkey
  id      : Pubkey

@[inline] def noQuote : QuotePins := ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

@[inline] def nonZero (k : Pubkey) : Bool := (k.w0 ||| k.w1 ||| k.w2 ||| k.w3) != 0

/-- The checks on everything but the address. `hasQuote` and `quote` are fixed per handler. -/
@[inline] def adapterSetup {ι : Type} (auth percProg mkt feed : ι) (hasQuote : Bool)
    (quote : Query ι 109 QuotePins) : Query ι 109 AdapterSetup := do
  Query.check ((← Query.ixLen) == 109) Err.invalidInstructionData
  Query.check ((← Query.lamports feed) != 0) Err.accountNotRentExempt
  -- the market takes its prices from this adapter; a market never changes its oracle authority
  Query.check (← Query.same (.field mkt Percolator.Rec.Market.oracleAuthOff) (.account auth)) PErr.unauthorized
  let feedType ← Query.argByteAt 2
  let quoteFeedType ← Query.argByteAt 3
  let maxFeedAge ← Query.arg 4
  let maxConfBps ← Query.arg 12
  let fundingBps ← Query.arg 20
  Query.check (feedType <= FEED_SWITCHBOARD) OErr.badFeedFormat
  Query.check (if hasQuote then quoteFeedType <= FEED_SWITCHBOARD else quoteFeedType == 0)
    OErr.badFeedFormat
  Query.check (maxFeedAge >= 1 && maxFeedAge <= MAX_ORACLE_STALENESS && maxConfBps <= BPS_DEN &&
    fundingBps <= BPS_DEN) PErr.invalidParams
  let feedId ← argPubkey 28
  -- a Pyth price account can be rewritten to hold another feed: the id is what names the price
  Query.check (feedType != FEED_PYTH_V2 || nonZero feedId) OErr.badFeedId
  let hybrid ← Query.argByteAt 92
  let alpha ← Query.arg 93
  let maxDev ← Query.arg 101
  Query.check (hybrid <= 1 && alpha <= BPS_DEN && maxDev <= BPS_DEN &&
    (alpha > 0 || hybrid != 0 || maxDev == 0)) PErr.invalidParams
  let q ← quote
  Query.check (quoteFeedType != FEED_PYTH_V2 || nonZero q.id) OErr.badFeedId
  let flags := (if hasQuote then FLAG_HAS_QUOTE else 0) |||
    (if nonZero feedId then FLAG_PIN_FID else 0) |||
    (if nonZero q.id then FLAG_PIN_QFID else 0) |||
    (if hybrid != 0 then FLAG_HYBRID_AH else 0)
  return { feedType, quoteFeedType, flags, percProg := ← readKey percProg,
           market := ← readKey mkt, feedAccount := ← readKey feed, maxFeedAge, maxConfBps,
           dex := ← readDex mkt, marketId := ← Percolator.Rec.Market.q.marketId mkt,
           fundingBps, feedOwner := ← readOwner feed, feedId, quoteFeed := q.account,
           quoteFeedOwner := q.owner, quoteFeedId := q.id, alpha, maxDev }

/-- The quote side's feed. -/
@[inline] def quotePins {ι : Type} (quote : ι) : Query ι 109 QuotePins := do
  Query.check ((← Query.lamports quote) != 0) Err.accountNotRentExempt
  return ⟨← readKey quote, ← readOwner quote, ← argPubkey 60⟩

/-- The new account: every field, with both sides empty. -/
@[inline] def newAdapter (s : AdapterSetup) (bump : UInt8) : Rec.Adapter :=
  { pdaBump := bump, feedType := s.feedType, quoteFeedType := s.quoteFeedType, flags := s.flags,
    percProg := s.percProg, market := s.market, feedAccount := s.feedAccount,
    maxFeedAge := s.maxFeedAge, maxConfBps := s.maxConfBps, fundingBps := s.fundingBps,
    feedOwner := s.feedOwner, feedId := s.feedId, quoteFeed := s.quoteFeed,
    quoteFeedOwner := s.quoteFeedOwner, quoteFeedId := s.quoteFeedId, ewmaAlphaBps := s.alpha,
    average := 0, ewmaMaxDevBps := s.maxDev, movedAt := 0,
    baseSeen := 0, baseLive := 0, baseId := 0, basePrice := 0, baseConf := 0, baseTime := 0,
    baseLookedAt := 0, quoteSeen := 0, quoteLive := 0, quoteId := 0, quotePrice := 0,
    quoteConf := 0, quoteTime := 0, quoteLookedAt := 0, dex := s.dex, marketId := s.marketId }

/-- A new adapter: this program's, of the record's size, all zero in its first word, signing. -/
@[inline] def freshAdapter {ι : Type} : AccountSpec ι :=
  { writable := true, signer := true, owner := .program, minSize := Rec.Adapter.size,
    exactSize := some Rec.Adapter.size, tag := some (0, 0) }

@[inline] def initHandler {n : Nat} (adp percProg mkt : Fin n) (read : Query (Fin n) 109 AdapterSetup)
    (signer : PdaSigner (Fin n)) : LeanSVM.Verify.Handler 1 (Fin n) 109 AdapterSetup Unit where
  targets := fun _ => adp
  specs :=
    [(adp, freshAdapter),
     (mkt, { owner := .account percProg, minSize := Percolator.Rec.Market.size,
             exactSize := some Percolator.Rec.Market.size, tag := some ((0 : UInt64), MAGIC_MARKET) })]
  errAlias := PErr.aliasedAccounts
  read := read
  compute := fun _ _ => Query.Scalar.pure ()
  fields := fun _ s _ _ => Rec.Adapter.init (newAdapter s signer.bump)
  event := fun s slot _ => ⟨0, s.maxFeedAge, slot, s.alpha, 0⟩

/-- The address that signs for the market: `["orac", adapter]`, at account 1. -/
def plainAuthority : PdaCheck (Fin 5) where
  tag     := TAG_ORAC_AUTH
  seed1   := .account 0
  account := 1

def quoteAuthority : PdaCheck (Fin 6) where
  tag     := TAG_ORAC_AUTH
  seed1   := .account 0
  account := 1

@[inline] def initPlain (signer : PdaSigner (Fin 5)) (_now : UInt64) :=
  initHandler 0 2 3 (adapterSetup (1 : Fin 5) 2 3 4 false (Query.pure noQuote)) signer

@[inline] def initQuote (signer : PdaSigner (Fin 6)) (_now : UInt64) :=
  initHandler 0 2 3 (adapterSetup (1 : Fin 6) 2 3 4 true (quotePins 5)) signer

def initAdapterPlain (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly 5 (fun input => do
    unroll_entry (Handler.entryPda plainAuthority initPlain (input := input))) (input := input)

def initAdapterQuote (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly 6 (fun input => do
    unroll_entry (Handler.entryPda quoteAuthority initQuote (input := input))) (input := input)

end Percolator.Oracle
