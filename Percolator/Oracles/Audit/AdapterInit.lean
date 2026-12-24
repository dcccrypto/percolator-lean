import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseWords
import Percolator.Records
import Percolator.Oracle.Impl.Adapter

/-!
# Percolator.Oracles.Audit.AdapterInit

**The adapter's Init (op 0), as sentences.** It sets up one adapter for one market and its feeds.
The market must already name the adapter's `authority` as its oracle authority: whoever creates a
market picks the adapter's key first.

The market is that one and no later one: the record keeps its address, its DEX and its number, and a crank refuses a
market that differs in any of them, such as a new one made at the same address after this one is closed.

Before using it, check the market's `maxMoveBps`, set when the market was created. A crank moves the mark by at most
that share of it (half of it, if above 1, in the slot right after the last update), and waiting longer adds
nothing. With open positions, a mark whose share rounds to 0 (`mark` times `maxMoveBps` below 10,000; the mark is in
millionths) cannot be moved: the market goes stale and can only be wound down at that mark. So `maxMoveBps` must be
large enough that 10,000 / `maxMoveBps` millionths is far below any price the token can fall to. With 100, 1% a crank,
that is $0.0001.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterInit

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAdapter

accounts InitAcc := adapter, authority, core, market, feed

svm_call Init accounts InitAcc entry Percolator.Oracle.Adapter.dispatch opcode 0
  records adapter : Percolator.Oracle.Rec.Adapter, market : Percolator.Rec.Market

/-! ### The instruction data: 109 bytes -/

structure Args where
  /-- 0 or 1. With 1, account 5 is the quote feed: the price is feed over quote feed. -/
  hasQuote      : UInt8
  feedType      : UInt8
  quoteFeedType : UInt8
  maxFeedAge    : UInt64
  maxConfBps    : UInt64
  fundingBps    : UInt64
  /-- Zeros pin no id, which a Pyth feed does not allow. -/
  feedId        : Pubkey
  quoteFeedId   : Pubkey
  /-- After-hours: the average is used when the feed has stopped. -/
  hybrid        : UInt8
  /-- Weight of a new publication in the average; 0 without `hybrid` keeps no average. -/
  alphaBps      : UInt64
  maxDevBps     : UInt64

def argsOf (ix : ByteArray) : Args :=
  ⟨byteArrayRead ix 1, byteArrayRead ix 2, byteArrayRead ix 3, byteArrayReadU64 ix 4,
   byteArrayReadU64 ix 12, byteArrayReadU64 ix 20, byteArrayReadPubkey ix 28,
   byteArrayReadPubkey ix 60, byteArrayRead ix 92, byteArrayReadU64 ix 93, byteArrayReadU64 ix 101⟩

/-- The limits on the arguments. -/
structure Args.Allowed (a : Args) : Prop where
  quoteByte  : a.hasQuote ≤ 1
  feed       : a.feedType ≤ FEED_SWITCHBOARD
  quoteFeed  : if a.hasQuote = 1 then a.quoteFeedType ≤ FEED_SWITCHBOARD else a.quoteFeedType = 0
  age        : 1 ≤ a.maxFeedAge ∧ a.maxFeedAge ≤ MAX_ORACLE_STALENESS
  conf       : a.maxConfBps ≤ BPS_DEN
  funding    : a.fundingBps ≤ BPS_DEN
  hybridByte : a.hybrid ≤ 1
  alpha      : a.alphaBps ≤ BPS_DEN
  deviation  : a.maxDevBps ≤ BPS_DEN
  /-- A Pyth feed is pinned by its id, not only by its account: the account can be rewritten to hold
  another feed. -/
  pinned     : a.feedType = FEED_PYTH_V2 → a.feedId ≠ default
  quotePinned : a.hasQuote = 1 → a.quoteFeedType = FEED_PYTH_V2 → a.quoteFeedId ≠ default
  /-- Without an average there is nothing to configure for one. -/
  noAverage  : a.alphaBps = 0 → a.hybrid = 0 → a.maxDevBps = 0

/-! ### The accounts -/

variable (d : Init)

def Init.args : Args := argsOf d.ix

/-- Account 5, when the instruction says there is a quote feed. -/
def Init.quote : Option (AttemptAccount ByteArray) :=
  if d.args.hasQuote = 1 then (Attempt.passed d id).head? else none

/-- `["orac", adapter]`: the seeds of the address that signs for a market. -/
def seeds (adapter : Pubkey) : List UInt8 := u32ToLeBytes TAG_ORAC_AUTH ++ pubkeyToBytes adapter

/-- What an Init asks. -/
structure Init.Allowed (d : Init) : Prop where
  /-- Five accounts, six with a quote feed, all different. -/
  accounts  : d.metas.length = 5 + (if d.args.hasQuote = 1 then 1 else 0) ∧ d.Distinct
  length    : d.ix.size = 109
  args      : d.args.Allowed
  /-- The adapter signs, and is an account of this program of the record's size that was never
  written: its marker is 0. So an adapter is set up once. -/
  signed    : d.adapter.signed ∧ d.adapter.writable
  fresh     : IsRecord d.adapter.old d.pid Percolator.Oracle.Rec.Adapter.size 0
  /-- `authority` is the canonical program address of `["orac", adapter]`. -/
  authority : AtCanonical (seeds d.adapter.key) d.pid d.authority.key
  /-- `market` is a market of the program `core` (owned by it, of a market's size, with its marker)
  that takes its prices from `authority`. -/
  market    : IsRecord d.market.old d.core.key Percolator.Rec.Market.size
                Percolator.MAGIC_MARKET
  named     : d.market.before.oracleAuth = d.authority.key
  feed      : d.feed.old.lamports ≠ 0
  quote     : d.args.hasQuote = 1 → ∃ q, d.quote = some q ∧ q.old.lamports ≠ 0

/-! ### The new record -/

def flagsOf (a : Args) : UInt8 :=
  (if a.hasQuote = 1 then FLAG_HAS_QUOTE else 0) |||
  (if a.feedId ≠ default then FLAG_PIN_FID else 0) |||
  (if a.hasQuote = 1 ∧ a.quoteFeedId ≠ default then FLAG_PIN_QFID else 0) |||
  (if a.hybrid ≠ 0 then FLAG_HYBRID_AH else 0)

/-- The adapter's record after a successful Init, with the bump `bump`. Both sides are empty: no
publication seen, no price. -/
def Init.record (d : Init) (bump : UInt8) : Percolator.Oracle.Rec.Adapter :=
  let a := d.args
  { pdaBump := bump, feedType := a.feedType, quoteFeedType := a.quoteFeedType, flags := flagsOf a,
    percProg := d.core.key, market := d.market.key, feedAccount := d.feed.key,
    maxFeedAge := a.maxFeedAge, maxConfBps := a.maxConfBps, fundingBps := a.fundingBps,
    feedOwner := d.feed.old.owner, feedId := a.feedId,
    quoteFeed := (d.quote.map (·.key)).getD default,
    quoteFeedOwner := (d.quote.map (·.old.owner)).getD default,
    quoteFeedId := if a.hasQuote = 1 then a.quoteFeedId else default,
    ewmaAlphaBps := a.alphaBps, average := 0, ewmaMaxDevBps := a.maxDevBps,
    movedAt := 0,
    dex := d.market.before.dex, marketId := d.market.before.marketId,
    baseSeen := 0, baseLive := 0, baseId := 0, basePrice := 0, baseConf := 0, baseTime := 0,
    baseLookedAt := 0, quoteSeen := 0, quoteLive := 0, quoteId := 0, quotePrice := 0,
    quoteConf := 0, quoteTime := 0, quoteLookedAt := 0 }

/-! ### The sentences -/

/-- Init succeeds only if it is allowed. -/
def OnlyIf : Prop := ∀ d : Init, d.ok → d.Allowed

/-- A successful Init writes the whole record, with the canonical bump of the authority. The
account keeps its owner, lamports and length, no other account changes and nothing is called. -/
def Effect : Prop := ∀ d : Init, d.ok →
  (∃ bump, CanonicalBump (seeds d.adapter.key) d.pid d.authority.key bump ∧
    d.adapter.after = d.record bump) ∧
  byteArrayReadU32 d.adapter.new.data 0 = Percolator.Oracle.Rec.Adapter.marker ∧
  d.adapter.OnlyDataChanges ∧ d.OnlyChanges [d.adapter.key] ∧ d.calls = []

/-- An allowed Init succeeds. -/
def Works : Prop := ∀ d : Init, d.Allowed → d.ok

/-- An Init succeeds, with and without a quote feed. -/
def Example : Prop := ∀ hasQuote : UInt8, hasQuote ≤ 1 → ∃ d : Init, d.args.hasQuote = hasQuote ∧ d.ok

structure Promises : Prop where
  onlyIf : OnlyIf
  effect : Effect
  works  : Works

end Percolator.Oracles.Audit.AdapterInit
