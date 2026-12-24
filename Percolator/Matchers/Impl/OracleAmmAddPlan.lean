import LeanSVM.Verify.DslEvent
import Percolator.Layout
import Percolator.OracleAdapter
import Percolator.Matchers.Impl.OracleAmmBase

/-!
# Percolator.Matchers.Impl.OracleAmmAddPlan

The checks of adding one market to a context that is being built, and what the slot then holds.
The addresses that have to be derived are checked by the handler, not here.
-/

set_option autoImplicit false

namespace Percolator.OracleAmmMatcher.Plan

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher

/-- What the creator asks for, from the instruction. -/
structure Args where
  feedType   : UInt8
  flags      : UInt8
  corrGroup  : UInt8
  marketId   : UInt64
  maxInvQty  : UInt64
  maxFillQty : UInt64
  maxFeedAge : UInt64
  maxConfBps : UInt64
  feedId     : Pubkey

/-- The market account. -/
structure MarketFacts where
  key       : Pubkey
  id        : UInt64
  dex       : Pubkey
  tradeFee  : UInt64
  imBps     : UInt64
  minMm     : UInt64
  markPrice : UInt64

/-- The market's oracle adapter. -/
structure AdapterFacts where
  key         : Pubkey
  flags       : UInt8
  alpha       : UInt64
  percProg    : Pubkey
  market      : Pubkey
  feedType    : UInt8
  feedAccount : Pubkey
  feedOwner   : Pubkey
  feedId      : Pubkey

/-- The feed account passed. -/
structure FeedFacts where
  key      : Pubkey
  owner    : Pubkey
  lamports : UInt64

/-- What one market's slot holds for good. The running statistics, seeded with the market's mark
price, are not here. -/
structure Slot where
  marketId    : UInt64
  feedType    : UInt8
  flags       : UInt8
  corrGroup   : UInt8
  tradeFee    : UInt16
  imBps       : UInt16
  minMm       : UInt64
  maxInvQty   : UInt64
  maxFillQty  : UInt64
  maxFeedAge  : UInt64
  maxConf     : UInt64
  feedAccount : Pubkey
  feedOwner   : Pubkey
  feedId      : Pubkey
  /-- The adapter account the market was checked with. -/
  adapter     : Pubkey

/-- The context, as far as adding markets goes. `dex` is the portfolio's. -/
structure Build where
  declared : UInt8
  percProg : Pubkey
  dex      : Pubkey
  markets  : List Slot
  /-- Set by the last add: the context quotes. -/
  usable   : Bool

def limitsOk (a : Args) : Bool :=
  a.feedType != FEED_CUSTOM && decide (a.feedType ≤ FEED_SWITCHBOARD) && a.marketId != 0 && a.maxInvQty != 0 &&
  a.maxFillQty != 0 && decide (1 ≤ a.maxFeedAge) && decide (a.maxFeedAge ≤ 300) &&
  decide (a.maxConfBps ≤ 500)

def marketOk (c : Build) (a : Args) (m : MarketFacts) : Bool :=
  m.id == a.marketId && decide (m.dex = c.dex) && decide (m.tradeFee ≤ 1000) &&
  decide (m.imBps ≤ BPS_DEN)

/-- The adapter reports the raw feed of this market, and it is the feed passed. -/
def adapterOk (c : Build) (a : Args) (m : MarketFacts) (ad : AdapterFacts) (f : FeedFacts) : Bool :=
  (ad.flags &&& (FLAG_HAS_QUOTE ||| FLAG_HYBRID_AH)) == 0 && ad.alpha == 0 &&
  decide (ad.percProg = c.percProg) && decide (ad.market = m.key) && ad.feedType == a.feedType &&
  decide (f.key = ad.feedAccount) && decide (f.owner = ad.feedOwner) && f.lamports != 0 &&
  ((ad.flags &&& FLAG_PIN_FID) == 0 || ((a.flags &&& 1) != 0 && decide (a.feedId = ad.feedId)))

def slotOf (a : Args) (m : MarketFacts) (ad : AdapterFacts) (f : FeedFacts) : Slot where
  marketId := a.marketId
  feedType := a.feedType
  flags := a.flags &&& 1
  corrGroup := a.corrGroup
  tradeFee := m.tradeFee.toUInt16
  imBps := m.imBps.toUInt16
  minMm := m.minMm
  maxInvQty := a.maxInvQty
  maxFillQty := a.maxFillQty
  maxFeedAge := a.maxFeedAge
  maxConf := a.maxConfBps
  feedAccount := f.key
  feedOwner := f.owner
  feedId := if (a.flags &&& 1) != 0 then a.feedId else ⟨0, 0, 0, 0⟩
  adapter := ad.key

/-- A new context for `n` markets. -/
def create (n : UInt8) (percProg dex : Pubkey) : Option Build :=
  if 1 ≤ n ∧ n ≤ 8 then some ⟨n, percProg, dex, [], false⟩ else none

/-- One more market. `none`: refused. -/
def add (c : Build) (a : Args) (m : MarketFacts) (ad : AdapterFacts) (f : FeedFacts) :
    Option Build :=
  if !c.usable && limitsOk a && marketOk c a m && adapterOk c a m ad f &&
      c.markets.all (fun s => s.marketId != a.marketId) then
    some { c with markets := c.markets ++ [slotOf a m ad f],
                  usable := c.markets.length + 1 == c.declared.toNat }
  else none

end Percolator.OracleAmmMatcher.Plan
