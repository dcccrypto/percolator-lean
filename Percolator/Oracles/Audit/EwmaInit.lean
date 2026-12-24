import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseWords
import Percolator.Records
import Percolator.EwmaOracle

/-!
# Percolator.Oracles.Audit.EwmaInit

**EwmaOracle's Init (op 0), as sentences.** It sets up one oracle for one market, its live feed and,
in a terminal market, possibly a settle feed of its own. The market must already name the oracle's
`authority` as its oracle authority: whoever creates a market picks the oracle's key first.

The market is that one and no later one: the record keeps its address, its DEX and its number, and a crank refuses a
market that differs in any of them, such as a new one made at the same address after this one is closed.

`Crankable`, `Band`, `Ages`, `FeeBudget` and `Limits` say which choices are accepted for a market.

Init reads nothing of a feed account but its lamports. A feed account in another format than the
named kind is accepted, and every crank of it (every settlement, for a settle feed) refuses.

WARNING: no instruction of this program checks who owns a feed. A crank takes the owner that the
feed account had at Init, so a "Pyth" feed may be any program's account in Pyth's format. Whoever
uses a market has to look at `liveFeed`, `liveFeedOwner` and `liveFeedId` in the oracle's record,
and the same three of the settle feed.

`authority` does not sign Init, and nobody can sign for it outside this program: it is a program
address.

Anybody can name a program of their own as `core`: an oracle says nothing about a market of another
Core, and a Core listens only to the authority that its market names.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaInit

open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle Percolator.OracleAdapter

/-! ### The instruction data: 141 bytes -/

accounts InitAcc := oracle, authority, core, market, feed

svm_call Init accounts InitAcc entry Percolator.EwmaOracle.dispatch opcode 0
  records oracle : Percolator.EwmaOracle.Rec.Oracle, market : Percolator.Rec.Market

/-- The creator's choices: `[0, hasSettle, mode, feedKind, settleKind, band@5, maxAge@13,
maxConf@21, horizon@29, expiry@37, minSettle@45, maxSettle@53, settleAge@61, settleConf@69,
feedId@77, settleFeedId@109]`. -/
def argsOf (ix : ByteArray) : InitArgs :=
  { mode := byteArrayRead ix 2, feedKind := byteArrayRead ix 3, settleKind := byteArrayRead ix 4,
    band := (byteArrayReadU64 ix 5).toUInt16, maxAge := byteArrayReadU64 ix 13,
    maxConf := byteArrayReadU64 ix 21, horizon := byteArrayReadU64 ix 29,
    expiry := byteArrayReadU64 ix 37, minSettle := byteArrayReadU64 ix 45,
    maxSettle := byteArrayReadU64 ix 53, settleAge := byteArrayReadU64 ix 61,
    settleConf := byteArrayReadU64 ix 69 }

variable (d : Init)

def Init.args : InitArgs := argsOf d.ix

/-- 0 or 1. With 1, account 5 is the settle feed. -/
def Init.hasSettle : UInt8 := byteArrayRead d.ix 1

/-- The feed ids; zeros pin nothing. -/
def Init.feedId : Pubkey := byteArrayReadPubkey d.ix 77
def Init.settleFeedId : Pubkey := byteArrayReadPubkey d.ix 109

/-- What the checks of the choices read in the market. -/
def Init.mkt : InitMkt :=
  { mark := d.market.before.markPrice, maxMove := d.market.before.maxMoveBps,
    imBps := d.market.before.imBps, mmBps := d.market.before.mmBps,
    tradeFee := d.market.before.tradeFeeBps, funding := d.market.before.fundingCfg }

/-- The settle feed: account 5 when there is one, else the live feed. -/
def Init.settle : AttemptAccount ByteArray :=
  (if d.hasSettle = 1 then (Attempt.passed d id).head? else none).getD d.feed

/-- `["ewma", oracle]`: the seeds of the address that signs for a market. -/
def seeds (oracle : Pubkey) : List UInt8 := u32ToLeBytes TAG_EWMA_AUTH ++ pubkeyToBytes oracle

/-- What an Init asks. -/
structure Init.Allowed (d : Init) : Prop where
  /-- Five accounts, six with a settle feed of its own, all different. -/
  accounts  : d.metas.length = 5 + (if d.hasSettle = 1 then 1 else 0) ∧ d.Distinct
  length    : d.ix.size = 141
  settleByte : d.hasSettle ≤ 1
  /-- The band is at most 100%. -/
  band      : byteArrayReadU64 d.ix 5 ≤ BPS_DEN
  /-- The choices suit the market: mode, feeds, ages, settle prices, band, fee budget. -/
  plan      : ∃ decay, (initPlan d.args d.mkt).eval = .ok decay
  /-- The oracle signs, and is an account of this program of the record's size that was never
  written: its marker is 0. So an oracle is set up once. -/
  signed    : d.oracle.signed ∧ d.oracle.writable
  fresh     : IsRecord d.oracle.old d.pid Percolator.EwmaOracle.Rec.Oracle.size 0
  /-- `authority` is the canonical program address of `["ewma", oracle]`. -/
  authority : AtCanonical (seeds d.oracle.key) d.pid d.authority.key
  /-- A Pyth feed is pinned by its id, not only by its account: the account can be rewritten to hold
  another feed. -/
  pinned    : d.args.feedKind = FEED_PYTH_V2 → d.feedId ≠ default
  settlePinned : d.args.mode = MODE_TERMINAL → d.args.settleKind = FEED_PYTH_V2 →
                  d.settleFeedId ≠ default
  /-- `core` is another program than this one, and `market` an active market of it that takes its
  prices from `authority`. It is not asked to be executable: an account that `core` owns and that
  carries the market marker was written by a program at that address. -/
  core      : d.core.key ≠ d.pid
  market    : IsRecord d.market.old d.core.key Percolator.Rec.Market.size
                Percolator.MAGIC_MARKET
  active    : d.market.before.status = STATUS_ACTIVE
  named     : d.market.before.oracleAuth = d.authority.key
  feeds     : d.feed.old.lamports ≠ 0 ∧ d.settle.old.lamports ≠ 0

/-! ### The new record -/

def flagsOf (d : Init) : UInt8 :=
  (if d.feedId ≠ default then FLAG_PIN_LIVE_FID else 0) |||
  (if d.settleFeedId ≠ default then FLAG_PIN_SETTLE_FID else 0)

/-- The oracle's record after a successful Init: live, its price the market's mark (0 for a market
without a price yet), nothing settled, cranked now. `decay` is the market's funding decay. -/
def Init.record (d : Init) (bump : UInt8) (decay : UInt64) : Percolator.EwmaOracle.Rec.Oracle :=
  let a := d.args
  { state := STATE_LIVE, pdaBump := bump, feedKind := a.feedKind, settleFeedKind := a.settleKind,
    flags := flagsOf d, mode := a.mode, ahBandBps := a.band, reserved := 0,
    percProg := d.core.key, market := d.market.key, dex := d.market.before.dex, marketId := d.market.before.marketId,
    liveFeed := d.feed.key,
    liveFeedOwner := d.feed.old.owner, liveFeedId := d.feedId, settleFeed := d.settle.key,
    settleFeedOwner := d.settle.old.owner, settleFeedId := d.settleFeedId,
    maxFeedAge := a.maxAge, maxConfBps := a.maxConf, markHorizonSlots := a.horizon,
    expirySlot := a.expiry, minSettlePrice := a.minSettle, maxSettlePrice := a.maxSettle,
    settleMaxAge := a.settleAge, settleMaxConfBps := a.settleConf, ewmaPrice := d.mkt.mark,
    settledPrice := 0, lastCrankSlot := d.c.slot, decaySlots := decay,
    lastLivePrice := d.mkt.mark }

/-! ### The sentences about a call -/

/-- An Init succeeds exactly when it is allowed. -/
def Init.WhoCan : Prop := ∀ d : Init, d.ok ↔ d.Allowed

/-- A successful Init writes the whole record, with the canonical bump of the authority and the
market's funding decay. The account keeps its owner, lamports and length, no other account changes
and nothing is called. -/
def Effect : Prop := ∀ d : Init, d.ok →
  (∃ bump decay, CanonicalBump (seeds d.oracle.key) d.pid d.authority.key bump ∧
    (initPlan d.args d.mkt).eval = .ok decay ∧ d.oracle.after = d.record bump decay) ∧
  byteArrayReadU32 d.oracle.new.data 0 = Percolator.EwmaOracle.Rec.Oracle.marker ∧
  d.oracle.OnlyDataChanges ∧ d.OnlyChanges [d.oracle.key] ∧ d.calls = []

/-! ### Which choices are accepted -/

/-- **Every market that is accepted can be cranked and settled.** The price is between $0.01 and the
largest price, one step can move it, the feed formats have handlers, and in a terminal market the
settle prices are in the same range. A market without a price (mark 0) takes its first one from the
feed, and a feed below $0.01 gives it none. -/
def Crankable : Prop :=
  ∀ a m d, (initPlan a m).eval = .ok d →
    (m.mark = 0 ∨ BPS_DEN ≤ m.mark) ∧ m.mark ≤ MAX_PRICE ∧ 2 ≤ m.maxMove ∧ m.maxMove ≤ BPS_DEN ∧
    hasHandler a.feedKind = true ∧ 1 ≤ a.horizon ∧ 1 ≤ d ∧
    (a.mode = MODE_AFTER_HOURS ∨ a.mode = MODE_TERMINAL) ∧
    (a.mode = MODE_TERMINAL → hasHandler a.settleKind = true ∧
      BPS_DEN ≤ a.minSettle ∧ a.minSettle ≤ a.maxSettle ∧ a.maxSettle ≤ MAX_PRICE)

/-- **The after-hours band** is not zero and satisfies
`band * (1 + maintenance) ≤ initial - maintenance`, so that a price move by the band alone does not take a
position opened with full initial margin at the last live price to liquidation.
Not covered: a mark that was already outside the band when the feed stopped, positions opened at a mark
other than the last live price, settlement, positions under the market's smallest margin, margin from unpaid
gains, and rounding. -/
def Band : Prop :=
  ∀ a m d, (initPlan a m).eval = .ok d →
    m.mmBps ≤ m.imBps ∧ m.imBps ≤ BPS_DEN ∧ a.band ≠ 0 ∧
    a.band.toNat * (10000 + m.mmBps.toNat) ≤ (m.imBps.toNat - m.mmBps.toNat) * 10000

/-- **Ages are bounded**: no limit above 9,000 (slots, or seconds for Pyth). Within that the creator
chooses, and bears the risk of a wide limit: whoever settles may pick among all quotes it admits. -/
def Ages : Prop :=
  ∀ a m d, (initPlan a m).eval = .ok d → 1 ≤ a.maxAge ∧ a.maxAge ≤ 9000 ∧ a.settleAge ≤ 9000

/-- **Moving the price while the feed is down must not pay, after fees:** the market has a trade fee
and a funding decay, its funding rate is at most `MAX_FUND_8H_BPS`, and the fee covers what the
larger of funding and the price step can move over the decay (`evBudgetOkU64`). -/
def FeeBudget : Prop :=
  ∀ a m d, (initPlan a m).eval = .ok d →
    m.funding ≠ 0 ∧ 0 < m.tradeFee ∧ m.tradeFee ≤ BPS_DEN ∧
    d = (m.funding >>> 48) &&& 0xFFFF ∧ (m.funding >>> 32) &&& 0xFFFF ≤ MAX_FUND_8H_BPS ∧
    evBudgetOkU64 m.maxMove ((m.funding >>> 32) &&& 0xFFFF) d m.tradeFee a.horizon = true

/-- **The other limits:** the confidence limits are at most 100%, the horizon is bounded, and a
terminal market's settle age is not 0. -/
def Limits : Prop :=
  ∀ a m d, (initPlan a m).eval = .ok d →
    a.maxConf ≤ BPS_DEN ∧ a.horizon ≤ MAX_MARK_HORIZON_SLOTS ∧
    (a.mode = MODE_TERMINAL → 1 ≤ a.settleAge ∧ a.settleConf ≤ BPS_DEN)

structure InitPromises : Prop where
  feeBudget : FeeBudget
  limits : Limits
  crankable : Crankable
  band : Band
  ages : Ages
  whoCan : Init.WhoCan
  effect : Effect

end Percolator.Oracles.Audit.EwmaInit
