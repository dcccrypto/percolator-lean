import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.TransactionHandlerWorks
import Percolator.EwmaOracle
import Percolator.Oracles.Audit.EwmaCrankProgram

/-!
# Percolator.Oracles.Audit.EwmaSettle

What one successful `EwmaOracle` `TriggerSettle` did to the chain. The instruction is `[2, kind]`,
and anyone may send it. Accounts: `0: cfg`, `1: mkt`, `2: settleFeed`, `3: percProg`.

Kind 0 reads a Custom feed, kind 1 a Pyth feed, kind 2 a Chainlink feed, kind 3 a Switchboard feed.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaSettle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle
open Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.EwmaCrankProgram (Quoted see)

/-- A word of the config. -/
def cfgWord (x : Query.Inputs (Fin 4)) (off : UInt64) : UInt64 := byteArrayReadU64 (x.acct 0).data off.toNat

/-- The age limit of the settle feed: `settleMaxAge`, and also `maxFeedAge` when the live feed has
the same format, `kind`. -/
def ageLimit (x : Query.Inputs (Fin 4)) (kind : UInt8) : UInt64 :=
  if kind != byteArrayRead (x.acct 0).data Rec.Oracle.feedKindOff.toNat ||
      cfgWord x Rec.Oracle.settleMaxAgeOff < cfgWord x Rec.Oracle.maxFeedAgeOff
  then cfgWord x Rec.Oracle.settleMaxAgeOff else cfgWord x Rec.Oracle.maxFeedAgeOff

/-- The settle feed is the account fixed at Init, held by the owner fixed at Init. -/
def Pinned (x : Query.Inputs (Fin 4)) (kind : UInt8) : Prop :=
  byteArrayRead (x.acct 0).data Rec.Oracle.settleFeedKindOff.toNat = kind ∧
  x.key 2 = (Key.field 0 Rec.Oracle.settleFeedOff).get x ∧
  (x.acct 2).owner = (Key.field 0 Rec.Oracle.settleFeedOwnerOff).get x

/-- A quote of a format that counts in slots (`kind` is not Pyth) within the age limit, published at
or after expiry. What a feed gives is `EwmaCrankProgram.Quoted`; only a used quote settles. -/
def FeedQuoted (kind : UInt8) (x : Query.Inputs (Fin 4)) (now : Handler.ClockNow)
    (q : Quote) : Prop :=
  Pinned x kind ∧
  ∃ s, (see kind (2 : Fin 4) false (.field 0 Rec.Oracle.settleFeedIdOff) ⟨now.slot, now.unixTime⟩).eval x = .ok s ∧
    Quoted false s ⟨now.slot, now.unixTime⟩
      (sinceExpiry (ageLimit x kind) now.slot (cfgWord x Rec.Oracle.expirySlotOff)) q

/-- A Pyth quote within the age limit in seconds, posted at or after expiry. The post slot is chosen
by whoever posts, so the publish time must also be no older than the time since expiry, at three
slots to a second or fewer. -/
def PythQuoted (x : Query.Inputs (Fin 4)) (now : Handler.ClockNow)
    (q : Quote) : Prop :=
  let posted := byteArrayReadU64 (x.acct 2).data PythOff.postedSlot.toNat
  let published := byteArrayReadU64 (x.acct 2).data PythOff.publishTime.toNat
  let expiry := cfgWord x Rec.Oracle.expirySlotOff
  Pinned x FEED_PYTH_V2 ∧
  (∃ s, (seePyth (l := 2) (2 : Fin 4) ⟨now.slot, now.unixTime⟩
    ((byteArrayRead (x.acct 0).data Rec.Oracle.flagsOff.toNat &&& FLAG_PIN_SETTLE_FID) != 0)
    (.field 0 Rec.Oracle.settleFeedIdOff)).eval x = .ok s ∧
    Quoted true s ⟨now.slot, now.unixTime⟩ (ageLimit x FEED_PYTH_V2) q) ∧
  expiry ≤ posted ∧
  (now.unixTime < published ∨ now.unixTime - published ≤ (now.slot - expiry) / 3)

/-- **When a settlement is accepted,** in the accounts it is given: the writable config is this
program's, funded, a terminal oracle still live and past its expiry; account 1 and account 3 are the
market and program that it names, the market funded and active. The quote of the settle feed is fresh (`quoted`),
its confidence within `settleMaxConfBps` of the price (with the product in range), and the price
between the lowest and highest settle price. `Settled` says an accepted settlement had all of this,
and `SettleWorks` that with all of this it is accepted. -/
structure Allowed (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop)
    (x : Query.Inputs (Fin 4)) (now : Handler.ClockNow) (q : Quote) : Prop where
  writable : x.writable 0 = true
  owned    : (x.acct 0).owner = x.pid
  funded   : (x.acct 0).lamports ≠ 0
  size     : UInt64.ofNat (x.acct 0).data.size = Rec.Oracle.size
  magic    : byteArrayReadU32 (x.acct 0).data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE
  terminal : byteArrayRead (x.acct 0).data Rec.Oracle.modeOff.toNat = MODE_TERMINAL
  live     : byteArrayRead (x.acct 0).data Rec.Oracle.stateOff.toNat = STATE_LIVE
  program  : x.key 3 = (Key.field 0 Rec.Oracle.percProgOff).get x
  market   : x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x
  /-- The market that the oracle was set up for: its DEX and its number, not only its address. -/
  sameMarket : (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Oracle.dexOff).get x ∧
    byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.marketIdOff.toNat = cfgWord x Rec.Oracle.marketIdOff
  marketOwner  : (x.acct 1).owner = x.key 3
  marketFunded : (x.acct 1).lamports ≠ 0
  marketSize   : UInt64.ofNat (x.acct 1).data.size = Percolator.Rec.Market.size
  marketMagic  : byteArrayReadU32 (x.acct 1).data (0 : UInt64).toNat = MAGIC_MARKET
  marketActive : byteArrayRead (x.acct 1).data Percolator.Rec.Market.statusOff.toNat = STATUS_ACTIVE
  expired  : cfgWord x Rec.Oracle.expirySlotOff ≤ now.slot
  feed     : quoted x now q
  fresh    : q.fresh = true
  inRange  : q.price.toNat * (cfgWord x Rec.Oracle.settleMaxConfBpsOff).toNat / 10000 < 2 ^ 64
  narrow   : q.conf.toNat ≤ q.price.toNat * (cfgWord x Rec.Oracle.settleMaxConfBpsOff).toNat / 10000
  low      : cfgWord x Rec.Oracle.minSettlePriceOff ≤ q.price
  high     : q.price ≤ cfgWord x Rec.Oracle.maxSettlePriceOff

/-- **One settlement.** The accounts were `Allowed`. The price is stored,
    and the state becomes terminated if the market is already at it and settling
otherwise. No other account changed and no call was made.

Anybody can send this at any time after expiry, first come first served, with any quote that is from
after expiry and still fresh then. The choice among those is limited only by the age limit of the
config, which the market's creator sets. Nothing is promised about how soon somebody sends it. -/
def Settled (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop)
    (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall) : Prop :=
  ∃ (x : Query.Inputs (Fin 4)) (q : Quote), Saw x c ms sg ix pid ∧
    Allowed quoted x ⟨c.slot, c.unixTimestamp⟩ q ∧ calls = [] ∧
    Wrote c c' pid
      [(x.key 0, (Writes.nil
        |>.put Rec.Oracle.settledPriceOff q.price
        |>.put 0 (patchStateWord0 (byteArrayReadU64 (x.acct 0).data 0)
          (if q.price == byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.markPriceOff.toNat then STATE_TERMINATED
           else STATE_SETTLING))).words)]

/-- **A settlement that is allowed succeeds.** The instruction `[2, kind]` of the program, with four
different accounts that are `Allowed`, is a step of the chain, and makes no call. So no content of a
feed and no state of the market outside `Allowed` can stop it. -/
def SettleWorks (kind : UInt8)
    (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop) : Prop :=
  ∀ (d : Deployment), d.entrypoint = dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 2 → byteArrayRead ix 1 = kind → 2 ≤ ix.size → 4 ≤ ms.length →
    ((ms.take 4).map TxAccMeta.key).Nodup →
    (∀ x : Query.Inputs (Fin 4), Saw x c ms sg ix d.progId →
      ∃ q, Allowed quoted x ⟨c.slot, c.unixTimestamp⟩ q) →
    ∃ c', EntryStep d c (.ours ms sg ix []) c'

/-- Every successful `[2, kind]` of this `kind` is one settlement. -/
def SettleOfKind (kind : UInt8)
    (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Quote → Prop) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls →
    byteArrayRead ix 0 = 2 → byteArrayRead ix 1 = kind →
    Settled quoted c c' ms sg ix pid calls

/-- **There is no other settlement.** A successful instruction with first byte 2 names one of the
four kinds; any other second byte, or none, is refused. -/
def OnlyKinds : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls → byteArrayRead ix 0 = 2 →
    2 ≤ ix.size ∧ (byteArrayRead ix 1 = FEED_CUSTOM ∨
      byteArrayRead ix 1 = FEED_PYTH_V2 ∨
      byteArrayRead ix 1 = FEED_CHAINLINK ∨
      byteArrayRead ix 1 = FEED_SWITCHBOARD)

structure SettlePromises : Prop where
  custom      : SettleOfKind FEED_CUSTOM (FeedQuoted FEED_CUSTOM)
  pyth        : SettleOfKind FEED_PYTH_V2 PythQuoted
  chainlink   : SettleOfKind FEED_CHAINLINK (FeedQuoted FEED_CHAINLINK)
  switchboard : SettleOfKind FEED_SWITCHBOARD (FeedQuoted FEED_SWITCHBOARD)
  onlyKinds   : OnlyKinds
  customWorks      : SettleWorks FEED_CUSTOM (FeedQuoted FEED_CUSTOM)
  pythWorks        : SettleWorks FEED_PYTH_V2 PythQuoted
  chainlinkWorks   : SettleWorks FEED_CHAINLINK (FeedQuoted FEED_CHAINLINK)
  switchboardWorks : SettleWorks FEED_SWITCHBOARD (FeedQuoted FEED_SWITCHBOARD)

end Percolator.Oracles.Audit.EwmaSettle
