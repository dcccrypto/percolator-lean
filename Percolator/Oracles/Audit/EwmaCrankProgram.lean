import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandlerSeeds
import LeanSVM.Verify.TransactionHandlerCall
import Percolator.Core.Audit.PriceAnswers
import Percolator.Oracles.Audit.EwmaInit
import Percolator.EwmaOracle
import Percolator.Oracles.Audit.EwmaCrank

/-!
# Percolator.Oracles.Audit.EwmaCrankProgram

What one successful `EwmaOracle` crank did to the chain. The instruction is `[1, kind]`.
Accounts: `0: cfg`, `1: mkt`, `2: liveFeed`, `3: ewoPda`, `4: percProg`.

Kind 0 reads a Custom feed, kind 1 a Pyth feed, kind 2 a Chainlink feed, kind 3 a Switchboard feed,
kind 4 reads no feed
and steps a settling oracle. The price itself is decided by
`crankPlan`, about which `Percolator.Oracles.Audit.EwmaCrank` speaks. `EveryKindWorks` and
`EveryKindWorksWithTheRealCore` say when a crank succeeds.

What links these sentences, which are about the Lean program, to the ELF on chain is the lean-svm
compiler's certificate, checked by compiled validators and not by the Lean kernel.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt Percolator Percolator.EwmaOracle
open Percolator.Oracle Percolator.OracleAdapter
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslPdaQuery
open Percolator.Core.Audit.PriceAnswers

/-- The words of the config that the price decision reads. -/
def cfgOf (d : ByteArray) : CrankCfg where
  settled  := byteArrayReadU64 d Rec.Oracle.settledPriceOff.toNat
  lastLive := byteArrayReadU64 d Rec.Oracle.lastLivePriceOff.toNat
  decay    := byteArrayReadU64 d Rec.Oracle.decaySlotsOff.toNat
  horizon  := byteArrayReadU64 d Rec.Oracle.markHorizonSlotsOff.toNat
  maxConf  := byteArrayReadU64 d Rec.Oracle.maxConfBpsOff.toNat
  maxAge   := byteArrayReadU64 d Rec.Oracle.maxFeedAgeOff.toNat
  band     := byteArrayReadU16 d Rec.Oracle.ahBandBpsOff.toNat
  feedKind := byteArrayRead d Rec.Oracle.feedKindOff.toNat
  flags    := byteArrayRead d Rec.Oracle.flagsOff.toNat
  bump     := byteArrayRead d Rec.Oracle.pdaBumpOff.toNat

/-- The words of the market that the price decision reads. -/
def mktOf (d : ByteArray) : CrankMkt :=
  let word := fun (off : UInt64) => byteArrayReadU64 d off.toNat
  { mark := word Percolator.Rec.Market.markPriceOff
    lastSlot := word Percolator.Rec.Market.lastOracleSlotOff
    maxMove := word Percolator.Rec.Market.maxMoveBpsOff
    empty := word Percolator.Rec.Market.oiLongOff == 0 && word Percolator.Rec.Market.oiShortOff == 0 &&
      word Percolator.Rec.Market.rawBasisLongOff == 0 && word Percolator.Rec.Market.rawBasisShortOff == 0
    premium := word Percolator.Rec.Market.premiumEwmaOff }

/-- The live feed is the account fixed at Init, held by the owner fixed at Init. -/
def Pinned (x : Query.Inputs (Fin 5)) (kind : UInt8) : Prop :=
  byteArrayRead (x.acct 0).data Rec.Oracle.feedKindOff.toNat = kind ∧
  x.key 2 = (Key.field 0 Rec.Oracle.liveFeedOff).get x ∧
  (x.acct 2).owner = (Key.field 0 Rec.Oracle.liveFeedOwnerOff).get x

/-- **What a feed gives a crank or a settlement.** `s` is what the shared reader finds in the pinned
account, per format as `Percolator.Oracles.Audit.AdapterRead` says. There are three outcomes:
* **Refused:** the account is not a publication of its format, or the price is fresh and is 0 or
  above `MAX_PRICE`.
* **After hours:** a crank goes on without the price if it is not fresh (older than `maxAge` or dated
  in the future, whatever it says), or fresh with a confidence above `maxConfBps` of the price. A
  settlement is refused in both cases.
* **Used:** all the rest.

Here: the refusals, and that fresh means not dated in the future and young enough by the feed's own
time (`Percolator.Oracles.Audit.AdapterCrank.Age`). The confidence is judged by `crankPlan`
(`Percolator.Oracles.Audit.EwmaCrank`). -/
def Quoted (pyth : Bool) (s : Seen) (now : Now) (maxAge : UInt64) (q : Quote) : Prop :=
  s.formed = true ∧
  (q.fresh = true ↔ s.dated = true ∧ freshAt pyth now s.time maxAge = true) ∧
  (q.fresh = true → 0 < q.price ∧ q.price ≤ MAX_PRICE) ∧
  q.price = s.price ∧ q.conf = s.conf

/-- The reader of format `kind`. `pin` and `fid` are Pyth's: a feed id given at Init must match. -/
def see {n : Nat} (kind : UInt8) (i : Fin n) (pin : Bool) (fid : Key (Fin n)) (now : Now) : Query (Fin n) 2 Seen :=
  if kind = FEED_PYTH_V2 then seePyth i now pin fid
  else if kind = FEED_CHAINLINK then seeChainlink i now
  else if kind = FEED_SWITCHBOARD then seeSwitchboard i now
  else seeCustom i now

/-- What the live feed of format `kind` gave. -/
def FeedQuoted (kind : UInt8) (x : Query.Inputs (Fin 5)) (now : Handler.ClockNow) (cfg : CrankCfg)
    (q : Quote) : Prop :=
  Pinned x kind ∧
  ∃ s, (see kind (2 : Fin 5) ((cfg.flags &&& FLAG_PIN_LIVE_FID) != 0) (.field 0 Rec.Oracle.liveFeedIdOff)
    ⟨now.slot, now.unixTime⟩).eval x = .ok s ∧
    Quoted (kind == FEED_PYTH_V2) s ⟨now.slot, now.unixTime⟩ cfg.maxAge q

/-- A settling crank reads no feed. -/
def NoQuote (_x : Query.Inputs (Fin 5)) (_now : Handler.ClockNow) (_cfg : CrankCfg)
    (q : Quote) : Prop := q = ⟨false, 0, 0⟩

/-- The data of the call to Core: the price, and no funding. -/
def callData (o : CrankOut) : List UInt8 :=
  (IxBytes.u8 IxOp.updateOracle (IxBytes.u64 o.mark (IxBytes.u8 0 (IxBytes.u64 0 IxBytes.nil)))).toBytes

/-- What the crank writes to the oracle. -/
def written (x : Inputs (Fin 5)) (slot : UInt64) (state : UInt8) (o : CrankOut) : List (Pubkey × Contract.Words) :=
  [(x.key 0, (Writes.nil
    |>.put Rec.Oracle.lastCrankSlotOff slot
    |>.put Rec.Oracle.ewmaPriceOff o.mark
    |>.put Rec.Oracle.lastLivePriceOff o.lastLive
    |>.put 0 (patchStateWord0 (byteArrayReadU64 (x.acct 0).data 0)
      (if o.done then STATE_TERMINATED else state))).words)]

/-- **One crank.** The accounts were the config of this program in state `state`, the market and the
program that it names, and the market belongs to that program. `crankPlan` decided on what those
accounts held. Then exactly one call was made: to that program, `UpdateOracle` with the decided
price, the market writable and account 3 marked as signer. Four words of the config hold the result,
and no other account that was not passed to the call changed. It does not say whose address account 3
is, or who else could sign for it. -/
def Cranked (state : UInt8)
    (quoted : Query.Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop)
    (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall) : Prop :=
  ∃ x : Query.Inputs (Fin 5), Saw x c ms sg ix pid ∧
    let cfg := (x.acct 0).data
    let mkt := (x.acct 1).data
    (x.acct 0).owner = pid ∧ x.writable 0 = true ∧ UInt64.ofNat cfg.size = Rec.Oracle.size ∧
    byteArrayReadU32 cfg (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧
    byteArrayRead cfg Rec.Oracle.stateOff.toNat = state ∧
    x.key 4 = (Key.field 0 Rec.Oracle.percProgOff).get x ∧
    x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x ∧
    (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Oracle.dexOff).get x ∧
    byteArrayReadU64 mkt Percolator.Rec.Market.marketIdOff.toNat = byteArrayReadU64 cfg Rec.Oracle.marketIdOff.toNat ∧
    (x.acct 1).owner = x.key 4 ∧ UInt64.ofNat mkt.size = Percolator.Rec.Market.size ∧
    byteArrayReadU32 mkt (0 : UInt64).toNat = MAGIC_MARKET ∧
    ∃ (q : Quote) (o : CrankOut) (made : CpiCall),
      quoted x ⟨c.slot, c.unixTimestamp⟩ (cfgOf cfg) q ∧
      (crankPlan ⟨state, cfgOf cfg, mktOf mkt, c.slot, q⟩).eval = .ok o ∧
      calls = [made] ∧
      made.Is (x.key 4) (asked (x.key 1) (x.key 3)) (callData o) ∧
      WroteBut c c' pid (written x c.slot state o) [x.key 1]

/-- Every successful `[1, kind]` of this `kind` is one crank of the oracle in `state`. -/
def CrankOfKind (kind state : UInt8)
    (quoted : Query.Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls →
    byteArrayRead ix 0 = 1 → byteArrayRead ix 1 = kind →
    Cranked state quoted c c' ms sg ix pid calls

/-- **There is no other crank.** A successful instruction with first byte 1 names one of the five
kinds; any other second byte, or none, is refused. -/
def OnlyKinds : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls → byteArrayRead ix 0 = 1 →
    2 ≤ ix.size ∧ (byteArrayRead ix 1 = FEED_CUSTOM ∨
      byteArrayRead ix 1 = FEED_PYTH_V2 ∨
      byteArrayRead ix 1 = FEED_CHAINLINK ∨
      byteArrayRead ix 1 = FEED_SWITCHBOARD ∨
      byteArrayRead ix 1 = KIND_SETTLING)

/-- **The oracle signs only as itself.** Whoever a successful crank's call to Core names as signer has signed this
transaction, or is the address that this program derives from the `ewma` tag, the config account's key and the bump
stored in the config. Nobody else can be made to sign. `Init` stores the canonical bump (`EwmaInit`); the crank does
not check it. -/
def SignsOnlyAsItself : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls → byteArrayRead ix 0 = 1 →
    ∃ x : Query.Inputs (Fin 5), Saw x c ms sg ix pid ∧
      ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true →
        key ∈ sg ∨
          pdaMatchesBytes (keySeeds TAG_EWMA_AUTH (x.key 0) (cfgOf (x.acct 0).data).bump) pid key = true

structure CrankProgram : Prop where
  custom      : CrankOfKind FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM)
  pyth        : CrankOfKind FEED_PYTH_V2 STATE_LIVE (FeedQuoted FEED_PYTH_V2)
  chainlink   : CrankOfKind FEED_CHAINLINK STATE_LIVE (FeedQuoted FEED_CHAINLINK)
  switchboard : CrankOfKind FEED_SWITCHBOARD STATE_LIVE (FeedQuoted FEED_SWITCHBOARD)
  settling    : CrankOfKind KIND_SETTLING STATE_SETTLING NoQuote
  onlyKinds   : OnlyKinds
  signsOnlyAsItself : SignsOnlyAsItself

/-- What a crank asks, on the accounts as they are. `state` is the state of the oracle that the kind is for: live
(`STATE_LIVE`, with a feed) or settling (`STATE_SETTLING`, without one). The accounts are the oracle, the market that it
names, the feed, the oracle's signing address and that market's program. `quoted` is what the feed says (`q`). A quote
that is not fresh is not refused here: `crankPlan` then decides without its price, by the after-hours rule. `o` is
what `crankPlan` decides. -/
structure Crankable (state : UInt8)
    (quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop)
    (x : Inputs (Fin 5)) (now : Handler.ClockNow) (q : Quote) (o : CrankOut) : Prop where
  writable  : x.writable 0 = true
  funded    : (x.acct 0).lamports ≠ 0
  oracle    : (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = Rec.Oracle.size.toNat ∧
                byteArrayReadU32 (x.acct 0).data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE
  /-- Live or settling, as the kind asks. -/
  inState   : byteArrayRead (x.acct 0).data Rec.Oracle.stateOff.toNat = state
  core      : x.key 4 = (Key.field 0 Rec.Oracle.percProgOff).get x
  named     : x.key 1 = (Key.field 0 Rec.Oracle.marketOff).get x
  /-- The market that the oracle was set up for: its DEX and its number, not only its address. -/
  sameMarket : (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Oracle.dexOff).get x ∧
                byteArrayReadU64 (x.acct 1).data Percolator.Rec.Market.marketIdOff.toNat =
                  byteArrayReadU64 (x.acct 0).data Rec.Oracle.marketIdOff.toNat
  market    : (x.acct 1).owner = x.key 4 ∧ (x.acct 1).data.size = Percolator.Rec.Market.size.toNat ∧
                byteArrayReadU32 (x.acct 1).data (0 : UInt64).toNat = MAGIC_MARKET
  held      : (x.acct 1).lamports ≠ 0
  open_     : x.writable 1 = true ∧ (x.acct 1).executable = false
  /-- Account 3 is the canonical `["ewma", oracle]` address. -/
  authority : CanonicalBump (Percolator.Oracles.Audit.EwmaInit.seeds (x.key 0)) x.pid (x.key 3)
                (byteArrayRead (x.acct 0).data Rec.Oracle.pdaBumpOff.toNat)
  feed      : quoted x now (cfgOf (x.acct 0).data) q
  /-- The decision. With a quote that is not usable, or while settling, this is the branch of `crankPlan` that does not
  take the feed's price. -/
  decided   : (crankPlan ⟨state, cfgOf (x.acct 0).data, mktOf (x.acct 1).data, now.slot, q⟩).eval = .ok o

/-- **A crankable oracle can be cranked, if Core accepts.** The instruction `[1, kind]` with five different accounts
that are `Crankable` is a step of the chain, whoever sends it, as long as the called program accepts the call. It makes
exactly one call, `UpdateOracle` with the decision, to the market's program, with the market writable and account 3
signing. It writes the result to the oracle, and no other account outside that call changes. -/
def Works (kind state : UInt8)
    (quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop :=
  ∀ (d : Deployment), d.entrypoint = EwmaOracle.dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 1 → byteArrayRead ix 1 = kind → 2 ≤ ix.size → 5 ≤ ms.length →
    ((ms.take 5).map TxAccMeta.key).Nodup →
  ∀ (x : Inputs (Fin 5)) (q : Quote) (o : CrankOut), Saw x c ms sg ix d.progId →
    Crankable state quoted x ⟨c.slot, c.unixTimestamp⟩ q o →
    (∀ c₁, Wrote c c₁ d.progId (written x c.slot state o) →
      LeanSVM.Verify.Accepts cpi (x.key 4) (callData o) (asked (x.key 1) (x.key 3)) c₁) →
    ∃ c' made, EntryStep d c (.ours ms sg ix [made]) c' ∧
      made.Is (x.key 4) (asked (x.key 1) (x.key 3)) (callData o) ∧
      WroteBut c c' d.progId (written x c.slot state o) [x.key 1]

/-- **With the real Core.** If the price that the crank decides is one that Core takes (`CoreWouldTake`: Core's own
`Allowed` of Op 4. This program is not Core itself), the crank succeeds. Nothing is assumed about what Core answers.
ASSUMED about Solana (`CoreAnswers`): a call of the real Core that would succeed does succeed. -/
def SucceedsWithTheRealCore (kind state : UInt8)
    (quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop :=
  ∀ (d : Deployment), d.entrypoint = EwmaOracle.dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 1 → byteArrayRead ix 1 = kind → 2 ≤ ix.size → 5 ≤ ms.length →
    ((ms.take 5).map TxAccMeta.key).Nodup →
  ∀ (x : Inputs (Fin 5)) (q : Quote) (o : CrankOut), Saw x c ms sg ix d.progId →
    Crankable state quoted x ⟨c.slot, c.unixTimestamp⟩ q o →
    CoreWouldTake c d.progId (x.key 4) (x.key 1) (x.key 3) (callData o) →
    CoreAnswers cpi c d.progId (x.key 4) (x.key 1) (x.key 3) (written x c.slot state o) (callData o) →
    ∃ c' made, EntryStep d c (.ours ms sg ix [made]) c' ∧
      made.Is (x.key 4) (asked (x.key 1) (x.key 3)) (callData o) ∧
      WroteBut c c' d.progId (written x c.slot state o) [x.key 1]

/-- Every kind of crank succeeds if Core accepts: with each of the four feed formats, and settling. -/
structure EveryKindWorks : Prop where
  custom      : Works FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM)
  pyth        : Works FEED_PYTH_V2 STATE_LIVE (FeedQuoted FEED_PYTH_V2)
  chainlink   : Works FEED_CHAINLINK STATE_LIVE (FeedQuoted FEED_CHAINLINK)
  switchboard : Works FEED_SWITCHBOARD STATE_LIVE (FeedQuoted FEED_SWITCHBOARD)
  settling    : Works KIND_SETTLING STATE_SETTLING NoQuote

/-- The same with the real Core. -/
structure EveryKindWorksWithTheRealCore : Prop where
  custom      : SucceedsWithTheRealCore FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM)
  pyth        : SucceedsWithTheRealCore FEED_PYTH_V2 STATE_LIVE (FeedQuoted FEED_PYTH_V2)
  chainlink   : SucceedsWithTheRealCore FEED_CHAINLINK STATE_LIVE (FeedQuoted FEED_CHAINLINK)
  switchboard : SucceedsWithTheRealCore FEED_SWITCHBOARD STATE_LIVE (FeedQuoted FEED_SWITCHBOARD)
  settling    : SucceedsWithTheRealCore KIND_SETTLING STATE_SETTLING NoQuote

/-- There is a chain on which all premises of `SucceedsWithTheRealCore` hold, with Core's program deployed at
account 4. -/
def RealExample (kind state : UInt8)
    (quoted : Inputs (Fin 5) → Handler.ClockNow → CrankCfg → Quote → Prop) : Prop :=
  ∃ (d : Deployment) (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (x : Inputs (Fin 5)) (q : Quote) (o : CrankOut),
    d.entrypoint = EwmaOracle.dispatch ∧ Deployed (x.key 4) Percolator.Core.program cpi linked ∧
    CpiPolicyNested d.progId cpi ∧ PinnedUnlinked linked ∧
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg ∧ AgaveTxBounds c ms sg ix ∧
    byteArrayRead ix 0 = 1 ∧ byteArrayRead ix 1 = kind ∧ 2 ≤ ix.size ∧ 5 ≤ ms.length ∧
    ((ms.take 5).map TxAccMeta.key).Nodup ∧ Saw x c ms sg ix d.progId ∧
    Crankable state quoted x ⟨c.slot, c.unixTimestamp⟩ q o ∧
    CoreWouldTake c d.progId (x.key 4) (x.key 1) (x.key 3) (callData o) ∧
    CoreAnswers cpi c d.progId (x.key 4) (x.key 1) (x.key 3) (written x c.slot state o) (callData o)

/-- The premises of `SucceedsWithTheRealCore` hold together, for a crank with a feed and for a settling one. -/
def RealExamples : Prop :=
  RealExample FEED_CUSTOM STATE_LIVE (FeedQuoted FEED_CUSTOM) ∧ RealExample KIND_SETTLING STATE_SETTLING NoQuote

end Percolator.Oracles.Audit.EwmaCrankProgram
