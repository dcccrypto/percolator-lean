import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandlerSeeds
import LeanSVM.Verify.TransactionHandlerCall
import Percolator.Core.Audit.PriceAnswers
import Percolator.Oracle.Impl.Adapter
import Percolator.Oracle.Impl.AdapterCrank
import Percolator.Oracles.Audit.AdapterInit
import Percolator.Oracles.Audit.AdapterRecordProgram

/-!
# Percolator.Oracles.Audit.AdapterCrankProgram

What one successful `OracleAdapter` crank did to the chain. Accounts: `0: adapter`, `1: mkt`,
`2: oracAuth`, `3: percProg`. Which price the crank decides is in `AdapterCrank`. `Works` and
`SucceedsWithTheRealCore` say when a crank succeeds.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaQuery
  Percolator
  Percolator.Oracle Percolator.OracleAdapter Percolator.Oracles.Audit.AdapterRecordProgram
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto Percolator.Core.Audit.PriceAnswers

/-- **The price decision on the account bytes:** the two recorded sides, the average and the setup
words of the adapter `adp`, and the market words of `mkt`, given to `adapterCrank` (see
`AdapterCrank`). -/
def decision (adp mkt : ByteArray) (now : Now) : Query.Scalar Update :=
  let flags := byteArrayRead adp Rec.Adapter.flagsOff.toNat
  let hybrid := (flags &&& FLAG_HYBRID_AH) != 0
  adapterCrank (sideOf adp Rec.Adapter.baseSeenOff) (byteArrayRead adp Rec.Adapter.feedTypeOff.toNat == FEED_PYTH_V2)
    ((flags &&& FLAG_HAS_QUOTE) != 0) (sideOf adp Rec.Adapter.quoteSeenOff)
    (byteArrayRead adp Rec.Adapter.quoteFeedTypeOff.toNat == FEED_PYTH_V2)
    ⟨wordAt adp Rec.Adapter.averageOff, wordAt adp Rec.Adapter.movedAtOff⟩
    ⟨wordAt adp Rec.Adapter.maxFeedAgeOff, wordAt adp Rec.Adapter.maxConfBpsOff,
      wordAt adp Rec.Adapter.ewmaAlphaBpsOff != 0 || hybrid, hybrid, wordAt mkt Percolator.Rec.Market.maxStalenessOff⟩
    ⟨wordAt mkt Percolator.Rec.Market.markPriceOff, wordAt mkt Percolator.Rec.Market.maxMoveBpsOff,
        wordAt mkt Percolator.Rec.Market.fundingCfgOff,
      wordAt mkt Percolator.Rec.Market.lastOracleSlotOff,
      wordAt mkt Percolator.Rec.Market.oiLongOff == 0 && wordAt mkt Percolator.Rec.Market.oiShortOff == 0 &&
        wordAt mkt Percolator.Rec.Market.rawBasisLongOff == 0 && wordAt mkt Percolator.Rec.Market.rawBasisShortOff == 0⟩
    (wordAt adp Rec.Adapter.fundingBpsOff) now

/-- The data of the call to Core. -/
def callData (u : Update) : List UInt8 :=
  (IxBytes.u8 IxOp.updateOracle
    (IxBytes.u64 u.mark (IxBytes.u8 u.fundSign (IxBytes.u64 u.fund IxBytes.nil)))).toBytes

/-- **What one accepted crank did:** the accounts were this adapter, the market it was set up for
(address, DEX and number) and that market's program; the price is `decision` of the two accounts; exactly one
`UpdateOracle` call was made with it, to that program, with the market writable and account 2 marked as signer; no
account outside the call changed. Who can sign as account 2 is `SignsOnlyAsItself`. -/
def Cranked : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix → RanCalling crankAdapter c ms sg ix pid c' calls →
    ∃ (x : Query.Inputs (Fin 4)) (u : Update) (made : CpiCall),
      Saw x c ms sg ix pid ∧ (x.acct 0).owner = pid ∧ UInt64.ofNat (x.acct 0).data.size = Rec.Adapter.size ∧
      byteArrayReadU32 (x.acct 0).data (0 : UInt64).toNat = MAGIC_ADAPTER ∧
      x.key 3 = (Key.field 0 Rec.Adapter.percProgOff).get x ∧ x.key 1 = (Key.field 0 Rec.Adapter.marketOff).get x ∧
      (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Adapter.dexOff).get x ∧
      wordAt (x.acct 1).data Percolator.Rec.Market.marketIdOff = wordAt (x.acct 0).data Rec.Adapter.marketIdOff ∧
      (x.acct 1).owner = x.key 3 ∧ x.writable 1 = true ∧
      UInt64.ofNat (x.acct 1).data.size = Percolator.Rec.Market.size ∧
          byteArrayReadU32 (x.acct 1).data (0 : UInt64).toNat = MAGIC_MARKET ∧
      (decision (x.acct 0).data (x.acct 1).data ⟨c.slot, c.unixTimestamp⟩).eval = .ok u ∧
      calls = [made] ∧
      made.Is (x.key 3) (asked (x.key 1) (x.key 2)) (callData u) ∧
      WroteBut c c' pid [] [x.key 1]

/-- **The oracle signs only as itself.** Whoever a successful crank's call to Core names as signer has signed this
transaction, or is the address that this program derives from the `orac` tag, the adapter account's key and the bump
stored in the adapter. Nobody else can be made to sign. `Init` stores the canonical bump (`AdapterInit`); the crank
does not check it. -/
def SignsOnlyAsItself : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix → RanCalling crankAdapter c ms sg ix pid c' calls →
    ∃ x : Query.Inputs (Fin 4), Saw x c ms sg ix pid ∧
      ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true →
        key ∈ sg ∨ pdaMatchesBytes (keySeeds TAG_ORAC_AUTH (x.key 0)
          (byteArrayRead (x.acct 0).data Rec.Adapter.pdaBumpOff.toNat)) pid key = true

/-- **A record stores its side and no other.** After the words of a record are written to an adapter
account, that side holds `record` of the old side and the reading, and the other side is as it was. -/
def SidesStored : Prop :=
  ∀ (quote : Bool) (a : ChainAcct) (r : Reading) (slot : UInt64),
    a.data.size = Rec.Adapter.size.toNat →
    let new := afterWrites a (written quote a.data r slot).words
    sideOf new (sideAt quote) = record (sideOf a.data (sideAt quote)) r slot ∧
    sideOf new (sideAt (!quote)) = sideOf a.data (sideAt (!quote))

/-- **A crank uses what the record stored.** After an accepted record, take a crank of the same
adapter, with the adapter account as the record left it. The record was `Allowed` for a reading `r`
of its feed, and the one `UpdateOracle` call of the crank carries the `decision` made from exactly
the bytes that record wrote (`SidesStored` says what they hold). -/
def CrankUsesRecord : Prop :=
  ∀ entry quote format read, Recorded entry quote format read →
  ∀ (c c' d d' : Chain) (ms ms' : List TxAccMeta) (sg sg' : List Pubkey) (ix ix' : ByteArray)
    (pid : Pubkey) (calls calls' : List CpiCall),
    AgaveTxBounds c ms sg ix → RanCalling entry c ms sg ix pid c' calls →
    AgaveTxBounds d ms' sg' ix' → RanCalling crankAdapter d ms' sg' ix' pid d' calls' →
    ∀ adapter feed mkt auth prog rest rest', ms = adapter :: feed :: rest →
      ms' = adapter :: mkt :: auth :: prog :: rest' → d.accts adapter.key = c'.accts adapter.key →
      ∃ x r a u made,
        Saw x c ms sg ix pid ∧ Allowed quote format read x ⟨c.slot, c.unixTimestamp⟩ r ∧
        c.accts adapter.key = some a ∧
        (decision (afterWrites a (written quote a.data r c.slot).words)
          (d.acctOrEmpty mkt.key).data ⟨d.slot, d.unixTimestamp⟩).eval = .ok u ∧
        calls' = [made] ∧
        made.Is prog.key (asked mkt.key auth.key) (callData u)

/-- A successful crank on an adapter for a feed of the format `feed`, whose account 2 is the
canonical program address that the adapter signs with. With `afterHours` the market uses the average
and the recorded publication is too old; without it, neither. -/
def Runs (feed : UInt8) (afterHours : Bool) : Prop :=
  ∃ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (made : CpiCall) (x : Query.Inputs (Fin 4)),
    AgaveTxBounds c ms sg ix ∧ RanCalling crankAdapter c ms sg ix pid c' [made] ∧
    Saw x c ms sg ix pid ∧
    let adp := (x.acct 0).data
    CanonicalBump (Percolator.Oracles.Audit.AdapterInit.seeds (x.key 0)) pid (x.key 2)
      (byteArrayRead adp Rec.Adapter.pdaBumpOff.toNat) ∧
    byteArrayRead adp Rec.Adapter.feedTypeOff.toNat = feed ∧
    (byteArrayRead adp Rec.Adapter.flagsOff.toNat &&& FLAG_HYBRID_AH != 0) = afterHours ∧
    freshAt (feed == FEED_PYTH_V2) ⟨c.slot, c.unixTimestamp⟩ (wordAt adp (Rec.Adapter.baseSeenOff + SideOff.time))
      (wordAt adp Rec.Adapter.maxFeedAgeOff) = !afterHours

/-- A Crank succeeds and hands Core a price: with a custom feed, with a Pyth feed, and after
hours. -/
def Example : Prop := Runs FEED_CUSTOM false ∧ Runs FEED_PYTH_V2 false ∧ Runs FEED_CUSTOM true

/-- What a crank asks, on the accounts as they are: the adapter, the market it was set up for and
that market's program, with the adapter's signing address at account 2, and a price decision `u`. -/
structure Crankable (x : Query.Inputs (Fin 4)) (now : Now) (u : Update) : Prop where
  funded     : (x.acct 0).lamports ≠ 0
  adapter    : (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = Rec.Adapter.size.toNat ∧
                 byteArrayReadU32 (x.acct 0).data (0 : UInt64).toNat = MAGIC_ADAPTER
  core       : x.key 3 = (Key.field 0 Rec.Adapter.percProgOff).get x
  named      : x.key 1 = (Key.field 0 Rec.Adapter.marketOff).get x
  /-- The market that the adapter was set up for: its DEX and its number, not only its address. -/
  sameMarket : (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Adapter.dexOff).get x ∧
                wordAt (x.acct 1).data Percolator.Rec.Market.marketIdOff = wordAt (x.acct 0).data
                Rec.Adapter.marketIdOff
  market     : (x.acct 1).owner = x.key 3 ∧ (x.acct 1).data.size = Percolator.Rec.Market.size.toNat ∧
                 byteArrayReadU32 (x.acct 1).data (0 : UInt64).toNat = MAGIC_MARKET
  held       : (x.acct 1).lamports ≠ 0
  writable   : x.writable 1 = true ∧ (x.acct 1).executable = false
  authority  : CanonicalBump (Percolator.Oracles.Audit.AdapterInit.seeds (x.key 0)) x.pid (x.key 2)
                 (byteArrayRead (x.acct 0).data Rec.Adapter.pdaBumpOff.toNat)
  decided    : (decision (x.acct 0).data (x.acct 1).data now).eval = .ok u

/-- **A crankable adapter can be cranked, if Core accepts.** The instruction `[1]` with four different accounts that
are `Crankable` is a step of the chain, whoever sends it, as long as the called program accepts the call. It makes
exactly one call, `UpdateOracle` with the decision, to the market's program, with the market writable and account 2
signing, and no account outside that call changes. -/
def Works : Prop :=
  ∀ (d : Deployment), d.entrypoint = Oracle.Adapter.dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 1 → 1 ≤ ix.size → 4 ≤ ms.length → ((ms.take 4).map TxAccMeta.key).Nodup →
  ∀ (x : Query.Inputs (Fin 4)) (u : Update), Saw x c ms sg ix d.progId →
    Crankable x ⟨c.slot, c.unixTimestamp⟩ u →
    (∀ c₁, Wrote c c₁ d.progId [] → LeanSVM.Verify.Accepts cpi (x.key 3) (callData u)
      (asked (x.key 1) (x.key 2)) c₁) →
    ∃ c' made, EntryStep d c (.ours ms sg ix [made]) c' ∧
      made.Is (x.key 3) (asked (x.key 1) (x.key 2)) (callData u) ∧
      WroteBut c c' d.progId [] [x.key 1]

/-- **With the real Core.** If the price that the crank decides is one that Core takes (`CoreWouldTake`: Core's own
`Allowed` of Op 4. This program is not Core itself), the crank succeeds. Nothing is assumed about what Core answers.
ASSUMED about Solana (`CoreAnswers`): a call of the real Core that would succeed does succeed. -/
def SucceedsWithTheRealCore : Prop :=
  ∀ (d : Deployment), d.entrypoint = Oracle.Adapter.dispatch →
  ∀ (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (_returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray),
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    byteArrayRead ix 0 = 1 → 1 ≤ ix.size → 4 ≤ ms.length → ((ms.take 4).map TxAccMeta.key).Nodup →
  ∀ (x : Inputs (Fin 4)) (u : Oracle.Update), Saw x c ms sg ix d.progId →
    Crankable x ⟨c.slot, c.unixTimestamp⟩ u →
    CoreWouldTake c d.progId (x.key 3) (x.key 1) (x.key 2) (callData u) →
    CoreAnswers cpi c d.progId (x.key 3) (x.key 1) (x.key 2) [] (callData u) →
    ∃ c' made, EntryStep d c (.ours ms sg ix [made]) c' ∧
      made.Is (x.key 3) (asked (x.key 1) (x.key 2)) (callData u) ∧
      WroteBut c c' d.progId [] [x.key 1]

/-- There is a chain on which all premises of `SucceedsWithTheRealCore` hold, with Core's program deployed at
account 3. -/
def RealExample : Prop :=
  ∃ (d : Deployment) (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (x : Query.Inputs (Fin 4)) (u : Update),
    d.entrypoint = Oracle.Adapter.dispatch ∧ Deployed (x.key 3) Percolator.Core.program cpi linked ∧
    CpiPolicyNested d.progId cpi ∧ PinnedUnlinked linked ∧
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg ∧ AgaveTxBounds c ms sg ix ∧
    byteArrayRead ix 0 = 1 ∧ 1 ≤ ix.size ∧ 4 ≤ ms.length ∧ ((ms.take 4).map TxAccMeta.key).Nodup ∧
    Saw x c ms sg ix d.progId ∧ Crankable x ⟨c.slot, c.unixTimestamp⟩ u ∧
    CoreWouldTake c d.progId (x.key 3) (x.key 1) (x.key 2) (callData u) ∧
    CoreAnswers cpi c d.progId (x.key 3) (x.key 1) (x.key 2) [] (callData u)

end Percolator.Oracles.Audit.AdapterCrankProgram
