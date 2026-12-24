import LeanSVM.Verify.PromiseHistory
import Percolator.Oracle.Impl.Adapter
import Percolator.Oracles.Audit.AdapterRecordProgram
import Percolator.Oracle.Records

/-!
# Percolator.Oracles.Audit.AdapterHistory

What holds of an `OracleAdapter` account over every history: all instructions of the program (Init
included), other programs, the passing of time, and accounts without lamports vanishing. What one
record and one crank do is in `AdapterRecordProgram` and `AdapterCrankProgram`.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterHistory

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter
  Percolator.Oracles.Audit.AdapterRecordProgram

/-- The entries of `Record`, by the second byte: the format of the feed and the side. What each does is in
`AdapterRecordProgram.RecordProgram`. -/
def recordEntries : List (UInt8 × (Ptr → SolanaM Unit)) :=
  [(0, recordCustomBase), (1, recordPythBase), (2, recordChainlinkBase), (3, recordSwitchboardBase),
   (4, recordCustomQuote), (5, recordPythQuote), (6, recordChainlinkQuote), (7, recordSwitchboardQuote)]

/-- **There are three instructions.** A successful run of the program is one of Init, Crank and
Record, chosen by the first byte; a Record is one of `recordEntries`, chosen by the second. Anything
else, empty data included, is refused. -/
def OnlyThreeInstructions : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling Percolator.Oracle.Adapter.dispatch c ms sg ix pid c' calls →
    0 < ix.size ∧
      ((byteArrayRead ix 0 = 0 ∧ RanCalling Percolator.Oracle.Adapter.init c ms sg ix pid c' calls) ∨
        (byteArrayRead ix 0 = 1 ∧ RanCalling Percolator.Oracle.crankAdapter c ms sg ix pid c' calls) ∨
        (byteArrayRead ix 0 = 2 ∧ 2 ≤ ix.size ∧
          ∃ entry, (byteArrayRead ix 1, entry) ∈ recordEntries ∧ RanCalling entry c ms sg ix pid c' calls))

/-- `r` is what an allowed record of this side reads from the feed of the adapter, in one of the four
formats. `Allowed` says that the feed account and its owner are those fixed at Init. -/
def FromFeed (quote : Bool) (x : Query.Inputs (Fin 2)) (now : Handler.ClockNow) (r : Reading) : Prop :=
  Allowed quote FEED_CUSTOM (judged false (seeCustom 1)) x now r ∨
  Allowed quote FEED_PYTH_V2 (fun lim => pythReading lim quote) x now r ∨
  Allowed quote FEED_CHAINLINK (judged false (seeChainlink 1)) x now r ∨
  Allowed quote FEED_SWITCHBOARD (judged false (seeSwitchboard 1)) x now r

/-- **Every Record reads the adapter's own feed and writes the adapter.** The second byte is below 8;
from 4 on it records the quote side. The side gets what the feed holds, no other account changes and
no program is called. So there is no other kind of record. -/
def EveryRecordReadsTheFeed : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling Percolator.Oracle.Adapter.dispatch c ms sg ix pid c' calls →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    2 ≤ ix.size ∧ byteArrayRead ix 1 < 8 ∧ calls = [] ∧
    ∃ x r, Saw x c ms sg ix pid ∧
      FromFeed (decide (4 ≤ byteArrayRead ix 1)) x ⟨c.slot, c.unixTimestamp⟩ r ∧
      Wrote c c' pid
        [(x.key 0, (written (decide (4 ≤ byteArrayRead ix 1)) (x.acct 0).data r c.slot).words)]

/-- **The adapter calls a program, and signs for it, only in Crank.** Which call that is, with which
price, is `AdapterCrankProgram.Cranked`. -/
def CallsOnlyInCrank : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling Percolator.Oracle.Adapter.dispatch c ms sg ix pid c' calls → calls ≠ [] →
    byteArrayRead ix 0 = 1 ∧ RanCalling Percolator.Oracle.crankAdapter c ms sg ix pid c' calls

/-- The account at `key` is an adapter of the program `pid`. -/
def IsAdapter (pid key : Pubkey) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Rec.Adapter.size.toNat ∧ a.lamports ≠ 0 ∧
    byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_ADAPTER

/-- What Init chose: the adapter's record without the average and the two recorded sides. -/
def settings (data : ByteArray) : Percolator.Oracle.Rec.Adapter :=
  { Percolator.Oracle.Rec.Adapter.readBytes data with
    average := 0, movedAt := 0,
    baseSeen := 0, baseLive := 0, baseId := 0, basePrice := 0, baseConf := 0, baseTime := 0,
    baseLookedAt := 0, quoteSeen := 0, quoteLive := 0, quoteId := 0, quotePrice := 0,
    quoteConf := 0, quoteTime := 0, quoteLookedAt := 0 }

/-- **An adapter stays, and its settings never change:** market (address, DEX and number) and its program,
feeds, their owners and formats, limits, average weight and limit, funding, and the bump of its oracle authority. -/
def SettingsFixed : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey),
    HistoryPath (EntryStep d) c history c' → IsAdapter d.progId key c →
    IsAdapter d.progId key c' ∧ settings (c'.acctOrEmpty key).data = settings (c.acctOrEmpty key).data

/-- The entry `e`, run on `s`, was a record of this side of the adapter at `key`, reading its feed,
and `s'` holds the side that the record makes from the one in `s`. -/
def RecordsTheFeed (quote : Bool) (dep : Deployment) (key : Pubkey) (s : Chain) (e : TxEntry) (s' : Chain) :
    Prop :=
  ∃ ms sg ix calls x r, e = .ours ms sg ix calls ∧ Saw x s ms sg ix dep.progId ∧ x.key 0 = key ∧
    FromFeed quote x ⟨s.slot, s.unixTimestamp⟩ r ∧
    sideOf (s'.acctOrEmpty key).data (sideAt quote) =
      record (sideOf (s.acctOrEmpty key).data (sideAt quote)) r s.slot

/-- What `held` reads from the adapter is at the end what it was at the start, or what some entry of
the history that satisfies `made` left there. -/
def FromStartOr {α : Type} (held : ByteArray → α) (made : Chain → TxEntry → Chain → Prop)
    (dep : Deployment) (key : Pubkey) (c : Chain) (history : List TxEntry) (c' : Chain) : Prop :=
  held (c'.acctOrEmpty key).data = held (c.acctOrEmpty key).data ∨
  ∃ before e after s s', history = before ++ e :: after ∧ HistoryPath (EntryStep dep) c before s ∧
    EntryStep dep s e s' ∧ HistoryPath (EntryStep dep) s' after c' ∧ made s e s' ∧
    held (c'.acctOrEmpty key).data = held (s'.acctOrEmpty key).data

/-- **Only a record of the pinned feed moves a side.** Over any history, a side of an adapter is what it
was, or what a record of that side that read the adapter's own feed left there. -/
def SidesComeFromTheFeed : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey) (quote : Bool),
    HistoryPath (EntryStep d) c history c' → IsAdapter d.progId key c →
    FromStartOr (fun data => sideOf data (sideAt quote)) (RecordsTheFeed quote d key) d key c history c'

/-- **So does the average:** only a record of the base feed changes it. -/
def AverageComesFromTheFeed : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey),
    HistoryPath (EntryStep d) c history c' → IsAdapter d.progId key c →
    FromStartOr (fun data => wordAt data Rec.Adapter.averageOff) (RecordsTheFeed false d key) d key c history c'

/-- What a side says was published: the number, price, confidence and time. -/
def publication (s : Side) : UInt64 × UInt64 × UInt64 × UInt64 := (s.id, s.price, s.conf, s.time)

/-- The entry `e`, run on `s`, was a record of this side of the adapter at `key` that read the usable
publication `p` from its feed. -/
def ReadTheFeed (quote : Bool) (dep : Deployment) (key : Pubkey) (p : UInt64 × UInt64 × UInt64 × UInt64)
    (s : Chain) (e : TxEntry) : Prop :=
  ∃ ms sg ix calls x r, e = .ours ms sg ix calls ∧ Saw x s ms sg ix dep.progId ∧ x.key 0 = key ∧
    FromFeed quote x ⟨s.slot, s.unixTimestamp⟩ r ∧ r.usable = true ∧ p = (r.id, r.price, r.conf, r.time)

/-- **A live price was recorded from the pinned feed.** If a side is live after a history, its
publication was live there before the history, or an entry of the history read it from the adapter's
own feed. Init leaves both sides empty (`AdapterInit.Effect`), so every live price was read from the
feed. -/
def LivePriceWasRecorded : Prop :=
  ∀ (d : Deployment), d.entrypoint = Percolator.Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey) (quote : Bool),
    HistoryPath (EntryStep d) c history c' → IsAdapter d.progId key c →
    let old := sideOf (c.acctOrEmpty key).data (sideAt quote)
    let new := sideOf (c'.acctOrEmpty key).data (sideAt quote)
    new.live = true →
      (old.live = true ∧ publication new = publication old) ∨
      ∃ before e after s s', history = before ++ e :: after ∧ HistoryPath (EntryStep d) c before s ∧
        EntryStep d s e s' ∧ HistoryPath (EntryStep d) s' after c' ∧
        ReadTheFeed quote d key (publication new) s e

end Percolator.Oracles.Audit.AdapterHistory
