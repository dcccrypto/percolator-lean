import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandler
import Percolator.EwmaOracle
import Percolator.Oracle.Records

/-!
# Percolator.Oracles.Audit.EwmaLatch

What no later transaction can undo, over every history: all instructions of this program (Init
included), other programs, the passing of time, and accounts without lamports vanishing.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaLatch

open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle

/-- The account at `key` is an oracle of the program `pid` that has left the live state, with `price`
as its settle price. -/
def Latched (pid key : Pubkey) (price : UInt64) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Rec.Oracle.size.toNat ∧ a.lamports ≠ 0 ∧
    byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE ∧
    byteArrayRead a.data Rec.Oracle.stateOff.toNat ≠ STATE_LIVE ∧
    byteArrayReadU64 a.data Rec.Oracle.settledPriceOff.toNat = price

/-- **A settle price is final.** Once an oracle has left the live state, no history changes its
settle price or makes it live again: not cranks, not further settlements, not other programs, not
the passing of time. -/
def SettlePriceIsFinal : Prop :=
  ∀ (d : Deployment), d.entrypoint = dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey) (price : UInt64),
    HistoryPath (EntryStep d) c history c' →
    Latched d.progId key price c → Latched d.progId key price c'

/-- The account at `key` is an oracle of the program `pid`. -/
def IsOracle (pid key : Pubkey) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Rec.Oracle.size.toNat ∧ a.lamports ≠ 0 ∧
    byteArrayReadU32 a.data (0 : UInt64).toNat = MAGIC_EWMA_ORACLE

/-- What Init chose: the oracle's record without the five things that change later. -/
def settings (data : ByteArray) : Percolator.EwmaOracle.Rec.Oracle :=
  { Percolator.EwmaOracle.Rec.Oracle.readBytes data with
    state := 0, ewmaPrice := 0, settledPrice := 0, lastCrankSlot := 0, lastLivePrice := 0 }

/-- **An oracle stays, and its settings never change:** market (address, DEX and number), feeds, limits,
band, mode, bump. -/
def SettingsFixed : Prop :=
  ∀ (d : Deployment), d.entrypoint = dispatch →
  ∀ (c c' : Chain) (history : List TxEntry) (key : Pubkey),
    HistoryPath (EntryStep d) c history c' → IsOracle d.progId key c →
    IsOracle d.progId key c' ∧ settings (c'.acctOrEmpty key).data = settings (c.acctOrEmpty key).data

end Percolator.Oracles.Audit.EwmaLatch
