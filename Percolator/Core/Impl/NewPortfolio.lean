import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import Percolator.Core.Impl.ZeroWrites
import Percolator.Records

/-! Core Op 5: a trader makes an empty portfolio. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.NewPortfolio
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.VerifiedHandler (AccountSpec)
open Percolator
open Percolator.Rec (Dex Portfolio)

accounts Init := dex, pfl, owner

/-- What Op 5 reads. -/
structure Seen where
  (dexKey ownerKey : Pubkey)

/-- The portfolio account exists already: it belongs to this program, was never used, and signs. -/
@[inline] def unused : AccountSpec (Fin Init.count) where
  writable  := true
  signer    := true
  owner     := .program
  minSize   := Portfolio.accountSize
  exactSize := some Portfolio.accountSize
  tag       := some (0, 0)
  errTag    := Err.accountAlreadyInitialized

/-- Every place becomes empty, then the header is written. -/
@[inline] def emptyPortfolio (s : Seen) : Writes :=
  zeroWrites ((Portfolio.accountSize - Portfolio.size) / 8).toNat (by decide)
    (Portfolio.init { (default : Portfolio) with dex := s.dexKey, owner := s.ownerKey }) Portfolio.size

open Init in
/-- Op 5. -/
@[inline] def init (_ : UInt64) : Handler 1 (Fin Init.count) 1 Seen Unit where
  targets := fun _ => pfl
  specs := [(dex, Dex.account {}), (pfl, unused), (owner, { signer := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    -- a closed dex: its own key signs for every portfolio in it
    let closed ← Dex.q.reserved dex
    check (closed == 0 || (← signer dex)) Err.missingRequiredSignature
    return ⟨← readKey dex, ← readKey owner⟩
  compute := fun _ _ => pure ()
  fields := fun _ s _ _ => emptyPortfolio s
  event := fun _ slot _ => ⟨5, slot, 0, 0, 0⟩

def initEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly init LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.Core.Impl.NewPortfolio
