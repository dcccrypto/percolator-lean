import Percolator.Vault.Impl.Layout
import LeanSVM.Verify.VerifiedHandler

/-!
# Percolator.Vault.Impl.VaultSpecs

What the vault's operations require of the vault's own records. `AccountSpec` can only ask for a least size, so
operations say the exact size with `exactSize`.
-/
namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler (AccountSpec)
open Percolator Percolator.PercolatorVault

def vaultSpec {ι : Type} : AccountSpec ι :=
  { writable := true, owner := .program, minSize := PvOff.size,
    tag := some (PvOff.magic, MAGIC_PVAULT), errTag := PErr.invalidMagic }

def receiptSpec {ι : Type} : AccountSpec ι :=
  { writable := true, owner := .program, minSize := PvRecOff.size,
    tag := some (PvRecOff.magic, MAGIC_PVREC), errTag := PErr.invalidMagic }

/-- The account's data is exactly `n` bytes long. -/
@[inline] def exactSize {ι : Type} {l : Nat} (i : ι) (n : UInt64) : Query ι l Unit := do
  check ((← size i) == n) Err.invalidAccountData

end Percolator.PercolatorVault.Queue
