import Percolator.Vault.Impl.Layout
import LeanSVM.Verify.Query

/-!
# Percolator.Vault.Impl.VaultPayout

The arithmetic of Op 3 (Withdraw): from the stored numbers, what is paid and what the books say afterwards. It reads
and writes no account. Nothing dispatches it yet.
-/
namespace Percolator.PercolatorVault.Payout

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

/-- What a withdrawal is decided by. -/
structure Stored where
  /-- Shares asked to be burnt, and the least payout the owner accepts. -/
  (burn least : UInt64)
  /-- Of the receipt: its shares, the shares it has queued, the request's cap, when the request is due, and the slot of
      the last deposit. -/
  (shares pending cap unlock deposited : UInt64)
  /-- Of the vault: all shares, all queued shares, the withdraw delay and the deposit lockup. -/
  (total queued delay lockup : UInt64)
  /-- Of the portfolio: free cash, locked margin, margin in use, and whether it has positions. -/
  (free locked margin : UInt64)
  positions : Bool

/-- What is paid, and the numbers to store. -/
structure Paid where
  (payout shares pending cap total queued : UInt64)
  deriving DecidableEq

@[inline] def pay (s : Stored) (now : UInt64) : Scalar Paid := do
  Scalar.require (0 < s.burn && s.burn <= s.shares && s.shares <= s.total &&
    s.total - s.burn >= DEAD_PV_SHARES) PErr.insufficientFunds
  let locked ← Scalar.add s.deposited s.lockup
  Scalar.require (locked <= now && (!s.positions || s.deposited < now)) VErr.lockupActive
  Scalar.require (s.delay == 0 || (s.burn <= s.pending && s.unlock <= now)) VErr.withdrawTimerActive
  let value ← Scalar.add s.free s.locked
  let part ← Scalar.mulDiv s.burn value s.total
  let taken := if s.burn <= s.pending then s.burn else s.pending
  let used ← Scalar.ite (s.pending == 0) (Pure.pure 0) (Scalar.mulDiv taken s.cap s.pending)
  let payout := if s.delay == 0 || part <= used then part else used
  Scalar.require (payout <= s.free) PErr.insufficientFunds
  Scalar.require (payout == 0 || s.margin <= (value - payout) / 5) PErr.insufficientMargin
  Scalar.require (s.least <= payout && (0 < s.least || s.burn == s.shares)) VErr.minSharesNotMet
  let queued ← Scalar.sub s.queued taken
  let cap ← Scalar.sub s.cap used
  return ⟨payout, s.shares - s.burn, s.pending - taken, cap, s.total - s.burn, queued⟩

end Percolator.PercolatorVault.Payout
