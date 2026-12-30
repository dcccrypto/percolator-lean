import Percolator.Insurance.Audit.InsuranceRequest

/-! Promises of Op 6 `Forfeit`. -/

namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule
open Percolator.InsuranceModule.Rec (Pool Receipt)

svm_call Forfeit accounts InsuranceModule.Forfeit entry InsuranceModule.dispatch opcode 6
  records pool : Pool, receipt : Receipt, mkt : Percolator.Rec.Market

namespace Forfeit
/-- The money that counts here: what `RequestWithdraw` counts, and for a buffer also the fees that wait in the market
    (at most the largest number of 64 bits). A program that takes the fees may pay a part of them into the buffer. -/
def moneyWithFees (p : Pool) (m : Percolator.Rec.Market) : Nat :=
  if p.poolKind = 0 then moneyBehind p m else min (m.buffer.toNat + m.rewardAccrued.toNat) (2 ^ 64 - 1)

variable (d : Forfeit)
open Classical in
/-- What all shares of the receipt are worth: their part of the pool's money, rounded down, with what the market has
    lent out and, for a buffer, with the fees that wait. 0 when the pool's market is gone or replaced. -/
noncomputable def worth : Nat := if IsMarketOf d.pool.before d.mkt then
  d.receipt.before.shares.toNat * moneyWithFees d.pool.before d.mkt.before / d.pool.before.totalShares.toNat else 0

/-- The call is well formed: four different accounts, the owner signed, and their writable receipt, its writable pool
    and the address of the pool's market belong together. -/
def WellFormed : Prop :=
  d.metas.length = 4 ∧ d.Distinct ∧ d.owner.signed ∧ d.receipt.writable ∧ d.pool.writable ∧
  IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧ d.receipt.before.pool = d.pool.key ∧
  d.receipt.before.owner = d.owner.key ∧
  IsRecord d.pool.old d.pid Pool.size Pool.marker ∧ d.pool.before.market = d.mkt.key

/-- Who may give shares up, and when: only the owner, and only shares that are worth nothing. The pool's market is gone
    or replaced, or their part of the pool's money, with the fees that wait for a buffer, is less than one unit. No
    waiting time is asked for. -/
def Allowed : Prop :=
  d.WellFormed ∧ 0 < d.receipt.before.shares ∧ d.receipt.before.shares ≤ d.pool.before.totalShares ∧ d.worth = 0
end Forfeit

/-- 1. A Forfeit succeeds exactly when it is allowed. So a market that is gone, or was created anew, never locks a
    receipt: it is worth 0 to the old shares, the owner forfeits them, `CloseReceipt` then pays the receipt's SOL back
    to the owner. (`Withdraw` refuses such a market.) -/
def Forfeit.OnlyAndAlwaysIfAllowed : Prop := Forfeit.ExactlyThisManyAccounts ∧ ∀ d : Forfeit, d.ok ↔ d.Allowed

/-- 2. All shares of the receipt are gone, and so is an open request. The receipt can be closed. Nothing is paid.
    Explanation, not proved: in a live market you lose less than one unit for all your shares together. If you were the
    last holder, up to 1,000 units of rounding dust can stay with the 1,000 locked first shares. -/
def Forfeit.ReceiptIsEmpty : Prop := ∀ d : Forfeit, d.ok → d.receipt.after = { d.receipt.before with
  shares := 0, minShares := 0, pendingWithdrawShares := 0, withdrawUnlockSlot := 0, exitCapPayout := 0 }

/-- 3. The pool has exactly these shares fewer, and nothing else in it changes. So nobody else's part gets smaller. -/
def Forfeit.PoolHasFewer : Prop := ∀ d : Forfeit, d.ok →
  d.pool.after = { d.pool.before with totalShares := d.pool.after.totalShares } ∧
  d.pool.after.totalShares.toNat + d.receipt.before.shares.toNat = d.pool.before.totalShares.toNat

/-- 4. Nothing else changes: no money moves, no program is called, and of the pool and the receipt only the data
    changes. They are still a pool and a receipt. Bytes that no field names are not compared. -/
def Forfeit.NothingElse : Prop := ∀ d : Forfeit, d.ok →
  d.OnlyChanges [d.pool.key, d.receipt.key] ∧ d.pool.OnlyDataChanges ∧ d.receipt.OnlyDataChanges ∧
  IsRecord d.pool.new d.pid Pool.size Pool.marker ∧ IsRecord d.receipt.new d.pid Receipt.size Receipt.marker ∧
  d.calls = []

/-- 5. There are examples that work: with a market that is gone, and with a market that has no insurance left. -/
def Forfeit.SomeCallSucceeds : Prop := (∃ d : Forfeit, d.ok ∧ d.c.accts d.mkt.key = none) ∧
  ∃ d : Forfeit, d.ok ∧ IsMarketOf d.pool.before d.mkt

/-- The two attempts are by the same owner, on the same accounts, at the same moment. -/
def Forfeit.SameAs (f : Forfeit) (r : Request) : Prop :=
  (r.c, r.pid, r.pool.key, r.receipt.key, r.owner.key, r.mkt.key) =
    (f.c, f.pid, f.pool.key, f.receipt.key, f.owner.key, f.mkt.key)

/-- 6. Nobody can give up shares that a request would accept. And whoever holds shares in a pool with a waiting time can
    do exactly one of two things with all of them: request them, or forfeit them. So nobody is stuck. One exception: a
    buffer that is worth nothing to them, and fees that wait in its market. Then the fees are paid out first (our
    Launcher: `Distribute`, which anybody may call, also in the same transaction), and one of the two works.
    `f` and `r` are two well formed attempts. No request is open: whoever has one can withdraw it later or cancel it. A
    pool without a waiting time has no requests, there `Withdraw` takes this place. -/
def Forfeit.RequestOrForfeit : Prop := ∀ (f : Forfeit) (r : Request), f.SameAs r → f.WellFormed → r.WellFormed →
  r.amount = r.receipt.before.shares → 0 < r.amount → r.amount ≤ r.pool.before.totalShares →
  r.receipt.before.pendingWithdrawShares = 0 → r.pool.before.withdrawDelaySlots ≠ 0 →
  r.c.slot.toNat + r.pool.before.withdrawDelaySlots.toNat < 2 ^ 64 →
  (r.ok → ¬ f.ok) ∧ (f.pool.before.poolKind = 0 ∨ f.mkt.before.rewardAccrued = 0 → (r.ok ↔ ¬ f.ok))

/-- 7. An example of 6: all insurance is lent out at the moment. The shares can be requested, and not forfeited. -/
def Forfeit.LentIsNotLost : Prop :=
  ∃ (f : Forfeit) (r : Request), f.SameAs r ∧ r.mkt.before.insurance = 0 ∧ r.ok ∧ ¬ f.ok

/-- 8. Nobody gives up a part of fees that wait. When shares of a buffer are forfeited in a live market, their part of
    the buffer and of all fees that wait there together is less than one unit. -/
def Forfeit.NoFeesAreGivenUp : Prop := ∀ d : Forfeit, d.ok → IsMarketOf d.pool.before d.mkt →
  d.pool.before.poolKind ≠ 0 → d.receipt.before.shares.toNat *
    (d.mkt.before.buffer.toNat + d.mkt.before.rewardAccrued.toNat) < d.pool.before.totalShares.toNat

/-- 9. An example of 8: the buffer is empty and fees wait. The call is well formed, and it is refused. -/
def Forfeit.WaitingFeesAreNotLost : Prop := ∃ f : Forfeit, f.WellFormed ∧ IsMarketOf f.pool.before f.mkt ∧
  f.mkt.before.buffer = 0 ∧ f.mkt.before.rewardAccrued ≠ 0 ∧ ¬ f.ok

def Forfeit.Promises : Prop :=
  OnlyAndAlwaysIfAllowed ∧ ReceiptIsEmpty ∧ PoolHasFewer ∧ NothingElse ∧ SomeCallSucceeds ∧ RequestOrForfeit ∧
  LentIsNotLost ∧ NoFeesAreGivenUp ∧ WaitingFeesAreNotLost
end Percolator.Insurance.Audit
