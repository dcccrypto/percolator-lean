import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Proofs.Records
import Percolator.Insurance.Audit.InsuranceDeposit
import Percolator.Insurance.Proofs.ClosePromises
import Percolator.Insurance.Proofs.DepositRun

/-!
# Percolator.Insurance.Proofs.DepositAllowed

Op 1 `Deposit`: what the declared handler reads and how it prices, in the words of `Audit/InsuranceDeposit.lean`.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositAllowed

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit

theorem row : ((1 : UInt8), CheckedDispatch.exactly InsuranceModule.Deposit.count
    (Handler.entry deposit LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument) ∈ rows :=
  DepositRun.depositEntry_eq ▸ .tail _ (.head _)

theorem sized : Handler.WellSized depositCpi := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
  all_goals
    simp only [depositCpi, BoundCpiSpecExt.unsigned, PdaSpecN.optReserve]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

theorem safe (now : UInt64) : (deposit now).toUpdateN.Safe := DepositRun.deposit_safe
theorem bounded (now : UInt64) : (deposit now).toUpdateN.Bounded := DepositRun.deposit_bounded

/-- What the handler reads. -/
def view (d : Deposit) : DepositRead where
  amount := byteArrayReadU64 d.ix 1
  minShares := byteArrayReadU64 d.ix 9
  nav := if d.pool.before.poolKind = 0 then d.mkt.before.insurance else d.mkt.before.buffer
  total := d.pool.before.totalShares
  shares := d.receipt.before.shares
  oldMin := d.receipt.before.minShares
  op := poolDepositOp d.pool.before.poolKind
  poolKey := d.pool.key
  ownerKey := d.owner.key

theorem nav_eq (d : Deposit) : byteArrayReadU64 d.mkt.old.data (poolCashOff d.pool.before.poolKind).toNat =
    if d.pool.before.poolKind = 0 then d.mkt.before.insurance else d.mkt.before.buffer := by
  unfold poolCashOff
  by_cases zero : d.pool.before.poolKind = 0
  · rw [ite_eq_left (beq_iff_eq.mpr zero), ite_eq_left zero]
    rfl
  · rw [ite_eq_right (fun h => zero (beq_iff_eq.mp h)), ite_eq_right zero]
    rfl

theorem zeros {a b c d : UInt64} : (a ||| b ||| c ||| d) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  simp only [UInt64.or_eq_zero_iff, and_assoc]

theorem reads_iff (d : Deposit) (v : DepositRead) : (deposit d.c.slot).read.eval d.inputs = .ok v ↔
    d.core.key ≠ d.pid ∧ d.pool.before.percolatorProg = d.core.key ∧ d.pool.before.dex = d.dex.key ∧
      d.pool.before.market = d.mkt.key ∧ d.pool.before.quoteMint = d.mint.key ∧
      d.mkt.before.marketId = d.pool.before.marketId ∧
      d.mkt.before.status = STATUS_ACTIVE ∧ d.token.key = poolTokenProg ∧
      (d.pool.before.poolKind = 0 → d.mkt.before.insFronted = 0) ∧
      UInt64.ofNat d.receipt.old.data.size = Receipt.size ∧ (d.FirstUse ∨ d.InUse) ∧
      0 < byteArrayReadU64 d.ix 1 ∧ view d = v := by
  have signs : d.inputs.signer InsuranceModule.Deposit.receipt = true ↔ d.receipt.signed := by
    change decide _ = true ↔ _
    exact decide_eq_true_iff
  have front : (d.mkt.before.insFronted = 0 ∨ ¬ d.pool.before.poolKind = 0) ↔
      (d.pool.before.poolKind = 0 → d.mkt.before.insFronted = 0) := by
    by_cases zero : d.pool.before.poolKind = 0
    · simp only [zero, not_true_eq_false, or_false, true_implies]
    · simp only [zero, not_false_eq_true, or_true, false_implies]
  have marks : ¬ (Receipt.marker = 0) := by decide
  have same : ({ view d with
      nav := byteArrayReadU64 d.mkt.old.data (poolCashOff d.pool.before.poolKind).toNat } : DepositRead) = v ↔
      view d = v := by
    rw [nav_eq]
    exact Iff.rfl
  change depositRead.eval d.inputs = .ok v ↔ _
  unfold depositRead
  query_ok [Pool.q.percolatorProg, Pool.q.dex, Pool.q.market, Pool.q.quoteMint, Pool.eval_q.poolKind,
    Pool.eval_q.marketId, Pool.eval_q.totalShares, Percolator.Rec.Market.eval_q.marketId,
        Percolator.Rec.Market.eval_q.status, Percolator.Rec.Market.eval_q.insFronted, Receipt.q.pool,
    Receipt.q.owner, Receipt.eval_q.shares, Receipt.eval_q.minShares, Receipt.eval_q.pendingWithdrawShares,
    Receipt.eval_q.withdrawUnlockSlot, Receipt.eval_q.exitCapPayout,
    Query.branch, Query.arg, keyEqConst, Bool.not_eq_true', decide_eq_false_iff_not, DslPubkeyQuery.readKey,
    Query.size]
  by_cases first : byteArrayReadU32 d.receipt.old.data 0 = 0
  · rw [ite_eq_left (show byteArrayReadU32 (d.inputs.acct InsuranceModule.Deposit.receipt).data (UInt64.toNat 0) = 0
      from first)]
    query_ok [Receipt.eval_q.pendingWithdrawShares, Receipt.eval_q.withdrawUnlockSlot, Query.signer,
      Receipt.eval_q.exitCapPayout, zeros]
    refine (and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr eq_comm <| and_congr eq_comm <|
      and_congr eq_comm <| and_congr eq_comm <|
      and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr front <| and_congr Iff.rfl <| and_congr ?_ <|
      and_congr Iff.rfl same)
    exact ⟨fun h => .inl ⟨first, signs.mp h.1, h.2⟩, fun h => h.elim
      (fun h => ⟨signs.mpr h.2.1, h.2.2⟩) fun h => absurd (h.1.symm.trans first) marks⟩
  · rw [ite_eq_right (show ¬ byteArrayReadU32 (d.inputs.acct InsuranceModule.Deposit.receipt).data (UInt64.toNat 0) = 0
      from first)]
    query_ok [Receipt.q.pool, Receipt.q.owner]
    refine (and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr eq_comm <| and_congr eq_comm <|
      and_congr eq_comm <| and_congr eq_comm <|
      and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr front <| and_congr Iff.rfl <| and_congr ?_ <|
      and_congr Iff.rfl same)
    exact ⟨.inr, fun h => h.elim (fun h => absurd h.1 first) id⟩

theorem add_ok {a b c : UInt64} : (Scalar.add a b).eval = .ok c ↔ a.toNat + b.toNat < 2 ^ 64 ∧ c = a + b := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error _) = .ok c ↔ _
  split
  · simp [*, eq_comm]
  · simp [*]

theorem mulDiv_ok {a b k c : UInt64} : (Scalar.mulDiv a b k).eval = .ok c ↔
    k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64 ∧ c = UInt64.ofNat (a.toNat * b.toNat / k.toNat) := by
  change (if k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64
    then Except.ok (UInt64.ofNat (a.toNat * b.toNat / k.toNat)) else Except.error _) = .ok c ↔ _
  split
  · rename_i h
    simp [h.1, h.2, eq_comm]
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun p => h ⟨p.1, p.2.1⟩)

theorem nat {n : Nat} (lt : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]

theorem cash_eq (d : Deposit) : (view d).nav.toNat = d.cash := rfl

/-- What the price calculation asks, and what it gives. -/
theorem price_iff (d : Deposit) (b : DepositPlan) : (depositPrice (view d) d.c.slot).eval = .ok b ↔
    0 < d.minted ∧ d.least ≤ d.minted ∧ d.newTotal < 2 ^ 64 ∧ d.receipt.before.shares.toNat + d.minted < 2 ^ 64 ∧
    d.total ≤ 1000 * d.cash ∧
    b = ⟨UInt64.ofNat d.minted, UInt64.ofNat d.newTotal, UInt64.ofNat (d.receipt.before.shares.toNat + d.minted)⟩ := by
  have small : d.amount < 2 ^ 64 := UInt64.toNat_lt _
  have dead : DEAD_INS_SHARES.toNat = 1000 := rfl
  have zero : (view d).total = 0 ↔ d.total = 0 := (UInt64.toNat_inj (b := 0)).symm
  -- The part that both cases share.
  have rest (minted total : UInt64) (is : minted.toNat = d.minted) :
      (0 < minted ∧ (view d).minShares ≤ minted ∧ total.toNat = d.newTotal ∧ d.newTotal < 2 ^ 64 ∧
        ∃ shares, (Scalar.add (view d).shares minted).eval = .ok shares ∧ (⟨minted, total, shares⟩ : DepositPlan) = b) ↔
      total.toNat = d.newTotal ∧ 0 < d.minted ∧ d.least ≤ d.minted ∧ d.newTotal < 2 ^ 64 ∧
        d.receipt.before.shares.toNat + d.minted < 2 ^ 64 ∧ b = ⟨UInt64.ofNat d.minted, UInt64.ofNat d.newTotal,
          UInt64.ofNat (d.receipt.before.shares.toNat + d.minted)⟩ := by
    have m : minted = UInt64.ofNat d.minted := by rw [← is, UInt64.ofNat_toNat]
    have sum : (view d).shares + minted = UInt64.ofNat (d.receipt.before.shares.toNat + d.minted) := by
      rw [← is, UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
      rfl
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, is]
    constructor
    · rintro ⟨some_, least, t, fits, shares, added, rfl⟩
      obtain ⟨room, rfl⟩ := add_ok.mp added
      rw [is] at room
      refine ⟨t, some_, least, fits, room, ?_⟩
      rw [sum, ← t, UInt64.ofNat_toNat, ← m]
    · rintro ⟨t, some_, least, fits, room, rfl⟩
      refine ⟨some_, least, t, fits, _, add_ok.mpr ⟨?_, rfl⟩, ?_⟩
      · rw [is]
        exact room
      · rw [sum, ← t, UInt64.ofNat_toNat, ← m]
  have ratio (pos : d.total ≠ 0) :
      decide (((view d).total - 1) / DEAD_INS_SHARES < (view d).nav) = true ↔ d.total ≤ 1000 * d.cash := by
    have ge1 : (1 : UInt64) ≤ (view d).total := UInt64.le_iff_toNat_le.mpr (Nat.pos_of_ne_zero pos)
    rw [decide_eq_true_iff, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ ge1, dead]
    change (d.total - 1) / 1000 < d.cash ↔ d.total ≤ 1000 * d.cash
    omega
  have swap (A B C D R E : Prop) : (A ∧ B ∧ C ∧ D ∧ R ∧ E) ↔ R ∧ A ∧ B ∧ C ∧ D ∧ E :=
    ⟨fun ⟨a, b, c, d, r, e⟩ => ⟨r, a, b, c, d, e⟩, fun ⟨r, a, b, c, d, e⟩ => ⟨a, b, c, d, r, e⟩⟩
  rw [swap]
  unfold depositPrice
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_ite, Scalar.eval_ok_pure]
  have posAmount : (view d).amount.toNat = d.amount := rfl
  have positive (x : UInt64) : decide (x > 0) = true ↔ 0 < x := decide_eq_true_iff
  have enough (x : UInt64) : decide (x ≥ (view d).minShares) = true ↔ (view d).minShares ≤ x := decide_eq_true_iff
  simp only [positive, enough]
  by_cases none : d.total = 0
  · have none' := zero.mpr none
    have mint : d.minted = d.amount - 1000 := ite_eq_left none
    have sum : d.newTotal = d.cash + d.amount := ite_eq_left none
    have sub (big : DEAD_INS_SHARES < (view d).amount) :
        ((view d).amount - DEAD_INS_SHARES).toNat = d.minted := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt big), dead, mint]
      rfl
    rw [and_iff_right (show d.total ≤ 1000 * d.cash by rw [none]; exact Nat.zero_le _)]
    simp only [none', beq_self_eq_true, true_and, Bool.true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨_, ⟨_, big, rfl⟩, _, some_, _, least, t, added, more⟩
      obtain ⟨fits, rfl⟩ := add_ok.mp added
      refine ((rest _ _ (sub (of_decide_eq_true big))).mp ⟨some_, least, ?_, ?_, more⟩).2
      · rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits, sum]
        rfl
      · rw [sum]
        exact fits
    · intro may
      have big : DEAD_INS_SHARES < (view d).amount := by
        rw [UInt64.lt_iff_toNat_lt, dead, posAmount]
        have := may.1
        omega
      have fits : (view d).nav.toNat + (view d).amount.toNat < 2 ^ 64 := by
        have := may.2.2.1
        rwa [sum] at this
      have t : ((view d).nav + (view d).amount).toNat = d.newTotal := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits, sum]
        rfl
      obtain ⟨some_, least, _, _, more⟩ := (rest _ _ (sub big)).mpr ⟨t, may⟩
      exact ⟨_, ⟨⟨⟩, decide_eq_true big, rfl⟩, ⟨⟩, some_, ⟨⟩, least, _, add_ok.mpr ⟨fits, rfl⟩, more⟩
  · have none' : ((view d).total == 0) = false := beq_eq_false_iff_ne.mpr fun e => none (zero.mp e)
    have mint : d.minted = d.amount * d.total / d.cash := ite_eq_right none
    have sum : d.newTotal = d.total + d.minted := ite_eq_right none
    simp only [none', Bool.false_eq_true, false_and, true_and, false_or]
    constructor
    · rintro ⟨m, ⟨_, _, _, low, divided⟩, _, some_, _, least, t, added, more⟩
      refine ⟨(ratio none).mp low, ?_⟩
      obtain ⟨_, small, rfl⟩ := mulDiv_ok.mp divided
      obtain ⟨fits, rfl⟩ := add_ok.mp added
      have is : (UInt64.ofNat
          ((view d).amount.toNat * (view d).total.toNat / (view d).nav.toNat)).toNat = d.minted := by
        rw [nat small, mint]
        rfl
      rw [is] at fits
      refine ((rest _ _ is).mp ⟨some_, least, ?_, ?_, more⟩).2
      · rw [UInt64.toNat_add, is, Nat.mod_eq_of_lt fits, sum]
        rfl
      · rw [sum]
        exact fits
    · rintro ⟨low, may⟩
      have small : d.minted < 2 ^ 64 := by
        have := may.2.2.1
        omega
      have cash : (view d).nav ≠ 0 := by
        intro e
        have : d.cash = 0 := congrArg UInt64.toNat e
        have := may.1
        simp_all
      have is := nat small
      have fits : (view d).total.toNat + (UInt64.ofNat d.minted).toNat < 2 ^ 64 := by
        rw [is]
        have := may.2.2.1
        rwa [sum] at this
      have t : ((view d).total + UInt64.ofNat d.minted).toNat = d.newTotal := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits, is, sum]
        rfl
      obtain ⟨some_, least, _, _, more⟩ := (rest _ _ is).mpr ⟨t, may⟩
      refine ⟨UInt64.ofNat d.minted, ⟨⟨⟩, UInt64.pos_iff_ne_zero.mpr cash,
        ⟨⟩, (ratio none).mpr low, mulDiv_ok.mpr ⟨cash, ?_, congrArg _ mint⟩⟩, ⟨⟩, some_, ⟨⟩, least, _, add_ok.mpr ⟨fits, rfl⟩, more⟩
      rw [mint] at small
      exact small

end Percolator.Insurance.Proofs.DepositAllowed

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.DepositAllowed."
