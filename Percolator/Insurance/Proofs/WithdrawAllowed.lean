import Percolator.Insurance.Audit.InsuranceWithdraw
import Percolator.Insurance.Proofs.DepositAllowed

/-!
# Percolator.Insurance.Proofs.WithdrawAllowed

Op 2 and Op 8 `Withdraw`: what the declared handler checks, reads and computes, in the words of
`Audit/InsuranceWithdraw.lean`.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.WithdrawAllowed

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Insurance.Proofs.DepositAllowed (add_ok mulDiv_ok nat)

/-- The address that signs, with the bump that the pool stores. -/
def withdrawGate (kind : PoolKind) : PdaGate (Fin InsuranceModule.Withdraw.count) :=
  (poolSigns kind).storedBump InsuranceModule.Withdraw.pool Pool.bumpOff

/-- The shares' part of the cash, and the same part of the limit of the request. -/
def part (v : WithdrawV) : Nat := v.shares.toNat * v.cash.toNat / v.total.toNat
def most (v : WithdrawV) : Nat := v.shares.toNat * v.limit.toNat / v.requested.toNat
def pay (v : WithdrawV) : Nat := if v.delay ≠ 0 ∧ ¬ v.status = STATUS_RESOLVED then min (part v) (most v) else part v

/-- What the calculation asks. -/
def Fine (v : WithdrawV) (slot : UInt64) : Prop :=
  0 < v.shares.toNat ∧ 0 < v.least.toNat ∧ v.shares.toNat ≤ v.held.toNat ∧ v.held.toNat ≤ v.total.toNat ∧
  (v.cooldown ≠ 0 → v.lastDeposit.toNat + v.cooldown.toNat ≤ slot.toNat) ∧
  (v.delay ≠ 0 → v.shares.toNat ≤ v.requested.toNat ∧ v.unlockSlot ≤ slot) ∧ v.least.toNat ≤ pay v

/-- What it gives. -/
def outOf (v : WithdrawV) : WithdrawOut :=
  let left := if v.delay = 0 then v.requested else v.requested - v.shares
  let gone := v.delay ≠ 0 ∧ left = 0
  { payout := UInt64.ofNat (pay v), requested := left
    unlockSlot := if gone then 0 else v.unlockSlot
    limit := if v.delay = 0 then v.limit else if gone then 0 else v.limit - UInt64.ofNat (most v) }

theorem share_le {a b k : Nat} (le : a ≤ k) : a * b / k ≤ b := by
  refine Nat.div_le_of_le_mul ?_
  exact Nat.mul_le_mul_right b le

theorem pos_iff (x : UInt64) : 0 < x ↔ 0 < x.toNat := UInt64.lt_iff_toNat_lt

theorem compute_iff (kind : PoolKind) (now slot : UInt64) (v : WithdrawV) (out : WithdrawOut) :
    ((withdraw kind now).compute v slot).eval = .ok out ↔ Fine v slot ∧ outOf v = out := by
  have cool : (Scalar.when (v.cooldown != 0) (do
      let free ← Scalar.add v.lastDeposit v.cooldown
      Scalar.require (free <= slot) IErr.cooldownActive)).eval = .ok () ↔
      (v.cooldown ≠ 0 → v.lastDeposit.toNat + v.cooldown.toNat ≤ slot.toNat) := by
    simp only [Scalar.eval_ok_when, Scalar.eval_ok_bind, Scalar.eval_ok_require, bne_iff_ne, decide_eq_true_eq]
    refine imp_congr_right fun _ => ⟨?_, fun late => ?_⟩
    · rintro ⟨free, added, late⟩
      obtain ⟨fits, rfl⟩ := add_ok.mp added
      rwa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fits] at late
    · have fits := Nat.lt_of_le_of_lt late slot.toNat_lt
      refine ⟨_, add_ok.mpr ⟨fits, rfl⟩, ?_⟩
      rwa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  have some_ (few : 0 < v.shares.toNat) {b : UInt64} (le : v.shares.toNat ≤ b.toNat) : b ≠ 0 := by
    rintro rfl
    exact absurd (Nat.lt_of_lt_of_le few le) (by decide)
  -- What both kinds of pool share.
  have shape (rest : UInt64 → Scalar WithdrawOut) : ((do
      Scalar.require (0 < v.shares && 0 < v.least) PErr.invalidParams
      Scalar.require (v.shares <= v.held) PErr.insufficientFunds
      Scalar.require (v.held <= v.total) PErr.nonzeroState
      Scalar.when (v.cooldown != 0) do
        let free ← Scalar.add v.lastDeposit v.cooldown
        Scalar.require (free <= slot) IErr.cooldownActive
      let part ← Scalar.mulDiv v.shares v.cash v.total
      rest part) : Scalar WithdrawOut).eval = .ok out ↔
      (0 < v.shares.toNat ∧ 0 < v.least.toNat ∧ v.shares.toNat ≤ v.held.toNat ∧ v.held.toNat ≤ v.total.toNat ∧
        (v.cooldown ≠ 0 → v.lastDeposit.toNat + v.cooldown.toNat ≤ slot.toNat)) ∧
        (rest (UInt64.ofNat (part v))).eval = .ok out := by
    rw [← cool]
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require, Bool.and_eq_true, decide_eq_true_eq, pos_iff,
      UInt64.le_iff_toNat_le]
    constructor
    · rintro ⟨_, ⟨few, least⟩, _, held, _, total, _, over, p, divided, more⟩
      obtain ⟨_, _, rfl⟩ := mulDiv_ok.mp divided
      exact ⟨⟨few, least, held, total, over⟩, more⟩
    · rintro ⟨⟨few, least, held, total, over⟩, more⟩
      have le := Nat.le_trans held total
      exact ⟨(), ⟨few, least⟩, (), held, (), total, (), over, _,
        mulDiv_ok.mpr ⟨some_ few le, Nat.lt_of_le_of_lt (share_le le) v.cash.toNat_lt, rfl⟩, more⟩
  refine (shape _).trans ?_
  have partFits (few : v.shares.toNat ≤ v.held.toNat) (held : v.held.toNat ≤ v.total.toNat) : part v < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (share_le (Nat.le_trans few held)) v.cash.toNat_lt
  by_cases none : v.delay = 0
  · have flag : (v.delay == 0) = true := by rw [none]; rfl
    have flag' : (v.delay != 0) = false := by rw [none]; rfl
    simp only [Scalar.eval_ok_bind, Scalar.eval_ite, flag, flag', ite_true, Scalar.eval_pure, Except.ok.injEq,
      Scalar.eval_ok_require, decide_eq_true_eq, Bool.false_and, Bool.false_eq_true, ite_false]
    unfold Fine outOf pay
    simp only [none, ite_true, ne_eq, not_true_eq_false, false_and, ite_false, false_implies, true_and]
    constructor
    · rintro ⟨⟨few, least, held, total, over⟩, _, rfl, _, enough, rfl⟩
      rw [ite_self, UInt64.le_iff_toNat_le, nat (partFits held total)] at enough
      exact ⟨⟨few, least, held, total, over, enough⟩, by rw [ite_self]⟩
    · rintro ⟨⟨few, least, held, total, over, enough⟩, rfl⟩
      refine ⟨⟨few, least, held, total, over⟩, _, rfl, (), ?_, by rw [ite_self]⟩
      rwa [ite_self, UInt64.le_iff_toNat_le, nat (partFits held total)]
  · have flag : (v.delay == 0) = false := beq_eq_false_iff_ne.mpr none
    have flag' : (v.delay != 0) = true := bne_iff_ne.mpr none
    have small (held : v.shares.toNat ≤ v.held.toNat) (total : v.held.toNat ≤ v.total.toNat)
        (asked : v.shares.toNat ≤ v.requested.toNat) :
        (if (v.status == STATUS_RESOLVED ||
            decide (UInt64.ofNat (part v) ≤ UInt64.ofNat (most v))) = true then
          UInt64.ofNat (part v) else UInt64.ofNat (most v)) =
          UInt64.ofNat (pay v) ∧ (UInt64.ofNat (pay v)).toNat = pay v := by
      have a := partFits held total
      have b : most v < 2 ^ 64 := Nat.lt_of_le_of_lt (share_le asked) v.limit.toNat_lt
      have le : UInt64.ofNat (part v) ≤ UInt64.ofNat (most v) ↔ part v ≤ most v := by
        rw [UInt64.le_iff_toNat_le, nat a, nat b]
      have cond : (v.status == STATUS_RESOLVED ||
          decide (UInt64.ofNat (part v) ≤ UInt64.ofNat (most v))) = true ↔ v.status = STATUS_RESOLVED ∨ part v ≤ most v := by
        rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, le]
      by_cases last : v.status = STATUS_RESOLVED
      · have all : pay v = part v := ite_eq_right fun h => h.2 last
        rw [ite_eq_left (cond.mpr (.inl last)), all]
        exact ⟨rfl, nat a⟩
      have less_ : pay v = min (part v) (most v) := ite_eq_left ⟨none, last⟩
      rw [less_]
      refine ⟨?_, nat (by omega)⟩
      by_cases less : part v ≤ most v
      · rw [ite_eq_left (cond.mpr (.inr less)), Nat.min_eq_left less]
      · rw [ite_eq_right (fun h => (cond.mp h).elim last less), Nat.min_eq_right (by omega)]
    simp only [Scalar.eval_ok_bind, Scalar.eval_ite, flag, flag', Bool.false_eq_true, ite_false, Scalar.eval_pure,
      Except.ok.injEq, Scalar.eval_ok_require, decide_eq_true_eq, Bool.true_and, beq_iff_eq]
    unfold Fine outOf
    simp only [none, ite_false, ne_eq, not_false_eq_true, true_and, true_implies]
    constructor
    · rintro ⟨⟨few, least, held, total, over⟩, _, ⟨_, asked, _, due, divided⟩, _, enough, rfl⟩
      obtain ⟨_, _, limited⟩ := mulDiv_ok.mp divided
      obtain rfl : _ = UInt64.ofNat (most v) := limited
      rw [UInt64.le_iff_toNat_le] at asked
      obtain ⟨same, is⟩ := small held total asked
      rw [same, UInt64.le_iff_toNat_le, is] at enough
      exact ⟨⟨few, least, held, total, over, ⟨asked, due⟩, enough⟩, by rw [← same]⟩
    · rintro ⟨⟨few, least, held, total, over, ⟨asked, due⟩, enough⟩, rfl⟩
      obtain ⟨same, is⟩ := small held total asked
      refine ⟨⟨few, least, held, total, over⟩, UInt64.ofNat (most v), ⟨(), UInt64.le_iff_toNat_le.mpr asked, (), due,
        mulDiv_ok.mpr ⟨some_ few asked, Nat.lt_of_le_of_lt (share_le asked) v.limit.toNat_lt, rfl⟩⟩, (), ?_, ?_⟩
      · rwa [same, UInt64.le_iff_toNat_le, is]
      · rw [← same]

theorem row (kind : PoolKind) : (kind.withdrawOp, CheckedDispatch.exactly InsuranceModule.Withdraw.count
    (Handler.signedEntry (withdrawGate kind) (withdraw kind) (withdrawCpi kind) (dupErr := PErr.aliasedAccounts))
    Err.invalidArgument) ∈ rows := by
  cases kind
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem sized (kind : PoolKind) : Handler.WellSized (withdrawCpi kind) := by
  cases kind
  all_goals
    refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
    all_goals
      simp only [withdrawCpi, BoundCpiSpecExt.unsigned, PdaSpecN.optReserve]
      first
        | decide
        | exact Nat.le_of_ble_eq_true rfl

theorem safe (kind : PoolKind) (now : UInt64) : (withdraw kind now).toUpdateN.Safe := by
  refine (withdraw kind now).safe
    (tSpecs := fun i => if i = 0 then Pool.account { writable := true } else Receipt.account { writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (.head _)
    | 1, 0 => exact .inr (.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact .head _
    | 1 => exact .tail _ (.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact fun f hf => Pool.set_inside _ f hf
    | 1 => exact fun f hf => Receipt.set_inside _ f hf

theorem bounded (kind : PoolKind) (now : UInt64) : (withdraw kind now).toUpdateN.Bounded := by
  cases kind
  all_goals
    refine (withdraw _ now).bounded (by dsl_each decide) (fun x long sat _ => ?_)
    have poolSize : UInt64.ofNat (x.acct InsuranceModule.Withdraw.pool).data.size = Pool.size :=
      (sat _ (.head _)).exactSize _ rfl
    have receiptSize : UInt64.ofNat (x.acct InsuranceModule.Withdraw.receipt).data.size = Receipt.size :=
      (sat _ (.tail _ (.head _))).exactSize _ rfl
    have mktSize := UInt64.le_iff_toNat_le.mp ((sat _ (.tail _ (.tail _ (.tail _ (.head _))))).minSize
      (by decide))
    change 17 ≤ x.ix.size at long
    simp only [withdraw]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct InsuranceModule.Withdraw.pool).data.size).toNat
         rw [poolSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct InsuranceModule.Withdraw.receipt).data.size).toNat
         rw [receiptSize]
         decide)
      | exact Nat.le_trans (by decide) mktSize
      | exact Nat.le_trans (show _ ≤ 17 by decide) long

theorem size_small {n : Nat} {op : UInt8} {entry : Ptr → SolanaM Unit} (d : Attempt entry op n) (i : Fin n) :
    (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
  have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this

/-- The spec of a record of the program `core`, at least this long. -/
theorem sat_foreign {n : Nat} {op : UInt8} {entry : Ptr → SolanaM Unit} (d : Attempt entry op n) (i core : Fin n)
    (w : Bool) (size : UInt64) (mark : UInt32) (e : UInt64) (some_ : 0 < size) : AccountSpec.Sat d.inputs i
      { writable := w, owner := .account core, minSize := size, tag := some (0, mark), errTag := e } ↔
      (w = true → metaIsWritable d.metas (d.key i) = true) ∧
      (d.c.acctOrEmpty (d.key i)).lamports ≠ 0 ∧ (d.c.acctOrEmpty (d.key i)).owner = d.key core ∧
      size.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size ∧
      byteArrayReadU32 (d.c.acctOrEmpty (d.key i)).data 0 = mark := by
  have sized : size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size ↔
      size.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (size_small d i)]
  constructor
  · exact fun s => ⟨s.writable, s.lamports rfl, s.owner, sized.mp (s.minSize some_), s.tag 0 mark rfl⟩
  · rintro ⟨writes, live, owned, long, tagged⟩
    refine ⟨writes, nofun, owned, fun _ => sized.mpr long, fun off v same => (nomatch same), fun off v same => ?_,
      fun _ => live, fun m same => (nomatch same)⟩
    cases same
    exact tagged

theorem specs_iff {kind : PoolKind} (d : Audit.Withdraw kind) :
    (∀ p ∈ (withdraw kind d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      (d.pool.writable ∧ IsRecord d.pool.old d.pid Pool.size Pool.marker) ∧
      (d.receipt.writable ∧ IsRecord d.receipt.old d.pid Receipt.size Receipt.marker) ∧ d.owner.signed ∧
      (d.mkt.writable ∧ d.mkt.old.lamports ≠ 0 ∧ d.mkt.old.owner = d.core.key ∧
        Percolator.Rec.Market.size.toNat ≤ d.mkt.old.data.size ∧
        byteArrayReadU32 d.mkt.old.data 0 = Percolator.Rec.Market.marker) ∧
      d.dest.writable ∧ d.vault.writable := by
  spec_facts [withdraw, Pool.account, Pool.accountOf, Receipt.account, Receipt.accountOf]
  rw [sat_foreign d _ _ _ _ _ _ (by decide)]
  simp only [true_implies]
  exact Iff.rfl

/-- What the handler reads. -/
def view {kind : PoolKind} (d : Audit.Withdraw kind) : WithdrawV where
  shares := byteArrayReadU64 d.ix 1
  least := byteArrayReadU64 d.ix 9
  held := d.receipt.before.shares
  total := d.pool.before.totalShares
  cash := byteArrayReadU64 d.mkt.old.data (poolCashOff kind.byte).toNat
  cooldown := d.pool.before.cooldownSlots
  delay := d.pool.before.withdrawDelaySlots
  lastDeposit := d.receipt.before.lastDepositSlot
  requested := d.receipt.before.pendingWithdrawShares
  unlockSlot := d.receipt.before.withdrawUnlockSlot
  limit := d.receipt.before.exitCapPayout
  oldMin := d.receipt.before.minShares
  status := d.mkt.before.status

theorem reads_iff {kind : PoolKind} (d : Audit.Withdraw kind) (v : WithdrawV) :
    (withdraw kind d.c.slot).read.eval d.inputs = .ok v ↔ d.core.key ≠ d.pid ∧
      d.pool.before.poolKind = kind.byte ∧ d.pool.before.dex = d.dex.key ∧ d.pool.before.market = d.mkt.key ∧
      d.pool.before.quoteMint = d.mint.key ∧ d.pool.before.percolatorProg = d.core.key ∧
      d.pool.before.marketId = d.mkt.before.marketId ∧ d.receipt.before.pool = d.pool.key ∧
      d.receipt.before.owner = d.owner.key ∧ d.token.key = poolTokenProg ∧
      view d = v := by
  simp only [withdraw]
  query_ok [Pool.eval_q.poolKind, Pool.q.dex, Pool.q.market, Pool.q.quoteMint, Pool.q.percolatorProg,
    Pool.eval_q.marketId, Percolator.Rec.Market.eval_q.marketId, Receipt.q.pool, Receipt.q.owner,
    Query.arg, Receipt.eval_q.shares, Pool.eval_q.totalShares, Pool.eval_q.cooldownSlots,
    Pool.eval_q.withdrawDelaySlots, Receipt.eval_q.lastDepositSlot,
    Receipt.eval_q.pendingWithdrawShares, Receipt.eval_q.withdrawUnlockSlot,
    Receipt.eval_q.exitCapPayout, Receipt.eval_q.minShares, Percolator.Rec.Market.eval_q.status, keyEqConst, Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl

theorem gate_iff {kind : PoolKind} (d : Audit.Withdraw kind) (own : d.pool.old.owner = d.pid)
    (market : d.pool.before.market = d.mkt.key) :
    (withdrawGate kind).matchesPda d.inputs = true ↔ d.PoolCanSign := by
  have seeds : (poolSigns kind).flatBytes d.inputs = u32ToLeBytes kind.tag ++ pubkeyToBytes d.pool.before.market ++
      u64ToLeBytes d.pool.before.cooldownSlots ++ u64ToLeBytes d.pool.before.withdrawDelaySlots := by
    rw [market]
    rw [List.append_assoc, List.append_assoc]
    rfl
  refine ((poolSigns kind).storedBump_matches_iff_valid _ _ _).trans ?_
  refine (and_iff_right own).trans ?_
  refine ((poolSigns kind).validFor_iff _ _).trans ?_
  rw [seeds]
  exact Iff.rfl

end Percolator.Insurance.Proofs.WithdrawAllowed

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.WithdrawAllowed."
