import LeanSVM.Verify.HandlerMeets
import Percolator.Insurance.Audit.InsuranceRequest
import Percolator.Insurance.Proofs.ClosePromises
import Percolator.Insurance.Proofs.RequestRun

/-!
# Percolator.Insurance.Proofs.RequestPromises

Op 4: each promise of `Audit/InsuranceRequest.lean`, on the deployed dispatcher.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.RequestPromises

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Abi
open Percolator.Insurance.Audit
open Percolator.Insurance.Proofs.RequestRun (ReadOk read_iff plan_iff requestEntry_eq request_safe request_bounded)

theorem row : ((4 : UInt8), CheckedDispatch.exactly InsuranceModule.Request.count
    (Handler.entry request LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument) ∈ rows :=
  requestEntry_eq ▸ .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

/-- What the handler reads. -/
def view (d : Request) : RequestRead :=
  { amount := d.amount, delay := d.pool.before.withdrawDelaySlots, total := d.pool.before.totalShares
    kind := d.pool.before.poolKind, insurance := d.mkt.before.insurance, lent := d.mkt.before.insFronted
    buffer := d.mkt.before.buffer, fees := d.mkt.before.rewardAccrued }

theorem pos_iff (x : UInt64) : 0 < x ↔ x ≠ 0 := by
  rw [UInt64.lt_iff_toNat_lt, ne_eq, ← UInt64.toNat_inj]
  exact Nat.pos_iff_ne_zero

theorem plan_iff' (d : Request) (b : RequestPlan) : (requestPlan (view d) d.c.slot).eval = .ok b ↔
    d.pool.before.totalShares ≠ 0 ∧ b.limit.toNat = d.worth ∧ 0 < b.limit ∧
      b.unlock.toNat = d.c.slot.toNat + d.pool.before.withdrawDelaySlots.toNat := plan_iff

theorem meets_iff (d : Request) : (9 ≤ d.ix.size ∧ d.Meets (request d.c.slot)) ↔ d.Allowed := by
  have specs : (∀ p ∈ (request d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      IsRecord d.pool.old d.pid Pool.size Pool.marker ∧
      (d.receipt.writable ∧ IsRecord d.receipt.old d.pid Receipt.size Receipt.marker) ∧ d.owner.signed ∧
      Percolator.Rec.Market.size.toNat ≤ d.mkt.old.data.size ∧
          byteArrayReadU32 d.mkt.old.data 0 = Percolator.Rec.Market.marker := by
    spec_facts [request, Receipt.account, Receipt.accountOf, Pool.account, Pool.accountOf]
    rw [d.sat_sized InsuranceModule.Request.mkt _ rfl rfl rfl rfl]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => h.2.2, fun h => ⟨nofun, nofun, h⟩⟩
  have reads (v : RequestRead) : (request d.c.slot).read.eval d.inputs = .ok v ↔ ReadOk d.inputs v := read_iff
  constructor
  · rintro ⟨long, count, distinct, sat, v, b, read, plan⟩
    obtain ⟨pool, ⟨writable, record⟩, signed, size, tag⟩ := specs.mp sat
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl⟩ := (reads v).mp read
    obtain ⟨some_, limit, positive, unlock⟩ := (plan_iff' d b).mp plan
    exact ⟨⟨count, long, distinct, signed, writable, record, h1, h2, pool, h3⟩, ⟨h4, size, tag, h5⟩, h8, h9, some_,
      limit ▸ UInt64.lt_iff_toNat_lt.mp positive, (pos_iff _).mp h6, h7, limit ▸ b.limit.toNat_lt,
      unlock ▸ b.unlock.toNat_lt⟩
  · rintro ⟨⟨count, long, distinct, signed, writable, record, h1, h2, pool, h3⟩, ⟨h4, size, tag, h5⟩, h8, h9, some_,
      positive, h6, h7, fits, room⟩
    have limit := UInt64.toNat_ofNat_of_lt' fits
    refine ⟨long, count, distinct, specs.mpr ⟨pool, ⟨writable, record⟩, signed, size, tag⟩, view d,
      ⟨UInt64.ofNat d.worth, UInt64.ofNat (d.c.slot.toNat + d.pool.before.withdrawDelaySlots.toNat)⟩,
      (reads _).mpr ⟨h1, h2, h3, h4, h5, (pos_iff _).mpr h6, h7, h8, h9, rfl⟩, (plan_iff' d _).mpr
        ⟨some_, limit, UInt64.lt_iff_toNat_lt.mpr ?_, UInt64.toNat_ofNat_of_lt' room⟩⟩
    exact Nat.lt_of_lt_of_eq positive limit.symm

theorem succeeds_iff (d : Request) : d.ok ↔ 9 ≤ d.ix.size ∧ d.Meets (request d.c.slot) :=
  d.quiet_iff request dispatch_rows row (request_safe _) (request_bounded _)
    (fun _ _ _ _ => rfl) (fun _ no => nomatch no)

theorem only_and_always : Request.OnlyAndAlwaysIfAllowed :=
  ⟨Attempt.exactlyOf (inner := Handler.entry request LeanSVM.getClockSlot PErr.aliasedAccounts)
      (tooMany := Err.invalidArgument) fun d ok => d.row dispatch_rows row ok (by decide), fun d =>
    (succeeds_iff d).trans (meets_iff d)⟩

/-- The three fields that a request writes. -/
def fields (d : Request) (b : RequestPlan) : List Receipt.Put :=
  [.pendingWithdrawShares d.amount, .withdrawUnlockSlot b.unlock, .exitCapPayout b.limit]

theorem wrote (d : Request) (ok : d.ok) : ∃ b, (requestPlan (view d) d.c.slot).eval = .ok b ∧
    WroteBut d.c d.committed d.pid [(d.receipt.key, (Receipt.set (fields d b)).words)] [] ∧ d.calls = [] := by
  obtain ⟨_, _, _, _, v, b, read, plan⟩ := (meets_iff d).mpr ((only_and_always.2 d).mp ok)
  obtain ⟨_, calls, wrote⟩ := d.quiet_did request dispatch_rows row (request_safe _) (request_bounded _)
    (fun _ _ _ _ => rfl) ok
  have did := And.intro (wrote v b read plan) calls
  obtain rfl := (read_iff.mp read).value
  exact ⟨b, plan, did⟩

theorem data_eq (d : Request) (ok : d.ok) {b : RequestPlan}
    (wrote : WroteBut d.c d.committed d.pid [(d.receipt.key, (Receipt.set (fields d b)).words)] []) :
    d.receipt.new = { d.receipt.old with
      data := DslLifecycle.applyWordsBytes d.receipt.old.data (Receipt.set (fields d b)).words } := by
  have new := d.newData ok wrote (i := InsuranceModule.Request.receipt) (.head _) List.not_mem_nil
    ((only_and_always.2 d).mp ok).1.2.2.2.2.2.1.1 Receipt.readBytes
  rwa [show afterWrites _ _ = _ from DslLifecycle.contract_words_apply_data ..] at new

theorem is_queued : Request.IsQueued := fun d ok => by
  obtain ⟨b, plan, wrote, _⟩ := wrote d ok
  obtain ⟨_, limit, _, unlock⟩ := (plan_iff' d b).mp plan
  have size := ((only_and_always.2 d).mp ok).1.2.2.2.2.2.1.2.2.1
  have after : d.receipt.after = { d.receipt.before with
      pendingWithdrawShares := d.amount, withdrawUnlockSlot := b.unlock
      exitCapPayout := b.limit } := by
    change Receipt.readBytes d.receipt.new.data = _
    rw [data_eq d ok wrote]
    exact Receipt.readBytes_set _ _ (Nat.le_of_eq size.symm)
  dsimp only
  rw [after]
  exact ⟨rfl, unlock, limit⟩

theorem nothing_else : Request.NothingElse := fun d ok => by
  obtain ⟨b, _, wrote, calls⟩ := wrote d ok
  obtain ⟨live, owned, size, marker⟩ := ((only_and_always.2 d).mp ok).1.2.2.2.2.2.1
  have only := d.onlyData ok wrote (i := InsuranceModule.Request.receipt) (.head _) List.not_mem_nil live
    Receipt.readBytes
  refine ⟨d.onlyChanges wrote (fun _ listed => ?_) (fun _ no => nomatch no), only, ⟨?_, ?_, ?_, ?_⟩, calls⟩
  · exact List.mem_singleton.mpr (congrArg Prod.fst (List.mem_singleton.mp listed))
  · rw [data_eq d ok wrote]
    exact live
  · rw [data_eq d ok wrote]
    exact owned
  · exact only.2.2.trans size
  · rw [data_eq d ok wrote]
    exact Receipt.set_marker _ _ (Nat.le_of_eq size.symm) marker

end Percolator.Insurance.Proofs.RequestPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.RequestPromises."
