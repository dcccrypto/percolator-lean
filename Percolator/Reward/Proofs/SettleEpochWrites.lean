import Percolator.Reward.Proofs.SettleEpochRun
import Percolator.Reward.Proofs.SubmitBidWrites
import LeanSVM.Verify.MemBytesCore

/-!
# Percolator.Reward.Proofs.SettleEpochWrites

Op 3 `SettleEpoch`: what a successful run read, and the words it left in the config and the epoch.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SettleEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.SettleEpoch
open Percolator.Reward.Proofs.SubmitBid (patched afterWrites_eq patched_size byte_patched_outside word_patched)
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

variable {d : Call} {x : Query.Inputs (Fin 6)} {a : SettleRead} {b : SettlePlan}

theorem Ran.data (r : Ran d x a b) (i : Fin 6) : (x.acct i).data = (d.c.acctOrEmpty (x.key i)).data :=
  congrArg ChainAcct.data (r.saw.acct i)

theorem Ran.configSat (r : Ran d x a b) : AccountSpec.Sat x Settle.config ((settleEpoch 0).specs[0]'(by decide)).2 :=
  r.sat ((settleEpoch 0).specs[0]'(by decide)) (List.getElem_mem (by
    show _ < (settleEpoch 0).specs.length
    decide))

theorem Ran.epochSat (r : Ran d x a b) : AccountSpec.Sat x Settle.epoch ((settleEpoch 0).specs[1]'(by decide)).2 :=
  r.sat ((settleEpoch 0).specs[1]'(by decide)) (List.getElem_mem (by
    show _ < (settleEpoch 0).specs.length
    decide))

theorem Ran.escrowSat (r : Ran d x a b) : AccountSpec.Sat x Settle.escrow ((settleEpoch 0).specs[2]'(by decide)).2 :=
  r.sat ((settleEpoch 0).specs[2]'(by decide)) (List.getElem_mem (by
    show _ < (settleEpoch 0).specs.length
    decide))

theorem Ran.configData (r : Ran d x a b) : (x.acct Settle.config).data = d.cfgData d.c := by
  rw [r.data, r.named.config]
  rfl

theorem Ran.epochData (r : Ran d x a b) : (x.acct Settle.epoch).data = d.epochData d.c := by
  rw [r.data, r.named.epoch]
  rfl

theorem Ran.fields (r : Ran d x a b) : a.pot = d.epoch.before.pot ∧ a.total = d.epoch.before.totalBids ∧
    a.virtBids = d.epoch.before.virtBids ∧
    a.rate = rewRate (d.cfgData d.c) ∧
    a.pending = rewPending (d.cfgData d.c) ∧ a.endSlot = epEndSlot (d.epochData d.c) := by
  rw [r.read.read]
  dsimp only
  rw [r.configData, r.epochData]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ran.passed (_r : Ran d x a b) : Handler.passedTo x (if a.total != 0 then some burnCall else none) a d.c.slot b =
    if a.total != 0 then [x.key Settle.escrow, x.key Settle.mint] else [] := by
  split
  all_goals rfl

theorem Ran.paid (r : Ran d x a b) : b.paid.toNat = d.paid := by
  obtain ⟨pot, total, virt, _⟩ := r.fields
  rw [r.priced.paid, pot, total, virt]
  rfl

theorem Ran.injective (r : Ran d x a b) : Function.Injective x.key := by
  have apart := List.pairwise_iff_getElem.mp r.distinct
  intro i j same
  rcases Nat.lt_trichotomy i.val j.val with less | equal | more
  · exact (apart i.val j.val (by simp) (by simp) less (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact same)).elim
  · exact Fin.ext equal
  · exact (apart j.val i.val (by simp) (by simp) more (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact same.symm)).elim

/-- A written record of the program: the same account, with the words in its data. -/
theorem Ran.written (r : Ran d x a b) {i : Fin 6} {spec : AccountSpec (Fin 6)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Settle.config, (settleConfigWrites b).words),
      (x.key Settle.epoch, (settleEpochWrites b).words)])
    (notCalled : i ∉ [Settle.escrow, Settle.mint]) :
    ∃ old, d.c.accts (x.key i) = some old ∧ d.c.acctOrEmpty (x.key i) = old ∧
      d.committed.accts (x.key i) = some { old with data := patched old.data words } := by
  obtain ⟨old, found, same, _, _⟩ := r.saw.account sat program
  have free : x.key i ∉ Handler.passedTo x (if a.total != 0 then some burnCall else none) a d.c.slot b := by
    rw [r.passed]
    split
    · intro listed_
      apply notCalled
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed_ ⊢
      exact listed_.imp (fun h => r.injective h) (fun h => r.injective h)
    · exact List.not_mem_nil
  have after := r.wrote.written _ listed free old found
  rw [afterWrites_eq] at after
  exact ⟨old, found, (r.saw.acct i).symm.trans same, after⟩

def configWords (b : SettlePlan) : Contract.Words :=
  [(312, b.rate), (328, 0), (344, b.pending)]

def epochWords (b : SettlePlan) : Contract.Words := [(0, Rec.Epoch.marker.toUInt64 + 0x100000000), (72, b.paid)]

theorem Ran.configAfter (r : Ran d x a b) :
    d.cfgData d.committed = patched (d.cfgData d.c) (configWords b) ∧ (d.cfgData d.c).size = 368 := by
  have words : (settleConfigWrites b).words = configWords b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.configSat rfl
    (by
      rw [words]
      exact List.mem_cons_self ..) (by decide)
  rw [r.named.config] at before after
  have now : d.cfgData d.committed = patched old.data (configWords b) := by
    unfold Call.cfgData Chain.acctOrEmpty
    rw [after]
  refine ⟨by rw [now, ← before]; rfl, ?_⟩
  have exact_ := r.configSat.exactSize Rec.Reward.size rfl
  rw [r.configData] at exact_
  exact (ofNat_eq_iff (d.small Settle.config)).mp exact_

theorem Ran.epochAfter (r : Ran d x a b) :
    d.epochData d.committed = patched (d.epochData d.c) (epochWords b) ∧ (d.epochData d.c).size = 96 := by
  have words : (settleEpochWrites b).words = epochWords b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.epochSat rfl
    (by
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  rw [r.named.epoch] at before after
  have now : d.epochData d.committed = patched old.data (epochWords b) := by
    unfold Call.epochData Chain.acctOrEmpty
    rw [after]
  refine ⟨by rw [now, ← before]; rfl, ?_⟩
  have exact_ := r.epochSat.exactSize Rec.Epoch.size rfl
  rw [r.epochData] at exact_
  exact (ofNat_eq_iff (d.small Settle.epoch)).mp exact_

theorem config_word (data : ByteArray) (size : data.size = 368) (b : SettlePlan) :
    ∀ word ∈ configWords b, byteArrayReadU64 (patched data (configWords b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [configWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, UInt64.toNat_ofNat]
    exact ⟨by decide, by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

theorem epoch_word (data : ByteArray) (size : data.size = 96) (b : SettlePlan) :
    ∀ word ∈ epochWords b, byteArrayReadU64 (patched data (epochWords b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [epochWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      UInt64.toNat_ofNat]
    exact ⟨by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [epochWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

theorem Ran.keptAll (r : Ran d x a b) {i : Fin 6} {spec : AccountSpec (Fin 6)} (sat : spec.Sat x i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (x.key i, words) ∈ [(x.key Settle.config, (settleConfigWrites b).words),
      (x.key Settle.epoch, (settleEpochWrites b).words)])
    (notCalled : i ∉ [Settle.escrow, Settle.mint]) :
    d.committed.acctOrEmpty (x.key i) =
      { d.c.acctOrEmpty (x.key i) with data := (d.committed.acctOrEmpty (x.key i)).data } := by
  obtain ⟨old, _, before, after⟩ := r.written sat program listed notCalled
  rw [before]
  unfold Chain.acctOrEmpty
  rw [after]

end Percolator.Reward.Proofs.SettleEpoch
