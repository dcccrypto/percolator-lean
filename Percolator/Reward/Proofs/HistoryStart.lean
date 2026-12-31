import Percolator.Reward.Proofs.HistoryInit
import Percolator.Reward.Proofs.StartEpochWorks
import Percolator.Reward.Proofs.CollectPromises

/-!
# Percolator.Reward.Proofs.HistoryStart

`StartEpoch` in a history: it writes the config and the new epoch, and calls nobody.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Reward.Audit.StartEpoch

/-- Apart from the config and the epoch it writes nothing: it calls no program. -/
theorem start_rest (d : Call) (ok : d.ok) (k : Pubkey) (isConfig : k ≠ d.config.key) (isEpoch : k ≠ d.epoch.key) :
    Only d.c d.committed k := by
  refine Only.same ((StartEpoch.nothingElseChanges d ok).2.2.2.2.1 k ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨isConfig, isEpoch⟩

theorem start_fine (d : Call) (ok : d.ok) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have changes := StartEpoch.nothingElseChanges d ok
  have opened := StartEpoch.opensTheNextEpoch d ok
  have config : d.committed.acctOrEmpty d.config.key = d.config.new :=
    (d.after_survivor ok changes.2.2.1.1).symm
  have epoch : d.committed.acctOrEmpty d.epoch.key = d.epoch.new :=
    (d.after_survivor ok opened.2.1).symm
  by_cases isConfig : k = d.config.key
  · subst isConfig
    have new : IsReward d.committed d.pid d.config.key := by
      unfold IsReward
      rw [config]
      exact changes.2.2.1
    refine fine_config allowed.config.1 new ?_ ?_
    all_goals
      have after : rewardAt d.committed d.config.key = d.config.after := by
        unfold rewardAt
        rw [config]
        rfl
      have before : rewardAt d.c d.config.key = d.config.before := rfl
      rw [after, before, changes.1]
    · rfl
    · exact id
  by_cases isEpoch : k = d.epoch.key
  · subst isEpoch
    have new := opened.2
    refine fine_other ?_ ?_ fun _ => ?_
    · rw [show (d.c.acctOrEmpty d.epoch.key).data.size = Reward.Rec.Epoch.size.toNat from allowed.blank.2.2.1]
      decide
    · rw [epoch, new.2.2.1]
      decide
    · rw [epoch, new.2.2.2]
      decide
  exact (start_rest d ok k isConfig isEpoch).fine

/-! ### `Collect` -/

/-- What the runtime keeps of the program's accounts across the call of a `Collect`: the frame's own rule. -/
theorem collect_ran (d : Audit.Collect.Call) (ok : d.ok) :
    RanCalling Collect.collectRun d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  have routed : RanCalling collectEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩ := d.ran ok
    rw [Collect.dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
    exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩
  obtain ⟨-, inner⟩ := RanCalling.exactly d.fits routed (by decide)
  rw [← show handleCollect = Collect.collectRun from funext Collect.handle_eq]
  exact inner

/-- What `Collect` does to an account of the program: at most its call takes lamports, and it takes none, because the
Core that the config records is another program. -/
theorem collect_rest (d : Audit.Collect.Call) (ok : d.ok) (inv : Inv d.pid d.c) (k : Pubkey)
    (own : (d.c.acctOrEmpty k).owner = d.pid) : Only d.c d.committed k := by
  have allowed := Collect.onlyIf.1 d ok
  have other : d.core.key ≠ d.pid := by
    rw [allowed.accounts.1]
    exact ((inv d.config.key).2 ⟨allowed.config.2.1, allowed.config.2.2⟩).core
  obtain ⟨x, a, b, r⟩ := Collect.ran d ok
  obtain ⟨count, v, new, -, -, kept⟩ := Handler.ran_signed_ours (fun _ now => (collect now).toVerifiedHandlerN) (fun _ => Collect.safe _)
    (fun _ => Collect.bounded _) Collect.claim_sized (unsigned := fun _ _ _ => rfl) d.fits (collect_ran d ok)
  have inputs := r.isInputs count
  have program : x.key collectCall.progSlot = d.core.key := r.named.core
  obtain ⟨c₁, wrote, ours, -⟩ := kept (inputs ▸ program.symm ▸ other)
  refine Only.of_untouched wrote ours (fun listed => ?_) own
  simp at listed

theorem collect_fine (d : Audit.Collect.Call) (ok : d.ok) (inv : Inv d.pid d.c) (k : Pubkey)
    (own : (d.c.acctOrEmpty k).owner = d.pid) : Fine d.pid d.c d.committed k :=
  (collect_rest d ok inv k own).fine

end Percolator.Reward.Proofs.History
