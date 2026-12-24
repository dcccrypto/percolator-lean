import LeanSVM.Verify.CalleeModel
import Percolator.HistoryEffect
import Percolator.Oracles.Proofs.AdapterCrankWorks
import Percolator.Oracles.Proofs.AdapterHistory
import Percolator.Oracles.Proofs.AdapterRuns
import Percolator.Oracles.Audit.AdapterCrank

/-!
# A record, then a crank of the same adapter

A named example for `CrankUsesRecord`: its premises hold together. The record of a custom feed and the crank of the
adapter as the record left it both succeed by their pages. The market's program takes every call.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterExample
open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.AdapterRecordProgram Percolator.Oracles.Audit.AdapterHistory
open Percolator.Oracles.Audit.AdapterCrankProgram Percolator.Oracles.Proofs.AdapterRuns Percolator.HistoryKit
open Percolator.Core.Audit.PriceAnswers (asked)

deriving instance DecidableEq for Except
deriving instance DecidableEq for Reading
deriving instance DecidableEq for Update

/-- An adapter without a publication yet. -/
def empty : ChainAcct := adapterAccount (setup FEED_CUSTOM 0 [])

def chainWith (a : ChainAcct) : Chain :=
  chain [a, marketAccount, feedAccount feed customData, ⟨core, systemProgId, 1, ⟨⟨[]⟩⟩, true⟩,
    ⟨authority, systemProgId, 0, ⟨⟨[]⟩⟩, false⟩]

/-- What the record finds in the feed. -/
def reading : Reading := ⟨true, 100, 100_000_000, 0, 100, true⟩

/-- The adapter as the record leaves it. -/
def full : ChainAcct :=
  { empty with data := applyFast empty.data (written false empty.data reading 100).words }

theorem fits (a : ChainAcct) (is : a = empty ∨ a = full) :
    AgaveTxBounds (chainWith a) (recordMetas false) [] ⟨#[2, 0]⟩ ∧
      AgaveTxBounds (chainWith a) crankMetas [] crankIx := by
  rcases is with rfl | rfl
  all_goals exact ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, ⟨by decide, by decide +kernel, by decide +kernel⟩⟩

/-! ### The record -/

/-- What the program sees of the record. -/
def recordSeen : Query.Inputs (Fin 2) :=
  seenBy (chainWith empty) (recordMetas false) [] ⟨#[2, 0]⟩ pid fun i => [adapter, feed][i]

theorem record_allowed : Allowed false FEED_CUSTOM (judged false (seeCustom 1)) recordSeen
    ⟨(chainWith empty).slot, (chainWith empty).unixTimestamp⟩ reading := by
  unfold Allowed
  refine ⟨?_, rfl, ?_, ?_, nofun, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

theorem record_ran : ∃ c' calls, RanCalling recordCustomBase (chainWith empty) (recordMetas false) [] ⟨#[2, 0]⟩ pid c'
    calls ∧ c'.accts adapter = some full := by
  have bounds := (fits empty (.inl rfl)).1
  have keys : ((recordMetas false).take 2).map TxAccMeta.key = List.ofFn recordSeen.key := rfl
  obtain ⟨c', step⟩ := AdapterRecordProgram.recordWorks.customBase dep rfl defaultCpiHandler [] (fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested pid) unlinked_nil (chainWith empty) (recordMetas false) [] _
    (fun _ listed => nomatch listed) bounds rfl rfl (Nat.le_refl 2) (Nat.le_refl 2) (by decide) fun x saw => by
      rw [sees saw keys]
      exact ⟨show (1_000_000 : UInt64) ≠ 0 by decide, reading, record_allowed⟩
  obtain ⟨-, ⟨no, -⟩ | ⟨no, -⟩ | ⟨-, -, entry, row, ran⟩⟩ := AdapterHistory.onlyThreeInstructions _ _ _ _ _ _ _ bounds
    step.ranCalling.2
  · exact absurd no (by decide)
  · exact absurd no (by decide)
  obtain rfl : entry = recordCustomBase := by
    simp only [recordEntries, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at row
    rcases row with ⟨-, h⟩ | ⟨no, -⟩ | ⟨no, -⟩ | ⟨no, -⟩ | ⟨no, -⟩ | ⟨no, -⟩ | ⟨no, -⟩ | ⟨no, -⟩
    · exact h
    all_goals exact absurd no (by decide)
  refine ⟨c', _, ran, ?_⟩
  obtain ⟨x, r, saw, allowed, -, wrote⟩ := AdapterRecordProgram.recordProgram.customBase _ _ _ _ _ _ _ bounds ran
  rw [sees saw keys] at allowed wrote
  obtain rfl : reading = r := by
    obtain ⟨-, -, -, -, -, -, -, -, says⟩ := record_allowed
    obtain ⟨-, -, -, -, -, -, -, -, also_⟩ := allowed
    exact Except.ok.inj (says.symm.trans also_)
  have now := wrote.written _ (List.Mem.head _) empty rfl
  rw [TypedRecord.afterWrites_eq, apply_fast] at now
  exact now

/-! ### The crank -/

/-- What the program sees of the crank. -/
def crankSeen : Query.Inputs (Fin 4) :=
  seenBy (chainWith full) crankMetas [] crankIx pid fun i => [adapter, market, authority, core][i]

theorem crank_allowed (rest : List Query.TrailEntry) : Crankable { crankSeen with rest }
    ⟨(chainWith full).slot, (chainWith full).unixTimestamp⟩ ⟨100_000_000, 0, 0⟩ := by
  have all : Crankable crankSeen ⟨(chainWith full).slot, (chainWith full).unixTimestamp⟩ ⟨100_000_000, 0, 0⟩ := by
    constructor
    case authority =>
      change tryFindPda _ _ = some _
      decide +kernel
    all_goals decide +kernel
  exact ⟨all.funded, all.adapter, all.core, all.named, all.sameMarket, all.market, all.held, all.writable,
    all.authority, all.decided⟩

/-- The market's program takes every call and changes nothing. -/
theorem core_kept : OnlyOwnData core fun mem _ => some mem := by
  intro mem _ mem' is _ _
  cases is
  rfl

theorem crank_ran : ∃ c' calls, RanCalling crankAdapter (chainWith full) crankMetas [] crankIx pid c' calls := by
  have bounds := (fits full (.inr rfl)).2
  have count : 4 ≤ crankMetas.length := Nat.le_refl 4
  have saw := Saw.of_inputs (c := chainWith full) (sg := []) (ix := crankIx) (pid := pid) count
  rw [sees saw (rfl : _ = List.ofFn crankSeen.key)] at saw
  obtain ⟨c', made, step, -⟩ := AdapterCrankProgram.works dep rfl (calleeModel core fun mem _ => some mem) []
    (fun _ _ => none) (calleeModel_policy core_kept (by decide) (by decide) pid) unlinked_nil (chainWith full)
    crankMetas [] _ (fun _ listed => nomatch listed) bounds rfl (Nat.le_refl 1) count (by decide +kernel) _ _ saw
    (crank_allowed _) fun c₁ wrote => calleeModel_accepts core_kept (fun a listed => by
      rw [show c₁.acctOrEmpty a.1 = (chainWith full).acctOrEmpty a.1 from wrote.others a.1 List.not_mem_nil]
      have small : ∀ a ∈ asked market authority,
          ((chainWith full).acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide +kernel
      exact small a listed) fun mem _ _ => ⟨mem, rfl⟩
  obtain ⟨-, ⟨no, -⟩ | ⟨-, ran⟩ | ⟨no, -⟩⟩ := AdapterHistory.onlyThreeInstructions _ _ _ _ _ _ _ bounds
    step.ranCalling.2
  · exact absurd no (by decide)
  · exact ⟨c', _, ran⟩
  · exact absurd no (by decide)

/-- The premises of `CrankUsesRecord`. -/
theorem premises : Recorded recordCustomBase false FEED_CUSTOM (judged false (seeCustom 1)) ∧
    ∃ (c c' d d' : Chain) (ms ms' : List TxAccMeta) (sg sg' : List Pubkey) (ix ix' : ByteArray) (pid : Pubkey)
      (calls calls' : List CpiCall),
      AgaveTxBounds c ms sg ix ∧ RanCalling recordCustomBase c ms sg ix pid c' calls ∧
      AgaveTxBounds d ms' sg' ix' ∧ RanCalling crankAdapter d ms' sg' ix' pid d' calls' ∧
      ∃ adapter feed mkt auth prog rest rest', ms = adapter :: feed :: rest ∧
        ms' = adapter :: mkt :: auth :: prog :: rest' ∧ d.accts adapter.key = c'.accts adapter.key := by
  obtain ⟨c', calls, record, left⟩ := record_ran
  obtain ⟨d', calls', crank⟩ := crank_ran
  exact ⟨AdapterRecordProgram.recordProgram.customBase, chainWith empty, c', chainWith full, d', _, _, _, _, _, _, pid,
    calls, calls', (fits empty (.inl rfl)).1, record, (fits full (.inr rfl)).2, crank, ⟨adapter, true⟩, ⟨feed, false⟩,
    ⟨market, true⟩, ⟨authority, false⟩, ⟨core, false⟩, [], [], rfl, rfl, left.symm⟩

/-- What `LiveIsNewest` assumes holds together: a side that the program accepts as live now. -/
theorem liveSide : ∃ (s : Percolator.Oracle.Side) (pyth : Bool) (lim : Percolator.Oracle.CrankLimits)
    (now : Percolator.Oracle.Now), Audit.AdapterRecord.Sound s ∧ Audit.AdapterCrank.Good s pyth lim now ∧ s.id ≠ 0 := by
  refine ⟨⟨7, true, 7, 100, 1, 1000, 50⟩, true, ⟨60, 100, false, false, 100⟩, ⟨50, 1000⟩, ?_, ?_, by decide⟩
  · exact ⟨by decide, fun _ => ⟨rfl, by decide⟩⟩
  · exact ⟨rfl, rfl, by decide, ⟨by decide, by decide⟩, by decide⟩

#print axioms premises

end Percolator.Oracles.Proofs.AdapterExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterExample."
