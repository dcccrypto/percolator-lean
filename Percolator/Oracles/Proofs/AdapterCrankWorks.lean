import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.TransactionHandlerCall
import Percolator.Oracle.Impl.Adapter
import Percolator.Oracles.Audit.AdapterInit
import Percolator.Oracles.Proofs.AdapterCrankProgram

/-!
# Percolator.Oracles.Proofs.AdapterCrankWorks

A crankable adapter can be cranked (`Handler.works_call_seeds`).
-/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CallRecord LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto LeanSVM.Verify.DslPdaQuery
open Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.AdapterCrankProgram Percolator.Oracles.Audit.AdapterRecordProgram

theorem routedCrank : Attempt.Routes Adapter.dispatch 1 crankAdapter := by
  intro c ms sg ix pid st bounds same nonEmpty op
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have long : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (UInt64.ofNat ix.size).toNat = ix.size from b.ixSlice_len_toNat]
    exact nonEmpty)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 1 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 nonEmpty
    rw [op] at h
    exact (congrFun same _).trans h
  unfold Adapter.dispatch
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

/-- The read of a crankable adapter succeeds. -/
theorem read_ok {x : Query.Inputs (Fin 4)} {now : Now} {u : Update} (ok : Crankable x now u) :
    ∃ s : CrankState, (crankStateRead (l := 1)).eval x = .ok s := by
  unfold crankStateRead sideQ
  simp only [Query.query_bind, Query.query_pure, Query.check_ok, Query.same, Query.byte, Query.word,
    Query.key_account, Query.key_field, Except.ok.injEq, exists_eq_left', exists_and_left, decide_eq_true_eq]
  exact ⟨ok.core, ok.named, ok.sameMarket.1, beq_iff_eq.mpr ok.sameMarket.2, _, default, default, default, default, rfl⟩

/-- What was read gives the decision on the account bytes, and the stored bump. -/
theorem read_plan {x : Query.Inputs (Fin 4)} {s : CrankState} (now : Now)
    (done : (crankStateRead (l := 1)).eval x = .ok s) :
    (s.plan now).eval = (decision (x.acct 0).data (x.acct 1).data now).eval ∧
      s.bump = byteArrayRead (x.acct 0).data Rec.Adapter.pdaBumpOff.toNat := by
  unfold crankStateRead sideQ at done
  svm_query_ok [Nat.add_zero] at done
  obtain ⟨_, _, _, _, rfl⟩ := done
  exact ⟨rfl, rfl⟩

/-- `Crankable` reads the keys, the accounts, the writable flags and the program only. -/
theorem Crankable.same {x y : Query.Inputs (Fin 4)} {now : Now} {u : Update} (ok : Crankable x now u)
    (keys : y.key = x.key) (accts : y.acct = x.acct) (flags : y.writable = x.writable) (pid : y.pid = x.pid) :
    Crankable y now u := by
  obtain ⟨key, acct, writable, signer, ix, program, rest⟩ := x
  obtain ⟨key', acct', writable', signer', ix', program', rest'⟩ := y
  dsimp only at keys accts flags pid
  subst keys accts flags pid
  exact ⟨ok.funded, ok.adapter, ok.core, ok.named, ok.sameMarket, ok.market, ok.held, ok.writable, ok.authority,
    ok.decided⟩

theorem works : Works := by
  intro d at_ cpi linked returns policy unlinked c ms sg ix signed bounds op long count unique x₀ u saw₀ ok₀ accepts₀
  let x := trailingInputs c ms sg ix d.progId (prefixIndex 4 count) 4
  have saw : Saw x c ms sg ix d.progId := by
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := d.progId) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys : x.key = x₀.key := funext fun i => by
    have listed := saw.keys.symm.trans saw₀.keys
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at listed
    obtain ⟨zero, one, two, three, -⟩ := listed
    match i with
    | 0 => exact zero
    | 1 => exact one
    | 2 => exact two
    | 3 => exact three
  have ok : Crankable x ⟨c.slot, c.unixTimestamp⟩ u :=
    Crankable.same ok₀ keys (funext fun i => by rw [saw.acct i, saw₀.acct i, keys])
      (funext fun i => by rw [saw.writable i, saw₀.writable i, keys]) (saw.program.trans saw₀.program.symm)
  have accepts : ∀ c₁, Wrote c c₁ d.progId [] → LeanSVM.Verify.Accepts cpi (x.key 3) (callData u)
      [(x.key 1, true, false), (x.key 2, false, true)] c₁ := by
    rw [keys]
    exact accepts₀
  rw [← keys]
  obtain ⟨s, readRun⟩ := read_ok ok
  obtain ⟨plan, bump⟩ := read_plan ⟨c.slot, c.unixTimestamp⟩ readRun
  have sat : ∀ p ∈ (adapterCrankHandler c.unixTimestamp).specs, p.2.Sat x p.1 := by
    intro p hp
    simp only [adapterCrankHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    have adapterSize : UInt64.ofNat (x.acct 0).data.size = Rec.Adapter.size := by
      rw [ok.adapter.2.1, UInt64.ofNat_toNat]
    have marketSize : UInt64.ofNat (x.acct 1).data.size = Percolator.Rec.Market.size := by
      rw [ok.market.2.1, UInt64.ofNat_toNat]
    rcases hp with rfl | rfl
    · refine ⟨fun h => (nomatch h), fun h => (nomatch h), ok.adapter.1, fun _ => ?_, fun _ _ h => (nomatch h),
        fun off expected h => ?_, fun _ => ok.funded, fun n h => ?_⟩
      · rw [adapterSize]
        exact UInt64.le_refl _
      · cases h
        exact ok.adapter.2.2
      · cases h
        exact adapterSize
    · refine ⟨fun _ => ok.writable.1, fun h => (nomatch h), ok.market.1, fun _ => ?_, fun _ _ h => (nomatch h),
        fun off expected h => ?_, fun _ => ok.held, fun n h => ?_⟩
      · rw [marketSize]
        exact UInt64.le_refl _
      · cases h
        exact ok.market.2.2
      · cases h
        exact marketSize
  have entries : (updateCall.entries s c.slot u).list = [(1, true, false), (2, false, true)] := rfl
  have address : pdaMatchesBytes (keySeeds TAG_ORAC_AUTH (x.key 0) s.bump) d.progId (x.key 2) = true := by
    have found := tryFindPda_some_spec _ _ ok.authority
    rw [show x.pid = d.progId from saw.program] at found
    obtain ⟨-, -, digest, -, offCurve, -⟩ := found
    rw [bump, pdaMatchesBytes_eq_true_iff]
    refine ⟨?_, offCurve⟩
    rw [digest]
    simp [keySeeds, flattenSeedBytes, Percolator.Oracles.Audit.AdapterInit.seeds]
  have different : x.key 1 ≠ x.key 2 := fun same => by
    have keys := saw.keys
    rw [keys] at unique
    simp only [List.ofFn_succ, List.ofFn_zero] at unique
    exact (List.nodup_cons.mp (List.nodup_cons.mp unique).2).1 (List.mem_cons.mpr (Or.inl same))
  obtain ⟨calls, c', -, called, kept, post, ran, sameCalls, commit⟩ := Handler.works_call_seeds
    (fun _ => adapterCrankHandler c.unixTimestamp) (safe _) (bounded _) (spec := updateCall)
    (when_ := fun _ _ _ => true) sized (fun a slot new p => after_eq c.unixTimestamp slot a slot new p)
    (signs := [x.key 2])
    { progId := d.progId, entrypoint := Handler.entry (fun _ => adapterCrankHandler c.unixTimestamp) getClockSlot
        PErr.aliasedAccounts, isOffCurve := d.isOffCurve, isProgPda := d.isProgPda, userSigns := d.userSigns,
      pdaSigns := d.pdaSigns }
    (dupErr := PErr.aliasedAccounts) (ms := ms) (sg := sg) (ix := ix) (c := c) policy unlinked rfl signed
    bounds count unique long sat (fun _ hp => (nomatch hp)) readRun (plan.trans ok.decided)
    (fun _ => ⟨0, x.key 2, rfl, rfl, rfl, address⟩)
    (fun _ =>
      { program := ok.core
        different := by
          rw [entries]
          exact List.nodup_cons.mpr ⟨fun h => different (List.mem_singleton.mp h),
            List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
        writable := fun e member writes => by
          rw [entries] at member
          rcases List.mem_cons.mp member with rfl | member
          · exact ok.writable
          rw [List.mem_singleton.mp member] at writes
          exact nomatch writes
        signed := fun e member signs => by
          rw [entries] at member
          rcases List.mem_cons.mp member with rfl | member
          · exact nomatch signs
          rw [List.mem_singleton.mp member]
          exact List.mem_append_left _ (List.mem_singleton.mpr rfl) })
    (fun _ c₁ wrote => by
      rw [show updateCall.target.eval x = x.key 3 from ok.core.symm]
      exact accepts c₁ wrote)
    (by
      change Query.Fits x 0 Rec.Adapter.percProgOff 32
      unfold Query.Fits
      rw [ok.adapter.2.1]
      decide) (fun i => i.elim0)
  obtain ⟨made, one, is⟩ := called
  have entry_ : crankAdapter ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) = .ok () post := by
    change Handler.entryTimed (fun now => adapterCrankHandler now.unixTime) Handler.getClockNow
      PErr.aliasedAccounts ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) = _
    rw [Handler.entryTimed_start (fun now => adapterCrankHandler now.unixTime) PErr.aliasedAccounts cpi linked
      returns bounds count unique]
    exact ran
  have whole : d.entrypoint ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) = .ok () post := by
    rw [at_, routedCrank c ms sg ix d.progId (Handler.start c ms sg ix d.progId cpi linked returns) bounds rfl
      (by omega) op]
    exact entry_
  refine ⟨c', made, ?_, is, kept⟩
  rw [commit, ← one, ← sameCalls]
  exact .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed bounds unlinked whole rfl

#print axioms works

end Percolator.Oracles.Proofs.AdapterCrankProgram
