import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.TransactionHandlerPda
import Percolator.Reward.Proofs.StartEpochChecks

/-!
# Percolator.Reward.Proofs.StartEpochRun

Op 1 `StartEpoch`: what a successful run of the dispatcher checked and wrote.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPubkeyQuery
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto LeanSVM.Verify.CallRecord
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.StartEpoch

theorem handle_eq (input : Ptr) : handleStartEpoch input =
    Handler.entryPda startAuthority startEpoch PErr.aliasedAccounts (input := input) := by
  unfold handleStartEpoch
  exact DslEvent.verifiedBody_eq _ _

theorem routed : Attempt.Routes Handlers.dispatch 1 (CheckedDispatch.exactly 6
    (Handler.entryPda startAuthority startEpoch PErr.aliasedAccounts)) := by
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
  have body : handleStartEpoch = Handler.entryPda startAuthority startEpoch PErr.aliasedAccounts :=
    funext handle_eq
  refine Eq.trans ?_ (show startEpochEntry ACC_MEM_LO st = _ by unfold startEpochEntry; rw [body]; try rfl)
  unfold Handlers.dispatch
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

/-! ### The handler is safe, and its checks read inside the accounts -/

theorem start_safe (signer : PdaSigner (Fin 6)) (now : UInt64) : (startEpoch signer now).toUpdateN.Safe := by
  refine (startEpoch signer now).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then
      { writable := true, owner := .program, minSize := Rec.Reward.size, exactSize := some Rec.Reward.size,
        tag := some (0, MAGIC_REWARD), errTag := PErr.invalidMagic }
    else
      { signer := true, writable := true, owner := .program, minSize := Rec.Epoch.size,
        exactSize := some Rec.Epoch.size, tag := some (0, 0), errTag := Err.accountAlreadyInitialized })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j, ne with
    | 0, 0, ne => exact absurd rfl ne
    | 0, 1, _ => exact Or.inl (List.Mem.head _)
    | 1, 0, _ => exact Or.inr (List.Mem.head _)
    | 1, 1, ne => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 =>
      simp only [startEpoch, startConfigWrites, Writes.putPubkey, Writes.putPubkeyWords, Writes.put, Writes.nil,
        HandlerContract.Contract.Fits, Fin.isValue, ↓reduceIte]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide
    | 1 =>
      simp only [startEpoch, startEpochWrites, Writes.putPubkey, Writes.putPubkeyWords, Writes.put, Writes.nil,
        HandlerContract.Contract.Fits]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide

theorem start_bounded (signer : PdaSigner (Fin 6)) (now : UInt64) : (startEpoch signer now).toUpdateN.Bounded := by
  refine (startEpoch signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [startEpoch, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  change startRead.bounded x
  svm_query_bounds [startRead, marketRead]
  all_goals first
    | (show LeanSVM.Verify.Query.Fits _ _ _ _
       apply fits_of_specs sat
       case mem => dsl_mem
       all_goals decide)
    -- The market's counter and status: read only when the first branch found the market ours and whole.
    | (rename_i seen alive
       split at seen
       · next whole =>
         rw [whole.2]
         decide
       · cases seen
         cases alive)
    -- Each later read adds two hypotheses.
    | (rename_i seen _ _ alive
       split at seen
       · next whole =>
         rw [whole.2]
         decide
       · cases seen
         cases alive)
    | (rename_i seen _ _ _ _ alive
       split at seen
       · next whole =>
         rw [whole.2]
         decide
       · cases seen
         cases alive)
    | (rename_i seen _ _ _ _ _ _ alive
       split at seen
       · next whole =>
         rw [whole.2]
         decide
       · cases seen
         cases alive)
    | skip

/-! ### The accounts of an attempt -/

theorem saw (d : Call) : Saw d.inputs d.c d.metas d.sg d.ix d.pid := by
  have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) d.enough
  exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩

theorem key_eq (d : Call) (i : Fin 6) :
    d.inputs.key i = (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)).key := by
  unfold Attempt.inputs
  rfl

theorem acct_eq (d : Call) (i : Fin 6) : d.inputs.acct i = d.c.acctOrEmpty (d.inputs.key i) := (saw d).acct i

theorem small (d : Call) (i : Fin 6) : (d.inputs.acct i).data.size < 2 ^ 64 := by
  rw [acct_eq, key_eq]
  exact d.small i

/-- The address search of the handler is the one of the promise: seeds `"rewc"` and the config, this program. -/
theorem search (d : Call) : startAuthority.canonical d.inputs = tryFindPda d.claimSeeds (pubkeyToBytes d.pid) := by
  have seeds : startAuthority.flatBytes d.inputs = d.claimSeeds := by
    have key : d.inputs.key Start.config = d.config.key := key_eq d 0
    simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, startAuthority, Query.Key.get, List.append_nil, key,
      Call.claimSeeds]
  have program : startAuthority.prog.get d.inputs = d.pid := (saw d).program
  unfold PdaSeeds.canonical
  rw [seeds, program]

theorem canonical (d : Call) (address : startAuthority.matchesPda d.inputs = true) :
    CanonicalBump d.claimSeeds d.pid d.authority.key (startAuthority.bump d.inputs) := by
  have found := (startAuthority.matchesPda_iff d.inputs).mp address
  rw [search] at found
  exact found

/-! ### What a successful run saw, checked and wrote -/

structure Ran (d : Call) (a : StartRead) (b : StartPlan) : Prop where
  count : d.metas.length = Start.count
  distinct : d.Distinct
  long : 1 ≤ d.ix.size
  sat : ∀ q ∈ (startEpoch (startAuthority.gate.signer d.inputs) d.c.slot).specs, q.2.Sat d.inputs q.1
  read : Checked d.inputs a
  readEval : startRead.eval d.inputs = .ok a
  priced : Priced a.held a.pending a.minBatch a.rate d.c.slot a.slots a.previous a.over b
  address : startAuthority.matchesPda d.inputs = true
  calls : d.calls = []
  wrote : Wrote d.c d.committed d.pid [(d.config.key, (startConfigWrites a b).words),
    (d.epoch.key, (startEpochWrites a d.c.slot b).words)]

theorem ran (d : Call) (ok : d.ok) : ∃ a b, Ran d a b := by
  obtain ⟨met, address⟩ := d.met_pda_routed startEpoch routed (fun _ => start_safe _ _) (fun _ => start_bounded _ _) ok
  obtain ⟨count, distinct, sat, a, b, read, computed⟩ := met
  have run := d.ran_routed routed ok
  obtain ⟨_, run⟩ := RanCalling.exactly d.fits run (by decide)
  have long : (1 : UInt64).toNat ≤ d.ix.size := d.opcode.1
  obtain ⟨_, v, new, seen, _, _, read', computed', _, calls, wrote⟩ :=
    Handler.ran_pda_no_call startEpoch (fun _ => start_safe _ _) (fun _ => start_bounded _ _) (fun _ _ _ _ => rfl)
      d.fits run
  have value : v = a := by
    have h := read'.symm.trans read
    cases h
    rfl
  subst value
  have plan : new = b := by
    have h := computed'.symm.trans computed
    cases h
    rfl
  subst plan
  refine ⟨v, new, ⟨count, distinct, long, sat, checked read (small d Start.market), read, priced computed, address,
    calls, wrote⟩⟩

end Percolator.Reward.Proofs.StartEpoch
