import Percolator.Oracles.Audit.AdapterCrankProgram
import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.HandlerCpiValidate

/-! `Cranked` from `Handler.ran_call`. -/

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CallRecord LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPdaQuery
  Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.AdapterCrankProgram Percolator.Oracles.Audit.AdapterRecordProgram

/-- The call of `callAdapterUpdate`, as a declaration. -/
def updateCall : BoundCpiSpecExt (Fin 4) CrankState Update :=
  .signed (.field 0 Rec.Adapter.percProgOff) 3 184 24
    (fun _ _ u => IxBytes.u8 IxOp.updateOracle
      (IxBytes.u64 u.mark (IxBytes.u8 u.fundSign (IxBytes.u64 u.fund IxBytes.nil))))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 2 false true BoundEntries.nil))
    (fun s _ _ => { tag := TAG_ORAC_AUTH, seed1 := some (.account 0), bump := s.bump })

theorem after_eq (time _now : UInt64) (s : CrankState) (slot : UInt64) (u : Update) (p : Query.Cursor (Fin 4)) :
    (adapterCrankHandler time).after s slot u p = updateCall.toAfter s slot u p := rfl

theorem safe (time : UInt64) : (adapterCrankHandler time).toUpdateN.Safe := by
  refine (adapterCrankHandler time).toVerifiedHandlerN.safe (tSpecs := fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun _ _ _ _ _ _ _ _ _ i => i.elim0)

theorem bounded (time : UInt64) : (adapterCrankHandler time).toUpdateN.Bounded := by
  refine (adapterCrankHandler time).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [adapterCrankHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  have adapter := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  change crankStateRead.bounded x
  unfold crankStateRead sideQ
  svm_query_bounds [Nat.add_zero]
  all_goals first
    | exact adapter.fits (by decide) (by decide)
    | exact mkt.fits (by decide) (by decide)

theorem sized : Handler.WellSized updateCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_,
    fun _ h => by cases h⟩
  · change 18 ≤ 24
    decide
  · change 40 + 72 * 2 ≤ 184
    decide
  · change STACK_MEM_LO.toNat + 24 + 72 + 184 ≤ (STACK_MEM_HI - 40).toNat
    decide

theorem cranked : Cranked := by
  intro c c' ms sg ix pid calls bounds success
  have timed := Handler.untimed (fun now => adapterCrankHandler now.unixTime) bounds
    (show RanCalling (Handler.entryTimed (fun now => adapterCrankHandler now.unixTime)
      Handler.getClockNow PErr.aliasedAccounts) c ms sg ix pid c' calls from success)
  obtain ⟨count, s, u, saw, sat, inner, computed, _, called, wrote, _⟩ :=
    Handler.ran_call (fun _ => adapterCrankHandler c.unixTimestamp) (safe _) (bounded _) (spec := updateCall)
      (when_ := fun _ _ _ => true) sized (fun a slot new p => after_eq c.unixTimestamp slot a slot new p) bounds timed
  obtain ⟨made, one, is⟩ := called
  have adapter := sat _ (List.Mem.head _)
  have mkt := sat _ (List.Mem.tail _ (List.Mem.head _))
  refine ⟨_, u, made, saw, adapter.owner.trans saw.program, adapter.exactSize _ rfl, adapter.tag _ _ rfl, ?_⟩
  have decided : (decision ((trailingInputs c ms sg ix pid (prefixIndex 4 count) 4).acct 0).data
      ((trailingInputs c ms sg ix pid (prefixIndex 4 count) 4).acct 1).data ⟨c.slot, c.unixTimestamp⟩).eval =
        .ok u := by
    have h : crankStateRead.eval (trailingInputs c ms sg ix pid (prefixIndex 4 count) 4) = .ok s := inner
    unfold crankStateRead sideQ at h
    svm_query_ok [Nat.add_zero] at h
    rw [← computed]
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  have keys : ((trailingInputs c ms sg ix pid (prefixIndex 4 count) 4).key 3 =
        (Key.field 0 Rec.Adapter.percProgOff).get (trailingInputs c ms sg ix pid (prefixIndex 4 count) 4)) ∧
      ((trailingInputs c ms sg ix pid (prefixIndex 4 count) 4).key 1 =
        (Key.field 0 Rec.Adapter.marketOff).get (trailingInputs c ms sg ix pid (prefixIndex 4 count) 4)) ∧
      ((Key.field 1 Percolator.Rec.Market.dexOff).get (trailingInputs c ms sg ix pid (prefixIndex 4 count) 4) =
        (Key.field 0 Rec.Adapter.dexOff).get (trailingInputs c ms sg ix pid (prefixIndex 4 count) 4)) ∧
      wordAt ((trailingInputs c ms sg ix pid (prefixIndex 4 count) 4).acct 1).data Percolator.Rec.Market.marketIdOff =
        wordAt ((trailingInputs c ms sg ix pid (prefixIndex 4 count) 4).acct 0).data Rec.Adapter.marketIdOff := by
    have h : crankStateRead.eval (trailingInputs c ms sg ix pid (prefixIndex 4 count) 4) = .ok s := inner
    unfold crankStateRead at h
    svm_query_ok [Nat.add_zero] at h
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2.1, of_decide_eq_true h.2.2.1, h.2.2.2.1⟩
  exact ⟨keys.1, keys.2.1, keys.2.2.1, keys.2.2.2, mkt.owner, mkt.writable rfl, mkt.exactSize _ rfl, mkt.tag _ _ rfl,
    decided, one, is, wrote⟩

theorem signsOnlyAsItself : SignsOnlyAsItself := by
  intro c c' ms sg ix pid calls bounds success
  have timed := Handler.untimed (fun now => adapterCrankHandler now.unixTime) bounds
    (show RanCalling (Handler.entryTimed (fun now => adapterCrankHandler now.unixTime)
      Handler.getClockNow PErr.aliasedAccounts) c ms sg ix pid c' calls from success)
  obtain ⟨count, s, _, saw, _, inner, _⟩ :=
    Handler.ran_call (fun _ => adapterCrankHandler c.unixTimestamp) (safe _) (bounded _) (spec := updateCall)
      (when_ := fun _ _ _ => true) sized (fun a slot new p => after_eq c.unixTimestamp slot a slot new p) bounds timed
  obtain ⟨_, s', _, inner', _, signs⟩ :=
    Handler.ran_call_signers (fun _ => adapterCrankHandler c.unixTimestamp) (safe _) (bounded _) (spec := updateCall)
      (when_ := fun _ _ _ => true) sized (fun a slot new p => after_eq c.unixTimestamp slot a slot new p) rfl
      (j := 0) (tag := TAG_ORAC_AUTH) (bump := fun a _ _ => a.bump) (fun _ _ _ => rfl) bounds timed
  obtain rfl : s = s' := Except.ok.inj (inner.symm.trans inner')
  have stored : s.bump = byteArrayRead ((trailingInputs c ms sg ix pid (prefixIndex 4 count) 4).acct 0).data
      Rec.Adapter.pdaBumpOff.toNat := by
    have h : crankStateRead.eval (trailingInputs c ms sg ix pid (prefixIndex 4 count) 4) = .ok s := inner
    unfold crankStateRead sideQ at h
    svm_query_ok [Nat.add_zero] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  refine ⟨_, saw, fun made listed key writable signed => ?_⟩
  have who := signs made listed key writable signed
  rw [stored] at who
  exact who

theorem sidesStored : SidesStored := by
  intro quote a r slot size new
  have long : a.data.size = 472 := size
  have flag : ∀ b : Bool, ((if b = true then (1 : UInt64) else 0) != 0) = b := by decide
  cases quote
  all_goals
    simp only [new, afterWrites, written, Writes.put, Writes.nil, Contract.words,
      Contract.apply, ↓reduceIte, sideOf, wordAt, sideAt, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Rec.Adapter.baseSeenOff, Rec.Adapter.quoteSeenOff, Rec.Adapter.averageOff, Rec.Adapter.movedAtOff, SideOff.seen,
          SideOff.live, SideOff.id,
      SideOff.price, SideOff.conf, SideOff.time, SideOff.lookedAt, Rec.Adapter.averageOff, UInt64.reduceAdd,
      UInt64.reduceToNat]
    constructor
    all_goals
      simp (disch := ((try simp only [HandlerContract.patch_size]); omega)) only
        [LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint,
         Contract.byteArrayReadU64_patch_u64, flag]

theorem crankUsesRecord : CrankUsesRecord := by
  intro entry quote format read recorded c c' d d' ms ms' sg sg' ix ix' pid calls calls' bounds ran bounds' ran'
    adapter feed mkt auth prog rest rest' shape shape' same
  obtain ⟨x, r, saw, allowed, _, wrote⟩ := recorded c c' ms sg ix pid calls bounds ran
  obtain ⟨y, u, made, saw', _, _, _, _, _, _, _, _, _, _, _, decided, one, is,
      _⟩ := cranked d d' ms' sg' ix' pid calls' bounds' ran'
  subst shape shape'
  have first : x.key 0 = adapter.key := by
    have keys := saw.keys
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.ofFn_succ, List.ofFn_zero,
      List.cons.injEq] at keys
    exact keys.1.symm
  have keys' := saw'.keys
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.ofFn_succ, List.ofFn_zero,
    List.cons.injEq] at keys'
  obtain ⟨k0, k1, k2, k3, _⟩ := keys'
  have size : UInt64.ofNat (x.acct 0).data.size = Rec.Adapter.size := allowed.2.2.1
  have found : c.accts adapter.key = some (x.acct 0) := by
    have acct : x.acct 0 = c.acctOrEmpty adapter.key := by rw [saw.acct 0, first]
    cases get : c.accts adapter.key with
    | none =>
      have empty : x.acct 0 = c.acctOrEmpty adapter.key := acct
      rw [empty] at size
      simp only [Chain.acctOrEmpty, get] at size
      exact absurd size (by decide)
    | some a => rw [acct]; simp [Chain.acctOrEmpty, get]
  have after := wrote.written _ (List.mem_singleton.mpr rfl) (x.acct 0) (first ▸ found)
  rw [first] at after
  have now : (y.acct 0).data = afterWrites (x.acct 0) (written quote (x.acct 0).data r c.slot).words := by
    rw [saw'.acct 0, show y.key 0 = adapter.key from k0.symm]
    simp only [Chain.acctOrEmpty, same, after]
  have market : y.acct 1 = d.acctOrEmpty mkt.key := by rw [saw'.acct 1, show y.key 1 = mkt.key from k1.symm]
  rw [now, market] at decided
  rw [show y.key 3 = prog.key from k3.symm, show y.key 1 = mkt.key from k1.symm,
    show y.key 2 = auth.key from k2.symm] at is
  exact ⟨x, r, x.acct 0, u, made, saw, allowed, found, decided, one, is⟩

end Percolator.Oracles.Proofs.AdapterCrankProgram
