import Percolator.Audit.ExitStepCorollaries

/-!
# Percolator.Audit.ExitStepChain

One `ExitStepIff` instruction as one chain step (`percolator-lean#345`, `#351`), used to chain queue
instructions. Success comes from the `Enabled → ok` direction of the instance and the final state from its
exact commit, no handler run is assumed.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.ExitViewAuto

/-! ### 1. Reading the first commit -/

theorem words_lamports (k x : Pubkey) (fs : Contract.Words) (db : AccountDb) :
    ((Contract.words k fs).apply db x).lamports = (db x).lamports := by
  induction fs generalizing db with
  | nil => rfl
  | cons f fs ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    split
    all_goals simp_all

/-- On a funded transaction whose contract moves no lamports, every key of the committed chain reads as the
    working database. -/
theorem commit_view {K : Contract} {s : Scope} {c c₁ : Chain} (h : c₁.accts = K.commit s c)
    (funded : Funded c s.metas) (en : K.Enabled (fun _ _ => False) s c.acctOrEmpty)
    (lam : ∀ k, (K.apply c.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports) (k : Pubkey) :
    c₁.acctOrEmpty k = K.apply c.acctOrEmpty k := by
  have get : c₁.acctOrEmpty k = (match K.commit s c k with
      | some a => a
      | none => { key := k, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty, executable := false }) := by
    rw [← h]
    rfl
  cases wr : metaIsWritable s.metas k
  · rw [get, Contract.readOnly en wr]
    simp only [Contract.commit, wr, Bool.false_eq_true, ↓reduceIte]
    rfl
  · obtain ⟨m, hm, hk⟩ := List.any_eq_true.mp wr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have key : s.metas[i].key = k := beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ hk).1
    have ne : (c.acctOrEmpty k).lamports ≠ 0 := key ▸ funded ⟨i, hi⟩ (key.symm ▸ wr)
    rw [get]
    simp only [Contract.commit, wr, ↓reduceIte, lam, beq_iff_eq, ne]

/-! ### 2. One step -/

/-- The chain step that runs one transaction of `P`. -/
abbrev exitChainStep (pid : Pubkey) (P : ProgramDispatch) (isOffCurve : IsOffCurvePda)
    (isProgPda allowed : Pubkey → Prop) :=
  DslChainStep pid P.entrypoint P.cpiHandler isOffCurve isProgPda allowed

/-- **One `ExitStepIff` instruction as one chain step** (`B1.queue-chain`): enabled at `c`, the transaction
    `.tx ms sg ix` steps `c` to a state holding its exact commit in the same slot. -/
theorem exitStep_once {P : ProgramDispatch} {n : Nat} {op : UInt8}
    {Pre En : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (h : ExitStepIff P op (fun _ : Fin n => .distinct) Pre En none Eff)
    {c : Chain} {pid : Pubkey} {sg : List Pubkey} {ms : List TxAccMeta} {ix : ByteArray}
    {isOffCurve : IsOffCurvePda} {isProgPda allowed : Pubkey → Prop}
    (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k) (S : PrefixWithDup n (fun _ => .distinct) c ms sg ix pid)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = op)
    (pre : Pre (Query.inputs c ms sg ix pid (prefixIndex n S.lenLe)) ⟨pid, ms, sg⟩ c)
    (en : En (Query.inputs c ms sg ix pid (prefixIndex n S.lenLe)) ⟨pid, ms, sg⟩ c) :
    ∃ c₁, exitChainStep pid P isOffCurve isProgPda allowed c (.tx ms sg ix) c₁ ∧
      c₁.accts = Eff (Query.inputs c ms sg ix pid (prefixIndex n S.lenLe)) ⟨pid, ms, sg⟩ c ∧
      c₁.slot = c.slot := by
  have hIff := h.1 c pid ms sg ix S tag.1 tag.2 pre
  have hOk : P.ok c pid ms sg ix = true := hIff.1.mpr ⟨en, trivial⟩
  have hAccts := hIff.2.2.2 ⟨en, trivial⟩
  cases hEx : P.exec c pid ms sg ix with
  | err e t => simp [ProgramDispatch.ok, hEx, Contract.succeeded] at hOk
  | ok u sPost =>
    cases u
    have hRun : commitTx c ms sg sPost = P.run c pid ms sg ix := by
      simp [ProgramDispatch.run, hEx, commitStep]
    have hExSp : P.entrypoint ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid P.cpiHandler with
        stackSp := STACK_MEM_HI } = .ok () sPost := by
      rwa [serializeTxWithCpi_stackSp]
    exact ⟨commitTx c ms sg sPost, .dslTx c ms sg ix sPost hSign hExSp, hRun ▸ hAccts, rfl⟩

end Percolator.Audit
