import Percolator.Verify.Ripsolve.Leaves
import Percolator.Audit.ExitStep
/-! Proof tool, not part of any promise. `step_from NAME (by ripsolve)` proves an op's `ExitStepIff` from the tree that `#read_handler NAME`
read: at every leaf the checks passed on the way decide `Enabled` and give the values in `Effect`. -/
namespace Ripsolve.Any
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto Percolator.Audit

/-- `T` succeeds exactly when `En`, and then writes `W`. -/
def Rule {n : Nat} (En : Prop) (W : List (Wr n)) : Res n → Prop
  | .err _ => ¬ En
  | .done ws => En ∧ ws = W.reverse
  | .call .. => False
theorem rule_ite {n : Nat} {En : Prop} {W : List (Wr n)} {C : Prop} [Decidable C] {A B : Res n} (a : C → Rule En W A) (b : ¬ C → Rule En W B) :
    Rule En W (if C then A else B) := by
  split
  · exact a ‹_›
  · exact b ‹_›
theorem wr_congr {n : Nat} {i : Fin n} {o : Nat} {v w : UInt64} {ws vs : List (Wr n)} (h : v = w) (t : ws = vs) :
    (⟨i, o, u64ToLeBytes v⟩ :: ws : List (Wr n)) = ⟨i, o, u64ToLeBytes w⟩ :: vs := by rw [h, t]

theorem ran {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    {S : StrictInput.Prefix n c ms sg ix pid} {hl : n ≤ ms.length} {prog : Ptr → SolanaM Unit} {T : Res n} {En : Prop} {W : List (Wr n)}
    (sim : Sim S hl (prog ACC_MEM_LO (S.slots.sPreCpi defaultCpiHandler)) T) (h : Rule En W T) :
    (Contract.succeeded (prog ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = true ↔ En) ∧
    (En → (executeChainTxn c pid prog ms sg ix).accts = (con (inp c ms sg ix pid hl) W.reverse).commit ⟨pid, ms, sg⟩ c) ∧
    (¬ En → (executeChainTxn c pid prog ms sg ix).accts = c.accts) := by
  have d := tx_does sim
  cases T with
  | err e =>
    obtain ⟨t, r⟩ := sim
    change prog ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = _ at r
    rw [r]; exact ⟨⟨nofun, fun e => absurd e h⟩, fun e => absurd e h, fun _ => d.2⟩
  | done ws =>
    obtain ⟨t, room, r, -⟩ := sim
    change prog ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = _ at r
    rw [r]; exact ⟨⟨fun _ => h.1, fun _ => rfl⟩, fun _ => h.2 ▸ d.2.2, fun e => absurd h.1 e⟩
  | call => exact h.elim

theorem wide_ix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (b : AgaveTxBounds c ms sg ix) : (UInt64.ofNat ix.size).toNat = ix.size := by
  have := b.2.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem wide_data {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (b : AgaveTxBounds c ms sg ix) {i : Nat} (h : i < ms.length) :
    (UInt64.ofNat (c.acctOrEmpty (keyAt ms i h)).data.size).toNat = (c.acctOrEmpty (keyAt ms i h)).data.size := by
  have := b.2.1 ms[i] (List.getElem_mem h)
  change (c.acctOrEmpty (keyAt ms i h)).data.size + _ < _ at this
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) this)]

/-- The generic statement, from what the reader proves (`reads`, `refuses`) and the rule at every leaf. -/
theorem step_of {n : Nat} {prog : Ptr → SolanaM Unit} {op : UInt8} {En : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {W : Query.Inputs (Fin n) → Chain → List (Wr n)}
    (T : Chain → (ms : List TxAccMeta) → List Pubkey → ByteArray → Pubkey → n ≤ ms.length → Res n)
    (reads : ∀ c ms sg ix pid hl (S : StrictInput.Prefix n c ms sg ix pid) (cpi : VerifyCpiHandler), byteArrayRead ix 0 = op →
      Sim S hl (prog ACC_MEM_LO (S.slots.sPreCpi cpi)) (T c ms sg ix pid hl))
    (refuses : ∀ c ms sg ix pid (_ : AgaveTxBounds c ms sg ix) (cpi : VerifyCpiHandler), byteArrayRead ix 0 = op →
      (ms.length < n ∨ n ≤ ms.length ∧ StrictInput.Aliased n ms) → ∃ e t, prog ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .err e t)
    (rule : ∀ c ms sg ix pid (hl : n ≤ ms.length), AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
      Rule (En (inp c ms sg ix pid hl) ⟨pid, ms, sg⟩ c) (W (inp c ms sg ix pid hl) c) (T c ms sg ix pid hl)) :
    ExitStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) (fun _ _ _ => True) En none (Writes W) := by
  have run : ∀ c pid ms sg ix, ProgramDispatch.run ⟨prog, defaultCpiHandler⟩ c pid ms sg ix = executeChainTxn c pid prog ms sg ix := fun c pid ms sg ix => by
    simp only [ProgramDispatch.run, ProgramDispatch.exec, serializeTxWithCpi_default]; rfl
  have no : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → byteArrayRead ix 0 = op → (ms.length < n ∨ n ≤ ms.length ∧ StrictInput.Aliased n ms) →
      ProgramDispatch.ok ⟨prog, defaultCpiHandler⟩ c pid ms sg ix = false ∧ (ProgramDispatch.run ⟨prog, defaultCpiHandler⟩ c pid ms sg ix).accts = c.accts := by
    intro c pid ms sg ix b o h
    obtain ⟨e, t, r⟩ := refuses c ms sg ix pid b defaultCpiHandler o h
    simp only [ProgramDispatch.ok, ProgramDispatch.run, ProgramDispatch.exec, r]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, fun c pid ms sg ix b _ o d => no _ _ _ _ _ b o (.inr (dupViolates_iff_aliased_distinct.mp d)), fun c pid ms sg ix b _ o s => no _ _ _ _ _ b o (.inl s)⟩
  intro c pid ms sg ix S pos o idx x s _
  have m := ran (reads c ms sg ix pid S.lenLe S.toStrict defaultCpiHandler o) (rule c ms sg ix pid S.lenLe S.bounds pos o)
  simp only [SplPre, and_true, run]
  refine ⟨m.1, ?_, m.2.2, m.2.1⟩
  rw [Bool.eq_false_iff]; exact not_congr m.1

namespace Follow
open Lean Meta Elab Term Ripsolve.Any.Read

/-- `[a, b, …]` -/
partial def items (e : Expr) : Option (List Expr) :=
  match e.getAppFnArgs with
  | (``List.nil, _) => some []
  | (``List.cons, #[_, a, l]) => (a :: ·) <$> items l
  | _ => none

def num (e : Expr) : MetaM (Option Nat) := do return (← withTransparency .all (whnf e)).rawNatLit?

partial def walkRule (R T : Expr) (facts : List (Expr × Expr)) (k : List (Expr × Expr) → Expr → Expr → MetaM Expr) : MetaM Expr := do
  match T.getAppFnArgs with
  | (``ite, #[_, C, i, A, B]) =>
    let side (C A : Expr) := withLocalDeclD `h C fun h => do mkLambdaFVars #[h] (← walkRule R A (facts ++ [(C, h)]) k)
    let #[n, En, W] := R.getAppArgs | throwError "rule"
    mkAppOptM ``rule_ite #[n, En, W, C, i, A, B, ← side C A, ← side (mkApp (Lean.mkConst ``Not) C) B]
  | _ => k facts T (.app R T)

/-- What the leaves need to know about the transaction. -/
def setup (c ms sg ix pid hl op after : Expr) (n : Nat) (b : Expr) : MetaM Ctx := do
  let thms ← (simpNames ++ [``u32_eq, ``ite_prop, ``dat_size]).foldlM (fun (s : SimpTheorems) n => s.addConst n) {}
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let keys ← (Array.range n).mapM fun i => do
    let lt ← mkAppM ``Nat.lt_of_lt_of_le #[mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit (i + 1)) (mkRawNatLit n) rflTrue, hl]
    let lt ← mkExpectedTypeHint lt (← mkAppM ``LT.lt #[mkNatLit i, ← mkAppM ``List.length #[ms]])
    mkAppM ``keyAt #[ms, mkNatLit i, lt]
  let wide ← ((← mkAppM ``wide_ix #[b]) :: (← keys.toList.mapM fun k => mkAppM ``wide_data #[b, k.appArg!])).toArray.mapM fun h => do
    return ((← inferType h).getArg! 1 |>.appArg!, h)
  return { c, ms, sg, ix, pid, S := op, hl, n, after, keys, simp := ctx, procs := #[← Simp.getSimprocs], seen := ← IO.mkRef {}, wide }

/-- Everything of `step_of` but the leaves, which `finish` gets with the tree, `Enabled`, `Effect` and the transaction (c ms sg ix pid hl). -/
def stepWith (nm : Ident) (expected : Expr) (finish : Array Expr → Ctx → Expr → Expr → Expr → Array (Leaf × Expr) → TermElabM Unit) : TermElabM Expr := do
    let tree ← realizeGlobalConstNoOverload (mkIdent (nm.getId ++ `tree))
    let refuses := Lean.mkConst (tree.getPrefix ++ `refuses)
    let expected ← instantiateMVars expected
    let T0 := Lean.mkConst tree
    let part ← elabTermEnsuringType (← `(step_of $(mkIdent tree) $(mkIdent (tree.getPrefix ++ `reads)) $(mkIdent refuses.constName!) ?rule)) expected
    synthesizeSyntheticMVarsNoPostponing
    let some rule := (← getMVarsNoDelayed part)[0]? | throwError "step"
    let ruleT ← instantiateMVars (← rule.getType)
    let leaves : IO.Ref (Array (Leaf × Expr)) ← IO.mkRef #[]
    let pf ← forallTelescope ruleT fun xs G => do
      let #[c, ms, sg, ix, pid, hl, b, pos, op] := xs | throwError "rule"
      let R := G.appFn!
      let #[nE, En, W] := R.getAppArgs | throwError "rule"
      let some n ← lit? nE | throwError "account count"
      let some T ← unfoldDefinition? (mkAppN T0 #[c, ms, sg, ix, pid, hl]) | throwError "tree"
      let En' ← Flat.openAll {} En.headBeta
      let W' ← Flat.openAll {} W.headBeta
      withLocalDeclD `after (Lean.mkConst ``Chain) fun after => do
      let x ← setup c ms sg ix pid hl op after n b
      let ns ← IO.mkRef {}
      let prem ← [pos, op].mapM fun h => return (← inferType h, h)
      let none_ ← mkAppOptM ``List.nil #[← mkAppM ``Wr #[mkNatLit n]]
      let close (facts : List (Expr × Expr)) (g : Expr) : MetaM Expr := do
        match ← leaf x ns facts g with
        | .inr p => return p
        | .inl l => hole leaves l
      let body ← walkRule R T prem fun facts L want => do
        match L.getAppFnArgs with
        | (``Res.err, _) => mkExpectedTypeHint (← close facts (mkApp (Lean.mkConst ``Not) En')) want
        | (``Res.done, #[_, ws]) =>
          let some mine := items ws | throwError "writes"
          let some spec := items W' | throwError "the written fields must be a plain list:{indentExpr W'}"
          let order : MetaM Unit := throwError "Effect must list the fields that the handler writes, in its order"
          if mine.length != spec.length then order
          let mut eqs := []
          for (a, b) in mine.zip spec.reverse do
            let #[_, i, o, v] := a.getAppArgs | throwError "write"
            let #[_, j, q, w] := (← whnf b).getAppArgs | throwError "write"
            unless (← isDefEq i j) && (← num o) == (← num q) do order
            let (``u64ToLeBytes, #[v]) := v.getAppFnArgs | throwError "only 8-byte fields are supported"
            let (``u64ToLeBytes, #[w]) := w.getAppFnArgs | throwError "only 8-byte fields are supported"
            eqs := (i, o, v, w) :: eqs
          let goal ← eqs.foldlM (init := Lean.mkConst ``True) fun E (_, _, v, w) => return mkAnd (← mkEq v w) E
          let p ← close facts (mkAnd En' goal)
          let mut q ← mkAppM ``And.right #[p]
          let mut hs := []
          for _ in eqs do
            hs := (← mkAppM ``And.left #[q]) :: hs
            q ← mkAppM ``And.right #[q]
          let mut l ← mkEqRefl none_
          for ((i, o, v, w), h) in eqs.zip hs do
            l ← mkAppOptM ``wr_congr #[mkNatLit n, i, o, v, w, none, none, h, l]
          mkExpectedTypeHint (← mkAppM ``And.intro #[← mkAppM ``And.left #[p], l]) want
        | _ => throwError "this tree stops at a call"
      finish xs x T En W (← leaves.get)
      mkLambdaFVars xs (← instantiateMVars body)
    rule.assign pf
    instantiateMVars part

syntax "step_from " ident term:max : term
elab_rules : term <= expected
  | `(step_from $nm:ident $t:term) => stepWith nm expected fun _ _ _ _ _ leaves => solveAll leaves t

/-- `Enabled` at a concrete state, computed by the kernel. Named conditions without a decision procedure are opened first. -/
elab "check_enabled" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal
  let t ← Meta.transform (← instantiateMVars (← g.getType)) (pre := fun e => do
    let e := e.headBeta
    if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v)
    if e.getAppFn.isConst && !e.hasLooseBVars then
      if ← isProp e then if (← synthInstance? (.app (mkConst ``Decidable) e)).isNone then if let some e' ← unfoldDefinition? e then return .visit e'
    return .continue)
  Tactic.replaceMainGoal [← g.change t]
  Tactic.evalTactic (← `(tactic| decide +kernel))
end Follow

/-- So the op does succeed on some transaction. -/
theorem can_run {n : Nat} {prog : Ptr → SolanaM Unit} {op : UInt8} {En : Query.Inputs (Fin n) → Scope → Chain → Prop} {Eff}
    (h : ExitStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) (fun _ _ _ => True) En none Eff) (w : Can op En) :
    ∃ c pid ms sg ix, ProgramDispatch.ok ⟨prog, defaultCpiHandler⟩ c pid ms sg ix = true := by
  obtain ⟨c, pid, ms, sg, ix, hl, S, pos, o, e⟩ := w
  exact ⟨c, pid, ms, sg, ix, (h.1 c pid ms sg ix (.ofStrict S hl) pos o trivial).1.mpr ⟨e, trivial⟩⟩
end Ripsolve.Any
