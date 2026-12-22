import Percolator.Verify.Ripsolve.Reader
import Percolator.Verify.Ripsolve
/-! Proof tool, not part of any promise. From the statement at one leaf of a handler's tree to a statement about plain numbers:
the checks passed on the way are its premises, key equalities are used up, and what is not arithmetic gets a name. -/
namespace Ripsolve.Any
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto

theorem eq_turn {α : Type} (a b : α) : (a = b) = (b = a) := propext ⟨Eq.symm, Eq.symm⟩
def keyAt (ms : List TxAccMeta) (i : Nat) (h : i < ms.length) : Pubkey := ms[i].key
theorem u32_eq (a b : UInt32) : (a = b) = (a.toNat = b.toNat) := propext UInt32.toNat_inj.symm
theorem ite_prop (c : Prop) [Decidable c] (a b : Prop) : (if c then a else b) = ((c → a) ∧ (¬ c → b)) := by split <;> simp [*]
theorem ite_cases {α : Type} (c : Prop) [Decidable c] (a b : α) : (c → (if c then a else b) = a) ∧ (¬ c → (if c then a else b) = b) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
theorem dec_eq (P : Prop) [Decidable P] : (decide P = true) = P := propext decide_eq_true_iff

namespace Follow
open Lean Meta Elab Term Ripsolve.Any.Read

structure Names where
  vals : Array (Expr × Expr × Name × Expr) := #[]   -- term, variable, name, type
  props : Array (Expr × Expr × Name) := #[]

structure Ctx where
  c : Expr
  ms : Expr
  sg : Expr
  ix : Expr
  pid : Expr
  S : Expr
  hl : Expr
  n : Nat
  /-- the chain after the transaction -/
  after : Expr
  keys : Array Expr
  simp : Simp.Context
  procs : Simp.SimprocsArray
  /-- names given so far, shared by all leaves -/
  seen : IO.Ref Names
  /-- `UInt64.ofNat k` and the proof that it did not wrap -/
  wide : Array (Expr × Expr) := #[]

def reads : List Name := [``byteArrayRead, ``byteArrayReadU32, ``byteArrayReadU64, ``byteArrayReadPubkey]

/-- One spelling for keys, accounts, rights and offsets. Only unfolding, so Lean sees the same term. -/
def plain (x : Ctx) (e : Expr) : MetaM Expr := do
  let key (i : Expr) : MetaM (Option Expr) := do return (← lit? (← mkAppM ``Fin.val #[i])).bind fun k => x.keys[k]?
  Core.betaReduce (← Meta.transform e (post := fun e => do
    match e.getAppFnArgs with
    | (``Query.Inputs.key, #[_, _, i]) => if let some k ← key i then return .done k
    | (``Query.Inputs.acct, #[_, _, i]) => if let some k ← key i then return .done (← mkAppM ``Chain.acctOrEmpty #[x.c, k])
    | (``Query.Inputs.signer, #[_, _, i]) => if let some k ← key i then return .done (← mkDecide (← mkAppM ``Membership.mem #[x.sg, k]))
    | (``Query.Inputs.writable, #[_, _, i]) => if let some k ← key i then return .done (← mkAppM ``metaIsWritable #[x.ms, k])
    | (``Query.Inputs.pid, #[_, _]) => return .done x.pid
    | (``Query.Inputs.ix, #[_, _]) => return .done x.ix
    | (``TxAccMeta.key, #[m]) =>
      if let (``GetElem.getElem, #[_, _, _, _, _, l, i, _]) := m.getAppFnArgs then
        if l == x.ms then if let some k ← lit? i then if let some k := x.keys[k]? then return .done k
    | (f, #[d, o]) => if reads.contains f && !o.isRawNatLit then if let some k ← lit? o then return .done (mkApp2 e.getAppFn d (mkRawNatLit k))
    | _ => pure ()
    return .continue))

/-- A statement and its proof, in the plain spelling and simplified. -/
def tidy (x : Ctx) (P pf : Expr) : MetaM (Expr × Expr) := do
  let P' ← Flat.openAll {} (← plain x P)
  let (r, _) ← Meta.simp P' x.simp x.procs
  return (r.expr, ← mkAppM ``Eq.mp #[← mkExpectedTypeHint (← r.getProof) (← mkEq P r.expr), pf])
partial def split (P pf : Expr) : MetaM (List (Expr × Expr)) := do
  match P.getAppFnArgs with
  | (``And, #[a, b]) => return (← split a (← mkAppM ``And.left #[pf])) ++ (← split b (← mkAppM ``And.right #[pf]))
  | (``True, _) => return []
  | _ => return [(P, pf)]

/-- `e` with `a` replaced by `b`, and the function that was applied to `a`; none if `a` does not occur. -/
def swap (e a b : Expr) : MetaM (Option (Expr × Expr)) := do
  let f ← withReducible <| kabstract e a
  if !f.hasLooseBVars then return none
  return some (f.instantiate1 b, .lam `a (← inferType a) f .default)

/-! ### Naming what is not arithmetic -/
abbrev N := StateRefT Names MetaM
def scalar (t : Expr) : MetaM Bool := do let t ← whnfR t; return [``UInt64, ``UInt8, ``Bool, ``Nat].any t.isConstOf
def arith : List Name := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HAnd.hAnd, ``HShiftRight.hShiftRight, ``Min.min, ``Max.max]
/-- Which account a term is. -/
def acctNo (x : Ctx) (a : Expr) : MetaM (Option Nat) := do
  let (``Chain.acctOrEmpty, #[_, k]) := a.getAppFnArgs | return none
  return x.keys.idxOf? k
partial def nameOf (x : Ctx) (e : Expr) (i : Nat) : MetaM Name := do
  let other := .mkSimple s!"w{i}"
  let (e, sfx) := if e.isAppOf ``UInt32.toNat then (e.appArg!, "u") else (e, "")
  match e.getAppFnArgs with
  | (``ByteArray.size, #[b]) =>
    if b == x.ix then return `ix_size
    if let (``ChainAcct.data, #[a]) := b.getAppFnArgs then if let some i ← acctNo x a then return .mkSimple s!"size{i}"
    return other
  | (``UInt64.ofNat, #[k]) => return .mkSimple s!"{← nameOf x k i}_64"
  | (``metaIsWritable, #[_, k]) => return (x.keys.idxOf? k).elim other fun i => .mkSimple s!"writable{i}"
  | (``Decidable.decide, #[P, _]) =>
    if let (``Membership.mem, #[_, _, _, _, k]) := P.getAppFnArgs then return (x.keys.idxOf? k).elim other fun i => .mkSimple s!"signer{i}"
    return other
  | (f, #[d, o]) =>
    if !reads.contains f then return other
    let some k ← lit? o | return other
    let w := (match f with | ``byteArrayRead => "b" | ``byteArrayReadU32 => "w" | _ => "") ++ toString k ++ sfx
    if d == x.ix then return .mkSimple s!"ix_{w}"
    if let (``ChainAcct.data, #[a]) := d.getAppFnArgs then
      if let some i ← acctNo x a then return .mkSimple s!"acc{i}_{w}"
    return other
  | (``Chain.slot, _) => return `slot
  | _ => return other
def val (x : Ctx) (e : Expr) (names : IO.Ref (Std.HashSet Name)) : N Expr := do
  if let some (_, v, _) := (← get).vals.find? (·.1 == e) then return v
  let mut n ← nameOf x e ((← get).vals.size + 1)
  if (← names.get).contains n then n := .mkSimple s!"{n}_{(← names.get).size}"
  names.modify (·.insert n)
  let t ← whnfR (← inferType e)
  let v ← mkFreshExprMVarAt {} {} t .syntheticOpaque
  modify fun s => { s with vals := s.vals.push (e, v, n, t) }
  return v
def propName (x : Ctx) (e : Expr) : MetaM Name := do
  if let (``Eq, #[_, a, b]) := e.getAppFnArgs then
    if let (``ChainAcct.owner, #[a]) := a.getAppFnArgs then if b == x.pid then if let some i ← acctNo x a then return .mkSimple s!"owned{i}"
    let n ← nameOf x a 0
    if n != `w0 then if let some j := x.keys.idxOf? b then return .mkSimple s!"{n}_is_key{j}"
  if let (``Membership.mem, #[_, _, _, _, k]) := e.getAppFnArgs then if let some i := x.keys.idxOf? k then return .mkSimple s!"signer{i}"
  return `is
mutual
partial def value (x : Ctx) (ns : IO.Ref (Std.HashSet Name)) (e : Expr) : N Expr := do
  let e := e.consumeMData
  if !e.hasFVar then
    if (← whnfR (← inferType e)).isConstOf ``Nat then if let some k ← lit? e then return mkNatLit k
    return e
  match e.getAppFnArgs with
  | (``UInt64.toNat, #[a]) | (``UInt8.toNat, #[a]) | (``UInt8.toUInt64, #[a]) => return .app e.getAppFn (← value x ns a)
  | (``UInt64.ofNat, #[a]) => if arith.any a.isAppOf || a.isAppOf ``ite then return .app e.getAppFn (← value x ns a)
  | (``ite, #[t, c, _, a, b]) =>
    let c' ← prop x ns c true
    if let some c' := c' then
      return ← mkAppOptM ``ite #[t, c', ← synthInstance (.app (Lean.mkConst ``Decidable) c'), ← value x ns a, ← value x ns b]
  | (f, as) =>
    if arith.contains f && as.size ≥ 2 then
      let k := as.size - 2
      return mkAppN e.getAppFn ((as.extract 0 k).push (← value x ns as[k]!) |>.push (← value x ns as[k + 1]!))
  val x e ns
/-- The statement over names. `plainOnly`: none if an unknown statement occurs. -/
partial def prop (x : Ctx) (ns : IO.Ref (Std.HashSet Name)) (e : Expr) (plainOnly := false) : N (Option Expr) := do
  let e := e.consumeMData
  let two (f : Expr) (a b : Expr) : N (Option Expr) := do
    let (some a, some b) := (← prop x ns a plainOnly, ← prop x ns b plainOnly) | return none
    return some (mkApp2 f a b)
  if let .forallE _ a b _ := e then if !b.hasLooseBVars then
    let (some a, some b) := (← prop x ns a plainOnly, ← prop x ns b plainOnly) | return none
    return some (← mkArrow a b)
  match e.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) => return ← two e.getAppFn a b
  | (``Not, #[a]) => return (← prop x ns a plainOnly).map (mkApp (Lean.mkConst ``Not))
  | (``True, _) | (``False, _) => return some e
  | (``Eq, #[t, a, b]) => if ← scalar t then return some (mkApp3 e.getAppFn t (← value x ns a) (← value x ns b))
  | (``LE.le, #[t, i, a, b]) | (``LT.lt, #[t, i, a, b]) => if ← scalar t then return some (mkApp4 e.getAppFn t i (← value x ns a) (← value x ns b))
  | _ => pure ()
  if plainOnly then return none
  let mk (v : Expr) : MetaM Expr := mkEq v (Lean.mkConst ``Bool.true)
  if let some (_, v, _) := (← get).props.find? (·.1 == e) then return some (← mk v)
  let v ← mkFreshExprMVarAt {} {} (Lean.mkConst ``Bool) .syntheticOpaque
  let n ← propName x e
  let used ← ns.get
  let n := if used.contains n then .mkSimple s!"{n}_{used.size}" else n
  ns.modify (·.insert n)
  modify fun s => { s with props := s.props.push (e, v, n) }
  return some (← mk v)
end

/-- Does a condition hold a statement that is not arithmetic? -/
partial def opaqueIn (e : Expr) : MetaM Bool := do
  match e.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) => return (← opaqueIn a) || (← opaqueIn b)
  | (``Not, #[a]) => opaqueIn a
  | (``True, _) | (``False, _) => return false
  | (``Eq, #[t, _, _]) | (``LE.le, #[t, _, _, _]) | (``LT.lt, #[t, _, _, _]) => return !(← scalar t)
  | _ => return true
def choices (e : Expr) : List Expr := Id.run do
  let mut out := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut todo := [e]
  repeat
    let e :: r := todo | break
    todo := r
    if seen.contains e then continue
    seen := seen.insert e
    if e.isAppOfArity ``ite 5 && !e.hasLooseBVars then out := out.push e
    match e with
    | .app f a => todo := f :: a :: todo
    | .forallE _ a b _ | .lam _ a b _ => todo := a :: b :: todo
    | .mdata _ b => todo := b :: todo
    | _ => pure ()
  return out.toList

/-- Key equations have one direction: an account's key on the right, else a fixed order. The same comparison then has one name.
`(P, Q)` with `P = Q` for the first equation in `e` that is the other way round. -/
def turned (x : Ctx) (e : Expr) : Option (Expr × Expr) := do
  let E ← e.find? fun e => match e.getAppFnArgs with
    | (``Eq, #[t, a, b]) => t.isConstOf ``Pubkey && !e.hasLooseBVars && (if x.keys.contains a then !x.keys.contains b || b.lt a else !x.keys.contains b && b.lt a)
    | _ => false
  return (E, mkApp3 E.appFn!.appFn!.appFn! (E.getArg! 0) E.appArg! (E.getArg! 1))
/-- `P` with its key equations in that direction, and the proof. -/
partial def orient (x : Ctx) (P h : Expr) : MetaM (Expr × Expr) := do
  let some (E, F) := turned x P | return (P, h)
  let some (Q, f) ← swap P E F | return (P, h)
  orient x Q (← mkAppM ``Eq.mp #[← mkExpectedTypeHint (← mkCongrArg f (← turn E)) (← mkEq P Q), h])
where turn (E : Expr) : MetaM Expr := mkAppOptM ``eq_turn #[none, E.getArg! 1, E.appArg!]

/-- `g` with `l` replaced by `r`, from `eq : l = r`, and the way back. -/
def rw (g eq : Expr) (l r : Expr) : MetaM (Option (Expr × (Expr → MetaM Expr))) := do
  let some (g', f) ← swap g l r | return none
  return some (g', fun p => do mkAppM ``Eq.mpr #[← mkExpectedTypeHint (← mkCongrArg f eq) (← mkEq g g'), p])

/-- One successful leaf: a closed statement over names, and how it gives `G`. -/
structure Leaf where
  names : Names
  stmt : Expr
  /-- the conditions of the path, in the plain spelling -/
  path : List Expr
  /-- from a proof of `stmt` at the real values to a proof of the promise at this leaf -/
  back : Expr → MetaM Expr

def leaf (x : Ctx) (ns : IO.Ref (Std.HashSet Name)) (facts : List (Expr × Expr)) (G : Expr)
    (after : Option (List (Expr × Expr) → Expr → MetaM (Expr × List (Expr → MetaM Expr))) := none) : MetaM (Leaf ⊕ Expr) := do
  let mut fs : List (Expr × Expr) := []
  for (P, h) in facts do
    let (P, h) ← tidy x P h
    if P.isFalse then return .inr (← mkFalseElim G h)
    fs := fs ++ (← (← split P h).mapM fun (P, h) => orient x P h)
  let path := fs.map (·.1)
  let mut goal ← plain x G
  let mut outs : List (Expr → MetaM Expr) := []
  if let some f := after then
    let (g, os) ← f fs goal
    goal := g; outs := os
  let (r, _) ← Meta.simp (← plain x goal) x.simp x.procs
  let old := goal
  outs := (fun p => do mkAppM ``Eq.mpr #[← mkExpectedTypeHint (← r.getProof) (← mkEq old r.expr), p]) :: outs
  goal := r.expr
  -- equal keys become one
  let mut i := 0
  while i < fs.length do
    let (P, h) := fs[i]!
    i := i + 1
    let (``Eq, #[t, a, b]) := P.getAppFnArgs | continue
    if !(← whnfR t).isConstOf ``Pubkey || (← withReducible <| kabstract b a).hasLooseBVars then continue
    fs := fs.eraseIdx (i - 1)
    i := i - 1
    fs ← fs.mapM fun (Q, q) => do
      let some (Q', f) ← swap Q a b | return (Q, q)
      return (Q', ← mkAppM ``Eq.mp #[← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq Q Q'), q])
    if let some (g, o) ← rw goal h a b then goal := g; outs := o :: outs
  let (r, _) ← Meta.simp (← Flat.openAll {} goal) x.simp x.procs
  let old := goal
  outs := (fun p => do mkAppM ``Eq.mpr #[← mkExpectedTypeHint (← r.getProof) (← mkEq old r.expr), p]) :: outs
  goal := r.expr
  repeat
    let some (E, F) := turned x goal | break
    let some (g, o) ← rw goal (← orient.turn E) E F | break
    goal := g; outs := o :: outs
  fs ← fs.mapM fun (P, h) => orient x P h
  -- what a choice on something that is not arithmetic can be
  for e in choices (fs.foldl (fun E (P, _) => mkApp2 (Lean.mkConst ``And) P E) goal) do
    let #[_, C, dec, a, b] := e.getAppArgs | continue
    if !(← opaqueIn C) then continue
    let h ← mkAppOptM ``ite_cases #[none, C, dec, a, b]
    fs := fs ++ [(← inferType h, h)]
  for (w, h) in x.wide do
    if (goal.find? (· == w)).isSome || fs.any fun (P, _) => (P.find? (· == w)).isSome then fs := fs ++ [(← inferType h, h)]
  if goal.isTrue then
    let mut p := Lean.mkConst ``True.intro
    for o in outs do p ← o p
    return .inr p
  -- names
  trace s!"follow: goal {← ppExpr goal}"
  let ((stmt, used), nm) ← (do
    let mut used := []
    let mut E := (← prop x ns goal).get!
    for (P, h) in fs.reverse do
      E ← mkArrow (← prop x ns P).get! E
      used := (P, h) :: used
    return (E, used) : N _).run (← x.seen.get)
  x.seen.set nm
  let has (v : Expr) : Bool := (stmt.find? (· == v)).isSome
  let nm : Names := { vals := nm.vals.filter fun (_, v, _) => has v, props := nm.props.filter fun (_, v, _) => has v }
  let undo := outs
  let real := used.foldr (init := goal) fun (P, _) E => .forallE `h P E .default
  return .inl { names := nm, stmt, path, back := fun p => do
    -- the names at the real values, then each truth value back to its statement
    let at_ (ps : Nat) : MetaM Expr := do
      -- the first `ps` statements in full
      let e := stmt.replace fun s => match s.getAppFnArgs with
        | (``Eq, #[_, v, _]) => (nm.props.toList.take ps).findSome? fun (P, w, _) => if v == w then some P else none
        | _ => none
      let vs := nm.vals.map (·.2.1) ++ nm.props.map (·.2.1)
      let rs := nm.vals.map (·.1) ++ (← nm.props.mapM fun (P, _, _) => return mkApp2 (Lean.mkConst ``Decidable.decide) P (mkApp (Lean.mkConst ``Classical.propDecidable) P))
      return e.replaceFVars vs rs
    let mut p := p
    for i in [0:nm.props.size] do
      let (P, _, _) := nm.props[i]!
      let a ← at_ i
      let b ← at_ (i + 1)
      let d := mkApp2 (Lean.mkConst ``Decidable.decide) P (mkApp (Lean.mkConst ``Classical.propDecidable) P)
      let l ← mkEq d (Lean.mkConst ``Bool.true)
      let f ← withReducible <| kabstract a l
      let eq ← mkCongrArg (.lam `a (mkSort 0) f .default) (← mkAppOptM ``dec_eq #[P, mkApp (Lean.mkConst ``Classical.propDecidable) P])
      p ← mkAppM ``Eq.mp #[← mkExpectedTypeHint eq (← mkEq a b), p]
    p ← mkExpectedTypeHint p real
    for (_, h) in used do p := .app p h
    p := p.headBeta
    for o in undo do p ← o p
    return p }

/-- One plain statement for all leaves, proved by `t` in an empty context. -/
def solveAll (ls : Array (Leaf × Expr)) (t : Syntax) : TermElabM Unit := do
  -- one plain statement for all leaves
  let own (l : Leaf) : Array (Expr × Name × Expr) :=
    l.names.vals.map (fun v => (v.2.1, v.2.2.1, v.2.2.2)) ++ l.names.props.map (fun v => (v.2.1, v.2.2, Lean.mkConst ``Bool))
  let vs := ls.foldl (init := #[]) fun vs (l, _) => (own l).foldl (init := vs) fun vs v => if vs.any (·.1 == v.1) then vs else vs.push v
  let conj := ls.foldr (init := Lean.mkConst ``True) fun (l, _) E => mkApp2 (Lean.mkConst ``And) l.stmt E
  let holes := vs.map (·.1)
  let vs ← vs.mapM fun (_, n, t) => return (mkFVar (← mkFreshFVarId), n, t)
  let conj := conj.replaceFVars holes (vs.map (·.1))
  let mut lctx : LocalContext := {}
  for (v, n, t) in vs do lctx := lctx.mkLocalDecl v.fvarId! n t
  let main ← withLCtx lctx {} do
    let p ← elabTermEnsuringType t conj
    synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars (vs.map (·.1)) (← instantiateMVars p)
  trace "follow: solved"
  for (l, q) in ls, j in [0:ls.size] do
    let mine := (own l).filterMap fun (v, _) => (holes.idxOf? v).map (vs[·]!)
    let args ← vs.mapM fun (v, _, t) => do
      if mine.any (·.1 == v) then return v
      return if t.isConstOf ``Bool then Lean.mkConst ``Bool.false else if t.isConstOf ``Nat then mkNatLit 0 else if t.isConstOf ``UInt8 then toExpr (0 : UInt8) else toExpr (0 : UInt64)
    let r ← withLCtx lctx {} do
      let mut p := mkAppN main args
      for _ in [0:j] do p ← mkAppM ``And.right #[p]
      mkLambdaFVars (mine.map (·.1)) (← mkAppM ``And.left #[p])
    q.mvarId!.assign r

/-- A leaf's closed statement as a hole that `solveAll` fills when all leaves are known. -/
def hole (leaves : IO.Ref (Array (Leaf × Expr))) (l : Leaf) : MetaM Expr := do
  let rs := l.names.vals.map (·.1) ++ (l.names.props.map fun (P, _, _) => mkApp2 (Lean.mkConst ``Decidable.decide) P (mkApp (Lean.mkConst ``Classical.propDecidable) P))
  let vs := l.names.vals.map (fun v => (v.2.1, v.2.2.1, v.2.2.2)) ++ l.names.props.map (fun v => (v.2.1, v.2.2, Lean.mkConst ``Bool))
  let closed := vs.foldr (init := l.stmt) fun (v, n, t) E => .forallE n t (E.abstract #[v]) .default
  if closed.hasFVar || closed.hasExprMVar then throwError "could not name everything in{indentExpr closed}"
  trace s!"follow: leaf {← ppExpr closed}"
  let q ← mkFreshExprMVarAt {} {} closed
  leaves.modify (·.push (l, q))
  l.back (mkAppN q rs)
end Follow
end Ripsolve.Any
