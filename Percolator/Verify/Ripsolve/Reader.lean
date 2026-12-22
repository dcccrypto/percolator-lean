/- Proof tool, not part of any promise. The reader runs any `SolanaM Unit` term from the start of a transaction, and builds the decision tree of the handler
together with the proof that the handler does exactly what the tree says. Nothing here is trusted: a wrong step gives a proof
that Lean rejects. A step without a rule stops the reader with the term that it could not run.
-/
import Percolator.Verify.Ripsolve.Rules
open Lean Meta Elab
namespace Ripsolve.Any.Read
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Ripsolve.Any


/-- What never changes during a run. -/
structure Env where
  S : Expr
  hl : Expr
  x : Expr
  n : Nat
  ms : Expr
  ix : Expr
  pid : Expr
  pre : Expr
  cpi : Expr
  /-- `c ms sg ix pid n S hl`, the first arguments of every rule -/
  base : Array Expr
  /-- instruction bytes fixed by a premise: (byte offset, value, proof) -/
  known : List (Nat × Expr × Expr)
  simp : Simp.Context
  procs : Simp.SimprocsArray
  /-- calls that the reader does not enter -/
  stops : List Name
  /-- premises under which the parser refuses the accounts: the lemma's name and its last arguments -/
  refuse : Option (String × Array Expr) := none

def Env.lem (e : Env) (l : Name) (xs : Array Expr) : Expr := mkAppN (mkAppN (mkConst l) e.base) xs

/-- What changes: the state, the writes so far (newest first), the free stack, the proof of `At`, the checks passed. -/
structure Now where
  t : Expr
  ws : Expr
  room : Nat
  h : Expr
  facts : List (Expr × Expr)
  /-- the newest stack buffer: address, size, cells, proof of `Stk` -/
  stk : Option (Expr × Nat × Expr × Expr) := none

structure Stats where
  leaves : Nat := 0
  steps : Nat := 0

abbrev M := ReaderT Env (StateRefT Stats MetaM)

def refuse {α} (what : String) (e : Expr) : M α := do throwError "ANYLEAN cannot read this ({what}):{indentExpr e}"

/-- Progress lines, when ANYLEAN_TRACE names a file. -/
def trace (s : String) : MetaM Unit := do
  if let some f ← IO.getEnv "ANYLEAN_TRACE" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"{← IO.monoMsNow} {s}"

/-- Lean's kernel on one declaration, now (`addDecl` checks in the background). -/
def kernel (d : Declaration) : MetaM Unit := do
  match (← getEnv).toKernelEnv.addDecl (← getOptions) d with
  | .ok _ => pure ()
  | .error e => throwKernelException e

def lit? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  let t ← whnfR (← inferType e)
  let e ← if t.isConstOf ``UInt64 then mkAppM ``UInt64.toNat #[e] else pure e
  return (← withTransparency .all (whnf e)).rawNatLit?

def rflNat (n : Nat) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit n)
def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Beta, known projections, known matches. Only computation, so Lean sees the same term. -/
def clean (e : Expr) (zeta := true) : MetaM Expr := do
  Core.transform (← instantiateMVars e)
    (pre := fun e => do
      let e := e.consumeMData.headBeta
      if let .letE _ _ v b _ := e then if zeta || !v.isLambda then return .visit (b.instantiate1 v)
      return .continue e)
    (post := fun e => do
      let e := e.headBeta
      if let .proj _ i s := e then
        if let some (c, as) := (← ctor? s) then return .visit as[c.numParams + i]!
      if let .const f _ := e.getAppFn then
        if let some p ← getProjectionFnInfo? f then
          if !p.fromClass && e.getAppNumArgs > p.numParams then
            if let some (c, as) := (← ctor? (e.getArg! p.numParams)) then
              return .visit (mkAppN as[c.numParams + p.i]! e.getAppArgs[p.numParams + 1:])
        if (← isMatcher f) && !e.hasLooseBVars then
          if let .reduced e' ← reduceMatcher? e then return .visit e'
      return .done e)
where
  ctor? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
    let .const f _ := e.consumeMData.getAppFn | return none
    let some (.ctorInfo c) := (← getEnv).find? f | return none
    return some (c, e.consumeMData.getAppArgs)

/-! ### Pointers -/

inductive Base | data (i : Nat) | slot (k : Nat) | after | ix | program
  deriving Repr, BEq

def monadBind : Expr := mkApp2 (mkConst ``Monad.toBind [0, 0]) (mkConst ``SolanaM) (mkConst ``LeanSVM.SolanaM.instMonad)

def fin (i : Nat) : M Expr := do
  match (← read).n with
  | 0 => throwError "no accounts"
  | n + 1 => return toExpr (Fin.ofNat (n + 1) i)

def u64 (n : Nat) : Expr := toExpr (UInt64.ofNat n)

partial def baseExpr (b : Base) : M Expr := do
  let S := (← read).S
  match b with
  | .data i => mkAppM ``AccountView.dataPtr #[← mkAppM ``slotp #[S, ← fin i]]
  | .slot k => mkAppM ``TxSlotBundle.slotPtr #[← mkAppM ``HandlerContract.StrictInput.Prefix.slots #[S], mkNatLit k]
  | .after => mkAppM ``afterAccsPtr #[mkConst ``ACC_MEM_LO, ← mkAppM ``TxSlotBundle.specs #[← mkAppM ``HandlerContract.StrictInput.Prefix.slots #[S]]]
  | .ix => mkAppM ``HAdd.hAdd #[← baseExpr .after, u64 8]
  | .program => mkAppM ``TxSlotBundle.progIdPtr #[← mkAppM ``HandlerContract.StrictInput.Prefix.slots #[S]]

/-- `p = base + offset`, with the offset term, its number if it is fixed, and the proof. -/
partial def ptr (p : Expr) : M (Base × Expr × Expr) := do
  let p := p.consumeMData
  let whole (b : Base) : M (Base × Expr × Expr) := return (b, u64 0, ← mkAppM ``off0 #[p])
  match p.getAppFnArgs with
  | (``TxSlotBundle.slotPtr, as) =>
    let some k ← lit? as.back! | refuse "account number" p
    whole (.slot k)
  | (``afterAccsPtr, _) => whole .after
  | (``AccountView.dataPtr, #[s]) =>
    let (.slot k, o, _) ← ptr s | refuse "pointer" p
    unless (← lit? o) == some 0 do refuse "pointer" p
    unless k < (← read).n do refuse "account beyond the given account count" p
    whole (.data k)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let (B, o, h) ← ptr a
    let o' ← mkAppM ``HAdd.hAdd #[o, b]
    if B == .after && (← lit? o) == some 0 && (← lit? b) == some 8 then return (.ix, u64 0, ← mkAppM ``off0 #[p])
    if B == .ix && (← lit? o) == some 0 && b.isAppOf ``UInt64.ofNat then if ← isDefEq b.appArg! (← mkAppM ``ByteArray.size #[(← read).ix]) then
      return (.program, u64 0, ← mkAppM ``off0 #[p])
    if (← lit? o) == some 0 then
      -- `a` is the base itself
      return (B, b, ← mkEqRefl p)
    return (B, o', ← mkAppOptM ``add_off #[none, some b, none, none, some h])
  | (``Neg.neg, _) => refuse "pointer" p
  | _ => match ← unfoldDefinition? p with
    | some p' => ptr (← clean p')
    | none => refuse "pointer" p

/-! ### Facts -/

/-- From the passed checks: the largest known `k` with `k ≤ size`, as (k, proof of `k ≤ size`). -/
partial def bound (size : Expr) : List (Expr × Expr) → M (Option (Nat × Expr))
  | [] => return none
  | (C, h) :: r => do
    let a ← one C h
    let b ← bound size r
    match a, b with
    | some x, some y => return some (if x.1 ≥ y.1 then x else y)
    | some x, none => return some x
    | none, b => return b
where
  one (C h : Expr) : M (Option (Nat × Expr)) := do
    let isSize (e : Expr) : MetaM Bool := do
      if e.isAppOf ``UInt64.ofNat then withReducible (isDefEq e.appArg! size) else return false
    let fin (l : Name) (b : Expr) (d : Nat) : M (Option (Nat × Expr)) := do
      let some k ← lit? b | return none
      let h ← mkAppM l #[h]
      return some (k + d, ← mkExpectedTypeHint h (← mkAppM ``LE.le #[mkRawNatLit (k + d), size]))
    match C.getAppFnArgs with
    | (``Eq, #[_, a, b]) => if ← isSize a then fin ``fact_len b 0 else return none
    | (``LE.le, #[_, _, a, b]) => if ← isSize b then fin ``fact_le a 0 else return none
    | (``LT.lt, #[_, _, a, b]) => if ← isSize b then fin ``fact_lt a 1 else return none
    | (``And, #[_, _]) => bound size [(C.getArg! 0, ← mkAppM ``And.left #[h]), (C.getArg! 1, ← mkAppM ``And.right #[h])]
    | (``Or, #[p, q]) =>
      let side (p : Expr) : M (Option (Nat × Expr)) := withLocalDeclD `h p fun x => do
        let some (k, e) ← bound size [(p, x)] | return none
        return some (k, ← mkLambdaFVars #[x] e)
      let (some (a, ha), some (b, hb)) := (← side p, ← side q) | return none
      let e ← mkAppM ``fact_or #[h, ha, hb]
      return some (min a b, ← mkExpectedTypeHint e (← mkAppM ``LE.le #[mkRawNatLit (min a b), size]))
    | _ => return none

/-- Proof of `need ≤ size`, or stop. -/
def fits (now : Now) (need : Nat) (size : Expr) (at_ : Expr) : M Expr := do
  let some (k, h) ← bound size now.facts | refuse "no check before this access gives a length" at_
  unless need ≤ k do refuse s!"access needs {need} bytes, the checks give {k}" at_
  mkAppOptM ``fit_of #[mkRawNatLit need, none, none, h, rflTrue]

def factFor (now : Now) (C : Expr) : M (Option Expr) :=
  now.facts.findSomeM? fun (D, h) => do if ← withReducible (isDefEq C D) then return some h else return none

/-! ### Reading back the program's own writes -/

def width : Name → Nat | ``byteArrayRead => 1 | ``byteArrayReadU32 => 4 | ``byteArrayReadU64 => 8 | _ => 32

/-- The length of the bytes of a write. -/
def lenOf (bs : Expr) : Option Nat :=
  match bs.getAppFnArgs with
  | (``u64ToLeBytes, _) => some 8
  | (``u32ToLeBytes, _) => some 4
  | (``pubkeyToBytes, _) => some 32
  | (``List.cons, _) => some 1
  | (``List.replicate, #[_, m, _]) => m.rawNatLit?
  | _ => none

/-- `f (dat d i ws) k = v`, with `v` as far back as the writes allow. -/
partial def back (f : Name) (d i : Expr) (iv : Nat) (k : Nat) (fitd : Expr) (ws : Expr) : M (Expr × Expr) := do
  let here ← mkAppM f #[← mkAppM ``dat #[d, i, ws], mkRawNatLit k]
  let ws' ← whnfR ws
  match ws'.getAppFnArgs with
  | (``List.nil, _) =>
    let v ← mkAppM f #[d, mkRawNatLit k]
    return (v, ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq here v))
  | (``List.cons, #[_, w, r]) =>
    let #[_, j, o, bs] := w.getAppArgs | refuse "write" w
    let some jv ← lit? (← mkAppM ``Fin.val #[j]) | refuse "write" w
    let some ov ← lit? o | refuse "write" w
    let some len := lenOf bs
      | refuse "write" w
    let wd := width f
    if jv ≠ iv then
      let (v, h) ← back f d i iv k fitd r
      let ne ← mkDecideProof (← mkAppM ``Ne #[j, i])
      let e ← mkAppOptM ``dat_other #[none, d, i, j, o, bs, r, ne]
      let e ← mkCongrArg (← withLocalDeclD `a (← inferType d) fun a => do mkLambdaFVars #[a] (← mkAppM f #[a, mkRawNatLit k])) e
      return (v, ← mkEqTrans e h)
    if k + wd ≤ ov || ov + len ≤ k then
      let (v, h) ← back f d i iv k fitd r
      let l := match f with | ``byteArrayRead => ``miss_8 | ``byteArrayReadU32 => ``miss_32 | ``byteArrayReadU64 => ``miss_64 | _ => ``miss_key
      let A := mkNatLE (mkRawNatLit (k + wd)) (mkRawNatLit ov)
      let B := mkNatLE (mkRawNatLit (ov + len)) (mkRawNatLit k)
      let le (a b : Nat) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit a) (mkRawNatLit b) rflTrue
      let p := if k + wd ≤ ov then mkApp3 (mkConst ``Or.inl) A B (le (k + wd) ov) else mkApp3 (mkConst ``Or.inr) A B (le (ov + len) k)
      let e ← mkAppOptM l #[none, d, i, j, o, mkRawNatLit k, bs, r, p]
      return (v, ← mkEqTrans e h)
    if k == ov && wd == len && wd == 8 then
      return (bs.appArg!, ← mkAppOptM ``hit_64 #[none, d, i, o, r, bs.appArg!, fitd])
    if bs.isAppOf ``List.replicate && wd == 8 && ov ≤ k && k + wd ≤ ov + len then
      let v := u64 0
      let le (a b : Nat) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit a) (mkRawNatLit b) rflTrue
      return (v, ← mkAppOptM ``zero_64 #[none, d, i, o, mkRawNatLit k, r, mkRawNatLit len, fitd, le ov k, le (k + wd) (ov + len)])
    if k == ov && wd == len && wd == 1 && bs.isAppOf ``List.cons then
      return (bs.getArg! 1, ← mkAppOptM ``hit_8 #[none, d, i, o, r, bs.getArg! 1, fitd])
    return (here, ← mkEqRefl here)
  | _ => return (here, ← mkEqRefl here)
where mkNatLE (a b : Expr) : Expr := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) a b

/-! ### Steps -/

inductive Step
  /-- `m t = .ok v t` -/
  | val (v r : Expr)
  /-- `Eff S hl m t v ws' room'` -/
  | eff (v ws' : Expr) (room' : Nat) (r : Expr)
  /-- `m t = if C then .ok v t else .err e t` -/
  | guard (C v e r : Expr)
  /-- the check cannot pass -/
  | dead (e hb : Expr)

def acct (i : Nat) : M (Expr × Expr × Expr) := do
  let i ← fin i
  let a ← mkAppM ``Query.Inputs.acct #[(← read).x, i]
  let d ← mkAppM ``ChainAcct.data #[a]
  return (i, d, ← mkAppM ``ByteArray.size #[d])

/-- `C` and a proof of `(b = true) = C`, in the plain form used in the tree. -/
def condition (now : Now) (p : Expr) : M (Expr × Expr) := do
  let e ← read
  let (r, _) ← Meta.simp p e.simp e.procs
  let C := r.expr
  let h ← r.getProof
  let final (C' h' : Expr) : M (Expr × Expr) := return (C', ← mkEqTrans h h')
  if C.isTrue || C.isFalse then return (C, h)
  if !C.hasFVar then
    -- a comparison of constants: computed
    let d ← mkDecide C
    match (← withTransparency .all (whnf d)).constName? with
    | some ``Bool.true => return ← final (mkConst ``True) (← mkAppM ``eq_true #[mkApp3 (mkConst ``of_decide_eq_true) C d.appArg! rflTrue])
    | some ``Bool.false => return ← final (mkConst ``False) (← mkAppM ``eq_false #[mkApp3 (mkConst ``of_decide_eq_false) C d.appArg! (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))])
    | _ => pure ()
  if let some f ← factFor now C then return ← final (mkConst ``True) (← mkAppM ``eq_true #[f])
  if let some f ← factFor now (mkNot C) then return ← final (mkConst ``False) (← mkAppM ``eq_false #[f])
  return (C, h)
where mkNot (C : Expr) : Expr := if C.isAppOfArity ``Not 1 then C.appArg! else mkApp (mkConst ``Not) C

/-- A key operand: its value and the proof that memory holds it. -/
partial def key (now : Now) (p : Expr) : M (Expr × Expr) := do
  let e ← read
  -- a DSL key: which account, header key or stored key it is
  if p.isAppOf ``LeanSVM.Verify.Query.Key.ptr then
    if let some p' ← unfoldDefinition? p then return ← key now (← clean (← whnfCore p'))
  let slotOf (s : Expr) : M Expr := do
    let (.slot k, o, _) ← ptr s | refuse "key" p
    unless (← lit? o) == some 0 && k < e.n do refuse "key" p
    fin k
  let val (h : Expr) : M (Expr × Expr) := do return ((← instantiateMVars (← inferType h)).appArg!, h)
  match p.getAppFnArgs with
  | (``AccountView.keyPtr, #[s]) => val (← mkAppM ``key_account #[now.h, ← slotOf s])
  | (``AccountView.ownerPtr, #[s]) => val (← mkAppM ``key_owner #[now.h, ← slotOf s])
  | _ => match ← ptr p with
    | (.program, _, _) => val (← mkAppM ``key_program #[now.h])
    | (.data i, o, hp) =>
      let some k ← lit? o | refuse "computed offset" p
      let (iE, d, size) ← acct i
      let fit ← fits now (k + 32) size p
      let (v, hv) ← back ``byteArrayReadPubkey d iE i k fit now.ws
      return (v, ← mkAppOptM ``raw_key ((Array.replicate 11 none).push (some now.h) ++ #[some iE, none, some o, some (mkRawNatLit k), some hp, some (rflNat k), none, some fit, some hv]))
    | _ => refuse "key" p


/-- The rule for a primitive, if it has one. -/
def rule (now : Now) (m : Expr) : M (Option Step) := do
  let e ← read
  let slotOf (s : Expr) : M Nat := do
    let (.slot k, o, _) ← ptr s | refuse "account" m
    unless (← lit? o) == some 0 do refuse "account" m
    return k
  let slotIn (s : Expr) : M Expr := do
    let k ← slotOf s
    unless k < e.n do refuse "account beyond the given account count" m
    fin k
  let okVal (r : Expr) : M (Option Step) := do
    -- `r : m t = .ok v t`
    let ty ← instantiateMVars (← inferType r)
    return some (.val (ty.appArg!.getArg! 1) r)
  let start : M Unit := do
    unless ← withReducible (isDefEq now.t e.pre) do refuse "account parsing after the state changed" m
  let load (w : Nat) (p : Expr) (f raw : Name) (rawIx : Option Name) : M (Option Step) := do
    let (b, o, hp) ← ptr p
    if b == .after && (← lit? o) == some 0 && w == 8 then
      start
      return ← okVal (← mkAppM ``ix_len #[e.cpi, e.S])
    let some k ← lit? o | refuse "computed offset" m
    match b with
    | .slot i =>
      let l ← match w, k with
        | 8, 8 => pure ``key_w0 | 8, 16 => pure ``key_w1 | 8, 24 => pure ``key_w2 | 8, 32 => pure ``key_w3
        | _, _ => refuse "header field" m
      unless i < e.n do refuse "account beyond the given account count" m
      okVal (← mkAppM l #[now.h, ← fin i, hp, rflNat k])
    | .data i =>
      let (iE, d, size) ← acct i
      let fit ← fits now (k + w) size m
      let (v, hv) ← back f d iE i k fit now.ws
      return some (.val v (← mkAppOptM raw ((Array.replicate 11 none).push (some now.h) ++
        #[some iE, none, some o, some (mkRawNatLit k), some hp, some (rflNat k), none, some fit, some hv])))
    | .ix =>
      let some rawIx := rawIx | refuse "instruction data of this width" m
      let fit ← fits now (k + w) (← mkAppM ``ByteArray.size #[e.ix]) m
      let v ← mkAppM f #[e.ix, mkRawNatLit k]
      let (v, hv) ← match (if w == 1 then e.known.lookup k else none) with
        | some (v, h) => pure (v, h)
        | none => pure (v, ← mkEqRefl v)
      return some (.val v (← mkAppOptM rawIx ((Array.replicate 11 none).push (some now.h) ++
        #[none, some o, some (mkRawNatLit k), some hp, some (rflNat k), none, some fit, some hv])))
    | _ => refuse "load address" m
  let target (w : Nat) (p : Expr) : M (Nat × Expr × Expr × Expr × Expr × Expr × Expr) := do
    let (b, o, hp) ← ptr p
    let some k ← lit? o | refuse "computed offset" m
    let .data i := b | refuse "store address" m
    let (iE, _, size) ← acct i
    let fit ← fits now (k + w) size m
    let wrC ← mkEq (← mkAppM ``Query.Inputs.writable #[e.x, iE]) (mkConst ``Bool.true)
    let some wr ← factFor now wrC | refuse "store to an account that was not checked writable" m
    let ownC ← mkEq (← mkAppM ``ChainAcct.owner #[← mkAppM ``Query.Inputs.acct #[e.x, iE]]) e.pid
    let some own ← factFor now ownC | refuse "store to an account that was not checked to belong to the program" m
    return (k, iE, o, hp, wr, own, fit)
  let wrote (r : Expr) : M (Option Step) := do
    let ty ← instantiateMVars (← inferType r)
    return some (.eff (mkConst ``Unit.unit) (ty.getAppArgs[ty.getAppNumArgs - 2]!) now.room r)
  let store (w : Nat) (p v : Expr) (l : Name) : M (Option Step) := do
    let (k, iE, o, hp, wr, own, fit) ← target w p
    wrote (← mkAppOptM l ((Array.replicate 11 none).push (some now.h) ++
      #[some iE, none, some o, some (mkRawNatLit k), some hp, some (rflNat k), some wr, some own, some v, some fit]))
  match m.getAppFnArgs with
  | (``SolanaM.require, #[b, er]) =>
    let p ← mkEq b (mkConst ``Bool.true)
    let (C, hb) ← condition now p
    if C.isTrue then return some (.val (mkConst ``Unit.unit) (← mkAppOptM ``require_ok #[now.t, er, b, hb]))
    if C.isFalse then return some (.dead er hb)
    let inst ← synthInstance (mkApp (mkConst ``Decidable) C)
    return some (.guard C (mkConst ``Unit.unit) er (← mkAppOptM ``require_if #[now.t, er, C, inst, b, hb]))
  | (``Input.numAccounts, #[_]) => start; okVal (← mkAppM ``num_accounts #[e.cpi, e.S])
  | (``AccountView.nextCursor, #[s]) =>
    start
    let k ← slotOf s
    unless k < e.n do refuse "account beyond the given account count" m
    return some (.val (mkSlot e (k + 1)) (← mkAppOptM ``next_at #[none, none, none, none, none, none, some e.cpi, some e.S, some e.hl, some (mkNatLit k), some rflTrue]))
  | (``Input.skipAccounts, #[s, r]) =>
    start
    let k ← slotOf s
    if r.isAppOf ``UInt64.ofNat then
      unless k == 0 do refuse "account parsing" m
      return ← okVal (← mkAppM ``skip_all #[e.cpi, e.S])
    let (``HSub.hSub, #[_, _, _, _, _, d]) := r.getAppFnArgs | refuse "account parsing" m
    unless (← lit? d) == some k do refuse "account parsing" m
    okVal (← mkAppOptM ``skip_at #[none, none, none, none, none, none, some e.cpi, some e.S, some e.hl, some (mkRawNatLit k), some d, some (rflNat k), some rflTrue])
  | (``AccountView.requireNonDup, #[s, er]) => okVal (← mkAppM ``rd_nonDup #[now.h, ← slotIn s, er])
  | (``AccountView.isSigner, #[s]) => okVal (← mkAppM ``rd_signer #[now.h, ← slotIn s])
  | (``AccountView.isWritable, #[s]) => okVal (← mkAppM ``rd_writable #[now.h, ← slotIn s])
  | (``AccountView.dataLen, #[s]) => okVal (← mkAppM ``rd_size #[now.h, ← slotIn s])
  | (``pubkeyEq, #[p, q]) =>
    let (_, ha) ← key now p
    let (_, hb) ← key now q
    okVal (← mkAppM ``rd_keyEq #[ha, hb])
  | (``rawLoadU8, #[p]) => load 1 p ``byteArrayRead ``raw_8 (some ``raw_ix8)
  | (``rawLoadU32, #[p]) => load 4 p ``byteArrayReadU32 ``raw_32 none
  | (``rawLoadU64, #[p]) => load 8 p ``byteArrayReadU64 ``raw_64 (some ``raw_ix64)
  | (``rawStoreU8, #[p, v]) => store 1 p v ``raw_st8
  | (``rawStoreU32, #[p, v]) => store 4 p v ``raw_st32
  | (``rawStoreU64, #[p, v]) => store 8 p v ``raw_st64
  | (``pubkeyCopy, #[p, q]) =>
    let (k, iE, o, hp, wr, own, fit) ← target 32 p
    let (``AccountView.keyPtr, #[s]) := q.getAppFnArgs | refuse "source of a key copy" m
    wrote (← mkAppOptM ``raw_copy ((Array.replicate 11 none).push (some now.h) ++
      #[some iE, some (← slotIn s), none, some o, some (mkRawNatLit k), some hp, some (rflNat k), some wr, some own, some fit]))
  | (``CPI.zeroWords, #[p, r, cnt]) =>
    let some words ← lit? cnt | refuse "computed length" m
    let some r' ← lit? r | refuse "computed offset" m
    let z := mkRawNatLit (words * 8)
    let (k, iE, o, hp, wr, own, fit) ← target (words * 8) (← mkAppM ``HAdd.hAdd #[p, r])
    let (.data _, o', _) ← ptr p | refuse "store address" m
    let some off ← lit? o' | refuse "computed offset" m
    unless off == 0 do refuse "zeroWords away from the start of the data" m
    let nw ← pure <| e.lem ``no_wrap #[iE, r, cnt, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit (r' + words * 8)) (mkRawNatLit 10240) rflTrue]
    wrote (← mkAppOptM ``raw_zero ((Array.replicate 11 none).push (some now.h) ++
      #[some iE, some p, some o, some r, some cnt, some (mkRawNatLit k), some z, some hp, some (rflNat k), some wr, some own, some nw, some (rflNat (words * 8)), some fit]))
  | (``Math.mulDiv64, #[a, b, d]) =>
    let r ← mkAppOptM ``mulDiv_if #[now.t, a, b, d]
    let ty ← instantiateMVars (← inferType r)
    let #[_, C, _, o, x] := ty.appArg!.getAppArgs | refuse "mulDiv" m
    return some (.guard C (o.getArg! 1) (x.getArg! 1) r)
  | (``log64, #[a, b, c, d, f]) => return some (.eff (mkConst ``Unit.unit) now.ws now.room (← mkAppM ``ef_log64 #[now.h, a, b, c, d, f]))
  | (n, #[]) =>
    if n.componentsRev.head? == some `getClockSlot then
      trace "clock"
      let E ← mkFreshExprMVar (← mkArrow (mkConst ``UInt64) (mkConst ``UInt64))
      let own := m.isConstOf ``LeanSVM.getClockSlot
      if ← pure own <||> isDefEq m (mkApp (mkConst ``clockWith) E) then
        trace "clock ok"
        unless 41 ≤ now.room do refuse "stack" m
        let le := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit 41) (mkRawNatLit now.room) rflTrue
        let r ← if own then mkAppM ``ef_getClock #[now.h, le] else mkAppM ``ef_clock #[← instantiateMVars E, now.h, le]
        trace "clock done"
        let ty ← instantiateMVars (← inferType r)
        let as := ty.getAppArgs
        return some (.eff as[as.size - 3]! now.ws (now.room - 40) r)
    return none
  | _ => return none
where mkSlot (e : Env) (k : Nat) : Expr :=
  let s := e.pre  -- `S.slots.sPreCpi cpi`
  mkAppN (mkConst ``TxSlotBundle.slotPtr) (s.getAppArgs.pop.push (mkNatLit k))

/-- The rule for `m`. Where only a refusal is to be shown, a load from an unknown address gives an unknown value. -/
def ruleOr (now : Now) (m : Expr) : M (Option Step) := do
  if (← read).refuse.isNone then return ← rule now m
  try rule now m catch err =>
    let r ← whnf (mkApp m now.t)
    unless r.isAppOfArity ``SvmStep.ok 3 do throw err
    unless ← withReducible (isDefEq r.appArg! now.t) do throw err
    return some (.val (r.getArg! 1) (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq (mkApp m now.t) r)))

/-- Open the definition at the head, unless it is recursive. -/
def openDef (m : Expr) : M Expr := do
  -- a field of a record: reduce to that field
  let f := m.getAppFn
  let field ← match f with
    | .proj .. => pure true
    | .const c _ => isProjectionFn c
    | _ => pure false
  if field then
    let m' ← whnfCore (← if f.isProj then pure m else return (← unfoldDefinition? m).getD m)
    if m' != m && !m'.isLambda then return m'
    if let .proj s i r := m'.getAppFn then
      let r' ← whnf r
      if r' != r then return ((Expr.proj s i r').beta m'.getAppArgs)
  let .const n _ := m.getAppFn | refuse "no rule for this term" m
  if (``SvmStep.ok) == n then refuse "raw state" m
  let env ← getEnv
  if env.find? n |>.any (·.isInductive) then refuse "no rule for this term" m
  let some (.defnInfo d) := env.find? n | refuse "no rule for this constant" m
  if d.value.getUsedConstants.any fun c => c == ``WellFounded.fix || c == ``WellFounded.Nat.fix || c == ``Nat.rec || (`brecOn).isSuffixOf c || (`rec).isSuffixOf c || (`fix).isSuffixOf c then
    refuse "loop or recursion: needs a summary" m
  let some m' ← unfoldDefinition? m | refuse "no rule for this constant" m
  if m'.isLambda then refuse "works on the raw state: needs a rule" m
  return m'

/-- `firstAccount input` is the first slot: `m = f (firstAccount input)`, or none if it does not occur. -/
def first? (m : Expr) : M (Option Expr) := do
  let p := mkApp (mkConst ``Input.firstAccount) (mkConst ``ACC_MEM_LO)
  let f ← kabstract m p
  return if f.hasLooseBVars then some (.lam `a (mkConst ``LeanSVM.Ptr) f .default) else none

/-- A run that only reads: the value, and the proof of `m t = .ok v t`. -/
partial def pureVal (now : Now) (m : Expr) : M (Option (Expr × Expr)) := do
  let m ← clean m
  match m.getAppFnArgs with
  | (``Pure.pure, as) => let v := as.back!; return some (v, ← mkEqRefl (← mkAppM ``SvmStep.ok #[v, now.t]))
  | (``Bind.bind, #[_, _, _, _, m, f]) =>
    let some (u, r) ← pureVal now m | return none
    let some (v, k) ← pureVal now (f.beta #[u]) | return none
    return some (v, ← mkAppOptM ``val_bind #[now.t, none, none, v, m, f, u, r, k])
  | (``ite, #[_, D, i, a, b]) =>
    let (C, hb) ← condition now D
    if C.isTrue || C.isFalse then return none
    let side (C m : Expr) : M (Option (Expr × Expr)) := withLocalDeclD `hc C fun hc => do
      let some (u, r) ← pureVal { now with facts := (C, hc) :: now.facts } m | return none
      return some (u, ← mkLambdaFVars #[hc] r)
    let some (u, ha) ← side C a | return none
    let some (w, hb') ← side (mkApp (mkConst ``Not) C) b | return none
    let ic ← synthInstance (mkApp (mkConst ``Decidable) C)
    let v ← mkAppOptM ``ite #[none, C, ic, u, w]
    return some (v, ← mkAppOptM ``val_if #[now.t, none, C, ic, D, i, a, b, u, w, hb, ha, hb'])
  | (``SolanaM.fail, _) | (``SolanaM.require, _) => return none
  | _ => match ← ruleOr now m with
    | some (.val v r) => return some (v, r)
    | some _ => return none
    | none => pureVal now (← openDef m)

/-- Runs `m` in state `now.t`; gives the tree and the proof of `Sim S hl (m t) tree`. -/
partial def run (now : Now) (m : Expr) : M (Expr × Expr) := do
  let e ← read
  let m ← clean m (zeta := false)
  modify fun s => { s with steps := s.steps + 1 }
  if (← IO.getEnv "ANYLEAN_TRACE").isSome then trace s!"{(← ppExpr m).pretty.take 160}"
  let sim (T : Expr) : Expr := e.lem ``Sim #[mkApp m now.t, T]
  let hint (T p : Expr) : M (Expr × Expr) := do
    let ty := sim T
    if (← IO.getEnv "ANYLEAN_CHECK").isSome then
      -- check every step on its own, innermost first, to find the one Lean cannot follow
      let ty' ← instantiateMVars (← mkForallFVars (← getLCtx).getFVars ty)
      let p' ← instantiateMVars (← mkLambdaFVars (← getLCtx).getFVars p)
      trace s!"checking {(← ppExpr m).pretty.take 160}"
      kernel (.thmDecl { name := ← mkFreshUserName `step, levelParams := [], type := ty', value := p' })
      trace "ok"
    return (T, ← mkExpectedTypeHint p ty)
  let leaf : M Unit := modify fun s => { s with leaves := s.leaves + 1 }
  let nE := mkNatLit e.n
  let err (er : Expr) : Expr := mkApp2 (mkConst ``Res.err) nE er
  -- only inside a do-block: elsewhere the pointer may occur in a proof, whose type would no longer fit
  if let some f ← (if m.isAppOf ``Bind.bind then first? m else pure none) then
    let (T, p) ← run now (f.beta #[rule.mkSlot e 0])
    return ← hint T (← mkAppOptM ``run_congr #[none, none, none, none, none, none, e.S, e.hl, now.t, none, none, none, ← mkAppM ``first_ptr #[e.S], f, none, p])
  if let .letE _ _ J body _ := m then
    -- a join point `J`: one path if both sides only pick its argument, else one path per side
    if let some (v, r) ← (try joined now J body catch x => do trace s!"no join: {← x.toMessageData.toString}"; pure none) then
      let (T, p) ← run now (J.beta #[v])
      return ← hint T (r T p)
    let (T, p) ← run now (body.instantiate1 J)
    return ← hint T p
  match m.getAppFnArgs with
  | (``Pure.pure, _) =>
    leaf
    let T := mkApp2 (mkConst ``Res.done) nE now.ws
    hint T (← mkAppM ``ends #[now.h])
  | (``SolanaM.fail, #[_, er]) =>
    leaf
    hint (err er) (e.lem ``fails #[now.t, er])
  | (``ite, #[_, D, i, a, b]) =>
    branch now D (fun hb T => do hint T.1 (← mkAppOptM ``run_eq #[none, none, none, none, none, none, e.S, e.hl, now.t, none, none, none, ← mkAppOptM ``ite_pick #[none, D, i, a, b, hb], T.2]))
      (fun hb T => do hint T.1 (← mkAppOptM ``run_eq #[none, none, none, none, none, none, e.S, e.hl, now.t, none, none, none, ← mkAppOptM ``ite_skip #[none, D, i, a, b, hb], T.2]))
      a b fun C ic hb T k T' k' => do
        let R ← mkAppOptM ``ite #[none, C, ic, T, T']
        hint R (e.lem ``split_if #[now.t, T, T', C, ic, D, i, a, b, hb, k, k'])
  | (``Bind.bind, #[_, _, α, _, q, f]) =>
    match q.getAppFnArgs with
    | (``Bind.bind, #[_, _, β, _, q', g]) =>
      let inner ← withLocalDeclD `a β fun a => do mkLambdaFVars #[a] (← mkBind (g.beta #[a]) f)
      let (T, p) ← run now (← mkBind q' inner)
      hint T (e.lem ``assoc #[now.t, α, β, f, T, q', g, p])
    | (``Pure.pure, as) =>
      let (T, p) ← run now (f.beta #[as.back!])
      hint T (e.lem ``bind_pure #[now.t, α, f, T, as.back!, p])
    | (``SolanaM.fail, #[_, er]) =>
      leaf
      hint (err er) (e.lem ``bind_fails #[now.t, α, f, er])
    | (``ite, #[_, D, i, a, b]) =>
      if let some (v, r) ← (try pureVal now q catch x => do trace s!"no merge: {(← x.toMessageData.toString).take 400}"; pure none) then
        let (T, p) ← run now (f.beta #[v])
        return ← hint T (e.lem ``bind_val #[now.t, α, q, f, T, v, r, p])
      let ty ← inferType m
      let via (l : Name) (hb : Expr) (T : Expr × Expr) : M (Expr × Expr) := do
        let fn ← withLocalDeclD `q (← inferType q) fun z => do mkLambdaFVars #[z] (← mkBind z f)
        let _ := ty
        hint T.1 (← mkAppOptM ``run_congr #[none, none, none, none, none, none, e.S, e.hl, now.t, none, none, none, ← mkAppOptM l #[none, D, i, a, b, hb], fn, none, T.2])
      branch now D (via ``ite_pick) (via ``ite_skip) (← mkBind a f) (← mkBind b f) fun C ic hb T k T' k' => do
        let R ← mkAppOptM ``ite #[none, C, ic, T, T']
        hint R (e.lem ``split_bind #[now.t, α, f, T, T', C, ic, D, i, a, b, hb, k, k'])
    | (``stackAlloc, #[sz]) | (``rawStackAlloc, #[sz]) =>
      let some raw ← lit? sz | refuse "computed stack size" q
      let s := (raw + 7) / 8 * 8
      unless s + 1 ≤ now.room do refuse "stack" q
      let room' := now.room - s
      withLocalDeclD `p (mkConst ``LeanSVM.Ptr) fun p' => withLocalDeclD `t (mkConst ``SvmState) fun t' => do
        withLocalDeclD `h (e.lem ``At #[now.ws, mkRawNatLit room', t']) fun h' => do
          let cells ← mkAppOptM ``List.nil #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``UInt64]]
          withLocalDeclD `b (← mkAppM ``Stk #[t', p', mkRawNatLit s, cells]) fun b' => do
            let (T, p) ← run { now with t := t', room := room', h := h', stk := some (p', s, cells, b') } (f.beta #[p'])
            let k ← mkLambdaFVars #[p', t', h', b'] p
            hint T (e.lem ``bind_alloc #[now.ws, mkRawNatLit now.room, now.t, T, f, now.h, sz, mkRawNatLit s, mkRawNatLit room',
              rflNat s, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit (s + 1)) (mkRawNatLit now.room) rflTrue, rflNat 0, rflNat room', k])
    | _ =>
      if let some (p₀, size, cells, b) := now.stk then
        if let (``rawStoreU64, #[q', v]) := q.getAppFnArgs then
          if let some (o, hp) ← onStack p₀ q' then
            let some k ← lit? o | refuse "computed offset" q
            unless k + 8 ≤ size do refuse "store outside the stack buffer" q
            return ← withLocalDeclD `t (mkConst ``SvmState) fun t' => do
              withLocalDeclD `h (e.lem ``At #[now.ws, mkRawNatLit now.room, t']) fun h' => do
                let cells' ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[mkRawNatLit k, v], cells]
                withLocalDeclD `b (← mkAppM ``Stk #[t', p₀, mkRawNatLit size, cells']) fun b' => do
                  let (T, p) ← run { now with t := t', h := h', stk := some (p₀, size, cells', b') } (f.beta #[mkConst ``Unit.unit])
                  let c ← mkLambdaFVars #[t', h', b'] p
                  hint T (e.lem ``bind_push #[now.ws, mkRawNatLit now.room, now.t, T, f, now.h, p₀, q', o, mkRawNatLit size, cells, b, v,
                    mkRawNatLit k, hp, rflNat k, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit (k + 8)) (mkRawNatLit size) rflTrue, rflTrue, c])
      if let some (l, hs) := e.refuse then if let .const (.str (.str _ "Input") p) _ := q.getAppFn then if p.startsWith "parseStrict" then
        unless ← withReducible (isDefEq now.t e.pre) do refuse "account parsing after the state changed" m
        let lem := `Ripsolve.Any ++ .mkSimple (l ++ (p.drop 11).toString)
        let r := mkAppN (mkConst lem) (e.base.extract 0 5 ++ #[e.S, e.cpi, q.appArg!] ++ hs)
        let er := if l == "short" then mkConst ``Err.notEnoughAccountKeys else q.appArg!
        leaf
        return ← hint (← mkAppOptM ``Res.err #[nE, er]) (e.lem ``bind_rejects #[α, q, f, now.t, er, r])
      if let .const g _ := q.getAppFn then if e.stops.contains g then
        let some (p₀, _, _, b) := now.stk | refuse "call without a stack buffer" q
        leaf
        let k ← mkLambdaFVars #[p₀] m
        if k.hasAnyFVar (· == now.t.fvarId!) then refuse "the call depends on the machine state" q
        let cells := now.stk.get!.2.2.1
        let T ← mkAppOptM ``Res.call #[nE, now.ws, cells, k]
        unless 2048 ≤ now.room do refuse "less than 2048 bytes of stack left at the call" m
        return ← hint T (e.lem ``stops #[now.ws, mkRawNatLit now.room, now.t, k, p₀, mkRawNatLit now.stk.get!.2.1, cells, now.h, b, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit 2048) (mkRawNatLit now.room) rflTrue])
      match ← ruleOr now q with
      | some (.val v r) =>
        let (T, p) ← run now (f.beta #[v])
        hint T (e.lem ``bind_val #[now.t, α, q, f, T, v, r, p])
      | some (.dead er hb) =>
        leaf
        hint (err er) (← mkAppM ``require_no #[hb])
      | some (.guard C v er r) =>
        leaf
        let (T, k) ← withLocalDeclD `hc C fun hc => do
          let (T, p) ← run { now with facts := (C, hc) :: now.facts } (f.beta #[v])
          return (T, ← mkLambdaFVars #[hc] p)
        let ic ← synthInstance (mkApp (mkConst ``Decidable) C)
        let R ← mkAppOptM ``ite #[none, C, ic, T, err er]
        hint R (e.lem ``bind_if #[now.t, α, q, f, T, v, er, C, ic, r, k])
      | some (.eff v ws' room' r) =>
        withLocalDeclD `t (mkConst ``SvmState) fun t' => do
          let ty := e.lem ``At #[ws', mkRawNatLit room', t']
          withLocalDeclD `h ty fun h' => do
            let (T, p) ← run { now with t := t', ws := ws', room := room', h := h', stk := none } (f.beta #[v])
            let k ← mkLambdaFVars #[t', h'] p
            hint T (e.lem ``bind_eff #[now.t, α, q, f, T, v, ws', mkRawNatLit room', r, k])
      | none =>
        let (T, p) ← run now (← mkBind (← openDef q) f)
        hint T p
  | _ =>
    if (← rule now m).isSome then
      let unit := mkConst ``Unit
      let f := .lam `u unit (← mkAppOptM ``Pure.pure #[mkConst ``SolanaM, none, unit, mkConst ``Unit.unit]) .default
      let (T, p) ← run now (← mkBind m f)
      hint T (e.lem ``unit_right #[now.t, T, m, p])
    else
      let (T, p) ← run now (← openDef m)
      hint T p
where
  joined (now : Now) (J body : Expr) : M (Option (Expr × (Expr → Expr → Expr))) := do
    let e ← read
    let .lam _ α _ _ := J | return none
    let jt ← inferType J
    withLocalDeclD `j jt fun j => do
      let (``ite, #[_, D, i, a, b]) := (body.instantiate1 j).headBeta.getAppFnArgs | return none
      -- `a = q >>= j`
      let rec tail (a : Expr) : M (Option Expr) := do
        let a := a.headBeta.consumeMData
        if a.getAppFn == j && a.getAppNumArgs == 1 then return some (← mkAppOptM ``Pure.pure #[mkConst ``SolanaM, none, α, a.appArg!])
        let (``Bind.bind, #[_, _, β, _, q, f]) := a.getAppFnArgs | return none
        withLocalDeclD `x β fun x => do
          let some r ← tail (f.beta #[x]) | return none
          if r.isAppOf ``Pure.pure && r.appArg! == x then return some q
          return some (mkAppN (mkConst ``Bind.bind [0, 0]) #[mkConst ``SolanaM, monadBind, β, α, q, ← mkLambdaFVars #[x] r])
      let (some a, some b) := (← tail a, ← tail b) | return none
      if a.containsFVar j.fvarId! || b.containsFVar j.fvarId! || D.containsFVar j.fvarId! then return none
      let (C, hb) ← condition now D
      if C.isTrue || C.isFalse then return none
      let side (C m : Expr) : M (Option (Expr × Expr)) := withLocalDeclD `hc C fun hc => do
        let some (u, r) ← pureVal { now with facts := (C, hc) :: now.facts } m | return none
        return some (u, ← mkLambdaFVars #[hc] r)
      let some (u, ha) ← side C a | return none
      let some (w, hb') ← side (mkApp (mkConst ``Not) C) b | return none
      let ic ← synthInstance (mkApp (mkConst ``Decidable) C)
      let v ← mkAppOptM ``ite #[none, C, ic, u, w]
      return some (v, fun T p => e.lem ``join #[now.t, α, T, C, ic, D, i, a, b, J, u, w, hb, ha, hb', p])
  /-- `q = p + o`, for the stack buffer at `p`. -/
  onStack (p q : Expr) : M (Option (Expr × Expr)) := do
    if q == p then return some (u64 0, ← mkAppM ``off0 #[p])
    if let (``HAdd.hAdd, #[_, _, _, _, a, o]) := q.getAppFnArgs then
      if a == p then return some (o, ← mkEqRefl q)
    return none
  mkBind (q f : Expr) : M Expr := do
    let α := (← inferType f).bindingDomain!
    return mkAppN (mkConst ``Bind.bind [0, 0]) #[mkConst ``SolanaM, monadBind, α, mkConst ``Unit, q, f]
  branch (now : Now) (D : Expr) (yes no : Expr → Expr × Expr → M (Expr × Expr)) (a b : Expr)
      (both : (C ic hb T k T' k' : Expr) → M (Expr × Expr)) : M (Expr × Expr) := do
    let (C, hb) ← condition now D
    if C.isTrue then return ← yes hb (← run now a)
    if C.isFalse then return ← no hb (← run now b)
    let side (C m : Expr) : M (Expr × Expr) := withLocalDeclD `hc C fun hc => do
      let (T, p) ← run { now with facts := (C, hc) :: now.facts } m
      return (T, ← mkLambdaFVars #[hc] p)
    let ic ← synthInstance (mkApp (mkConst ``Decidable) C)
    let (T, k) ← side C a
    let (T', k') ← side (mkApp (mkConst ``Not) C) b
    both C ic hb T k T' k'

/-! ### The command -/

def simpNames : List Name := [``decide_eq_true_eq, ``beq_iff_eq, ``bne_iff_ne, ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true',
  ``Bool.not_eq_true, ``Bool.not_eq_false', ``decide_eq_false_iff_not, ``beq_eq_false_iff_ne, ``ge_iff_le, ``gt_iff_lt, ``ne_eq, ``Bool.decide_eq_true, ``eq_self, ``Bool.true_eq_false, ``true_and, ``and_true, ``Bool.false_eq_true]

partial def errs (T : Expr) : MetaM Expr := do
  if T.isAppOfArity ``ite 5 then mkAppOptM ``errs_ite #[none, some (T.getArg! 1), some (T.getArg! 2), none, none, some (← errs (T.getArg! 3)), some (← errs (T.getArg! 4))]
  else mkAppOptM ``errs_err #[T.getAppArgs[0]!, T.appArg!]

def opEq (ix : Expr) (k : Nat) : MetaM (Expr × Expr) := do
  let v := mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``UInt8) (mkRawNatLit k) (.app (mkConst ``UInt8.instOfNat) (mkRawNatLit k))
  return (v, ← mkEq (← mkAppM ``byteArrayRead #[ix, mkRawNatLit 0]) v)

partial def parts (e : Expr) : List Expr := if e.isAppOfArity ``Prod.mk 4 then e.getArg! 2 :: parts (e.getArg! 3) else [e]

/-- `name.refuses`: too few accounts, or a repeated one among the first `n`, end in an error. Read with no premise on the accounts, up to the parser. -/
def refusals (prog : Expr) (n : Nat) (op : Option Nat) (name : Name) : MetaM Unit := do
  let me ← Term.TermElabM.run' do
    let me ← Term.elabTerm (← `(fun (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (b : AgaveTxBounds c ms sg ix) (cpi : VerifyCpiHandler) =>
      let S : HandlerContract.StrictInput.Prefix 0 c ms sg ix pid := anyone b
      (inp c ms sg ix pid (Nat.zero_le _), S.slots.sPreCpi cpi, ms.length < $(quote n), $(quote n) ≤ ms.length, HandlerContract.StrictInput.Aliased $(quote n) ms))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars me
  lambdaTelescope me fun xs body => do
    let #[_, ms, _, ix, pid, b, cpi] := xs | throwError "setup"
    let body := if body.isLet then body.letBody!.instantiate1 body.letValue! else body
    let [x, pre, shortT, longT, aliasT] := parts body | throwError "setup"
    let S ← mkAppOptM ``anyone #[none, none, none, none, some pid, some b]
    let hl ← mkAppM ``Nat.zero_le #[longT.appArg!]
    let go (hop : Array (Nat × Expr × Expr)) : MetaM Unit := do
      let thms ← simpNames.foldlM (fun (s : SimpTheorems) n => s.addConst n) {}
      let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      let env : Env := { base := xs.extract 0 5 ++ #[mkNatLit 0, S, hl], cpi, S, hl, x, n := 0, ms, ix, pid, pre, known := hop.toList, stops := [], simp := ctx, procs := #[← Simp.getSimprocs] }
      let h ← mkAppM ``At.start #[S, cpi, hl]
      let ws ← mkAppOptM ``List.nil #[← mkAppM ``Wr #[mkNatLit 0]]
      let one (l : String) (hs : Array Expr) : MetaM Expr := do
        let ((T, pf), _) ← (run { t := pre, ws, room := 4096, h, facts := [] } (prog.beta #[mkConst ``ACC_MEM_LO])).run { env with refuse := some (l, hs) } |>.run {}
        let T ← instantiateMVars T
        mkLambdaFVars hs (← mkAppM ``refused #[← errs T, ← instantiateMVars pf])
      let a ← withLocalDeclD `h shortT fun h => one "short" #[h]
      let b ← withLocalDeclD `l longT fun l => withLocalDeclD `al aliasT fun al => one "twice" #[l, al]
      let hyps := xs ++ hop.map (·.2.2)
      let ty ← mkForallFVars hyps (← mkArrow (mkOr shortT (mkAnd longT aliasT)) (← inferType a).bindingBody!)
      let pf ← instantiateMVars (← mkLambdaFVars hyps (← mkAppM ``split_refused #[a, b]))
      let d := .thmDecl { name := name ++ `refuses, levelParams := [], type := ← instantiateMVars ty, value := pf }
      kernel d; addDecl d
    match op with
    | none => go #[]
    | some k =>
      let (v, ty) ← opEq ix k
      withLocalDeclD `hop ty fun h => go #[(0, v, h)]

/-- `#read_handler name n [op k] [until f g] := prog` defines `name.tree` and proves `name.reads`. -/
syntax "#read_handler " ident num (&"op" num)? (&"until" ident+)? " := " term : command

elab_rules : command
  | `(#read_handler $nm:ident $k:num $[op $o:num]? $[until $stops:ident*]? := $p:term) => Command.liftTermElabM do
    let t0 ← IO.monoMsNow
    let stops := (← (stops.getD #[]).mapM fun s => realizeGlobalConstNoOverloadWithInfo s).toList
    let n := k.getNat
    let prog ← Term.elabTermEnsuringType p (← mkArrow (mkConst ``LeanSVM.Ptr) (mkApp (mkConst ``SolanaM) (mkConst ``Unit)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let prog ← instantiateMVars prog
    let me ← `(fun (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (hl : $(quote n) ≤ ms.length) =>
      fun (S : HandlerContract.StrictInput.Prefix $(quote n) c ms sg ix pid) (cpi : VerifyCpiHandler) => (inp c ms sg ix pid hl, S.slots.sPreCpi cpi))
    let me ← Term.elabTerm me none
    Term.synthesizeSyntheticMVarsNoPostponing
    lambdaTelescope (← instantiateMVars me) fun xs body => do
      let #[_, ms, _, ix, pid, hl, S, cpi] := xs | throwError "setup"
      let (_, #[_, _, x, pre]) := body.getAppFnArgs | throwError "setup"
      let go (hop : Option (Expr × Nat)) : MetaM Unit := do
        let thms ← simpNames.foldlM (fun (s : SimpTheorems) n => s.addConst n) {}
        -- the given account count, as rewrite rules
        let thms ← (List.range (n + 1)).foldlM (fun (s : SimpTheorems) k => do
          let h ← mkAppOptM ``count_ge #[none, none, none, none, none, none, some S, some hl, some (u64 k), some rflTrue]
          s.add (.other (`count ++ .mkSimple (toString k))) #[] (← mkExpectedTypeHint h (← mkEq (← mkAppM ``LE.le #[u64 k, ← mkAppM ``UInt64.ofNat #[← mkAppM ``List.length #[ms]]]) (mkConst ``True)))) thms
        let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
        let known := match hop with
          | some (h, k) => [(0, mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``UInt8) (mkRawNatLit k) (.app (mkConst ``UInt8.instOfNat) (mkRawNatLit k)), h)]
          | none => []
        let base := (xs.extract 0 5).push (← inferType hl).getAppArgs[2]! |>.push S |>.push hl
        let env : Env := { base, cpi, S, hl, x, n, ms, ix, pid, pre, known, stops, simp := ctx, procs := #[← Simp.getSimprocs] }
        let h ← mkAppM ``At.start #[S, cpi, hl]
        let ws ← mkAppOptM ``List.nil #[← mkAppM ``Wr #[mkNatLit n]]
        let ((T, pf), st) ← (run { t := pre, ws, room := 4096, h, facts := [] } (prog.beta #[mkConst ``ACC_MEM_LO])).run env |>.run {}
        let t1 ← IO.monoMsNow
        trace "read done"
        let name := (← getCurrNamespace) ++ nm.getId
        let treeN := name ++ `tree
        let T ← instantiateMVars T
        -- account addresses, in the arguments of a call, are the only thing that needs `S`
        let data := if T.containsFVar S.fvarId! then xs.extract 0 7 else xs.extract 0 6
        let v ← instantiateMVars (← mkLambdaFVars data T)
        if v.hasFVar || v.hasMVar then throwError "the tree depends on the proof"
        addDecl <| .defnDecl { name := treeN, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe }
        let hyps := xs ++ (match hop with | some (h, _) => #[h] | none => #[])
        let sim ← mkAppM ``Sim #[S, hl, mkApp (prog.beta #[mkConst ``ACC_MEM_LO]) pre, mkAppN (mkConst treeN) data]
        let pf ← instantiateMVars (← mkLambdaFVars hyps pf)
        let ty ← instantiateMVars (← mkForallFVars hyps sim)
        let sizeOf (e : Expr) : MetaM Nat := e.numObjs
        let sz ← sizeOf pf
        trace "tree ok"
        kernel (.thmDecl { name := name ++ `reads, levelParams := [], type := ty, value := pf })
        addDecl <| .thmDecl { name := name ++ `reads, levelParams := [], type := ty, value := pf }
        trace "reads ok"
        let no ← try refusals prog n (o.map (·.getNat)) name; pure "" catch e => pure s!"; NO refusal lemma: {(← e.toMessageData.toString).take 300}"
        let t2 ← IO.monoMsNow
        let said := m!"{name}: {st.leaves} paths, {st.steps} steps; read {t1 - t0} ms, Lean check {t2 - t1} ms; proof {sz} nodes, tree {← sizeOf v} nodes{no}"
        if no != "" || (← IO.getEnv "ANYLEAN_VERBOSE").isSome then logInfo said
      match o with
      | none => go none
      | some o =>
        let k := o.getNat
        let ty ← mkEq (← mkAppM ``byteArrayRead #[ix, mkRawNatLit 0]) (mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``UInt8) (mkRawNatLit k) (.app (mkConst ``UInt8.instOfNat) (mkRawNatLit k)))
        withLocalDeclD `hop ty fun h => go (some (h, k))
end Ripsolve.Any.Read
