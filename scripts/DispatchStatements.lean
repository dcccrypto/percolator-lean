import Percolator.Verify.TypedCertifiedIndex

/- Print the declarations and their audit views with lake env lean scripts/DispatchStatements.lean. -/
open Lean Meta LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedChainComposition

/-- Unfold the statement wrappers and the pinned data, leaving the program bodies opaque. -/
private def auditType (ty : Expr) : MetaM Expr := do
  let wrappers := [``Dispatches, ``CursorReplayChainCommit, ``RejectsFrom, ``CursorChainCommit,
    ``isDeadOp, ``route, ``liveOps]
  let pins := ["rows", "expectedElfSize", "expectedSha256Hex"]
  Meta.transform ty (pre := fun e => do
    let some n := e.getAppFn.constName? | return .continue
    let .str ns label := n | return .continue
    if n ∈ wrappers || ns == `Percolator.IxOp || (ns.getPrefix == `Percolator.Verify && label ∈ pins) then
      let some body ← unfoldDefinition? e | throwError "Cannot unfold {n}"
      return .visit body
    return .continue)

private def hasFoldedPin (e : Expr) : Bool :=
  let wrappers := [``Dispatches, ``CursorReplayChainCommit, ``RejectsFrom, ``CursorChainCommit,
    ``isDeadOp, ``route, ``liveOps]
  let pins := ["rows", "expectedElfSize", "expectedSha256Hex"]
  (e.find? fun sub =>
    match sub.getAppFn.constName? with
    | some n =>
      match n with
      | .str ns label => n ∈ wrappers || ns == `Percolator.IxOp || (ns.getPrefix == `Percolator.Verify && label ∈ pins)
      | _ => false
    | none => false).isSome

run_meta do
  let mut rows := #[]
  let mut core := #[]
  for (name, info) in (← getEnv).constants do
    unless name.getPrefix.getPrefix == `Percolator.Verify && info.isTheorem do continue
    if name.getPrefix == `Percolator.Verify.TypedCertifiedCore ||
        (name.getPrefix == `Percolator.Verify.TypedChainComposition && name.getString!.startsWith "dispatch_") then
      core := core.push name
    let some head := info.type.getForallBody.getAppFn.constName? | continue
    if head ∈ [``Dispatches, ``CursorReplayChainCommit, ``RejectsFrom] then
      rows := rows.push (name, head)
  for (head, expected) in [(``Dispatches, 10), (``CursorReplayChainCommit, 10), (``RejectsFrom, 8)] do
    let found := rows.countP (·.2 == head)
    unless found == expected do throwError "Expected {expected} declarations of {head}, found {found}"
  unless core.size == 14 do throwError "Expected 14 Core declarations, found {core.size}"
  let some body := (← getConstInfo ``Percolator.Core.dispatch).value? | throwError "Missing Core dispatcher"
  let expandedCore ← auditType body
  if hasFoldedPin expandedCore then throwError "Core routing retained folded pin or opcode wrapper"
  logInfo m!"Core routing {expandedCore}"
  for name in (rows.map Prod.fst ++ core).qsort (fun a b => a.toString < b.toString) do
    let ty := (← getConstInfo name).type
    let expanded ← auditType ty
    if hasFoldedPin expanded then throwError "Expanded {name} retained folded pin or dispatch wrapper"
    logInfo m!"{name} : {ty}\nExpanded {name} : {expanded}"
