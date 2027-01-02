import Lean
open Lean Elab Command Language

/-! Mend FILE MODULE: replays a file. A command that still holds is taken as it is. For one that fails this program says so on
stdout and tries the texts it gets on stdin, one JSON line each, until it is told which one to take. It proves nothing itself. -/

def say (j : Json) : IO Unit := do let o ← IO.getStdout; o.putStrLn j.compress; o.flush

partial def theoremVal? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Lean.Parser.Command.in then theoremVal? stx[2] else
  if stx.isOfKind ``Lean.Parser.Command.declaration && stx[1].isOfKind ``Lean.Parser.Command.theorem then some stx[1][3] else none

structure Tried where
  st : Command.State
  ok : Bool
  cut : Bool
  parse : Bool
  ms : Nat
  errs : Array (Nat × Nat × String)
  hints : Array String := #[]
  warns : Array (Nat × Nat × String) := #[]
  goal : Option String := none

/-- An earlier try: Lean takes up a proof again at the first step that differs, as it does in the editor. -/
structure Kept where
  text : String
  stx : Syntax
  snap : SnapshotTask DynamicSnapshot

def common (a b : String) : Nat := Id.run do
  let (a, b) := (a.toUTF8, b.toUTF8)
  let mut i := 0
  while i < a.size && i < b.size && a[i]! == b[i]! do i := i + 1
  return i

def closest (ks : Array Kept) (text : String) : Option Kept :=
  (ks.foldl (fun (b : Option (Nat × Kept)) k =>
    let n := common k.text text
    match b with
    | some (m, _) => if m ≥ n then b else some (n, k)
    | none => some (n, k)) none).map (·.2)

/-- Has a finished step already reported an error? Then the verdict on this text is known. -/
partial def failed (t : SnapshotTree) : BaseIO Bool := do
  if t.element.diagnostics.msgLog.hasErrors then return true
  for c in t.children do
    if ← IO.hasFinished c.task then
      if ← failed c.task.get then return true
  return false

/-- The goals in front of byte `at_` of the text. -/
def goalsAt (st : Command.State) (map : FileMap) (at_ : Nat) : IO (Option String) := do
  for tree in st.infoState.trees do
    if let g :: _ := tree.goalsAt? map ⟨at_⟩ then
      let ci := { g.ctxInfo with mctx := g.tacticInfo.mctxBefore }
      return some (← ci.ppGoals g.tacticInfo.goalsBefore).pretty
  return none

/-- Every command of `text`, one after the other. With `keep` the first one starts from the closest earlier try. -/
partial def try_ (st0 : Command.State) (text : String) (ms : Nat) (lint := false) (keep : Option (IO.Ref (Array Kept)) := none)
    (stop := false) (goal := false) (many := false) : IO Tried := do
  let ictx := Parser.mkInputContext text "<cand>"
  let tk ← IO.CancelToken.new
  let done ← IO.mkRef false
  let t0 ← IO.monoMsNow
  let prom1 : IO.Promise DynamicSnapshot ← IO.Promise.new
  let early ← IO.mkRef false
  let timer ← IO.asTask (prio := .dedicated) do
    while !(← done.get) do
      if (← IO.monoMsNow) - t0 > ms then tk.set; break
      if keep.isSome && stop then
        if ← IO.hasFinished prom1.result! then
          if ← failed (toSnapshotTree prom1.result!.get) then early.set true; tk.set; break
      IO.sleep 10
  let mut st := { st0 with messages := {}, infoState := { enabled := lint || goal } }
  let mut ps : Parser.ModuleParserState := {}
  let mut parse := false; let mut thrown := false; let mut first := true; let mut more : Array Message := #[]
  let mut errs : Array (Nat × Nat × String) := #[]
  repeat
    let sc := st.scopes.head!
    let (stx, ps', msgs) := Parser.parseCommand ictx
      { env := st.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls } ps {}
    if msgs.hasErrors then parse := true; errs := errs.push (ps'.pos.byteIdx, ps'.pos.byteIdx, "parse"); break
    ps := ps'
    if Parser.isTerminalCommand stx then break
    -- a mend is one command, never two
    if !first && !many then parse := true; errs := errs.push (ps'.pos.byteIdx, ps'.pos.byteIdx, "parse"); break
    let prom : IO.Promise DynamicSnapshot ← if first then pure prom1 else IO.Promise.new
    let kept := if first then keep else none
    let old ← match kept with
      | some r => pure (closest (← r.get) text)
      | none => pure none
    let bundle : SnapshotBundle DynamicSnapshot := { old? := old.map (fun k => ⟨k.stx, k.snap⟩), «new» := prom }
    let snap? := if kept.isSome then some bundle else none
    let ctx : Command.Context := { fileName := "<cand>", fileMap := ictx.fileMap, snap?, cancelTk? := some tk }
    let ref ← IO.mkRef st
    match ← ((elabCommandTopLevel stx) ctx ref).toBaseIO with
    | .ok _ => pure ()
    | .error _ => thrown := true
    st ← ref.get
    prom.resolve <| .ofTyped { diagnostics := .empty : SnapshotLeaf }
    first := false
    if let some r := kept then
      let snap : SnapshotTask DynamicSnapshot := { stx? := some stx, task := prom.result!, cancelTk? := none }
      -- what the steps said stands in their snapshots
      for x in (toSnapshotTree snap.get).getAll do more := more ++ x.diagnostics.msgLog.toArray
      r.modify fun a => (if a.size ≥ 10 then a.eraseIdx! 0 else a).push { text, stx, snap }
    if thrown || (← tk.isSet) then break
  let cut := (← tk.isSet) && !(← early.get)
  done.set true
  let _ ← IO.wait timer
  let said := more.toList ++ st.messages.toList
  for m in said do
    let s ← m.data.toString
    -- `sorry` is no proof
    if m.severity == .error || (s.splitOn "declaration uses").length > 1 then
      errs := errs.push ((ictx.fileMap.ofPosition m.pos).byteIdx, (ictx.fileMap.ofPosition (m.endPos.getD m.pos)).byteIdx, (s.take 700).toString)
  let mut hints : Array String := #[]
  let mut warns := #[]
  for m in said do
    if m.severity == .warning then
      warns := warns.push ((ictx.fileMap.ofPosition m.pos).byteIdx, (ictx.fileMap.ofPosition (m.endPos.getD m.pos)).byteIdx, ((← m.data.toString).take 400).toString)
    if m.severity == .information then
      let s ← m.data.toString
      if (s.splitOn "Try this").length > 1 then hints := hints.push s
  errs := errs.qsort (fun a b => a.1 < b.1)
  let goal ← if goal then goalsAt st ictx.fileMap ((errs[0]?.map (·.1)).getD 0) else pure none
  return { st := { st with messages := {}, infoState := { enabled := false } }, warns, goal, ok := errs.isEmpty && !cut && !(← early.get) && !thrown && !parse, cut, parse, ms := (← IO.monoMsNow) - t0, errs, hints }

def spans (a : Array (Nat × Nat × String)) : Json :=
  Json.arr ((a.toList.take 6).map fun (a, b, m) => Json.mkObj [("a", a), ("b", b), ("m", m)]).toArray

def report (kind : String) (r : Tried) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("kind", Json.str kind), ("ok", r.ok), ("cut", r.cut), ("parse", r.parse), ("ms", r.ms), ("hints", toJson r.hints),
    ("errs", spans r.errs), ("warns", spans r.warns)] ++ (r.goal.map fun g => ("goal", Json.str g)).toList ++ extra)

unsafe def main (args : List String) : IO UInt32 := do
  let [file, mod] := args | IO.eprintln "FILE MODULE"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let src ← IO.FS.readFile file
  let ictx := Parser.mkInputContext src file
  let (header, ps0, msgs) ← Parser.parseHeader ictx
  let opts : Options := ({} : Options).setBool `Elab.async false
  let (env, msgs) ← processHeader header opts msgs ictx (leakEnv := true) (mainModule := mod.toName)
  if msgs.hasErrors then
    for m in msgs.toList do IO.eprintln (← m.toString)
    return 3
  let inp ← IO.getStdin
  let mut st := Command.mkState env msgs opts
  let mut ps := ps0
  say (Json.mkObj [("kind", "start"), ("at", ps0.pos.byteIdx)])
  repeat
    let sc := st.scopes.head!
    let (stx, ps', msgs) := Parser.parseCommand ictx
      { env := st.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls } ps {}
    ps := ps'
    if Parser.isTerminalCommand stx then break
    let some b := stx.getPos? | continue
    let some e := stx.getTailPos? | continue
    let whole := String.Pos.Raw.extract ictx.fileMap.source b e
    let r ← try_ st whole 600000
    let r := if msgs.hasErrors then { r with ok := false, errs := #[(0, 0, "does not parse")] } else r
    if r.ok then st := r.st; continue
    let val := if msgs.hasErrors then none else ((theoremVal? stx).bind (·.getPos?)).map fun v => v.byteIdx - b.byteIdx
    say (report "broken" r [("from", b.byteIdx), ("to", e.byteIdx), ("line", (ictx.fileMap.toPosition b).line),
      ("text", whole), ("val", match val with | some v => toJson v | none => Json.null)])
    let keep ← IO.mkRef (#[] : Array Kept)
    repeat
      let .ok j := Json.parse (← inp.getLine) | IO.eprintln "no answer"; return 4
      let .ok t := j.getObjValAs? String "text" | IO.eprintln "no text"; return 4
      let flag := fun (name : String) => (j.getObjValAs? Bool name).toOption.getD false
      let take := flag "take"
      -- what is taken, and the last look at a text, are run from the beginning
      let fresh := flag "fresh" || flag "lint" || flag "goal" || take
      let r ← try_ st t ((j.getObjValAs? Nat "ms").toOption.getD 600000) (lint := flag "lint")
        (keep := if fresh then none else some keep) (stop := flag "stop") (goal := flag "goal") (many := take)
      say (report "try" r)
      if take then st := r.st; break
  say (Json.mkObj [("kind", "end")])
  return 0
