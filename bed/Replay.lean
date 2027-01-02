import Lean
open Lean Elab Command Language

/-! Replay FILE JOBS OUT SECONDS. Every theorem gets a stub for its proof; a theorem in JOBS is first tried with each candidate. -/
namespace Bed

structure Cand where
  id : String
  text : String
  deriving FromJson, ToJson

structure Job where
  line : Nat
  cands : Array Cand
  deriving FromJson, ToJson

def okAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound, `Bed.stub]

/-- The declaration value of a `theorem` command, if `stx` is one. -/
partial def theoremVal? (stx : Syntax) : Option (Syntax × Syntax) :=
  if stx.isOfKind ``Lean.Parser.Command.in then theoremVal? stx[2] else
  if stx.isOfKind ``Lean.Parser.Command.declaration && stx[1].isOfKind ``Lean.Parser.Command.theorem then
    some (stx[1][1], stx[1][3]) else none

def parse (st : Command.State) (text : String) : Syntax × Bool :=
  let ictx := Parser.mkInputContext text "<cand>"
  let sc := st.scopes.head!
  let pm := { env := st.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls }
  let (stx, ps, msgs) := Parser.parseCommand ictx pm {} {}
  let rest := String.Pos.Raw.extract text ps.pos text.rawEndPos
  (stx, msgs.hasErrors || ps.recovering || !(rest.all Char.isWhitespace))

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

def run (st : Command.State) (text : String) (stx : Syntax) (ms : Nat) (keep : Option (IO.Ref (Array Kept)) := none)
    (stop := false) : IO (Command.State × Bool × Nat) := do
  let tk ← IO.CancelToken.new
  let done ← IO.mkRef false
  let prom : IO.Promise DynamicSnapshot ← IO.Promise.new
  let early ← IO.mkRef false
  let timer ← IO.asTask (prio := .dedicated) do
    let t0 ← IO.monoMsNow
    while !(← done.get) do
      if (← IO.monoMsNow) - t0 > ms then tk.set; break
      if keep.isSome && stop then
        if ← IO.hasFinished prom.result! then
          if ← failed (toSnapshotTree prom.result!.get) then early.set true; tk.set; break
      IO.sleep 10
  let old ← match keep with
    | some r => pure (closest (← r.get) text)
    | none => pure none
  let bundle : SnapshotBundle DynamicSnapshot := { old? := old.map (fun k => ⟨k.stx, k.snap⟩), «new» := prom }
  let snap? := if keep.isSome then some bundle else none
  let ctx : Command.Context := { fileName := "<cand>", fileMap := text.toFileMap, snap?, cancelTk? := some tk }
  let ref ← IO.mkRef { st with messages := {}, infoState := { enabled := false } }
  let t0 ← IO.monoMsNow
  let r ← ((elabCommandTopLevel stx) ctx ref).toBaseIO
  let t1 ← IO.monoMsNow
  let early ← early.get
  let cut := (← tk.isSet) && !early
  done.set true
  let _ ← IO.wait timer
  let mut st' ← ref.get
  prom.resolve <| .ofTyped { diagnostics := .empty : SnapshotLeaf }
  if let some r := keep then
    let snap : SnapshotTask DynamicSnapshot := { stx? := some stx, task := prom.result!, cancelTk? := none }
    let mut log : MessageLog := {}
    for x in (toSnapshotTree snap.get).getAll do log := log ++ x.diagnostics.msgLog
    st' := { st' with messages := log ++ st'.messages }
    r.modify fun a => (if a.size ≥ 10 then a.eraseIdx! 0 else a).push { text, stx, snap }
  let thrown := match r with | .ok _ => false | .error _ => true
  return (st', (thrown && !early) || cut, t1 - t0)

def firstError (st : Command.State) : IO String := do
  for m in st.messages.toList do
    if m.severity == .error then
      let s ← m.data.toString
      return (s.take 300).toString
  return ""

/-- The errors of a run, in the order of the text: byte offsets after `base`, and the words. -/
def errorsOf (st : Command.State) (text : String) (base : Nat) : IO Json := do
  let fm := text.toFileMap
  let mut xs : Array (Nat × Json) := #[]
  for m in st.messages.toList do
    if m.severity == .error then
      let a := (fm.ofPosition m.pos).byteIdx - base
      let b := (fm.ofPosition (m.endPos.getD m.pos)).byteIdx - base
      let s ← m.data.toString
      xs := xs.push (a, Json.mkObj [("a", a), ("b", b), ("m", ((s.take 700).toString : String))])
  return Json.arr ((xs.qsort (fun x y => x.1 < y.1)).toList.take 6 |>.map (·.2)).toArray

/-- The words of every "Try this" message, in the order of the text. -/
def hintsOf (st : Command.State) : IO Json := do
  let mut xs : Array String := #[]
  for m in st.messages.toList do
    if m.severity == .information then
      let s ← m.data.toString
      if (s.splitOn "Try this").length > 1 then xs := xs.push s
  return toJson xs

/-- New constants of `new`, and whether one of them names the stub or `sorryAx` by itself. -/
def cheats (old new : Environment) : Bool := Id.run do
  let mut bad := false
  for (n, c) in new.constants.map₂.toList do
    if !old.constants.map₂.contains n then
      let used := c.getUsedConstantsAsSet
      if used.contains `Bed.stub || used.contains ``sorryAx then bad := true
  return bad

def axiomsOf (st : Command.State) (n : Name) : IO (Array Name) := do
  let ctx : Command.Context := { fileName := "", fileMap := "".toFileMap, snap? := none, cancelTk? := none }
  let ref ← IO.mkRef st
  let r ← ((liftCoreM (collectAxioms n)) ctx ref).toBaseIO
  match r with | .ok a => return a | .error _ => return #[`unknown]

partial def idents (stx : Syntax) (acc : Array (Name × String)) : Array (Name × String) :=
  match stx with
  | .ident _ raw n _ => acc.push (n, raw.toString)
  | .node _ _ as => as.foldl (fun a s => idents s a) acc
  | _ => acc

/-- The theorems and definitions that the original proof names: `(theorems, definitions)`. -/
def namesUsed (st : Command.State) (v : Syntax) : IO (Array String × Array String) := do
  let sc := st.scopes.head!
  let mut ths := #[]; let mut defs := #[]
  for (n, raw) in idents v #[] do
    for (c, rest) in ResolveName.resolveGlobalName st.env sc.opts sc.currNamespace sc.openDecls n do
      if rest.isEmpty then
        match st.env.find? c with
        | some (.thmInfo _) => if !ths.contains raw then ths := ths.push raw
        | some (.defnInfo _) =>
          -- words of the core library such as `rfl` and `id` are not definitions to open
          let core := match st.env.getModuleIdxFor? c with
            | some i => (st.env.header.moduleNames[i.toNat]!).getRoot == `Init
            | none => false
          if !core && !defs.contains raw then defs := defs.push raw
        | _ => pure ()
  return (ths, defs)

def list (xs : Array String) : String := ", ".intercalate xs.toList

def oracle (ths defs : Array String) : Array Cand :=
  let all := ths ++ defs
  let a := list all
  #[⟨"o_grind", s!"by grind +lax [{a}]"⟩,
    ⟨"o_simpgrind", s!"by intros; (try simp only [{a}] at *) <;> grind +lax [{a}]"⟩,
    ⟨"o_simpomega", s!"by intros; simp_all [{a}] <;> omega"⟩]

/-- Backtracking search that is given exactly the lemmas of the original proof. -/
def oracle2 (ths defs : Array String) : Array Cand :=
  let t := list ths
  let add := (if ths.isEmpty then "" else s!" (add unsafe 50% apply [{t}])") ++ (if defs.isEmpty then "" else s!" (add norm unfold [{list defs}])")
  let un := " ".intercalate defs.toList
  #[⟨"p_elim", s!"by intros; solve_by_elim (maxDepth := 20) [{t}]"⟩,
    ⟨"p_elim_cons", s!"by intros; repeat' first | assumption | rfl | constructor | solve_by_elim (maxDepth := 12) [{t}]"⟩,
    ⟨"p_unfold_elim", s!"by intros; (try unfold {un} at *) <;> solve_by_elim (maxDepth := 12) [{t}]"⟩,
    ⟨"p_aesop", s!"by aesop{add}"⟩,
    ⟨"p_aesop_grind", s!"by aesop{add} (add unsafe 10% (by omega)) (add unsafe 5% (by grind))"⟩,
    ⟨"p_split_grind", s!"by intros; repeat' first | assumption | rfl | omega | (apply And.intro) | (apply Iff.intro) | intro _ | split | grind +lax [{list (ths ++ defs)}]"⟩]

end Bed
open Bed

unsafe def main (args : List String) : IO UInt32 := do
  let [file, jobsFile, out, secs] := args | IO.eprintln "FILE JOBS OUT SECONDS"; return 2
  let ms := secs.toNat! * 1000
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let jobs : Std.HashMap Nat Job ← do
    let mut m := {}
    for l in (← IO.FS.lines jobsFile) do
      match Json.parse l >>= fromJson? (α := Job) with
      | .ok j => m := m.insert j.line j
      | .error e => throw (IO.userError e)
    pure m
  -- what an earlier run that died has done
  let mut seen : Std.HashSet String := {}
  if ← System.FilePath.pathExists out then
    for l in (← IO.FS.lines out) do
      match Json.parse l with
      | .ok j => seen := seen.insert s!"{(j.getObjValD "line").compress}/{(j.getObjValAs? String "id").toOption.getD ""}"
      | _ => pure ()
  let h ← IO.FS.Handle.mk out .append
  let say (fs : List (String × Json)) : IO Unit := do h.putStrLn (Json.mkObj fs).compress; h.flush
  let src0 ← IO.FS.readFile file
  let extra := ((← IO.getEnv "BED_IMPORTS").getD "BedStub").splitOn ","
  let src := " ".intercalate (extra.map ("import " ++ ·)) ++ " " ++ src0
  let ictx := Parser.mkInputContext src file
  let (header, ps0, msgs) ← Parser.parseHeader ictx
  let opts : Options := ({} : Options) |>.setBool `Elab.async false |>.setBool `autoImplicit false
  let (env, msgs) ← processHeader header opts msgs ictx (leakEnv := true)
  if msgs.hasErrors then
    for m in msgs.toList do IO.eprintln (← m.toString)
    return 3
  let mut st := Command.mkState env msgs opts
  let mut ps := ps0
  let last := jobs.fold (fun a k _ => max a k) 0
  let mut stubs := 0; let mut kept := 0
  repeat
    let sc := st.scopes.head!
    let pm := { env := st.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls }
    let (stx, ps', _) := Parser.parseCommand ictx pm ps {}
    ps := ps'
    if Parser.isTerminalCommand stx then break
    let some b := stx.getPos? | continue
    let some e := stx.getTailPos? | continue
    let whole := String.Pos.Raw.extract src b e
    let line := (ictx.fileMap.toPosition b).line
    if line > last then break
    match theoremVal? stx with
    | none =>
      let (st', _, _) ← run st whole (parse st whole).1 3600000
      if st'.messages.hasErrors then IO.eprintln s!"{file}:{line}: {← firstError st'}"
      st := { st' with messages := {} }
    | some (ident, v) =>
      let some vb := v.getPos? | continue
      let pre := String.Pos.Raw.extract src b vb
      let idLine := (ictx.fileMap.toPosition (ident.getPos?.getD b)).line
      if let some job := jobs[idLine]? then
        let (ths, defs) ← namesUsed st v
        let orig := String.Pos.Raw.extract src vb e
        let base := #[(⟨"orig", orig⟩ : Cand)]
        let cands := base ++ (if job.cands.any (fun (c : Cand) => c.id == "oracle") then oracle ths defs else #[]) ++
          (if job.cands.any (fun (c : Cand) => c.id == "oracle2") then oracle2 ths defs else #[]) ++
          job.cands.filter (fun (c : Cand) => !(c.id.startsWith "oracle"))
        if job.cands.any (fun (c : Cand) => c.id == "ask") then
          let out ← IO.getStdout; let inp ← IO.getStdin
          out.putStrLn (Json.mkObj [("ask", idLine)]).compress; out.flush
          let keep ← IO.mkRef (#[] : Array Kept)
          repeat
            let l ← inp.getLine
            let .ok j := Json.parse l | break
            let .ok v := j.getObjValAs? String "text" | break
            let lim := (j.getObjValAs? Nat "ms").toOption.getD ms
            let text := pre ++ v
            let (cs, bad) := parse st text
            let base := pre.utf8ByteSize
            if bad then
              -- where the parser stopped
              let sc := st.scopes.head!
              let ic := Parser.mkInputContext text "<cand>"
              let (_, pend, _) := Parser.parseCommand ic
                { env := st.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls } {} {}
              out.putStrLn (Json.mkObj [("ok", false), ("ms", 0), ("parse", true),
                ("errs", Json.arr #[Json.mkObj [("a", pend.pos.byteIdx - base), ("b", pend.pos.byteIdx - base), ("m", "parse")]])]).compress
              out.flush; continue
            let mut (st', cut, t) ← run st text cs lim (some keep) ((j.getObjValAs? Bool "stop").toOption.getD false)
            -- what holds is run once more from the beginning
            if !cut && !st'.messages.hasErrors then (st', cut, t) ← run st text cs (max lim 60000)
            let errs ← errorsOf st' text base
            let mut ok := !cut && !st'.messages.hasErrors
            if ok then
              let sc := st.scopes.head!
              let name := sc.currNamespace ++ ident[0].getId
              match [name, mkPrivateName st'.env name, ident[0].getId].find? (st'.env.contains ·) with
              | none => ok := false
              | some n =>
                let ax ← axiomsOf st' n
                if cheats st.env st'.env || ax.any (!okAxioms.contains ·) then ok := false
            out.putStrLn (Json.mkObj [("ok", ok), ("ms", t), ("cut", cut), ("errs", errs), ("hints", ← hintsOf st')]).compress; out.flush
        else for c in cands do
          if seen.contains s!"{idLine}/{c.id}" then continue
          say [("line", idLine), ("id", c.id), ("start", true)]
          let text := if c.id == "orig" then pre ++ c.text else pre ++ ":= " ++ c.text
          let (cs, bad) := parse st text
          if bad then say [("line", idLine), ("id", c.id), ("ok", false), ("ms", 0), ("cut", false), ("err", "parse"), ("ax", Json.arr #[])]; continue
          let free := match st.scopes with
            | sc :: r => { st with scopes := { sc with opts := sc.opts.set `maxHeartbeats (0 : Nat) } :: r }
            | [] => st
          let (st', cut, t) ← run (if c.id == "orig" then st else free) text cs (if c.id == "orig" then 600000 else ms)
          let mut ok := !cut && !st'.messages.hasErrors
          let mut err ← firstError st'
          let mut ax : Array Name := #[]
          if ok then
            let sc := st.scopes.head!
            let name := sc.currNamespace ++ ident[0].getId
            let found := [name, mkPrivateName st'.env name, ident[0].getId].find? (st'.env.contains ·)
            match found with
            | none => ok := false; err := "no such constant"
            | some n =>
              ax ← axiomsOf st' n
              if cheats st.env st'.env then ok := false; err := "names the stub"
              else if ax.any (!okAxioms.contains ·) then err := "axioms"
          say [("line", idLine), ("id", c.id), ("ok", ok), ("ms", t), ("cut", cut), ("err", err),
            ("ax", toJson ((ax.filter (!okAxioms.contains ·)).map (fun (a : Name) => a.toString)))]
      let stub := pre ++ ":= Bed.stub"
      let (ss, bad) := parse st stub
      let (st', cut, _) ← run st stub ss 600000
      if bad || cut || st'.messages.hasErrors then
        kept := kept + 1
        let (st'', _, _) ← run st whole (parse st whole).1 3600000
        if st''.messages.hasErrors then IO.eprintln s!"{file}:{line}: {← firstError st''}"
        st := { st'' with messages := {} }
      else stubs := stubs + 1; st := { st' with messages := {} }
  say [("line", 0), ("id", "end"), ("stubs", stubs), ("kept", kept)]
  return 0
