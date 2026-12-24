/-
FeedRelay Lean reader (r19, council r18 #1): prints, for ONE Lean file, how Lean's OWN parser classifies every character:
  `S` inside a string literal (chunk atoms of an interpolated string included: the text of a hole `{..}` is code, not string),
  `C` comment (line, block, doc `/-- -/` and module doc `/-! -/`),
  `T` any other token (identifier, keyword, symbol, number, character literal, name literal),
  ` ` white space outside a string literal.
The file is read as BYTES; a CR byte, a NUL byte or invalid UTF-8 is refused. The header is processed (so the imported modules' syntax is known) and every
command is parsed with `Lean.Parser.parseCommand` (no elaboration). A parse error is a failure: the checker never reads a file Lean cannot parse.
Output: line 1 `LEANSCAN <lean version> <number of characters>`, line 2 the class string (one character per source character).
ci/check-funding-claims.py `leancross` compares that string with its own lexer's classes for the five scoped Lean files (CI job `feedrelay`).
usage (companions dir, pins built): lake env lean --run ci/feedrelay_leanscan.lean <file>
-/
import Lean
open Lean Parser Elab

/-- (start byte, end byte, class) of every token below `stx`; `cls` is the class the enclosing node gives its atoms -/
partial def walk (stx : Syntax) (cls : Char) (out : Array (Nat × Nat × Char)) : Array (Nat × Nat × Char) :=
  let add (info : SourceInfo) (out : Array (Nat × Nat × Char)) :=
    match info.getPos?, info.getTailPos? with
    | some p, some e => out.push (p.byteIdx, e.byteIdx, cls)
    | _, _ => out
  match stx with
  | .missing => out
  | .atom info _ => add info out
  | .ident info .. => add info out
  | .node _ k args =>
    let cls' :=
      if k == strLitKind || k == interpolatedStrLitKind then 'S'
      else if k == ``Command.docComment || k == ``Command.moduleDoc then 'C'
      else cls
    args.foldl (fun o a => walk a cls' o) out

/-- the class string of one file, or the reason Lean (or the byte rules) refuse it -/
unsafe def scanFile (path : String) : IO (Except String String) := do
  let bytes ← IO.FS.readBinFile path
  if bytes.data.any (· == 13) then return .error "CR byte refused"
  if bytes.data.any (· == 0) then return .error "NUL byte refused"
  let some input := String.fromUTF8? bytes | return .error "not valid UTF-8"
  let inputCtx := mkInputContext input path (normalizeLineEndings := false)
  let (header, mps, msgs0) ← parseHeader inputCtx
  let (env, msgs1) ← processHeader header {} msgs0 inputCtx
  let mut msgs := msgs1
  let mut toks := walk header.raw 'T' #[]
  let mut st := mps
  let mut fuel := input.utf8ByteSize + 1
  while fuel > 0 do
    fuel := fuel - 1
    let (stx, st', msgs') := parseCommand inputCtx { env := env, options := {} } st msgs
    msgs := msgs'
    st := st'
    toks := walk stx 'T' toks
    if isTerminalCommand stx then break
  if msgs.hasErrors then
    let mut t := ""
    for m in msgs.toList do t := t ++ (← m.toString).trimAscii.toString ++ " | "
    return .error s!"Lean reports errors (parse / header): {t}"
  -- class per byte, then one character per source character
  let mut cls : Array Char := Array.replicate bytes.size 'X'
  for (s, e, c) in toks do
    for i in [s:e] do
      if i < cls.size then cls := cls.set! i c
  let mut res : String := ""
  let mut p := 0
  for ch in input.toList do
    let c := cls[p]!
    let ws := ch == ' ' || ch == '\n'
    res := res.push (if c == 'S' then 'S' else if ws then ' ' else if c == 'X' then 'C' else c)
    p := p + ch.utf8Size
  return .ok res

/-- one file: prints `LEANSCAN <version> <characters>` and the class string; several files: `FILE <path>` before each, `ERROR <reason>` for a refused one -/
unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then IO.eprintln "usage: feedrelay_leanscan.lean FILE..."; return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let mut rc : UInt32 := 0
  for path in args do
    if args.length > 1 then IO.println s!"FILE {path}"
    match ← scanFile path with
    | .ok res => IO.println s!"LEANSCAN {Lean.versionString} {res.length}"; IO.println res
    | .error e => IO.println s!"ERROR {path}: {e}"; IO.eprintln s!"{path}: {e}"; rc := 1
  return rc
