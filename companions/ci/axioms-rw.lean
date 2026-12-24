/- CI: every declaration of the given modules (theorems, definitions, everything they use) rests on the standard axioms only
   (propext, Quot.sound, Classical.choice). A `sorry` shows up as `sorryAx`.
   Run after `lake build`: `lake env lean --run ci/axioms-rw.lean Companions.A Companions.B ...` -/
import Lean
open Lean

def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Walks everything `todo` rests on; returns the axioms met that are not allowed. `seen` is shared by all roots. -/
partial def walk (env : Environment) (todo : List Name) (seen : NameSet) (bad : List Name) : NameSet × List Name :=
  match todo with
  | [] => (seen, bad)
  | n :: rest =>
    if seen.contains n then walk env rest seen bad else
    let seen := seen.insert n
    match env.checked.get.find? n with
    | none => walk env rest seen (n :: bad)
    | some ci =>
      let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let more := match ci with
        | .inductInfo v => v.ctors
        | _ => []
      let bad := match ci with
        | .axiomInfo _ => if allowed.contains n then bad else n :: bad
        | _ => bad
      walk env (used.toList ++ more ++ rest) seen bad

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then IO.eprintln "FAIL: no modules given"; return 1
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.map fun m => { module := m }).toArray {} 0 (loadExts := false) (level := .private)
  -- every Companions module in the import closure, so that a helper module cannot be left out
  let names := env.header.moduleNames
  let mut seen : NameSet := {}
  let mut failed := false
  let mut theorems := 0
  let mut modules := 0
  for h : i in [0:names.size] do
    let m := names[i]
    unless (`Companions).isPrefixOf m do continue
    modules := modules + 1
    for ci in env.header.moduleData[i]!.constants do
      if ci matches .thmInfo _ then theorems := theorems + 1
      let (s, bad) := walk env [ci.name] seen []
      seen := s
      unless bad.isEmpty do
        failed := true
        IO.println s!"FAIL {m}: {ci.name} rests on {bad}"
  for m in mods do
    unless names.contains m do
      IO.println s!"FAIL: {m} was not imported"; failed := true
  if theorems == 0 then IO.println "FAIL: no theorem found"; failed := true
  if failed then return 1
  IO.println s!"axioms OK: {modules} modules, {theorems} theorem constants, {seen.size} constants walked, standard axioms only"
  return 0
