import Ours.Machine
/-! `replay trace.txt`: the machine of the proof against what the real class did (trace.ts): after every call the same orders, transactions and marks, and the same "never". -/
open Ours
def N.show (x : N) : String := toString x.toNat
def out (h : Held) : String := s!"{N.show h.s.o.name}[{" ".intercalate (h.out.map fun g => N.show g.tx)}]"
def flag (x : N) : String := if x.toNat = 0 then "0" else "1"
def digest (st : St) : String :=
  let e := match st.opened with
    | none => "-"
    | some e => s!"{out e.held} {flag e.dead} {flag e.gave} {match e.before with | [] => "-" | l => " ".intercalate (l.map out)}"
  s!"= {e} | {" ".intercalate (st.buried.map fun b => s!"{N.show b.s.o.name}:{flag b.gave}")}"
def sgn (a b c : Int) : Signed := ⟨⟨n a, n b, n c⟩⟩
def main (args : List String) : IO UInt32 := do
  let mut st : St := ⟨0, 0, 0, 0, none, [], [], []⟩
  let mut bad := 0; let mut calls := 0; let mut runs := 0; let mut nevers := 0; let mut last := ""
  for line in (← IO.FS.lines args.head!) do
    if line.startsWith "=" then
      calls := calls + 1
      if digest st ≠ line then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"{last}\n  real    {line}\n  machine {digest st}"
      continue
    last := line
    let words := line.splitOn " "
    match words.head!, words.tail!.map String.toInt! with
    | "I", [c, s, t, b] => st := ⟨c, s, t, b, none, [], [], []⟩; runs := runs + 1
    | "C", [k] => st := step st (.chain k.toNat)
    | "H", [v] => st := step st (.hear v)
    | "T", [v] => st := step st (.clock v)
    | "K", [a, b, c, r] => st := step st (.take (sgn a b c) (r = 1))
    | "B", [a, b, c, r] => st := step st (.come (sgn a b c) (r = 1))
    | "R", [a, b, c] => st := step st (.refuse (sgn a b c))
    | "S", [x, s] => st := step st (.sign (n x) (n s))
    | "F", [x] => st := step st (.fell (n x))
    | "L", [] => st := step st .clean
    | "Z", [v] => st := step st (.restart v 0)
    | "N", [a, b, c, y] =>
      if never st (sgn a b c) ≠ (y = 1 : Bool) then bad := bad + 1; IO.println s!"never: {line}"
      if y = 1 then nevers := nevers + 1
      st := step st (.tell (sgn a b c))
    | _, _ => IO.println s!"not read: {line}"; return 1
  IO.println s!"runs {runs}, calls {calls}, never said {nevers}, differences {bad}"
  return if bad = 0 ∧ calls > 10000 ∧ nevers > 100 then 0 else 1
