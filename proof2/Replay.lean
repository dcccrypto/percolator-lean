import Turns.Machine
/-! `replay trace.txt`: the machine of the proof against what the real class did (trace.ts): after every round the same payouts sent, and of each market the same times and the same count. -/
open Turns
structure Row where (k fees can makes ready first : Nat)
def rows : List Nat → List Row
  | a :: b :: c :: d :: e :: f :: l => ⟨a, b, c, d, e, f⟩ :: rows l
  | _ => []
def insert (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insert a l
def told (a b c : Array Nat) : St := ⟨fun k => a.getD k 0, fun k => b.getD k 0, fun k => c.getD k 0⟩
/-- `step`, with who is turned down, sent and placed worked out once and not for every market -/
def once (E : Awaitproof.Js.Engine) (s : St) (r : Round) (t p q : List Nat) : St :=
  let c := clear r s
  let tried := fun k => if k ∈ t ∨ k ∈ p then r.clock k else c.tried k
  { had := fun k => if k ∈ t ∨ k ∈ p ∨ (OTHERS = true ∧ k ∈ q) then r.clock k else c.had k
    tried
    sends := fun k => if k ∈ p then (if s.sends k = 0 ∧ r.makes k ≠ none then r.first k else s.sends k) + 1 else if KEPT = true ∧ tried k ≠ 0 then s.sends k else 0 }
theorem once_is_step (E : Awaitproof.Js.Engine) (s : St) (r : Round) : once E s r (turned E s r) (pays E s r) (places E s r) = step E s r := rfl
def main (args : List String) : IO UInt32 := do
  let mut st : St := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
  let mut n := 0; let mut bad := 0; let mut rounds := 0; let mut sent := 0; let mut full := 0; let mut shared := 0; let mut gone := 0; let mut now := ""
  for line in (← IO.FS.lines args.head!) do
    if line.startsWith "=" then
      rounds := rounds + 1
      if line ≠ now then
        bad := bad + 1
        if bad ≤ 3 then IO.println s!"round {rounds}\n  real    {line.take 600}\n  machine {now.take 600}"
      continue
    let words := (line.splitOn " ").filter (· ≠ "")
    match words.head!, words.tail!.map String.toNat! with
    | "I", [k] => n := k; st := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
    | "R", t :: l =>
      let l := rows l
      let known := l.foldl (fun (a : Array (Option Row)) x => a.setIfInBounds x.k (some x)) (Array.replicate n none)
      let of {α : Type} (d : α) (f : Row → α) (k : Nat) : α := ((known.getD k none).map f).getD d
      let r : Round := ⟨l.map (·.k), of 0 (·.fees), of false (·.can == 1), of none (fun x => if x.makes = 0 then none else some x.makes), of false (·.ready == 1), of 0 (·.first), fun _ => t⟩
      gone := gone + (l.filter (·.ready == 0)).length
      let p := pays Awaitproof.Js.insertion st r
      let q := places Awaitproof.Js.insertion st r
      if q.length = 25 then full := full + 1
      if p.length < q.length then shared := shared + 1
      sent := sent + p.length
      let next := once Awaitproof.Js.insertion st r (turned Awaitproof.Js.insertion st r) p q
      -- (as tables, so that no round works out the ones before it again)
      let a := (Array.range n).map next.had
      let b := (Array.range n).map next.tried
      let c := (Array.range n).map next.sends
      st := told a b c
      now := s!"= {" ".intercalate ((p.foldr insert []).map toString)} | {" ".intercalate ((List.range n).map fun k => s!"{st.had k},{st.tried k},{st.sends k}")}"
    | _, _ => IO.println s!"not read: {line.take 80}"; return 1
  IO.println s!"rounds {rounds}, payouts {sent}, rounds with all 25 places taken {full}, with an account to be made first {shared}, times that somebody was not in line {gone}, differences {bad}"
  return if bad = 0 ∧ rounds > 100 ∧ full > 20 ∧ shared > 5 ∧ gone > 100 then 0 else 1
