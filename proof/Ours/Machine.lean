import Ours.Number
/-!
One number of one seat on one server. Every rule in here is the translated one (`Ours.Number`); by hand is only what is stored where, and `Replay` plays that against the real class.
`sent` and `told` are kept for the claims alone: what was signed, and of which orders "never" was said.
-/
set_option autoImplicit false
namespace Ours
open Awaitproof

structure Sent where
  o : Order
  tx : N
  seen : N
deriving DecidableEq, Repr

structure St where
  chain : Int
  slot : Int
  now : Int
  start : Int
  opened : Option Entry
  buried : List Buried
  sent : List Sent
  told : List Order

def val (x : Option Bool) : Bool := x.getD false
def n (i : Int) : N := ⟨i.toNat⟩
def fresh (s : Signed) (now : Int) (before : List Held) : Entry := ⟨⟨s, []⟩, n 0, n 0, n now, before⟩

/-- `bury`; none: no room -/
def bury (v : List Buried) (s : Signed) (gave : N) (now : Int) (room : Bool) : Option (List Buried) :=
  if val (Number.known v s) = true then
    some (v.map fun b => if Number.same b.s s = true then { b with gave := n (Number.keptGave b.gave.toNat gave.toNat) } else b)
  else if room = true then some (v ++ [⟨s, gave, n now⟩]) else none

def never (st : St) (s : Signed) : Bool :=
  match st.opened with
  | some e => if Number.same e.held.s s = true then Number.neverOpen e else val (Number.neverBuried st.buried s)
  | none => val (Number.neverBuried st.buried s)

def take (st : St) (s : Signed) (room : Bool) : St :=
  if Number.formTake st.start s st.slot = false ∨ val (Number.known st.buried s) = true then st else
  match st.opened with
  | none => { st with opened := some (fresh s st.now []) }
  | some e =>
    if Number.same e.held.s s = true ∨ val (Number.stands e s st.slot st.now) = true then st else
    match bury st.buried e.held.s e.gave st.now room with
    | none => { st with opened := some { e with dead := n 1 } }
    | some v => { st with opened := some (fresh s st.now ((Number.next e st.slot st.now).getD [])), buried := v }

def waits (st : St) (s : Signed) : Bool := match st.opened with | some e => Number.same e.held.s s && e.dead.toNat == 0 | none => false
/-- an order that is refused before `take`: the door first, then `bury`, which leaves one alone that waits here -/
def come (st : St) (s : Signed) (room : Bool) : St :=
  if Number.formCome st.start s st.slot = false ∨ val (Number.known st.buried s) = true then st else
  if waits st s = true then st else
  match bury st.buried s (n 0) st.now room with
  | none => st
  | some v => { st with buried := v }

def refuse (st : St) (s : Signed) : St :=
  match st.opened with
  | some e => if Number.same e.held.s s = true then { st with opened := some { e with dead := n 1 } } else st
  | none => st

/-- Both callers (`lead`, `coSign`) hold to the two bounds on `seen`. -/
def sign (st : St) (tx seen : N) : St :=
  match st.opened with
  | some e =>
    if e.dead.toNat = 0 ∧ e.held.s.o.madeSlot.toNat ≤ seen.toNat ∧ (seen.toNat : Int) ≤ st.slot + 2 then
      { st with opened := some { e with gave := n 1, held := { e.held with out := e.held.out ++ [⟨tx, seen, n st.now⟩] } }, sent := st.sent ++ [⟨e.held.s.o, tx, seen⟩] }
    else st
  | none => st

def without (tx : N) (h : Held) : Held := { h with out := (Number.notFell h.out tx.toNat).getD [] }
/-- the chain has refused this transaction: it can never land -/
def fell (st : St) (tx : N) : St :=
  { st with opened := st.opened.map fun e => { e with held := without tx e.held, before := e.before.map (without tx) }, sent := st.sent.filter fun x => x.tx ≠ tx }

/-- `clean`; what it takes out of `open` it has refused before -/
def clean (st : St) : St :=
  { st with
    opened := match st.opened with
      | some e => if Number.openOver e st.slot st.now = true then none else if (e.held.s.o.lastSlot.toNat : Int) < st.slot then some { e with dead := n 1 } else some e
      | none => none
    buried := (Number.buriedStays st.buried st.slot st.now).getD [] }

/-- What can happen, in any order and any number of times. -/
inductive Op where
  /-- the chain goes on -/
  | chain (by_ : Nat)
  /-- this server hears of a slot: only forward, never one that has not come -/
  | hear (v : Int)
  /-- its clock says anything at all -/
  | clock (v : Int)
  | take (s : Signed) (room : Bool)
  | come (s : Signed) (room : Bool)
  | refuse (s : Signed)
  | sign (tx seen : N)
  | fell (tx : N)
  | clean
  /-- it starts again with nothing. Its node is then at most 4 slots behind what it signed last, and not 4 behind the orders it said "never" of -/
  | restart (v : Int) (more : Nat)
  /-- "never" is said of an order, if the rule says so -/
  | tell (s : Signed)

def step (st : St) : Op → St
  | .chain k => { st with chain := st.chain + k }
  | .hear v => if st.slot ≤ v ∧ v ≤ st.chain then { st with slot := v } else st
  | .clock v => { st with now := v }
  | .take s room => take st s room
  | .come s room => come st s room
  | .refuse s => refuse st s
  | .sign tx seen => sign st tx seen
  | .fell tx => fell st tx
  | .clean => clean st
  | .restart v more =>
    if v ≤ st.chain ∧ (∀ x ∈ st.sent, (x.o.madeSlot.toNat : Int) ≤ x.seen.toNat → (x.seen.toNat : Int) ≤ v + 4) ∧ ∀ o ∈ st.told, (o.madeSlot.toNat : Int) ≤ v + 14 then
      { st with slot := v, start := Number.since v + more, opened := none, buried := [] }
    else st
  | .tell s => if never st s = true then { st with told := s.o :: st.told } else st

inductive Reach : St → Prop where
  | start (chain slot now : Int) (more : Nat) : slot ≤ chain → Reach ⟨chain, slot, now, Number.since slot + more, none, [], [], []⟩
  | step {st : St} (op : Op) : Reach st → Reach (step st op)

/-- The program takes a fill in slot `c` only from the order's first slot to its last, and at most 10 slots after `seen`. -/
def Lands (x : Sent) (c : Int) : Prop :=
  (x.o.madeSlot.toNat : Int) ≤ c ∧ c ≤ x.o.lastSlot.toNat ∧ c ≤ x.seen.toNat + 10
end Ours
