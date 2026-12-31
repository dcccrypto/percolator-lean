import Turns.Line
import Turns.Text
/-!
One round of payouts of the helper (`Helper.fees`, and what `Saver.plan` and `Saver.send` keep of its jobs), by hand. `turns.ts` checks
the pieces of the text that it stands for, and `Replay.lean` runs it against the real class.
-/
set_option autoImplicit false
namespace Turns
open Awaitproof

/-- What the helper keeps of each market (a number) from one round to the next. 0 stands for nothing. -/
structure St where
  /-- when it last had a place -/
  had : Nat → Nat
  /-- the same, forgotten when its fees no longer wait -/
  tried : Nat → Nat
  /-- how often its payout was sent since: that says which node is asked -/
  sends : Nat → Nat

/-- What a round finds. All of it can be anything, and differ from round to round. -/
structure Round where
  /-- the markets whose fees wait -/
  waits : List Nat
  fees : Nat → Nat
  /-- can it be paid, by what its token accounts say? -/
  can : Nat → Bool
  /-- the account that has to be made first, where the creator's own can't take the fees -/
  makes : Nat → Option Nat
  /-- could it be sent now? (It was read since its last try, and its launcher's config was shown. One that is gone never is) -/
  ready : Nat → Bool
  /-- the count with which a market begins that makes such an account and was not tried yet -/
  first : Nat → Nat
  /-- the time at which something is noted of this market in this round -/
  clock : Nat → Nat

def card (s : St) (r : Round) (k : Nat) : Wait := ⟨⟨k⟩, ⟨s.had k⟩, ⟨s.tried k⟩, ⟨r.fees k⟩⟩
def ids (l : List Wait) : List Nat := l.map (·.k.toNat)

/-- who is in line at all -/
def inLine (r : Round) : List Nat := r.waits.filter fun k => !READY || r.ready k

/-- the start of a round -/
def clear (r : Round) (s : St) : St :=
  { s with had := fun k => if FORGET = true ∧ k ∉ r.waits then 0 else s.had k, tried := fun k => if k ∈ r.waits then s.tried k else 0 }

/-- who waits, by when each last had a place -/
def sorted (E : Js.Engine) (s : St) (r : Round) : List Wait := E.sort byLast ((inLine r).map (card s r))
/-- of those after the first 25, who was not tried in vain comes first -/
def line (E : Js.Engine) (s : St) (r : Round) : List Wait := (sorted E s r).take 25 ++ E.sort byVain ((sorted E s r).drop 25)

/-- further pieces are looked at while there are places and the next was not tried in vain: who was looked at, and who can be paid -/
def more (r : Round) : Nat → List Wait → List Wait → List Wait × List Wait
  | 0, _, plans => ([], plans)
  | _, [], plans => ([], plans)
  | n + 1, w :: l, plans =>
    if plans.length < 25 ∧ w.tried.toNat = 0 then
      let next := more r n ((w :: l).drop 25) (plans ++ ((w :: l).take PIECE).filter fun x => r.can x.k.toNat)
      ((w :: l).take PIECE ++ next.1, next.2)
    else ([], plans)

def look (r : Round) (l : List Wait) : List Wait × List Wait :=
  let next := more r l.length (l.drop 25) ((l.take PIECE).filter fun x => r.can x.k.toNat)
  (l.take PIECE ++ next.1, next.2.take 25)

/-- of the planned ones that would make the account `a`, the one that does -/
def oldest (r : Round) (a : Nat) (l : List Wait) (start : Option Wait) : Option Wait :=
  l.foldl (fun m w => if r.makes w.k.toNat = some a then (match m with | none => some w | some o => if older w o then some w else m) else m) start

def goes (r : Round) (plans : List Wait) (w : Wait) : Bool :=
  match r.makes w.k.toNat with
  | none => true
  | some a => (oldest r a plans none).any fun o => o.k.toNat == w.k.toNat

/-- who was looked at and can't be paid -/
def turned (E : Js.Engine) (s : St) (r : Round) : List Nat := ids ((look r (line E (clear r s) r)).1.filter fun x => !r.can x.k.toNat)
/-- who has one of the 25 places -/
def places (E : Js.Engine) (s : St) (r : Round) : List Nat := ids (look r (line E (clear r s) r)).2
/-- whose payout is sent -/
def pays (E : Js.Engine) (s : St) (r : Round) : List Nat :=
  let plans := (look r (line E (clear r s) r)).2
  ids (plans.filter (goes r plans))

/-- a round, with the sending of everything that it planned -/
def step (E : Js.Engine) (s : St) (r : Round) : St :=
  let tried := fun k => if k ∈ turned E s r ∨ k ∈ pays E s r then r.clock k else (clear r s).tried k
  { had := fun k => if k ∈ turned E s r ∨ k ∈ pays E s r ∨ (OTHERS = true ∧ k ∈ places E s r) then r.clock k else (clear r s).had k
    tried
    sends := fun k => if k ∈ pays E s r then (if s.sends k = 0 ∧ r.makes k ≠ none then r.first k else s.sends k) + 1 else if KEPT = true ∧ tried k ≠ 0 then s.sends k else 0 }

/-- the state before round `n` -/
def after (E : Js.Engine) (s : St) (rs : Nat → Round) : Nat → St
  | 0 => s
  | n + 1 => step E (after E s rs n) (rs n)

end Turns
