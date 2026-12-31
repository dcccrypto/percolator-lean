import Turns.Machine
/-!
What is claimed about the places of a round of payouts. To know what is proved, read this file and `Machine.lean`.
The rounds are any rounds: whose fees wait, how much, who can be paid and who can't may change from one to the next.
-/
set_option autoImplicit false
namespace Turns
open Awaitproof

/-- The clock goes on: what is noted in a round is later than all that was noted before. -/
def Ticks (s : St) (rs : Nat → Round) : Prop :=
  (∀ j k, s.had j < (rs 0).clock k) ∧ ∀ n j k, (rs n).clock j < (rs (n + 1)).clock k

/-- All that are ever in line are among `all`, and none is in a round twice. (Who waits and can't be sent, because it is gone, need not be: it makes no turn longer.) -/
def Among (all : List Nat) (rs : Nat → Round) : Prop := ∀ n, (rs n).waits.Nodup ∧ ∀ k ∈ inLine (rs n), k ∈ all

/-- Its fees wait, it could be sent now, and by what the accounts say it can be paid. -/
def Due (r : Round) (x : Nat) : Prop := x ∈ r.waits ∧ r.ready x = true ∧ r.can x = true

/-- **Who is gone leaves the line**: whoever has a place could be sent now. -/
def WhoIsGoneLeavesTheLine : Prop := ∀ (E : Js.Engine) (s : St) (r : Round) (x : Nat), x ∈ places E s r → x ∈ r.waits ∧ r.ready x = true

/-- so many rounds, at most, go by before a place -/
def turn (all : List Nat) : Nat := (all.length - 1) / 25

/-- **Each has its turn.** A market that is due in `turn all + 1` rounds one after the other has a place in one of them. -/
def EachHasItsTurn : Prop := ∀ (E : Js.Engine) (all : List Nat) (s : St) (rs : Nat → Round) (x t : Nat), Ticks s rs → Among all rs →
  (∀ n, t ≤ n → n ≤ t + turn all → Due (rs n) x) → ∃ n, t ≤ n ∧ n ≤ t + turn all ∧ x ∈ places E (after E s rs n) (rs n)

/-- **A place is a payout**: of the market itself or, where an account has to be made first, of a market that makes the same one:
    of those the one that was tried longest ago. -/
def APlaceIsAPayout : Prop := ∀ (E : Js.Engine) (s : St) (r : Round) (x : Nat), x ∈ places E s r →
  (r.makes x = none → x ∈ pays E s r) ∧
  ∀ a, r.makes x = some a → ∃ y ∈ pays E s r, r.makes y = some a ∧ ∀ z ∈ places E s r, r.makes z = some a → (clear r s).tried y ≤ (clear r s).tried z

/-- the node that is asked first with the payout of `x`, of `nodes` -/
def node (nodes : Nat) (s : St) (x : Nat) : Nat := s.sends x % nodes

/-- **Nobody waits for ever, also with bad nodes.** Of `nodes` nodes one, `good`, does its work: a payout sent through it is there before the
    next round. Whatever the others do: no market that takes its fees in its creator's own account is due in more than
    `nodes * (turn all + 1)` rounds one after the other. (`s.sends`: a helper that was just started, or any later state.) -/
def NobodyWaitsForEver : Prop := ∀ (E : Js.Engine) (all : List Nat) (s : St) (rs : Nat → Round) (x nodes good t : Nat), Ticks s rs → Among all rs →
  (∀ k, s.sends k ≠ 0 → s.tried k ≠ 0) → good < nodes → (∀ n, (rs n).makes x = none) →
  (∀ n, x ∈ pays E (after E s rs n) (rs n) → node nodes (after E s rs n) x = good → x ∉ (rs (n + 1)).waits) →
  ¬ ∀ n, t ≤ n → n ≤ t + nodes * (turn all + 1) → Due (rs n) x

end Turns
