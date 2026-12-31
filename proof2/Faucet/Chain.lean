import Awaitproof
/-!
What stands outside the faucet's code, as assumptions. Nothing here is proved: read it.
-/
set_option autoImplicit false
namespace Faucet
open Awaitproof

/-- The settings, the same on every server: grants an hour, and grants a day for one address. -/
structure Options where
  perHour : Nat
  perDay : Nat

/-- What `takeSlot` picked: the day, the hour and a number for it and, where the address of the visitor is known (and isn't
    one of our own), who it is and a number for that. The wallet's own ticket has no number: it is the wallet and the day. -/
structure Slot where
  day : Nat
  hour : Nat
  n : Nat
  caller : Option (String × Nat)

/-- A value in the code. `none` is `null`: the tickets could not be read. `word` is a refusal: "wallet", "hour" or "caller". -/
inductive Val where
  | undefined
  | none
  | word
  | slot (s : Slot)

/-- whether `if (v)` goes on -/
def Val.truthy : Val → Bool
  | .undefined | .none => false
  | .word | .slot _ => true

structure Err where
  status : Option Rat

/-- A grant that is on the chain: whose wallet got it, and the tickets it took (none, if it was sent without). -/
structure Grant where
  wallet : String
  slot : Option Slot

/-- The part of the chain that counts: the grants that landed. -/
abbrev Chain := List Grant

abbrev P (α : Type) := Prog Chain Err α

/-- Two grants of the same hour and number, or of the same address, day and number, need the same ticket. -/
def Slot.meets (a b : Slot) : Prop :=
  (a.hour = b.hour ∧ a.n = b.n) ∨ (∃ who i, a.caller = some (who, i) ∧ b.caller = some (who, i) ∧ a.day = b.day)

/-- Two grants that need the same ticket: of the hour, of the address, or of the wallet and the day. -/
def clashAfter (a b : Grant) : Prop := ∃ s t, a.slot = some s ∧ b.slot = some t ∧ (s.meets t ∨ (a.wallet = b.wallet ∧ s.day = t.day))

/-- A transaction on its way. It lands once or never, at any time, also after its server gave up. It can't land when one of
    its tickets is taken: the System program allocates an address once, and a transaction is done completely or not at all. -/
def flight (clash : Grant → Grant → Prop) (g : Grant) : P Unit :=
  .await Unit (fun s _ s' => s' = s ∨ ((∀ x ∈ s, ¬ clash g x) ∧ s' = g :: s)) .ret

/-- `send`: the transaction is on its way, and the answer can be anything, whether it lands or not. TypeScript doesn't let a
    `word` get here (`send` takes a `Slot` or `null`), so that sends nothing. -/
def sendWith (clash : Grant → Grant → Prop) (wallet : String) : Val → P Unit
  | .slot s => .fork (flight clash ⟨wallet, some s⟩) (Prog.awaitAny Unit)
  | .none | .undefined => .fork (flight clash ⟨wallet, Option.none⟩) (Prog.awaitAny Unit)
  | .word => Prog.awaitAny Unit

abbrev sendAfter := sendWith clashAfter

/-- What `takeSlot` can give back: `null`, a refusal, or numbers below the limits. -/
def Allowed (o : Options) : Val → Prop
  | .slot s => s.n < o.perHour ∧ ∀ who i, s.caller = some (who, i) → i < o.perDay
  | _ => True

/-- Reading the tickets changes nothing on the chain. -/
def look : P Unit := .tick

def takeSlot (o : Options) : P Val := .any Val (Allowed o) .ret

end Faucet
