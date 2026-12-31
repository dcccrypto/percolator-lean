import Faucet.After
/-!
What is claimed about the faucet. To know what is proved, read this file and `Chain.lean`; `Proof.lean` is for Lean.

"Whatever happens" below is `Reach`: any number of claims, from anybody, that overlap in every order, on any number of
servers; each can stop anywhere, and a transaction can land long after its server gave up.
-/
set_option autoImplicit false
namespace Faucet
open Awaitproof

/-- The grants of one clock hour. -/
def ofHour (h : Nat) (g : Grant) : Bool := g.slot.any fun s => s.hour == h
/-- The grants to one wallet on one day. -/
def ofWallet (w : String) (d : Nat) (g : Grant) : Bool := g.wallet == w && g.slot.any fun s => s.day == d
/-- The grants to one address on one day. -/
def ofAddress (who : String) (d : Nat) (g : Grant) : Bool := g.slot.any fun s => s.day == d && s.caller.any fun c => c.1 == who
/-- The grants that no ticket counts. -/
def uncounted (g : Grant) : Bool := g.slot.isNone

/-- **The limits hold.** Whatever happens: a wallet gets at most 1 grant a day, an address at most `perDay` a day, all together
    at most `perHour` an hour, and no grant goes out without tickets. -/
def LimitsHold (o : Options) (entry : P Unit) : Prop :=
  ∀ w, Reach entry ⟨[], []⟩ w →
    (∀ who d, w.state.countP (ofWallet who d) ≤ 1) ∧
    (∀ who d, w.state.countP (ofAddress who d) ≤ o.perDay) ∧
    (∀ h, w.state.countP (ofHour h) ≤ o.perHour) ∧
    w.state.countP uncounted = 0

end Faucet
