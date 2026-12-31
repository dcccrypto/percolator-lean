/-! The records that the rules read. What they count (slots, times, names) is never below 0. -/
namespace Ours
structure N where
  toNat : Nat
deriving DecidableEq, Repr, Inhabited
/-- One order. `name` stands for the text that the server compares (`whole`: what is signed, by whom, for which portfolio), and the slots are part of that text. -/
structure Order where
  name : N
  madeSlot : N
  lastSlot : N
deriving DecidableEq, Repr, Inhabited
structure Signed where
  o : Order
deriving DecidableEq, Repr, Inhabited
/-- A transaction signed here: `tx` stands for its bytes. -/
structure Given where
  tx : N
  seen : N
  «at» : N
deriving DecidableEq, Repr, Inhabited
structure Held where
  s : Signed
  out : List Given
deriving DecidableEq, Repr, Inhabited
structure Entry where
  held : Held
  dead : N
  gave : N
  arrived : N
  before : List Held
deriving DecidableEq, Repr, Inhabited
structure Buried where
  s : Signed
  gave : N
  «at» : N
deriving DecidableEq, Repr, Inhabited
structure WOrder where
  madeSlot : N
structure WWords where
  seen : N
  cap : N
end Ours
