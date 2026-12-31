/-! What orders the line of a round of payouts reads of a market. A time or an amount is never below 0; the time 0 stands for "none". -/
set_option autoImplicit false
namespace Turns
structure N where
  toNat : Nat
deriving DecidableEq, Repr
structure Wait where
  k : N
  /-- when it last had a place -/
  last : N
  /-- when it was last tried, if its fees have waited since -/
  tried : N
  fees : N
deriving DecidableEq, Repr
end Turns
