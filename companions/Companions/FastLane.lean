/-
  Companions.FastLane
    The price rule of the relay's fast lane (FeedRelay ops 8 `FastCrank` and 9 `SetFast`), as pure functions. Two of our pushers sign one transaction, each with
    its own price; their mean counts if they agree, and it is held within a band round the fully verified Pyth price that the relay reads anyway. A source time never
    goes back. Theorems: Companions/FastLaneVerify.lean. How and why: docs/fast-lane.md.
-/
import LeanSVM
import Percolator.Layout

namespace Companions.FastLane

open Percolator

/-- The two prices differ by at most this much of the lower one. -/
def AGREE_BPS   : UInt64 := 15
/-- The widest band round the Pyth price that the registrar may give. -/
def BAND_MAX    : UInt64 := 200
/-- The transaction lands within this many slots of the slot that its signers saw. -/
def SLOTS_MAX   : UInt64 := 12
/-- A source time is at most this far ahead of the chain's clock (as with a Pyth price). -/
def FUTURE_SECS : UInt64 := 30
/-- The pool's gate opens on a fast price at most this many slots old. -/
def GATE_SLOTS  : UInt64 := 25

/-- Both are prices, and they agree. -/
def agreeU (lo hi : UInt64) : Bool := lo > 0 && hi <= MAX_PRICE && (hi - lo) * BPS_DEN <= lo * AGREE_BPS

/-- The mean, rounded towards the lower price. -/
def midU (lo hi : UInt64) : UInt64 := lo + (hi - lo) / 2

/-- `x`, held within `band` bps of `p`. -/
def holdU (p band x : UInt64) : UInt64 :=
  let d := p * band / BPS_DEN
  let up := if x > p + d then p + d else x
  if up < p - d then p - d else up

/-- The price that the mark moves towards. -/
def fastTargetU (p band lo hi : UInt64) : UInt64 := holdU p band (midU lo hi)

/-- The first whole second that is not before `ms`. -/
def secCeilU (ms : UInt64) : UInt64 := ms / 1000 + (if ms % 1000 == 0 then 0 else 1)

/-- A Pyth price of the second `pub` is not older than a fast price of `ms`. -/
def pythNewerU (pub ms : UInt64) : Bool := secCeilU ms <= pub

/-- A pair of the moment `ms`, whose signers saw slot `slot`, may be used: newer than the last one, not older than the Pyth price, not from the future, and landed soon. -/
def timeOkU (ms last pub ts slot cur : UInt64) : Bool :=
  ms > last && ms / 1000 >= pub && ms / 1000 <= ts + FUTURE_SECS && slot <= cur && cur - slot <= SLOTS_MAX

end Companions.FastLane
