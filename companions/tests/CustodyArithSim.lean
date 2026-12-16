/-
  Grid / property sim for the v7 PositionCustody arithmetic (council lean-custody-r6 #5/#6, lane lean-custody-fix6), run with
  `lake env lean --run tests/CustodyArithSim.lean`. Compares the ELF's pure helpers with exact Nat math:
  - mulHi64 a b = floor(a*b / 2^64)            (the pre-check that keeps mulDiv64Ceil from failing generically)
  - the v7 leg cost: if mulHi64 < 1e10 - 1 then ceil(a*b/1e10) (must fit u64) else U64_MAX, and it is >= the exact cost capped at U64_MAX
  - satAdd64 a b = min(a + b, 2^64 - 1)
  - markWithin n c b <-> |n - c| <= b           (both directions)
  - giftMode only for (57, 0,0,0,0, MAX, MAX)
  over every pair of an extremes list (0, 1, 2^32 +- 1, 1e10 +- 1, 2^62, 2^63 +- 1, MAX - 1, MAX, ...) plus 200,000 pseudo-random pairs.
-/
import Companions.PositionCustody
open Companions.PositionCustody

def MAXN : Nat := 2^64 - 1
def D : Nat := 10_000_000_000
def ext : List UInt64 := [0, 1, 2, 3, 999, 1000, 1001, 0xFFFFFFFF, 0x100000000, 0x100000001, 9_999_999_999, 10_000_000_000, 10_000_000_001,
  20_000_000_000, 4611686018427387904, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0x8000000000000001, 0xFFFFFFFF00000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF]

def ceilDivN (x d : Nat) : Nat := (x + d - 1) / d
/-- v7 leg cost as the ELF computes it (mulDiv64Ceil modelled exactly over Nat when the pre-check passes). -/
def legCost (a b : UInt64) : Option Nat :=
  if mulHi64 a b < 10_000_000_000 - 1 then
    let q := ceilDivN (a.toNat * b.toNat) D
    if q ≤ MAXN then some q else none   -- none = mulDiv64Ceil would fail (the sim counts it as a mismatch)
  else some MAXN

def check1 (a b : UInt64) : List String := Id.run do
  let mut errs : List String := []
  if (mulHi64 a b).toNat != a.toNat * b.toNat / 2^64 then errs := s!"mulHi64 {a} {b}" :: errs
  match legCost a b with
  | none => errs := s!"legCost overflow {a} {b}" :: errs
  | some c => if c < min MAXN (ceilDivN (a.toNat * b.toNat) D) then errs := s!"legCost under {a} {b}" :: errs
  if (satAdd64 a b).toNat != min MAXN (a.toNat + b.toNat) then errs := s!"satAdd64 {a} {b}" :: errs
  for bd in ext do
    let want := a.toNat ≤ b.toNat + bd.toNat && b.toNat ≤ a.toNat + bd.toNat
    if markWithin a b bd != want then errs := s!"markWithin {a} {b} {bd}" :: errs
  return errs

def main (_ : List String) : IO UInt32 := do
  let mut n := 0; let mut bad : List String := []
  for a in ext do for b in ext do bad := check1 a b ++ bad; n := n + 1
  let mut x : UInt64 := 0x9E3779B97F4A7C15
  for _ in [0:200000] do
    x := x * 6364136223846793005 + 1442695040888963407; let a := x
    x := x * 6364136223846793005 + 1442695040888963407; let b := (x >>> (x % 64))
    bad := check1 a b ++ bad; n := n + 1
  -- giftMode exactness over the 2^7 on/off combinations of its seven conjuncts
  let mut g := 0
  for m in [0:128] do
    let bit (i : Nat) := (m >>> i) % 2 == 1
    let r := giftMode (if bit 0 then 57 else 74) (if bit 1 then 0 else 5) (if bit 2 then 0 else 5) (if bit 3 then 0 else 5) (if bit 4 then 0 else 5)
      (if bit 5 then U64_MAX else U64_MAX - 1) (if bit 6 then U64_MAX else 0)
    if r != (m == 127) then bad := s!"giftMode {m}" :: bad
    g := g + 1
  IO.println s!"custody arith sim: {n} (a,b) pairs x {ext.length} mark bounds, {g} giftMode combos: {bad.length} mismatches"
  for e in bad.take 10 do IO.println e
  return (if bad.isEmpty then 0 else 1)
