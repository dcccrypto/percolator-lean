import Companions.RiskControllerExit
open LeanSVM Percolator
namespace UpR8
abbrev K := Percolator.Core.Kernels.sideCapAndRedU64
def runU (m : SolanaM UInt64) : Option Nat := match m SvmState.empty with | .ok v _ => some v.toNat | .err _ _ => none
def runB (m : SolanaM Bool) (s : SvmState) : Option Bool := match m s with | .ok v _ => some v | .err _ _ => none
def u (n : Nat) : UInt64 := n.toUInt64
-- deterministic LCG
def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
def pick (x : Nat) (l : List Nat) : Nat := l.getD (x % l.length) 0
def raws : List Nat := [1, 2, 3, 7, 999, 1000, 1001, 1003, 7919, 1000003, 1000000007, 10000000000000000]
-- side states (oi, raw) with oi ≤ raw (ADL-floor states) and a few oi > raw (unreachable, recorded separately)
def sides (r : Nat) : List Nat := [r, r - 1, r / 2, r / 3 + 1, r / 1000 + 1, 1, 0].eraseDups
def legs (r : Nat) : List Nat := [1, 2, 999, 1000, 1001, r / 3, r / 2, r - 1, r].eraseDups.filter (fun x => 0 < x ∧ x ≤ r)
def pmkt (oiL rL : Nat) : Percolator.Verify.PureTradeCore.PureMarket :=
  { status := 0, lastOracleSlot := 0, maxStaleness := 0, markPrice := 1, imBps := 0, mmBps := 0, minMm := 0,
    tradeFeeBps := 0, maxOi := 0, maxFrontBps := 0, oiLong := oiL, oiShort := oiL, rawBasisLong := rL, rawBasisShort := rL,
    adlLong := Percolator.Verify.PureTradeCore.deriveAdl oiL rL, adlShort := Percolator.Verify.PureTradeCore.deriveAdl oiL rL, kLong := 0, kShort := 0,
    totalPosPnl := 0, realizedPool := 0, insurance := 0, insFronted := 0, rewardAccrued := 0 }
def pleg (s r : Nat) : Percolator.Verify.PureTradeCore.PureLeg := ⟨s, r, 0, 0, 0, 0, 0, 0⟩
structure Tally where
  n : Nat := 0
  bad : Nat := 0
  ex : List String := []
def Tally.add (t : Tally) (ok : Bool) (msg : String) : Tally :=
  { n := t.n + 1, bad := t.bad + (if ok then 0 else 1), ex := if ok || t.ex.length ≥ 4 then t.ex else t.ex ++ [msg] }
def grid : List (Nat × Nat × Nat) := Id.run do
  let mut out := []
  for r in raws do
    for oi in sides r do
      for l in legs r do
        out := (oi, r, l) :: out
  return out
def qtys (oi r l : Nat) : List Nat :=
  let cap := Percolator.Verify.PureTradeCore.legCloseCap (pmkt oi r) (pleg 1 l) 1
  [0, 1, 2, cap - 1, cap, cap + 1, oi, oi + 1].eraseDups
def checkA : Tally := Id.run do  -- sideCapAndRedU64 (K:888) vs Toly's Pure sideCapAndRed
  let mut t : Tally := {}
  for (oi, r, l) in grid do
    for q in qtys oi r l do
      let a := runU (K (u oi) (u r) (u l) (u q)); let b := Percolator.Verify.PureTradeCore.sideCapAndRed oi r l q
      t := t.add (a == b) s!"scr oi={oi} raw={r} leg={l} q={q}: U64={a} pure={b}"
  return t
def checkB : Tally := Id.run do  -- proportionalRawRedU64 vs Pure proportionalRawRed
  let mut t : Tally := {}
  for (oi, r, l) in grid do
    for q in qtys oi r l do
      let a := runU (Percolator.Core.Kernels.proportionalRawRedU64 (u q) (u l) (u r) (u oi))
      let b := Percolator.Verify.PureTradeCore.proportionalRawRed q l r oi
      t := t.add (a == some b) s!"prr oi={oi} raw={r} leg={l} q={q}: U64={a} pure={b}"
  return t
def checkC : Tally := Id.run do  -- deriveAdlU64, postAdlRawAddU64
  let mut t : Tally := {}
  for (oi, r, _) in grid do
    t := t.add (runU (Percolator.Core.Kernels.deriveAdlU64 (u oi) (u r)) == some (Percolator.Verify.PureTradeCore.deriveAdl oi r)) s!"adl oi={oi} raw={r}"
    for q in [1, 2, 999, 1000, 12345] do
      let a := runU (Percolator.Core.Kernels.postAdlRawAddU64 (u q) (u oi) (u r)); let b := Percolator.Verify.PureTradeCore.postAdlRawAdd q oi r
      t := t.add (a == b) s!"praw q={q} oi={oi} raw={r}: U64={a} pure={b}"
  return t
def checkD : Tally := Id.run do  -- K:246 legCloseCap (U64) vs Pure legCloseCap (leg on target side)
  let mut t : Tally := {}
  for (oi, r, l) in grid do
    let a := runU (Percolator.Core.Kernels.legCloseCap (u l) (u oi) (u r)); let b := Percolator.Verify.PureTradeCore.legCloseCap (pmkt oi r) (pleg 1 l) 1
    t := t.add (a == some b) s!"lcc oi={oi} raw={r} leg={l}: U64={a} pure={b}"
  return t
def checkE : Tally := Id.run do  -- RC simCapRed vs Core sideCapAndRedU64 (0 <-> refusal)
  let mut t : Tally := {}
  for (oi, r, l) in grid do
    for q in qtys oi r l do
      let a := runU (Companions.RiskController.simCapRed (u oi) (u r) (u l) (u q))
      let b := runU (K (u oi) (u r) (u l) (u q))
      t := t.add (a == some (b.getD 0)) s!"simCapRed oi={oi} raw={r} leg={l} q={q}: rc={a} core={b}"
  return t
def checkF : Tally := Id.run do  -- hand-off dust guard: Pure (R-x)*adl/1e9 > 0 vs U64 legCloseCap(R-x, oi, raw) > 0 (K:1087-1093)
  let mut t : Tally := {}
  for (oi, r, l) in grid do
    for q in qtys oi r l do
      match Percolator.Verify.PureTradeCore.sideCapAndRed oi r l q with
      | none => pure ()
      | some x =>
        let rem := l - x
        let pg := decide (0 < rem → 0 < rem * Percolator.Verify.PureTradeCore.deriveAdl oi r / Percolator.Verify.PureTradeCore.ADL1)
        let cg := rem == 0 || (runU (Percolator.Core.Kernels.legCloseCap (u rem) (u oi) (u r))).getD 0 > 0
        t := t.add (pg == cg) s!"dust oi={oi} raw={r} leg={l} q={q} rem={rem}: pure={pg} core={cg}"
  return t
#eval do
  for (nm, t) in [("A sideCapAndRedU64 vs Pure", checkA), ("B proportionalRawRed", checkB), ("C deriveAdl/postAdlRawAdd", checkC),
                  ("D legCloseCap K:246 vs Pure", checkD), ("E RC simCapRed vs Core", checkE), ("F hand-off dust guard Pure vs Core", checkF)] do
    IO.println s!"{nm}: cases={t.n} mismatches={t.bad}"
    for e in t.ex do IO.println s!"   e.g. {e}"
end UpR8
