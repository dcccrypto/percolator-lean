/-
  Percolator.Verify.PureTradeCore — minimal pure-Lean record & margin-stage model used by
  `AbstractReduceOnlySeq` and `AbstractReduceOnlyGuard` (close margin gate `imAfterClose`,
  fixed-market margin monotonicity `newMmOf`/`newImOf`, and exact no-ADL reduction `sideCapAndRed`).
-/
namespace Percolator.Verify.PureTradeCore

abbrev POS : Nat := 1000000
abbrev ADL1 : Nat := 1000000000
abbrev BPS : Nat := 10000

/-! ### Records -/

structure PureDex where
  vault : Nat
  totalCapital : Nat
  totalInsurance : Nat
  totalResidual : Nat
  totalRewards : Nat
  totalBuffer : Nat

structure PureMarket where
  status : Nat
  lastOracleSlot : Nat
  maxStaleness : Nat
  markPrice : Nat
  imBps : Nat
  mmBps : Nat
  minMm : Nat
  tradeFeeBps : Nat
  maxOi : Nat
  maxFrontBps : Nat
  oiLong : Nat
  oiShort : Nat
  rawBasisLong : Nat
  rawBasisShort : Nat
  adlLong : Nat
  adlShort : Nat
  kLong : Nat
  kShort : Nat
  totalPosPnl : Nat
  realizedPool : Nat
  insurance : Nat
  insFronted : Nat
  rewardAccrued : Nat

structure PurePflHdr where
  capital : Nat
  totalLockedMm : Nat
  totalMm : Nat
  totalIm : Nat

structure PureLeg where
  side : Nat
  rawBasis : Nat
  entryK : Nat
  posPnl : Nat
  cachedMm : Nat
  cachedIm : Nat
  lockedMm : Nat
  lastRefresh : Nat

structure PurePortfolio where
  hdr : PurePflHdr
  legs : Nat → PureLeg

structure World where
  dex : PureDex
  mkts : Nat → PureMarket
  pa : PurePortfolio
  pb : PurePortfolio

structure Env where
  j : Nat
  cur : Nat

def adlOf (m : PureMarket) (side : Nat) : Nat := if side = 1 then m.adlLong else m.adlShort

/-! ### Arithmetic & margin-stage kernels -/

def cdiv (a d : Nat) : Nat := (a + d - 1) / d
def mulDivCeil (a b d : Nat) : Nat := cdiv (a * b) d
def marginReq (eff mark bps : Nat) : Nat := if eff = 0 then 0 else mulDivCeil (mulDivCeil eff mark POS) bps BPS
def marginFloor (eff mark bps fl : Nat) : Nat :=
  if eff = 0 then 0 else if marginReq eff mark bps < fl then fl else marginReq eff mark bps
def proportionalRawRed (qty rLeg rSide oi : Nat) : Nat :=
  if oi = 0 ∨ rSide = 0 then rLeg else if oi = rSide then min qty rLeg
  else min (if mulDivCeil qty rSide oi = 0 then 1 else mulDivCeil qty rSide oi) rLeg
def sideCapAndRed (oi rMkt rLeg qty : Nat) : Option Nat :=
  if qty ≤ oi ∧ 0 < rLeg ∧ 0 < rMkt then
    let cap := if oi = rMkt then min rLeg oi else min (rLeg * oi / rMkt) oi
    if qty ≤ cap then
      let red := if qty = cap then rLeg else proportionalRawRed qty rLeg rMkt oi
      if 0 < red ∧ red ≤ rLeg ∧ red ≤ rMkt then some red else none
    else none
  else none
def legEff (m : PureMarket) (l : PureLeg) : Nat :=
  if l.side = 0 ∨ l.rawBasis = 0 then 0 else l.rawBasis * adlOf m l.side / ADL1
def imOk (cur : Nat) (p : PurePortfolio) : Bool :=
  (List.range 8).all (fun i =>
    (p.legs i).side == 0 || ((p.legs i).lastRefresh == cur && decide ((p.legs i).cachedMm ≤ (p.legs i).lockedMm)))
  && decide (p.hdr.totalIm ≤ p.hdr.capital + p.hdr.totalLockedMm)

/-! ### World accessors & close margin gate -/

def World.pfl (w : World) (b : Bool) : PurePortfolio := if b then w.pa else w.pb
def World.leg (w : World) (e : Env) (b : Bool) : PureLeg := (w.pfl b).legs e.j

def newMmOf (m : PureMarket) (l : PureLeg) : Nat :=
  if (l.side ≠ 0 ∧ 0 < l.rawBasis) ∧ marginFloor (legEff m l) m.markPrice m.mmBps m.minMm < m.minMm
  then m.minMm else marginFloor (legEff m l) m.markPrice m.mmBps m.minMm
def newImOf (m : PureMarket) (l : PureLeg) : Nat :=
  if (l.side ≠ 0 ∧ 0 < l.rawBasis) ∧ marginFloor (legEff m l) m.markPrice m.imBps m.minMm < m.minMm
  then m.minMm else marginFloor (legEff m l) m.markPrice m.imBps m.minMm

def requireIm (e : Env) (b : Bool) (w : World) : Option World :=
  if imOk e.cur (w.pfl b) = true then some w else none

def imAfterClose (e : Env) (px : Nat) (w : World) : Option World :=
  let mark := (w.mkts e.j).markPrice
  if px ≠ 0 ∧ px ≠ mark then (if mark < px then requireIm e false w else requireIm e true w) else some w

end Percolator.Verify.PureTradeCore
