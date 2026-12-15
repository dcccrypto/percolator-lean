/-
  Long-run funding AND tracking test for `Companions.FeedRelay.handleCrank` (councils lean-feedrelay-r5 #1/#3/#4 and r6 #1-#4, #6).

  A keeper cranks EVERY slot for thousands of slots. The sim measures, per scenario:
  - funding PAID against the formula `⌊(c₀ + Σ oldP·rate·dtCap) / DEN⌋` along the relay's own mark path over the landed cranks, with the
    exact per-landing accounting (`fundRunB_gap_le`): each landing that leaves units unpaid is classified (tracking / heartbeat / fit /
    256-unit / capHold = 0 band) and nothing else may lose a unit;
  - the mark's distance from the SOURCE target after every slot, against the proved bound `trk_run_bound` (one clamp step + one slot of source
    movement), and against a Core-alone reference (Toly's adapter clamp on every slot, no hold: Core's own tracking);
  - a Core-alone funding baseline on that every-slot schedule (pays `min(owed, Core's fundCap)` with a full carry): what an oracle that keeps
    Core's tracking can collect.

  What is real and what is a model:
  - REAL: `holdDtOf`, `gateRefusesU`, `fundSplitU`, `reserveOfU`, `reserveTargetU` (the functions `handleCrank` calls; `gateRefusesU_eq`,
    `fundSplitU_eq`, `reserveOfU_eq`, `reserveTargetU_dist` prove them equal to the `Nat` model) and Toly's `Percolator.OracleAdapter.ewmaBlendU64` (alpha > 0 rows).
  - MODEL: the rest of `handleCrank`'s arithmetic (`mulDiv64` as exact `Nat` division, Core's clamp / `fundCap`), written from
    `OracleAdapter.computeCrankStep` and `Core/SimpleOps.lean:211-229`; the funding rate is given per slot (premium pinned or a moving profile)
    instead of being derived from fills. The same scenarios run on the ELF in `e2e/feedrelay-longrun-e2e.ts`.
  - `r6` mode runs the round-5 gate (council r6's ELF 1c690195), copied verbatim below as `gateRefusesR6`: it must FAIL the tracking, fit and
    no-op assertions (RED); `new` is the code (GREEN).

  Run: `lake env lean --run tests/FeedRelayFundingSim.lean [new|r6|both] [quick]` (exit 1 when an assertion of the selected mode fails;
  `r6` mode exits 0 only if every RED expectation is met).
-/
import Companions.FeedRelay

open Companions.FeedRelay

namespace FundingSim

def DEN : Nat := 72000000000

/-- The round-5 gate (FeedRelay.lean @ d77aa7f1, ELF 1c690195), verbatim, for the RED mode. -/
def gateRefusesR6 (dt minFundDt holdDt : UInt64) (priceUnchanged halved : Bool) (pCap remBudget need capHold : UInt64) : Bool :=
  (dt < minFundDt && priceUnchanged) ||
  (dt < holdDt && remBudget > 0 && pCap <= remBudget && pCap < need && capHold > 0) ||
  (halved && dt < holdDt && (if pCap < remBudget then pCap else remBudget) < need)

structure Scn where
  name     : String
  p0       : Nat
  maxMove  : Nat
  maxStal  : Nat
  capField : Nat          -- fundingCfg cap field (maxFundE6 = capField * 100)
  rate     : Nat → Nat    -- funding rate (E6 / 8h) at slot t, ≤ maxFundE6
  minFundDt : Nat
  alpha    : Nat          -- source EWMA alpha (bps); 0 = pass-through
  slots    : Nat
  path     : Array Nat    -- source price at slot t = path[t-1]
  /-- `trk` = the tracking bound must hold (the source moves at most the theorem's v per slot); false for jump paths -/
  trk      : Bool := true

structure St where
  oldP : Nat
  last : Nat
  ewma : Nat
  c : Nat
  paid : Nat
  dropped : Nat
  accr : Nat
  landed : Nat
  held : Nat
  grow : Nat
  maxGrow : Nat
  lossTrk : Nat
  lossHb : Nat
  lossFit : Nat
  lossBig : Nat
  lossCap0 : Nat
  lossOther : Nat      -- units lost on a landing of none of the stated kinds: must be 0
  paidBig : Nat
  noopLand : Nat       -- landings that moved nothing and paid nothing before holdDt: must be 0 (r6 #4)
  badHold : Nat        -- holds of a price-moving, non-halved crank that was tracking-limited / did not fit / had pCap ≥ 256: must be 0
  lagMax : Nat         -- max |mark − target| after a slot (atoms)
  lagExcess : Int      -- max (|mark − target| − (one clamp step at the mark + v)) : must be ≤ 0 when `trk`
  lagBpMax : Nat       -- max lag vs target in 0.01 bp
  lagBpSum : Nat
  srcBpMax : Nat       -- max lag vs the RAW source in 0.01 bp (includes Toly's EWMA)
  maxGap : Nat
  -- Core alone: Toly's clamp every slot, no hold, funding min(owed, fundCap) with a full carry
  cP : Nat
  cC : Nat
  cPaid : Nat
  cLagBpMax : Nat

def u (n : Nat) : UInt64 := UInt64.ofNat n
def bp100 (d p : Nat) : Nat := if p == 0 then 0 else d * 1000000 / p   -- 0.01 bp

def clampStep (oldP tg maxAllowed : Nat) : Nat :=
  if tg ≥ oldP then oldP + min (tg - oldP) maxAllowed
  else let sv := min (oldP - tg) maxAllowed; if oldP > sv then oldP - sv else 1

def step (s : Scn) (r6 : Bool) (vmax : Nat) (st : St) (t : Nat) : St := Id.run do
  let raw := s.path[t-1]!
  let target := if s.alpha == 0 then raw else (Percolator.OracleAdapter.ewmaBlendU64 (u st.ewma) (u raw) (u s.alpha)).toNat
  let maxFundE6 := s.capField * 100
  let rate := min (s.rate t) maxFundE6
  -- Core alone (every slot is a dt = 1 update after the first)
  let cHalved := s.maxMove > 1
  let cMax := st.cP * (if cHalved then s.maxMove / 2 else s.maxMove) / 10000
  let cNp := clampStep st.cP target cMax
  let cStep := if cNp ≥ st.cP then cNp - st.cP else st.cP - cNp
  let cRem := cMax - cStep
  let cPC := st.cP * maxFundE6 / DEN
  let cFundCap := min (if cRem == 0 then 0 else cPC) cRem
  let cO := st.cC + st.cP * rate
  let cPay := min (cO / DEN) cFundCap
  let cC' := cO - cPay * DEN
  let cLag := bp100 (if cNp ≥ target then cNp - target else target - cNp) target
  let st := { st with
    cP := cNp, cC := cC', cPaid := st.cPaid + cPay, cLagBpMax := max st.cLagBpMax cLag, ewma := target }
  -- the relay
  let dt := t - st.last
  let oldP := st.oldP
  let halved := t == st.last + 1 && s.maxMove > 1
  let eff := if halved then s.maxMove / 2 else s.maxMove
  let maxAllowed := oldP * eff / 10000
  let maxFull := oldP * s.maxMove / 10000
  let dtCap := min dt 720000
  let pCap := oldP * (maxFundE6 * dtCap) / DEN
  let a := oldP * rate * dtCap
  let o := st.c + a
  let oW := o / DEN
  let oF := o % DEN
  let cW := st.c / DEN
  let reserve := (reserveOfU (u pCap) (u oW) (u maxAllowed)).toNat
  let target' := if reserve == 0 then target else (reserveTargetU (u oldP) (u target) (u maxAllowed) (u reserve)).toNat
  let np := clampStep oldP target' maxAllowed
  let stp := if np ≥ oldP then np - oldP else oldP - np
  let remBudget := maxAllowed - stp
  let fundCap := min (if remBudget == 0 then 0 else pCap) remBudget
  let holdDt := (holdDtOf (u s.maxStal)).toNat
  let capHold := oldP * (maxFundE6 * min holdDt 720000) / DEN
  let carryMaxW := min capHold 0x8000000
  let need := if oW > cW then oW - cW else 0
  let dist := if target ≥ oldP then target - oldP else oldP - target
  let room := maxAllowed - min reserve maxAllowed
  let trackLim := dist ≥ room
  let pNext := oldP * (maxFundE6 * min (dtCap + 1) 720000) / DEN
  let fits := pNext ≤ maxFull / 2
  let (fE0, _, _) := fundSplitU (u oW) (u oF) (u fundCap) (u carryMaxW)
  let refused :=
    if r6 then gateRefusesR6 (u dt) (u s.minFundDt) (u holdDt) (np == oldP) halved (u pCap) (u remBudget) (u need) (u capHold)
    else gateRefusesU (u dt) (u s.minFundDt) (u holdDt) (np == oldP) halved trackLim fits (oW != 0 || oF != 0) (u pCap) (u remBudget) (u need) (u capHold) fE0
  let lagOf (m : Nat) : Nat := if m ≥ target then m - target else target - m
  let rawLag (m : Nat) : Nat := bp100 (if m ≥ raw then m - raw else raw - m) raw
  if refused then
    let lg := lagOf oldP
    let bad := !halved && np != oldP && (trackLim || !fits || pCap ≥ 256)
    return { st with
                     held := st.held + 1, badHold := st.badHold + (if bad then 1 else 0),
                     lagMax := max st.lagMax lg, lagExcess := max st.lagExcess ((lg : Int) - (maxFull + vmax : Nat)),
                     lagBpMax := max st.lagBpMax (bp100 lg target), lagBpSum := st.lagBpSum + bp100 lg target,
                     srcBpMax := max st.srcBpMax (rawLag oldP) }
  let (fE, keepW, carryStore) := fundSplitU (u oW) (u oF) (u fundCap) (u carryMaxW)
  let fE := fE.toNat
  let dropU := (oW - fE) - keepW.toNat
  let g := if need > fundCap then need - fundCap else 0
  let kindHb := dt ≥ holdDt
  let kindFit := !fits
  let kindBig := pCap ≥ 256
  let kindCap0 := capHold == 0
  let kindTrk := trackLim
  let other := !(kindHb || kindFit || kindBig || kindCap0 || kindTrk || halved)
  let lg := lagOf np
  return { st with
           oldP := np, last := t, c := carryStore.toNat, paid := st.paid + fE, dropped := st.dropped + dropU,
           accr := st.accr + a, landed := st.landed + 1, grow := st.grow + g, maxGrow := max st.maxGrow g,
           lossTrk := st.lossTrk + (if kindTrk && !kindHb then g else 0),
           lossHb := st.lossHb + (if kindHb then g else 0),
           lossFit := st.lossFit + (if kindFit && !kindHb && !kindTrk then g else 0),
           lossBig := st.lossBig + (if kindBig && !kindHb && !kindTrk && !kindFit then g else 0),
           lossCap0 := st.lossCap0 + (if kindCap0 && !kindHb && !kindTrk && !kindFit && !kindBig then g else 0),
           lossOther := st.lossOther + (if other then g else 0),
           paidBig := st.paidBig + (if kindBig then fE else 0),
           noopLand := st.noopLand + (if np == oldP && fE == 0 && dt < holdDt then 1 else 0),
           lagMax := max st.lagMax lg, lagExcess := max st.lagExcess ((lg : Int) - ((np * s.maxMove / 10000) + vmax : Nat)),
           lagBpMax := max st.lagBpMax (bp100 lg target), lagBpSum := st.lagBpSum + bp100 lg target,
           srcBpMax := max st.srcBpMax (rawLag np), maxGap := max st.maxGap dt }

def vmaxOf (s : Scn) : Nat := Id.run do
  let mut v := 0
  for i in [1:s.path.size] do
    let a := s.path[i-1]!; let b := s.path[i]!
    v := max v (if a ≥ b then a - b else b - a)
  return v

def run (s : Scn) (r6 : Bool) : St := Id.run do
  let vmax := vmaxOf s
  let mut st : St := {
    oldP := s.p0, last := 0, ewma := s.p0, c := 0, paid := 0, dropped := 0, accr := 0, landed := 0, held := 0, grow := 0,
    maxGrow := 0, lossTrk := 0, lossHb := 0, lossFit := 0, lossBig := 0, lossCap0 := 0, lossOther := 0, paidBig := 0, noopLand := 0,
    badHold := 0, lagMax := 0, lagExcess := -1000000000000, lagBpMax := 0, lagBpSum := 0, srcBpMax := 0, maxGap := 0,
    cP := s.p0, cC := 0, cPaid := 0, cLagBpMax := 0 }
  for t in [1:s.slots+1] do
    st := step s r6 vmax st t
  return st

-- source paths -------------------------------------------------------------------------------------------------------------------
def flatPath (p T : Nat) : Array Nat := Array.replicate T p
/-- geometric drift of `ppb` parts per billion per slot (−10000 = −9%/h at 0.4 s slots; compounding, so −36%/h over 8 h ends near 32% of p0), floor 1 -/
def trendPath (p0 : Nat) (ppb : Int) (T : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty T
  let mut p : Int := p0
  for _ in [1:T+1] do
    p := p + p * ppb / 1000000000
    if p < 1 then p := 1
    a := a.push p.toNat
  return a
/-- ±`bp` basis points per slot, xorshift sign, fixed seed (the councils' walk; about crypto daily volatility at 1 bp) -/
def walkPath (p0 bp seed T : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty T
  let mut x := seed
  let mut p := p0
  for _ in [0:T] do
    x := x ^^^ ((x <<< 13) % 18446744073709551616); x := x ^^^ (x >>> 7); x := x ^^^ ((x <<< 17) % 18446744073709551616)
    let d := p * bp / 10000
    p := if x % 2 == 0 then p + d else (if p > d + 1 then p - d else 1)
    a := a.push p
  return a
/-- a crash: flat, then `bp` basis points down in one slot every `every` slots (jumps beyond a clamp step: tracking bound not asserted) -/
def jumpPath (p0 bp every T : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty T
  let mut p := p0
  for t in [1:T+1] do
    if t % every == 0 then p := p - p * bp / 10000
    a := a.push p
  return a

def G (p cap : Nat) : Nat := let d := p * cap * 100; if d == 0 then 0 else (DEN + d - 1) / d

structure Res where
  ok : Bool
  line : String

/-- One scenario. `new`: assert conservation, the exact per-landing bound, ≤ 1 unit per landing, no unit lost outside the stated landing
    kinds, no no-op landing, holds only within one reserved step / fitting / below 256 units, and (when `trk`) the tracking bound
    `trk_run_bound`. `r6`: report; RED expectations are checked in `main`. -/
def check (s : Scn) (r6 : Bool) : St × Res :=
  let st := run s r6
  let formula := st.accr / DEN
  let gap : Int := (formula : Int) - st.paid
  let cons := st.paid * DEN + st.c + st.dropped * DEN == st.accr
  let holdDt := (holdDtOf (u s.maxStal)).toNat
  let exact := gap ≤ (st.grow : Int)
  let perLanding := st.maxGrow ≤ 1
  let kinds := st.lossOther == 0
  let noop := st.noopLand == 0
  let holds := st.badHold == 0
  let trk := !s.trk || st.lagExcess ≤ 0
  let bigOk := st.lossBig * 256 ≤ st.paidBig + 256
  let ok := cons && exact && (r6 || (perLanding && kinds && noop && holds && trk && bigOk))
  let pm := if formula == 0 then 1000 else st.paid * 1000 / formula
  let cpm := if formula == 0 then 1000 else st.cPaid * 1000 / formula
  let pct (x : Nat) := s!"{x / 10}.{x % 10}%"
  let fl (b : Bool) (n : String) := if b then "" else s!" {n}"
  (st, { ok, line := s!"{if ok then "ok  " else "FAIL"} {s.name} [{if r6 then "r6" else "new"}] G={G s.p0 s.capField} holdDt={holdDt} landed={st.landed} held={st.held} paid={st.paid}/{formula} ({pct pm}) gap={gap} drop={st.dropped} loss[trk={st.lossTrk} hb={st.lossHb} fit={st.lossFit} big={st.lossBig} cap0={st.lossCap0} other={st.lossOther}] maxLoss/landing={st.maxGrow} noop={st.noopLand} badHold={st.badHold} lag<= {st.lagBpMax / 100}.{st.lagBpMax % 100 / 10}bp avg {st.lagBpSum / (max s.slots 1) / 100}.{st.lagBpSum / (max s.slots 1) % 100 / 10}bp (src {st.srcBpMax / 100}bp) excess={st.lagExcess} maxGap={st.maxGap} | core-alone paid {pct cpm} lag<= {st.cLagBpMax / 100}bp{fl cons "CONSERVATION"}{fl exact "EXACT-BOUND"}{if r6 then "" else fl perLanding "LOSS>1" ++ fl kinds "LOSS-OTHER" ++ fl noop "NOOP" ++ fl holds "BAD-HOLD" ++ fl trk "TRACKING" ++ fl bigOk "BIG"}" })

end FundingSim

open FundingSim in
def mk (name : String) (p0 mm ms cap : Nat) (rate : Nat → Nat) (minDt alpha T : Nat) (path : Array Nat) (trk := true) : Scn :=
  { name, p0, maxMove := mm, maxStal := ms, capField := cap, rate, minFundDt := minDt, alpha, slots := T, path, trk }

open FundingSim in
/-- (scenario, RED expectation on r6: "" = none, else the failure the r6 gate must show) -/
def scenarios (quick : Bool) : List (Scn × String) :=
  let T := if quick then 7200 else 28800
  let atCap (cap : Nat) : Nat → Nat := fun _ => cap * 100
  let frac (cap n d : Nat) : Nat → Nat := fun _ => cap * 100 * n / d
  -- a moving premium: a triangle wave between 0 and the cap, period 6000 slots
  let tri (cap : Nat) : Nat → Nat := fun t => let ph := t % 6000; cap * 100 * (if ph < 3000 then ph else 6000 - ph) / 3000
  let toly := [(1000000, "$1"), (100000000, "$100"), (150000000, "$150"), (3000000000, "$3000"), (60000000000, "$60k")]
  let tolyRows := toly.foldl (fun acc (p, pn) => acc ++ [
    (mk s!"TOLY {pn} mm5 cap5bps ms300 rate=cap -9%/h" p 5 300 5 (atCap 5) 10 0 T (trendPath p (-10000) T), if p ≥ 100000000 then "TRACKING" else ""),
    (mk s!"TOLY {pn} mm5 cap5bps ms300 rate=cap -36%/h" p 5 300 5 (atCap 5) 10 0 T (trendPath p (-40000) T), if p ≥ 100000000 then "TRACKING" else ""),
    (mk s!"TOLY {pn} mm5 cap5bps ms300 rate=cap +9%/h" p 5 300 5 (atCap 5) 10 0 T (trendPath p 10000 T), if p ≥ 100000000 then "TRACKING" else ""),
    (mk s!"TOLY {pn} mm5 cap5bps ms300 rate=cap walk1bp" p 5 300 5 (atCap 5) 10 0 T (walkPath p 1 88172645463325252 T), "")]) []
  let corners := [(2, 1500, 100), (3, 1500, 100), (2, 300, 100), (5, 1500, 5), (20, 300, 100), (100, 300, 100), (100, 1500, 100)]
  let cornerRows := corners.foldl (fun acc (mm, ms, cap) => acc ++ [
    (mk s!"LAUNCH $100 mm{mm} ms{ms} cap{cap} rate=cap -9%/h" 100000000 mm ms cap (atCap cap) 10 0 T (trendPath 100000000 (-10000) T), if mm ≤ 20 then "TRACKING" else ""),
    (mk s!"LAUNCH $100 mm{mm} ms{ms} cap{cap} rate=cap -36%/h" 100000000 mm ms cap (atCap cap) 10 0 T (trendPath 100000000 (-40000) T), "TRACKING"),
    (mk s!"LAUNCH $1 mm{mm} ms{ms} cap{cap} rate=cap walk1bp" 1000000 mm ms cap (atCap cap) 10 0 T (walkPath 1000000 1 88172645463325252 T), ""),
    (mk s!"LAUNCH $1.37 mm{mm} ms{ms} cap{cap} rate=cap flat" 1370000 mm ms cap (atCap cap) 10 0 T (flatPath 1370000 T), ""),
    (mk s!"LAUNCH $1.37 mm{mm} ms{ms} cap{cap} rate=cap drift -1bp/h" 1370000 mm ms cap (atCap cap) 600 0 T (trendPath 1370000 (-111) T), if mm ≤ 3 && ms == 1500 then "LOSS>1" else "")]) []
  let fundRows := [
    (mk "H1 $100 mm5 cap1% ms300 rate=cap -9%/h (r5 headline)" 100000000 5 300 100 (atCap 100) 1 0 T (trendPath 100000000 (-10000) T), "TRACKING"),
    (mk "H2 $100 mm5 cap1% ms300 rate=0.95cap -9%/h" 100000000 5 300 100 (frac 100 95 100) 1 0 T (trendPath 100000000 (-10000) T), ""),
    (mk "H5 $100 mm5 cap1% ms300 rate=cap walk1bp" 100000000 5 300 100 (atCap 100) 1 0 T (walkPath 100000000 1 88172645463325252 T), "TRACKING"),
    (mk "F1 $0.13 mm5 cap1% ms300 rate=cap flat (r6 #4)" 130000 5 300 100 (atCap 100) 1 0 T (flatPath 130000 T), "NOOP"),
    (mk "F2 $0.13 mm5 cap1% ms300 rate=0.999cap flat" 130000 5 300 100 (frac 100 999 1000) 1 0 T (flatPath 130000 T), "NOOP"),
    (mk "F3 $1 mm5 cap1% ms40 rate=0.999cap flat (r6 #4)" 1000000 5 40 100 (frac 100 999 1000) 1 0 T (flatPath 1000000 T), "NOOP"),
    (mk "F4 $100 mm5 cap1% ms300 rate=cap/2 flat" 100000000 5 300 100 (frac 100 1 2) 10 0 T (flatPath 100000000 T), ""),
    (mk "M1 $100 mm5 cap1% ms300 moving premium (0..cap) walk1bp" 100000000 5 300 100 (tri 100) 10 0 T (walkPath 100000000 1 88172645463325252 T), ""),
    (mk "M2 $5 mm5 cap1% ms1500 moving premium -9%/h" 5000000 5 1500 100 (tri 100) 10 0 T (trendPath 5000000 (-10000) T), ""),
    (mk "E1 $100 mm5 cap1% ms300 rate=cap alpha 5000 -9%/h" 100000000 5 300 100 (atCap 100) 10 5000 T (trendPath 100000000 (-10000) T), "TRACKING"),
    (mk "E2 $3000 mm20 cap1% ms600 rate=cap alpha 7000 walk1bp" 3000000000 20 600 100 (atCap 100) 10 7000 T (walkPath 3000000000 1 88172645463325252 T), ""),
    (mk "J1 $100 mm5 cap1% ms300 rate=cap crash -30bp every 500 slots" 100000000 5 300 100 (atCap 100) 10 0 T (jumpPath 100000000 30 500 T) (trk := false), ""),
    (mk "Z1 $1 mm5 cap5bps ms300 rate=cap walk1bp (G=144: tracking-priority zero)" 1000000 5 300 5 (atCap 5) 1 0 T (walkPath 1000000 1 88172645463325252 T), ""),
    (mk "Z2 $0.13 mm5 cap1% ms300 rate=cap/2 walk1bp" 130000 5 300 100 (frac 100 1 2) 1 0 T (walkPath 130000 1 88172645463325252 T), ""),
    (mk "B1 $0.05 mm5 cap1% ms300 flat (capHold=0 band: G=144 > holdDt? no; band edge)" 50000 5 300 100 (atCap 100) 1 0 T (flatPath 50000 T), ""),
    (mk "B2 $0.01 mm5 cap1% ms300 flat (G=720 > maxStal: unfundable)" 10000 5 300 100 (atCap 100) 1 0 T (flatPath 10000 T), "")]
  tolyRows ++ cornerRows ++ fundRows

def main (args : List String) : IO UInt32 := do
  let which := args.headD "both"
  let quick := args.contains "quick"
  let mut bad := 0
  let mut redMiss := 0
  let only := (args.find? (·.startsWith "only=")).map (·.drop 5)
  for (s, red) in scenarios quick do
    if let some pre := only then
      if !s.name.startsWith pre then continue
    if which == "new" || which == "both" then
      let (_, r) := FundingSim.check s false
      IO.println r.line
      if !r.ok then bad := bad + 1
    if which == "r6" || which == "both" then
      -- RED expectation: the r6 gate shows the named failure (the same assertion the new code passes)
      let (st, r) := FundingSim.check s true
      let shows := match red with
        | "TRACKING" => st.lagExcess > 0
        | "NOOP" => st.noopLand > 0
        | "LOSS>1" => st.maxGrow > 1
        | _ => true
      IO.println s!"{r.line}{if red == "" then "" else if shows then s!" [RED as expected: {red}]" else s!" [RED MISSING: {red}]"}"
      if !shows then redMiss := redMiss + 1
  IO.println s!"{if bad == 0 then "FUNDING SIM (new): all assertions hold" else s!"FUNDING SIM (new): {bad} scenario(s) failed"}"
  if which != "new" then IO.println s!"FUNDING SIM (r6 RED): {if redMiss == 0 then "every RED expectation met" else s!"{redMiss} RED expectation(s) missing"}"
  return (if bad == 0 && redMiss == 0 then 0 else 1)
