/-
  Long-run funding AND tracking test for `Companions.FeedRelay.handleCrank` (councils lean-feedrelay-r5 #1/#3/#4, r6 #1-#4, #6, r7 #1-#7).

  A keeper cranks EVERY slot for thousands of slots. The sim measures, per scenario:
  - funding PAID against the formula `⌊(c₀ + Σ oldP·rate·dtCap) / DEN⌋` along the relay's own mark path over the landed cranks, with the
    exact per-landing accounting (`fundRunB_gap_le`): each landing that leaves units unpaid is classified (tracking / heartbeat / fit /
    256-unit / capHold = 0 band) and nothing else may lose a unit; signed rows (premium sign flips) check conservation on signed values;
  - the mark's distance from the RAW source after every slot, against the proved bound T1S `trk_raw_bound` (`C + L`: one clamp step plus
    the EWMA's own lag `L = ⌈(10⁴ − α)·v/α⌉`, `L = 0` at α = 0), and from the smoothed target against T1R `trk_gate_run_bound` (`C`);
  - zero-pay landings (G12), no-op waits in the capHold = 0 band (G9c), mark age against the launcher's relay limit `ms − ms/16`;
  - a Core-alone reference (Toly's adapter: the same EWMA and Core's clamp on EVERY slot, no hold, funding `min(owed, Core's fundCap)`
    with a full carry): its tracking and what it collects.

  What is real and what is a model:
  - REAL: `holdDtOf`, `gateRefusesU`, `fundSplitU`, `reserveOfU`, `reserveTargetU` (the functions `handleCrank` calls; `gateRefusesU_eq`,
    `fundSplitU_eq`, `reserveOfU_eq`, `reserveTargetU_dist` prove them equal to the `Nat` model), Toly's `Percolator.OracleAdapter.ewmaBlendU64`
    and the outlier clamp of `smoothSource` (copied), `netOwed` for the signed carry.
  - The relay EWMA is advanced EXACTLY as the runtime does: round 7 (`new`) on every crank of the slot, held or landed (a hold is a
    successful no-CPI crank); round 6/7 head ce0bddf5 (`r7`) only on landed cranks (a refusal was a failed transaction).
  - MODEL: the rest of `handleCrank`'s arithmetic (`mulDiv64` as exact `Nat` division, Core's clamp / `fundCap`), written from
    `OracleAdapter.computeCrankStep` and `Core/SimpleOps.lean:211-229`; the funding rate is given per slot (premium pinned or a moving /
    sign-flipping profile; the multiplier enters only through the rate, which Core clamps at the cap) instead of being derived from fills.
    The same scenarios run on the ELF in `e2e/feedrelay-longrun-e2e.ts`.
  - `r7` mode runs the head gate (council r7's ELF ce0bddf5 @ e4064274), copied verbatim below as `gateRefusesR7`, with its EWMA: it must
    FAIL the named assertions (RED); `new` is the code (GREEN).

  Run: `lake env lean --run tests/FeedRelayFundingSim.lean [new|r7|both] [quick] [only=PREFIX]` (exit 1 when an assertion of the selected
  mode fails; `r7` mode exits 0 only if every RED expectation is met).
-/
import Companions.FeedRelay

open Companions.FeedRelay

namespace FundingSim

def DEN : Nat := 72000000000

/-- The head gate (FeedRelay.lean @ e4064274, ELF ce0bddf5), verbatim, for the RED mode. -/
def gateRefusesR7 (dt minFundDt holdDt : UInt64) (priceUnchanged halved trackLim fits owes : Bool) (pCap remBudget need capHold fundE6 : UInt64) : Bool :=
  (dt < minFundDt && priceUnchanged) ||
  (dt < holdDt && priceUnchanged && fundE6 == 0 && owes) ||
  (dt < holdDt && !trackLim && fits && pCap < HOLD_UNITS && remBudget > 0 && pCap <= remBudget && pCap < need && capHold > 0) ||
  (halved && dt < holdDt && (if pCap < remBudget then pCap else remBudget) < need)

structure Scn where
  name     : String
  p0       : Nat
  maxMove  : Nat
  maxStal  : Nat
  capField : Nat          -- fundingCfg cap field (maxFundE6 = capField * 100)
  rate     : Nat → Int    -- signed funding rate (E6 / 8h) at slot t (> 0: longs pay), |rate| clamped at maxFundE6
  minFundDt : Nat
  alpha    : Nat          -- source EWMA alpha (bps); 0 = pass-through
  maxDev   : Nat := 0     -- EWMA outlier clamp (bps of the previous EWMA); 0 = off
  slots    : Nat
  path     : Array Nat    -- raw source price at slot t = path[t-1]
  /-- `trk` = the tracking bounds must hold (the raw source moves at most v per slot within T1R/T1S's premise); false for jump paths -/
  trk      : Bool := true
  /-- `cmp` = the relay's raw lag must stay within Core alone's raw lag + one clamp step (step rows) -/
  cmp      : Bool := false

structure St where
  oldP : Nat
  last : Nat
  ewma : Nat            -- the relay's stored EWMA (cfg.ewmaPrice)
  cDir : Bool           -- carry direction (true = longs pay)
  c : Nat               -- carry numerator
  paid : Nat
  paidS : Int           -- signed paid (longs pay = +)
  dropped : Nat
  droppedS : Int
  accr : Nat
  accrS : Int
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
  noopLand : Nat       -- landings that moved nothing and paid nothing before holdDt while Core could pay within holdDt: must be 0 (r6 #4)
  zeroPayLand : Nat    -- landings before holdDt that paid 0 while whole units were owed, not tracking-limited, inside the hold: must be 0 (G12)
  noopWaitCap0 : Nat   -- price-unchanged cranks held past minFundDt while capHold = 0 (waiting buys nothing): must be 0 (G9c)
  halvedTrkLand : Nat  -- dt = 1 landings that were a half room behind (G10): must be 0
  badHold : Nat        -- holds of a price-moving, non-halved crank that was tracking-limited / did not fit / had pCap ≥ 256: must be 0
  lagMax : Nat         -- max |mark − target| after a slot (atoms)
  lagExcess : Int      -- max (|mark − target| − C) : must be ≤ 0 when `trk` (T1R)
  rawExcess : Int      -- max (|mark − raw| − (C + L)) : must be ≤ 0 when `trk` (T1S)
  cmpExcess : Int      -- max (|mark − raw| − |Core-alone mark − raw| − C) : must be ≤ 0 when `cmp`
  cMax : Nat           -- running max of one full clamp step at the mark (T1R's C)
  lagBpMax : Nat       -- max lag vs target in 0.01 bp
  srcBpMax : Nat       -- max lag vs the RAW source in 0.01 bp
  srcBpSum : Nat
  maxGap : Nat
  ageOver : Nat        -- slots whose mark age exceeded the launcher's relay limit ms − ms/16: must be 0
  -- Core alone: Toly's adapter (same EWMA, Core's clamp every slot, no hold), funding min(owed, fundCap) with a full signed carry
  cE : Nat
  cP : Nat
  cDirC : Bool
  cC : Nat
  cPaid : Nat
  cSrcBpMax : Nat
  cSrcBpSum : Nat

def u (n : Nat) : UInt64 := UInt64.ofNat n
def bp100 (d p : Nat) : Nat := if p == 0 then 0 else d * 1000000 / p   -- 0.01 bp
def dist (a b : Nat) : Nat := if a ≥ b then a - b else b - a

def clampStep (oldP tg maxAllowed : Nat) : Nat :=
  if tg ≥ oldP then oldP + min (tg - oldP) maxAllowed
  else let sv := min (oldP - tg) maxAllowed; if oldP > sv then oldP - sv else 1

/-- `smoothSource` (FeedRelay.lean): outlier clamp around the previous EWMA, then Toly's `ewmaBlendU64`. -/
def smooth (alpha maxDev prev raw : Nat) : Nat :=
  if alpha == 0 then raw else
  let clamped :=
    if maxDev > 0 && prev > 0 then
      let md := (prev * maxDev + 9999) / 10000
      if raw > prev then (if raw - prev > md then prev + md else raw)
      else (if prev - raw > md then (if prev > md then prev - md else 1) else raw)
    else raw
  (Percolator.OracleAdapter.ewmaBlendU64 (u prev) (u clamped) (u alpha)).toNat

def sgn (d : Bool) (x : Nat) : Int := if d then (x : Int) else -(x : Int)

def step (s : Scn) (r7 : Bool) (L : Nat) (st : St) (t : Nat) : St := Id.run do
  let raw := s.path[t-1]!
  let maxFundE6 := s.capField * 100
  let rateS := s.rate t
  let rDir := rateS ≥ 0
  let rate := min rateS.natAbs maxFundE6
  -- Core alone (every slot is a dt = 1 update after the first): Toly's adapter blends its EWMA on every landed crank
  let cTarget := smooth s.alpha s.maxDev st.cE raw
  let cHalved := s.maxMove > 1
  let cMax := st.cP * (if cHalved then s.maxMove / 2 else s.maxMove) / 10000
  let cNp := clampStep st.cP cTarget cMax
  let cStep := dist cNp st.cP
  let cRem := cMax - cStep
  let cPC := st.cP * maxFundE6 / DEN
  let cFundCap := min (if cRem == 0 then 0 else cPC) cRem
  let (cDir', cO) := Companions.FeedRelay.netOwed st.cDirC st.cC rDir (st.cP * rate)
  let cPay := min (cO / DEN) cFundCap
  let cC' := cO - cPay * DEN
  let cRawLag := dist cNp raw
  let st := { st with cE := cTarget, cP := cNp, cDirC := cDir', cC := cC', cPaid := st.cPaid + cPay, cSrcBpMax := max st.cSrcBpMax (bp100 cRawLag raw), cSrcBpSum := st.cSrcBpSum + bp100 cRawLag raw }
  -- the relay: the slot's EWMA from the STORED value (r7: advanced only by landed cranks; new: by every crank, once per slot)
  let target := smooth s.alpha s.maxDev st.ewma raw
  let dt := t - st.last
  let oldP := st.oldP
  let halved := t == st.last + 1 && s.maxMove > 1
  let eff := if halved then s.maxMove / 2 else s.maxMove
  let maxAllowed := oldP * eff / 10000
  let maxFull := oldP * s.maxMove / 10000
  let cMaxRun := max st.cMax maxFull
  let dtCap := min dt 720000
  let pCap := oldP * (maxFundE6 * dtCap) / DEN
  let a := oldP * rate * dtCap
  let (oDir, o) := Companions.FeedRelay.netOwed st.cDir st.c rDir a
  let oW := o / DEN
  let oF := o % DEN
  let cW := st.c / DEN
  let reserve := (reserveOfU (u pCap) (u oW) (u maxAllowed)).toNat
  let target' := if reserve == 0 then target else (reserveTargetU (u oldP) (u target) (u maxAllowed) (u reserve)).toNat
  let np := clampStep oldP target' maxAllowed
  let stp := dist np oldP
  let remBudget := maxAllowed - stp
  let fundCap := min (if remBudget == 0 then 0 else pCap) remBudget
  let holdDt := (holdDtOf (u s.maxStal)).toNat
  let capHold := oldP * (maxFundE6 * min holdDt 720000) / DEN
  let carryMaxW := min capHold 0x8000000
  -- `need` as the runtime computes it: new whole units of the netted owed amount over the carry's whole units (same direction)
  let need := if oW > cW then oW - cW else 0
  let distT := dist target oldP
  let room := maxAllowed - min reserve maxAllowed
  let trackLim := distT ≥ room
  let pNext := oldP * (maxFundE6 * min (dtCap + 1) 720000) / DEN
  let fits := pNext ≤ maxFull / 2
  let (fE0, _, _) := fundSplitU (u oW) (u oF) (u fundCap) (u carryMaxW)
  let owes := oW != 0 || oF != 0
  let refused :=
    if r7 then gateRefusesR7 (u dt) (u s.minFundDt) (u holdDt) (np == oldP) halved trackLim fits owes (u pCap) (u remBudget) (u need) (u capHold) fE0
    else gateRefusesU (u dt) (u s.minFundDt) (u holdDt) (np == oldP) halved trackLim fits owes (oW != 0) (u pCap) (u remBudget) (u need) (u capHold) fE0
  -- the EWMA the relay keeps after this slot
  let ewma' := if r7 && refused then st.ewma else target
  let lim := s.maxStal - s.maxStal / 16
  if refused then
    let lg := dist oldP target
    let rl := dist oldP raw
    let bad := !halved && np != oldP && (trackLim || !fits || pCap ≥ 256)
    let nw := np == oldP && capHold == 0 && dt ≥ s.minFundDt && !halved
    return { st with ewma := ewma', cMax := cMaxRun,
                     held := st.held + 1, badHold := st.badHold + (if bad then 1 else 0),
                     noopWaitCap0 := st.noopWaitCap0 + (if nw then 1 else 0),
                     lagMax := max st.lagMax lg, lagExcess := max st.lagExcess ((lg : Int) - cMaxRun),
                     rawExcess := max st.rawExcess ((rl : Int) - (cMaxRun + L : Nat)),
                     cmpExcess := max st.cmpExcess ((rl : Int) - (cRawLag + cMaxRun : Nat)),
                     lagBpMax := max st.lagBpMax (bp100 lg target),
                     srcBpMax := max st.srcBpMax (bp100 rl raw), srcBpSum := st.srcBpSum + bp100 rl raw,
                     ageOver := st.ageOver + (if dt > lim then 1 else 0) }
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
  let lg := dist np target
  let rl := dist np raw
  return { st with
           ewma := ewma', cMax := cMaxRun,
           oldP := np, last := t, cDir := oDir, c := carryStore.toNat, paid := st.paid + fE, paidS := st.paidS + sgn oDir fE,
           dropped := st.dropped + dropU, droppedS := st.droppedS + sgn oDir dropU,
           accr := st.accr + a, accrS := st.accrS + sgn rDir a, landed := st.landed + 1, grow := st.grow + g, maxGrow := max st.maxGrow g,
           lossTrk := st.lossTrk + (if kindTrk && !kindHb then g else 0),
           lossHb := st.lossHb + (if kindHb then g else 0),
           lossFit := st.lossFit + (if kindFit && !kindHb && !kindTrk then g else 0),
           lossBig := st.lossBig + (if kindBig && !kindHb && !kindTrk && !kindFit then g else 0),
           lossCap0 := st.lossCap0 + (if kindCap0 && !kindHb && !kindTrk && !kindFit && !kindBig then g else 0),
           lossOther := st.lossOther + (if other then g else 0),
           paidBig := st.paidBig + (if kindBig then fE else 0),
           noopLand := st.noopLand + (if np == oldP && fE == 0 && dt < holdDt && owes && capHold > 0 then 1 else 0),
           zeroPayLand := st.zeroPayLand + (if fE == 0 && oW != 0 && dt < holdDt && !trackLim && fits && pCap < 256 && capHold > 0 then 1 else 0),
           halvedTrkLand := st.halvedTrkLand + (if halved && trackLim && dt < holdDt then 1 else 0),
           lagMax := max st.lagMax lg, lagExcess := max st.lagExcess ((lg : Int) - cMaxRun),
           rawExcess := max st.rawExcess ((rl : Int) - (cMaxRun + L : Nat)),
           cmpExcess := max st.cmpExcess ((rl : Int) - (cRawLag + cMaxRun : Nat)),
           lagBpMax := max st.lagBpMax (bp100 lg target),
           srcBpMax := max st.srcBpMax (bp100 rl raw), srcBpSum := st.srcBpSum + bp100 rl raw, maxGap := max st.maxGap dt,
           ageOver := st.ageOver + (if dt > lim then 1 else 0) }

def vmaxOf (s : Scn) : Nat := Id.run do
  let mut v := 0
  for i in [1:s.path.size] do
    v := max v (dist s.path[i-1]! s.path[i]!)
  return v

/-- T1S's `L = ⌈(10⁴ − α)·v/α⌉` (0 at α = 0 or α ≥ 10⁴). -/
def lagL (alpha v : Nat) : Nat := if alpha == 0 || alpha ≥ 10000 then 0 else ((10000 - alpha) * v + alpha - 1) / alpha

def run (s : Scn) (r7 : Bool) : St := Id.run do
  let L := lagL s.alpha (vmaxOf s)
  let mut st : St := {
    oldP := s.p0, last := 0, ewma := s.p0, cDir := true, c := 0, paid := 0, paidS := 0, dropped := 0, droppedS := 0, accr := 0, accrS := 0,
    landed := 0, held := 0, grow := 0, maxGrow := 0, lossTrk := 0, lossHb := 0, lossFit := 0, lossBig := 0, lossCap0 := 0, lossOther := 0,
    paidBig := 0, noopLand := 0, zeroPayLand := 0, noopWaitCap0 := 0, halvedTrkLand := 0, badHold := 0, lagMax := 0,
    lagExcess := -1000000000000, rawExcess := -1000000000000, cmpExcess := -1000000000000, cMax := 0,
    lagBpMax := 0, srcBpMax := 0, srcBpSum := 0, maxGap := 0, ageOver := 0,
    cE := s.p0, cP := s.p0, cDirC := true, cC := 0, cPaid := 0, cSrcBpMax := 0, cSrcBpSum := 0 }
  for t in [1:s.slots+1] do
    st := step s r7 L st t
  return st

-- source paths -------------------------------------------------------------------------------------------------------------------
def flatPath (p T : Nat) : Array Nat := Array.replicate T p
/-- geometric drift of `ppb` parts per billion per slot (−10000 = −9%/h at 0.4 s slots; compounding), floor 1 -/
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
/-- one step of `bp` basis points (signed) at slot `at`, flat otherwise (the council r7 EWMA freeze case) -/
def stepPath (p0 : Nat) (bp : Int) (at0 T : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty T
  let p1 : Nat := (((p0 : Int) + (p0 : Int) * bp / 10000)).toNat
  for t in [1:T+1] do
    a := a.push (if t < at0 then p0 else p1)
  return a

def G (p cap : Nat) : Nat := let d := p * cap * 100; if d == 0 then 0 else (DEN + d - 1) / d

structure Res where
  ok : Bool
  line : String

/-- One scenario. `new`: assert conservation (signed), the exact per-landing bound, ≤ 1 unit per landing, no unit lost outside the stated
    landing kinds, no no-op / zero-pay / halved-tracking landing, no capHold = 0 no-op wait, holds only within one reserved step / fitting /
    below 256 units, the mark age within the launcher's relay limit, and (when `trk`) T1R against the target and T1S against the raw source;
    (when `cmp`) the raw lag within Core alone's + one clamp step. `r7`: report; RED expectations are checked in `main`. -/
def check (s : Scn) (r7 : Bool) : St × Res :=
  let st := run s r7
  let formula := st.accr / DEN
  let gap : Int := (formula : Int) - st.paid
  let cons := st.paidS * DEN + sgn st.cDir st.c + st.droppedS * DEN == st.accrS
  let holdDt := (holdDtOf (u s.maxStal)).toNat
  let signed := st.accr != st.accrS.natAbs
  let exact := signed || gap ≤ (st.grow : Int)
  let perLanding := st.maxGrow ≤ 1
  let kinds := st.lossOther == 0
  let noop := st.noopLand == 0
  let zp := st.zeroPayLand == 0
  let nw := st.noopWaitCap0 == 0
  let ht := st.halvedTrkLand == 0
  let holds := st.badHold == 0
  let age := st.ageOver == 0
  let trk := !s.trk || st.lagExcess ≤ 0
  let rawT := !s.trk || st.rawExcess ≤ 0
  let cmp := !s.cmp || st.cmpExcess ≤ 0
  let bigOk := st.lossBig * 256 ≤ st.paidBig + 256
  let ok := cons && exact && (r7 || (perLanding && kinds && noop && zp && nw && ht && holds && age && trk && rawT && cmp && bigOk))
  let pm := if formula == 0 then 1000 else st.paid * 1000 / formula
  let cpm := if formula == 0 then 1000 else st.cPaid * 1000 / formula
  let pct (x : Nat) := s!"{x / 10}.{x % 10}%"
  let bpS (x : Nat) := s!"{x / 100}.{x % 100 / 10}bp"
  let fl (b : Bool) (n : String) := if b then "" else s!" {n}"
  let T := max s.slots 1
  (st, { ok, line := s!"{if ok then "ok  " else "FAIL"} {s.name} [{if r7 then "r7" else "new"}] G={G s.p0 s.capField} holdDt={holdDt} L={lagL s.alpha (vmaxOf s)} landed={st.landed} held={st.held} paid={st.paid}/{formula} ({pct pm}){if signed then s!" signed net {st.paidS}/{st.accrS / DEN}" else ""} gap={gap} drop={st.dropped} loss[trk={st.lossTrk} hb={st.lossHb} fit={st.lossFit} big={st.lossBig} cap0={st.lossCap0} other={st.lossOther}] maxLoss/landing={st.maxGrow} noop={st.noopLand} zeroPay={st.zeroPayLand} cap0wait={st.noopWaitCap0} halvedTrk={st.halvedTrkLand} badHold={st.badHold} lagT<= {bpS st.lagBpMax} RAW<= {bpS st.srcBpMax} avg {bpS (st.srcBpSum / T)} excessT={st.lagExcess} excessRaw={st.rawExcess} vsCore={st.cmpExcess} maxGap={st.maxGap} | core-alone paid {pct cpm} RAW<= {bpS st.cSrcBpMax} avg {bpS (st.cSrcBpSum / T)}{fl cons "CONSERVATION"}{fl exact "EXACT-BOUND"}{if r7 then "" else fl perLanding "LOSS>1" ++ fl kinds "LOSS-OTHER" ++ fl noop "NOOP" ++ fl zp "ZEROPAY" ++ fl nw "CAP0WAIT" ++ fl ht "HALVEDTRK" ++ fl holds "BAD-HOLD" ++ fl age "AGE" ++ fl trk "TRACKING" ++ fl rawT "RAWTRACK" ++ fl cmp "VS-CORE" ++ fl bigOk "BIG"}" })

end FundingSim

open FundingSim in
def mk (name : String) (p0 mm ms cap : Nat) (rate : Nat → Int) (minDt alpha T : Nat) (path : Array Nat) (trk := true) (maxDev := 0) (cmp := false) : Scn :=
  { name, p0, maxMove := mm, maxStal := ms, capField := cap, rate, minFundDt := minDt, alpha, maxDev, slots := T, path, trk, cmp }

open FundingSim in
/-- (scenario, RED expectation on r7: "" = none, else the failure the r7 head must show) -/
def scenarios (quick : Bool) : List (Scn × String) :=
  let T := if quick then 7200 else 28800
  let atCap (cap : Nat) : Nat → Int := fun _ => (cap * 100 : Nat)
  let frac (cap n d : Nat) : Nat → Int := fun _ => (cap * 100 * n / d : Nat)
  -- a moving premium: a triangle wave between 0 and the cap, period 6000 slots
  let tri (cap : Nat) : Nat → Int := fun t => let ph := t % 6000; (cap * 100 * (if ph < 3000 then ph else 6000 - ph) / 3000 : Nat)
  -- premium sign flips: a square wave ±cap (period 3000) and a triangle through zero (−cap..+cap, period 6000)
  let sq (cap : Nat) : Nat → Int := fun t => if t % 3000 < 1500 then (cap * 100 : Nat) else -((cap * 100 : Nat) : Int)
  let triS (cap : Nat) : Nat → Int := fun t => let ph := t % 6000; ((cap * 100 * (if ph < 3000 then ph else 6000 - ph) / 1500 : Nat) : Int) - (cap * 100 : Nat)
  let toly := [(1000000, "$1"), (100000000, "$100"), (150000000, "$150"), (3000000000, "$3000"), (60000000000, "$60k")]
  let tolyRows := toly.foldl (fun acc (p, pn) => acc ++ [
    (mk s!"TOLY {pn} mm5 cap5bps ms300 rate=cap -9%/h" p 5 300 5 (atCap 5) 10 0 T (trendPath p (-10000) T), ""),
    (mk s!"TOLY {pn} mm5 cap5bps ms300 rate=cap -36%/h" p 5 300 5 (atCap 5) 10 0 T (trendPath p (-40000) T), ""),
    (mk s!"TOLY {pn} mm5 cap5bps ms300 rate=cap +9%/h" p 5 300 5 (atCap 5) 10 0 T (trendPath p 10000 T), ""),
    (mk s!"TOLY {pn} mm5 cap5bps ms300 rate=cap walk1bp" p 5 300 5 (atCap 5) 10 0 T (walkPath p 1 88172645463325252 T), "")]) []
  let corners := [(2, 1500, 100), (3, 1500, 100), (2, 300, 100), (5, 1500, 5), (20, 300, 100), (100, 300, 100), (100, 1500, 100)]
  let cornerRows := corners.foldl (fun acc (mm, ms, cap) => acc ++ [
    (mk s!"LAUNCH $100 mm{mm} ms{ms} cap{cap} rate=cap -9%/h" 100000000 mm ms cap (atCap cap) 10 0 T (trendPath 100000000 (-10000) T), ""),
    (mk s!"LAUNCH $100 mm{mm} ms{ms} cap{cap} rate=cap -36%/h" 100000000 mm ms cap (atCap cap) 10 0 T (trendPath 100000000 (-40000) T), ""),
    (mk s!"LAUNCH $1 mm{mm} ms{ms} cap{cap} rate=cap walk1bp" 1000000 mm ms cap (atCap cap) 10 0 T (walkPath 1000000 1 88172645463325252 T), ""),
    (mk s!"LAUNCH $1.37 mm{mm} ms{ms} cap{cap} rate=cap flat" 1370000 mm ms cap (atCap cap) 10 0 T (flatPath 1370000 T), ""),
    (mk s!"LAUNCH $1.37 mm{mm} ms{ms} cap{cap} rate=cap drift -1bp/h" 1370000 mm ms cap (atCap cap) 600 0 T (trendPath 1370000 (-111) T), "")]) []
  -- round 7 (council r7 veto, #2): the EWMA in the hold regime, measured against the RAW source; launcher alphas (5000, 10000 with the
  -- launcher's maxDev rule) and LTV alphas (100, 1000); one -3% step (r7 freeze case: the relay must stay within Core alone + one clamp
  -- step) and trends (T1S: C + L)
  let ewmaRows := [
    (mk "EW1 $100 mm5 cap5bps ms300 rate=cap alpha 100 step -3%" 100000000 5 300 5 (atCap 5) 10 100 T (stepPath 100000000 (-300) 100 T) (trk := false) (cmp := true), "VS-CORE"),
    (mk "EW2 $100 mm5 cap5bps ms1500 rate=cap alpha 100 step +3%" 100000000 5 1500 5 (atCap 5) 10 100 T (stepPath 100000000 300 100 T) (trk := false) (cmp := true), "VS-CORE"),
    (mk "EW3 $100 mm5 cap5bps ms300 rate=cap alpha 100 -2%/h" 100000000 5 300 5 (atCap 5) 10 100 T (trendPath 100000000 (-2222) T) (cmp := true), "RAWTRACK"),
    (mk "EW4 $100 mm5 cap5bps ms300 rate=cap alpha 1000 -9%/h" 100000000 5 300 5 (atCap 5) 10 1000 T (trendPath 100000000 (-10000) T) (cmp := true), "RAWTRACK"),
    (mk "EW5 $100 mm5 cap5bps ms300 rate=cap alpha 5000 maxDev 10 -9%/h (launcher min)" 100000000 5 300 5 (atCap 5) 10 5000 T (trendPath 100000000 (-10000) T) (maxDev := 10) (cmp := true), "RAWTRACK"),
    (mk "EW6 $1.37 mm100 cap1% ms1500 rate=cap alpha 5000 -9%/h" 1370000 100 1500 100 (atCap 100) 10 5000 T (trendPath 1370000 (-10000) T) (cmp := true), "RAWTRACK"),
    (mk "EW7 $100 mm5 cap5bps ms300 rate=cap alpha 10000 -9%/h" 100000000 5 300 5 (atCap 5) 10 10000 T (trendPath 100000000 (-10000) T) (cmp := true), ""),
    (mk "EW8 $3000 mm20 cap1% ms600 rate=cap alpha 7000 walk1bp" 3000000000 20 600 100 (atCap 100) 10 7000 T (walkPath 3000000000 1 88172645463325252 T), ""),
    (mk "EW9 $100 mm5 cap5bps ms300 rate=cap alpha 100 step -3% then -2%/h" 100000000 5 300 5 (atCap 5) 10 100 T
      ((stepPath 100000000 (-300) 100 (T / 2)) ++ trendPath 97000000 (-2222) (T - T / 2)) (trk := false) (cmp := true), "VS-CORE")]
  -- round 7 (council r7 #4): sources between Core's dt = 1 clamp (maxMove >>> 1) and half the full clamp, odd maxMove; rate 0 and rate = cap
  let fastRows := [
    (mk "V1 $100 mm5 cap5bps ms300 rate=0 -2.3bp/slot (odd maxMove)" 100000000 5 300 5 (fun _ => 0) 10 0 1500 (trendPath 100000000 (-230000) 1500), "RAWTRACK"),
    (mk "V2 $100 mm3 cap1% ms1500 rate=cap -1.4bp/slot" 100000000 3 1500 100 (atCap 100) 10 0 1500 (trendPath 100000000 (-140000) 1500), "RAWTRACK"),
    (mk "V3 $100 mm5 cap5bps ms300 rate=cap -2.3bp/slot" 100000000 5 300 5 (atCap 5) 10 0 1500 (trendPath 100000000 (-230000) 1500), ""),
    (mk "V4 $100 mm4 cap5bps ms300 rate=0 -1.9bp/slot (even maxMove)" 100000000 4 300 5 (fun _ => 0) 10 0 1500 (trendPath 100000000 (-190000) 1500), "")]
  let fundRows := [
    (mk "H1 $100 mm5 cap1% ms300 rate=cap -9%/h (r5 headline)" 100000000 5 300 100 (atCap 100) 1 0 T (trendPath 100000000 (-10000) T), ""),
    (mk "H2 $100 mm5 cap1% ms300 rate=0.95cap -9%/h" 100000000 5 300 100 (frac 100 95 100) 1 0 T (trendPath 100000000 (-10000) T), ""),
    (mk "H5 $100 mm5 cap1% ms300 rate=cap walk1bp" 100000000 5 300 100 (atCap 100) 1 0 T (walkPath 100000000 1 88172645463325252 T), ""),
    -- round 7 (council r7 #3, Risk): $1.37 mm4 ms1000 cap 25 bps rate = cap -9%/h; the zero-pay landings after each tracking landing
    (mk "R1 $1.37 mm4 cap25bps ms1000 rate=cap -9%/h (r7 Risk)" 1370000 4 1000 25 (atCap 25) 10 0 T (trendPath 1370000 (-10000) T), "ZEROPAY"),
    (mk "R2 $1.37 mm19 cap5bps ms1500 rate=cap -9%/h (r7 Risk)" 1370000 19 1500 5 (atCap 5) 10 0 T (trendPath 1370000 (-10000) T), ""),
    (mk "F1 $0.13 mm5 cap1% ms300 rate=cap flat (r6 #4)" 130000 5 300 100 (atCap 100) 1 0 T (flatPath 130000 T), ""),
    (mk "F2 $0.13 mm5 cap1% ms300 rate=0.999cap flat" 130000 5 300 100 (frac 100 999 1000) 1 0 T (flatPath 130000 T), ""),
    (mk "F3 $1 mm5 cap1% ms40 rate=0.999cap flat (r6 #4)" 1000000 5 40 100 (frac 100 999 1000) 1 0 T (flatPath 1000000 T), ""),
    (mk "F4 $100 mm5 cap1% ms300 rate=cap/2 flat" 100000000 5 300 100 (frac 100 1 2) 10 0 T (flatPath 100000000 T), ""),
    (mk "M1 $100 mm5 cap1% ms300 moving premium (0..cap) walk1bp" 100000000 5 300 100 (tri 100) 10 0 T (walkPath 100000000 1 88172645463325252 T), ""),
    (mk "M2 $5 mm5 cap1% ms1500 moving premium -9%/h" 5000000 5 1500 100 (tri 100) 10 0 T (trendPath 5000000 (-10000) T), ""),
    -- round 7 (council r7 LOW): premium sign flips (the signed carry nets across them: conservation on signed values)
    (mk "S1 $100 mm5 cap1% ms300 premium square ±cap walk1bp" 100000000 5 300 100 (sq 100) 10 0 T (walkPath 100000000 1 88172645463325252 T), ""),
    (mk "S2 $1.37 mm4 cap25bps ms1000 premium triangle -cap..+cap -9%/h" 1370000 4 1000 25 (triS 25) 10 0 T (trendPath 1370000 (-10000) T), ""),
    (mk "S3 $100 mm5 cap5bps ms300 premium square ±cap alpha 5000 -9%/h" 100000000 5 300 5 (sq 5) 10 5000 T (trendPath 100000000 (-10000) T), ""),
    (mk "J1 $100 mm5 cap1% ms300 rate=cap crash -30bp every 500 slots" 100000000 5 300 100 (atCap 100) 10 0 T (jumpPath 100000000 30 500 T) (trk := false), ""),
    (mk "Z1 $1 mm5 cap5bps ms300 rate=cap walk1bp (G=144: tracking-priority zero)" 1000000 5 300 5 (atCap 5) 1 0 T (walkPath 1000000 1 88172645463325252 T), ""),
    (mk "Z2 $0.13 mm5 cap1% ms300 rate=cap/2 walk1bp" 130000 5 300 100 (frac 100 1 2) 1 0 T (walkPath 130000 1 88172645463325252 T), ""),
    (mk "U3 $100 mm2 cap5bps ms300 rate=cap walk1bp (r7 Upstream)" 100000000 2 300 5 (atCap 5) 10 0 T (walkPath 100000000 1 88172645463325252 T), ""),
    (mk "B1 $0.05 mm5 cap1% ms300 flat (band edge)" 50000 5 300 100 (atCap 100) 1 0 T (flatPath 50000 T), ""),
    -- round 7 (council r7 #5): capHold = 0 (G = 720 > holdDt): Core cannot pay a unit within holdDt, so a no-op lands at minFundDt
    (mk "B2 $0.01 mm5 cap1% ms300 flat (G=720 > maxStal: unfundable)" 10000 5 300 100 (atCap 100) 1 0 T (flatPath 10000 T), "CAP0WAIT")]
  tolyRows ++ cornerRows ++ ewmaRows ++ fastRows ++ fundRows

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
    if which == "r7" || which == "both" then
      -- RED expectation: the r7 head shows the named failure (the same assertion the new code passes)
      let (st, r) := FundingSim.check s true
      let shows := match red with
        | "TRACKING" => st.lagExcess > 0
        | "RAWTRACK" => st.rawExcess > 0
        | "VS-CORE" => st.cmpExcess > 0
        | "NOOP" => st.noopLand > 0
        | "ZEROPAY" => st.zeroPayLand > 0
        | "CAP0WAIT" => st.noopWaitCap0 > 0
        | "LOSS>1" => st.maxGrow > 1
        | _ => true
      IO.println s!"{r.line}{if red == "" then "" else if shows then s!" [RED as expected: {red}]" else s!" [RED MISSING: {red}]"}"
      if !shows then redMiss := redMiss + 1
  IO.println s!"{if bad == 0 then "FUNDING SIM (new): all assertions hold" else s!"FUNDING SIM (new): {bad} scenario(s) failed"}"
  if which != "new" then IO.println s!"FUNDING SIM (r7 RED): {if redMiss == 0 then "every RED expectation met" else s!"{redMiss} RED expectation(s) missing"}"
  return (if bad == 0 && redMiss == 0 then 0 else 1)
