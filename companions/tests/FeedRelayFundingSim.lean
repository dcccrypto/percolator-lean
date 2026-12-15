/-
  Long-run funding test for `Companions.FeedRelay.handleCrank` (council lean-feedrelay-r5 findings 1, 3, 4).

  A keeper cranks EVERY slot for thousands of slots against a market whose mark path is the relay's own; the sim measures cumulative
  funding PAID against the formula `⌊(c₀ + Σ oldP·rate·dtCap) / DEN⌋` taken along the relay's own mark path over the landed cranks, and
  asserts the gap stays within the stated bound (see `FeedRelay.lean` `fundRunB_gap_le`, spec "Funding residual").

  What is real and what is a model:
  - REAL: `holdDtOf`, `gateRefusesU` and `fundSplitU` are the functions `handleCrank` calls (their equality to the `Nat` model is proved
    in `FeedRelay.lean`: `gateRefusesU_eq`, `fundSplitU_eq`); `reserveOfU` and `reserveTargetU` (the price step with the funding reserve) too.
  - MODEL: the rest of `handleCrank`'s arithmetic (`mulDiv64` as exact `Nat` division, Core's clamp / `fundCap`), written from
    `OracleAdapter.computeCrankStep` and `Core/SimpleOps.lean:211-229`. The same scenarios run on the ELF in `e2e/feedrelay-longrun-e2e.ts`.
  - `mode = false` runs the r5 logic (no reserve): the council's numbers are reproduced (RED); `mode = true` is the fix (GREEN).

  Run: `lake env lean --run tests/FeedRelayFundingSim.lean [old|new|both]` (exit 1 when an assertion fails).
-/
import Companions.FeedRelay

open Companions.FeedRelay

namespace FundingSim

def DEN : Nat := 72000000000

/-- A source path: `price t` for slot `t` (1-based). -/
structure Scn where
  name     : String
  p0       : Nat      -- initial mark and first source price (E6)
  maxMove  : Nat      -- Core maxMoveBps
  maxStal  : Nat      -- Core maxStaleness
  capField : Nat      -- fundingCfg cap field (maxFundE6 = capField * 100)
  rateNum  : Nat      -- rate = maxFundE6 * rateNum / rateDen (constant: the premium is pinned at the saturated value)
  rateDen  : Nat
  minFundDt : Nat
  slots    : Nat
  path     : Array Nat -- source price at slot t = path[t-1]
  /-- scenario class: `bound` = the stated bound must hold (source within one clamp step for G slots, or flat); `zero` = the stated
      Core-inherent zero regime (reported, only conservation and the exact per-landing bound asserted). -/
  boundRegime : Bool

structure St where
  oldP : Nat
  last : Nat
  c : Nat            -- carry numerator
  paid : Nat
  dropped : Nat      -- whole units dropped
  accr : Nat         -- Σ oldP·rate·dtCap over landed cranks
  landed : Nat
  held : Nat
  grow : Nat         -- Σ max(0, need − fundCap) over landed cranks (the exact per-landing bound)
  growHold : Nat     -- … of landings with pCap > 0
  growZero : Nat     -- … of landings with pCap = 0 (Core cannot pay a unit at that gap)
  growNoRoom : Nat   -- … of landings with pCap > 0, dt < holdDt and remBudget < pCap (the r5 exemption: must be 0 with the reserve)
  maxCarryW : Nat
  lagMax : Nat       -- max |np − clamped target| (price lag from the reserve)
  maxGap : Nat

def u (n : Nat) : UInt64 := UInt64.ofNat n

def step (s : Scn) (reserveMode : Bool) (st : St) (t : Nat) : St := Id.run do
  let dt := t - st.last
  if dt = 0 then return st
  let oldP := st.oldP
  let halved := t == st.last + 1 && s.maxMove > 1
  let eff := if halved then s.maxMove / 2 else s.maxMove
  let maxAllowed := oldP * eff / 10000
  let maxFundE6 := s.capField * 100
  let dtCap := min dt 720000
  let pCap := if dtCap == 0 then 0 else oldP * (maxFundE6 * dtCap) / DEN
  let rate := maxFundE6 * s.rateNum / s.rateDen
  let a := if rate == 0 then 0 else oldP * rate * dtCap
  let o := st.c + a
  let oW := o / DEN
  let oF := o % DEN
  let cW := st.c / DEN
  let target := s.path[t-1]!
  -- price step: the relay hands Toly's `computeCrankStep` the target pulled back by the reserve (the REAL `reserveOfU` and `reserveTargetU`), which then
  -- clamps to `maxAllowed` (model of `OracleAdapter.computeCrankStep`, non-empty market)
  let reserve := if reserveMode then (reserveOfU (u pCap) (u oW) (u maxAllowed)).toNat else 0
  let target' := if reserve == 0 then target else (reserveTargetU (u oldP) (u target) (u maxAllowed) (u reserve)).toNat
  let clampStep (tg : Nat) : Nat × Nat :=   -- (np, step)
    if tg ≥ oldP then
      let sv := min (tg - oldP) maxAllowed; (oldP + sv, sv)
    else
      let sv := min (oldP - tg) maxAllowed
      if oldP > sv then (oldP - sv, sv) else (1, oldP - 1)
  let (np, stp) := clampStep target'
  let (npFull, _) := clampStep target
  let remBudget := if maxAllowed ≥ stp then maxAllowed - stp else 0
  let maxFundDelta := if remBudget == 0 then 0 else pCap
  let fundCap := min maxFundDelta remBudget
  let holdDt := (holdDtOf (u s.maxStal)).toNat
  let holdCap := min holdDt 720000
  let capHold := if holdCap == 0 then 0 else oldP * (maxFundE6 * holdCap) / DEN
  let carryMaxW := min capHold 0x8000000
  let need := if oW > cW then oW - cW else 0
  let refused := gateRefusesU (u dt) (u s.minFundDt) (u holdDt) (np == oldP) halved (u pCap) (u remBudget) (u need) (u capHold)
  if refused then return { st with held := st.held + 1 }
  let (fE, keepW, carryStore) := fundSplitU (u oW) (u oF) (u fundCap) (u carryMaxW)
  let fE := fE.toNat
  let dropU := (oW - fE) - keepW.toNat
  let growU := if need > fundCap then need - fundCap else 0
  let lag := if np ≥ npFull then np - npFull else npFull - np
  return { oldP := np, last := t, c := carryStore.toNat, paid := st.paid + fE, dropped := st.dropped + dropU,
           accr := st.accr + a, landed := st.landed + 1, held := st.held,
           grow := st.grow + growU,
           growHold := st.growHold + (if pCap > 0 then growU else 0),
           growZero := st.growZero + (if pCap == 0 then growU else 0),
           growNoRoom := st.growNoRoom + (if pCap > 0 && dt < holdDt && remBudget < pCap then growU else 0),
           maxCarryW := max st.maxCarryW (carryStore.toNat / DEN),
           lagMax := max st.lagMax lag, maxGap := max st.maxGap dt }

def run (s : Scn) (reserveMode : Bool) : St := Id.run do
  let mut st : St := { oldP := s.p0, last := 0, c := 0, paid := 0, dropped := 0, accr := 0, landed := 0, held := 0, grow := 0,
                       growHold := 0, growZero := 0, growNoRoom := 0, maxCarryW := 0, lagMax := 0, maxGap := 0 }
  for t in [1:s.slots+1] do
    st := step s reserveMode st t
  return st

-- source paths ------------------------------------------------------------------------------------------------------------------
def flatPath (p T : Nat) : Array Nat := Array.replicate T p
/-- linear drift `ppb` parts per billion of p0 per slot (negative = down), floor at 1 -/
def trendPath (p0 : Nat) (ppb : Int) (T : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty T
  for t in [1:T+1] do
    let v : Int := (p0 : Int) + (p0 : Int) * ppb * (t : Int) / 1000000000
    a := a.push (if v < 1 then 1 else v.toNat)
  return a
/-- ±`bp` basis points per slot, xorshift sign, fixed seed (the council's walk) -/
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

def mkScn (name : String) (p0 maxMove maxStal capField rateNum rateDen minFundDt T : Nat) (path : Array Nat) (boundRegime : Bool) : Scn :=
  { name, p0, maxMove, maxStal, capField, rateNum, rateDen, minFundDt, slots := T, path, boundRegime }

/-- G = slots Core needs to pay one whole unit: ⌈DEN / (oldP · maxFund)⌉ (0 when maxFund = 0). -/
def gSlots (p0 capField : Nat) : Nat := let d := p0 * capField * 100; if d == 0 then 0 else (DEN + d - 1) / d

def fmtP (p : Nat) : String := s!"${p / 1000000}.{(p % 1000000) / 1000}"  -- coarse

structure Res where
  ok : Bool
  line : String
  pct : Nat      -- paid / formula in 0.1 %
  gap : Int
  formula : Nat

/-- Run one scenario and assert (when `assertAll`): conservation; the exact per-landing bound `gap ≤ Σ max(0, need − fundCap)` (`fundRunB_gap_le`);
    the RELAY-caused residual `growHold` (units of landings where Core's cap could pay, `pCap > 0`, but did not cover the new units) is at most
    one per hold window, `⌊T/holdDt⌋`; and no landing lost units to the price step taking the budget (`noRoom = 0`). `growZero` (landings at a
    gap where Core's cap pays 0) is the Core-inherent zero regime: reported, bounded only by the exact bound. -/
def check (s : Scn) (reserveMode : Bool) (assertAll : Bool) : Res :=
  let st := run s reserveMode
  let formula := st.accr / DEN
  let gap : Int := (formula : Int) - st.paid
  let cons := st.paid * DEN + st.c + st.dropped * DEN == st.accr
  let holdDt := (holdDtOf (u s.maxStal)).toNat
  let capHold0 := s.p0 * (s.capField * 100 * (min holdDt 720000)) / DEN
  let tBound := s.slots / (max holdDt 1)
  let exact := gap ≤ (st.grow : Int)
  let relayB := st.growHold ≤ tBound
  let noRoom := st.growNoRoom == 0
  let ok := cons && exact && (!assertAll || (relayB && noRoom))
  let permille := if formula == 0 then 1000 else (st.paid * 1000) / formula
  let pct := if formula == 0 then "-" else s!"{permille / 10}.{permille % 10}%"
  { ok, pct := permille, gap, formula,
    line := s!"{if ok then "ok  " else "FAIL"} {s.name} [{if reserveMode then "new" else "old"}] G={gSlots s.p0 s.capField} capHold={capHold0} holdDt={holdDt} landed={st.landed} held={st.held} paid={st.paid} formula={formula} ({pct}) gap={gap} carryW={st.maxCarryW} dropped={st.dropped} unpaid-landings: relay(pCap>0)={st.growHold}<={tBound} coreZero(pCap=0)={st.growZero} noRoom={st.growNoRoom} lag<={st.lagMax} maxGap={st.maxGap}{if !cons then " CONSERVATION" else ""}{if !exact then " EXACT-BOUND" else ""}{if assertAll && !relayB then " RELAY-BOUND" else ""}{if assertAll && !noRoom then " NO-ROOM" else ""}" }

end FundingSim

open FundingSim in
def scenarios : List Scn :=
  let T := 28800
  let prices := [(130000, "0.13"), (1000000, "1"), (5000000, "5"), (20000000, "20"), (100000000, "100"), (1000000000, "1000")]
  let rates := [(1, 1, "cap"), (999, 1000, "0.999cap"), (95, 100, "0.95cap"), (1, 2, "cap/2")]
  -- council headline: $100, maxMove 5, maxStal 300, cap 1%/8h (field 100), -9%/h = -10000 ppb/slot, every-slot keeper
  let headline := [
    mkScn "H1 $100 mm5 cap1% rate=cap -9%/h" 100000000 5 300 100 1 1 1 T (trendPath 100000000 (-10000) T) true,
    mkScn "H2 $100 mm5 cap1% rate=0.95cap -9%/h" 100000000 5 300 100 95 100 1 T (trendPath 100000000 (-10000) T) true,
    mkScn "H3 $100 mm5 cap1% rate=cap +9%/h" 100000000 5 300 100 1 1 1 T (trendPath 100000000 10000 T) true,
    mkScn "H4 $100 mm5 cap1% rate=cap -2.7%/h" 100000000 5 300 100 1 1 1 T (trendPath 100000000 (-3000) T) true,
    mkScn "H5 $100 mm5 cap1% rate=cap walk±1bp" 100000000 5 300 100 1 1 1 T (walkPath 100000000 1 88172645463325252 T) true,
    mkScn "H6 $100 mm20 cap1% rate=cap -9%/h" 100000000 20 300 100 1 1 1 T (trendPath 100000000 (-10000) T) true,
    mkScn "H7 $5 mm5 cap1% rate=cap -9%/h" 5000000 5 300 100 1 1 1 T (trendPath 5000000 (-10000) T) true,
    mkScn "H8 $1 mm5 cap1% rate=cap walk±1bp" 1000000 5 300 100 1 1 1 T (walkPath 1000000 1 88172645463325252 T) true,
    -- the stated zero regime: Core pays a unit only for a gap of G slots; the source moves more than one clamp step inside G
    mkScn "Z1 $1 mm5 cap5bps rate=cap walk±1bp (G=144)" 1000000 5 300 5 1 1 1 T (walkPath 1000000 1 88172645463325252 T) false,
    mkScn "Z2 $1 mm5 cap5bps rate=cap/2 walk±1bp" 1000000 5 300 5 1 2 1 T (walkPath 1000000 1 88172645463325252 T) false,
    mkScn "Z3 $0.13 mm5 cap1% rate=cap/2 walk±1bp (G=...)" 130000 5 300 100 1 2 1 T (walkPath 130000 1 88172645463325252 T) false ]
  -- flat price at / near the cap over the council's price range (finding 3) and flat rate sweep
  let flat := prices.foldl (fun acc (p, pn) =>
    acc ++ rates.map (fun (n, d, rn) => mkScn s!"F ${pn} mm5 cap1% rate={rn} flat" p 5 300 100 n d 1 T (flatPath p T) true)) []
  -- a price sweep at 0.999 cap, 60 prices from $0.05 to $2.23 (the Risk seat's sweep)
  let sweep := (List.range 60).map (fun i =>
    let p := 50000 + i * (2230000 - 50000) / 59
    mkScn s!"S{i} p={p} mm5 cap1% rate=0.999cap flat" p 5 300 100 999 1000 1 T (flatPath p T) true)
  headline ++ flat ++ sweep

def main (args : List String) : IO UInt32 := do
  let which := args.headD "both"
  let mut bad := 0
  let mut sweepN := 0
  let mut sweepWorst := 1000
  let mut sweepGapMax : Int := 0
  for s in scenarios do
    let isSweep := s.name.startsWith "S"
    for mode in [false, true] do
      if (mode && (which == "new" || which == "both")) || (!mode && (which == "old" || which == "both")) then
        -- the r5 logic (`old`) is shown, not asserted; the fix (`new`) is asserted
        let r := FundingSim.check s mode (mode || which == "old")
        if isSweep && mode then
          sweepN := sweepN + 1; sweepWorst := min sweepWorst r.pct; sweepGapMax := max sweepGapMax r.gap
          if !r.ok then IO.println r.line
        else if !isSweep then IO.println r.line
        if (mode || which == "old") && !r.ok then bad := bad + 1
  if which != "old" then
    IO.println s!"sweep: {sweepN} flat prices $0.05-$2.23 at 0.999 cap: worst paid {sweepWorst / 10}.{sweepWorst % 10}% of the formula, largest gap {sweepGapMax} units (bound ⌊T/holdDt⌋ = 109)"
  IO.println s!"{if bad == 0 then "FUNDING SIM: all assertions hold" else s!"FUNDING SIM: {bad} scenario(s) failed"}"
  return (if bad == 0 then 0 else 1)
