/-
  Long-run funding AND tracking test for `Companions.FeedRelay.handleCrank` (councils lean-feedrelay-r5 #1/#3/#4, r6 #1-#4, #6, r7 #1-#7,
  r8 #2/#4/#5).

  A keeper cranks EVERY slot for thousands of slots. The sim measures, per scenario:
  - funding PAID against the formula `⌊(c₀ + Σ oldP·rate·dtCap) / DEN⌋` along the relay's own mark path over the landed cranks, with the
    exact per-landing accounting (`fundRunB_gap_le`): each landing that leaves units unpaid is classified (tracking / heartbeat / fit /
    256-unit / capHold = 0 band) and nothing else may lose a unit; signed rows (premium sign flips) check conservation on signed values;
  - fix round 8: after every slot, the mark's distance from the smoothed target against T1R's `B = max(T, rsv + v)` and from the RAW
    source against T1S's `B + L` (`L = ⌈(10⁴ − α)·v/α⌉`, 0 at α = 0), with `T = min(full clamp, ⌈5 bp⌉)` and the reserve taken at the
    CURRENT mark (council r8 #2: the run-wide maximum was lenient on a falling price); the same bound against a cadence-2 Core keeper
    (VS-K2); the relay's lag against Core alone's lag + `H` (VS-CORE, see fix round 10 below);
  - zero-pay landings (G12), no-op waits in the capHold = 0 band (G9c), mark age against the launcher's relay limit `ms − ms/16`;
  - a Core-alone reference (Toly's adapter: the same EWMA and Core's clamp on EVERY slot, no hold, funding `min(owed, Core's fundCap)`
    with a full carry): its tracking and what it collects.

  What is real and what is a model:
  - REAL: `holdDtOf`, `gateRefusesU`, `fundSplitU`, `pricePlanU` (fix round 8; `reserveOfU`, `reserveTargetU`) (the functions `handleCrank`
    calls; `gateRefusesU_eq`, `fundSplitU_eq`, `pricePlanU_eq` prove them equal to the `Nat` model), Toly's `Percolator.OracleAdapter.ewmaBlendU64`
    and the outlier clamp of `smoothSource` (copied), `netOwed` for the signed carry.
  - The relay EWMA is advanced EXACTLY as the runtime does (since round 7): on every crank of the slot, held or landed (a hold is a
    successful no-CPI crank). An every-slot keeper never cranks twice in a slot, so the dt = 0 hold (round 8) is not exercised here (ELF
    rows FR-SS*).
  - MODEL: the rest of `handleCrank`'s arithmetic (`mulDiv64` as exact `Nat` division, Core's clamp / `fundCap`), written from
    `OracleAdapter.computeCrankStep` and `Core/SimpleOps.lean:211-229`; the funding rate is given per slot (premium pinned or a moving /
    sign-flipping profile; the multiplier enters only through the rate, which Core clamps at the cap) instead of being derived from fills.
    The same scenarios run on the ELF in `e2e/feedrelay-longrun-e2e.ts`.
  - Fix round 9 (council r9 #1, #2, #5, launcher hand-off): the hold decision is the REAL `crankHoldsU` with the hold-distance input
    `nearU` (one rule on every hold path), the horizon is the REAL `holdHznOf`; T1H is checked per slot (the mark within `H = ⌈5 bp⌉` of the
    target while the target moved at most Core's dt = 1 half clamp at the mark on every slot so far), every hold at `dist ≥ H` is counted
    (FAR-HOLD, must be 0), VS-CORE (the relay's lag within Core alone's + `H`), and the mark gap within the horizon (HZN).
  - Fix round 10 (council r10 #1, #2, #4): "relay lag ≤ Core-alone lag + H" is NOT a property of the relay. It is false on reversing sources
    (the relay followed the move faster than Core alone, so it is further from a target that comes back), with or without the far tracking
    hold (CTRL rows switch it off in the sim: the excess stays), and the excess has no fixed bound (REV-L: it grows with the trend length).
    VS-CORE stays asserted (≤ 0, no slack beyond `H`'s rounding) on every row not marked `rev`; `rev` rows (ATK, CTRL, ZZ, TINY, LIN, REV-L:
    the council seats' traces, named) must show the excess. FARB replaces the r10 far bound "H + fF + 2v": in the far scope (2·fH < fF and
    fH < H at the mark), once a landing is within H + fF of the target, landings stay within H + fF and held slots within H + fF + v while
    every slot's target move is at most fF/2 (a slot outside that disarms it until a landing is within H + fF again). `r10claim` mode
    re-checks the round-10 rows against the r10 statements: every one must fail them. G8X: the Risk seat's G8 sweep (relay ≥ Core alone).
  - `r9` mode runs the council r9 head (relay ELF 1269e52b @ c75fef0e): `pricePlanU` (unchanged), the gate without the hold-distance
    rule (`crankHolds` at dt ≥ 1 = `gateRefusesU`) and the outer window `holdDtOf`; it must FAIL the named assertions (RED).

  Run: `lake env lean --run tests/FeedRelayFundingSim.lean [new|r9|both|r10claim] [quick] [only=PREFIX]` (exit 1 when an assertion of the
  selected mode fails; `r9` mode exits 0 only if every RED expectation is met; `r10claim` exits 0 only if every round-10 row fails the r10
  statements).
-/
import Companions.FeedRelay

open Companions.FeedRelay

namespace FundingSim

def DEN : Nat := 72000000000

/-- The council r9 head's hold decision at dt ≥ 1 (FeedRelay.lean @ c75fef0e, ELF 1269e52b), for the RED mode: the gate alone, no
    hold-distance rule. (`pricePlanU` is unchanged in round 9; the r9 head's window was `holdDtOf`.) -/
def holdsR9 (dt minFundDt holdDt : UInt64) (pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : UInt64) : Bool :=
  dt == 0 || gateRefusesU dt minFundDt holdDt pu ha tl ft ow owW pCap remBudget need capHold fe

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
  /-- fix round 10 (council r10 #1): a STATED COUNTER-EXAMPLE row (reversing source): the r9 statement "relay lag ≤ Core-alone lag + H" is
      false here, so VS-CORE must show an excess (> 0); every other assertion still holds -/
  rev      : Bool := false
  /-- fix round 10: a CONTROL row: the far tracking hold switched off in the SIM ONLY (not the runtime), to show the reversal excess does
      not come from it; only conservation and the reversal excess are asserted -/
  farOff   : Bool := false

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
  maxGrow : Nat        -- max units unpaid at one landing WITHIN the move budget (≤ 1)
  lossTrk : Nat
  lossHb : Nat
  lossFit : Nat
  lossBig : Nat
  lossCap0 : Nat
  lossBeyond : Nat     -- fix round 8: units carried at landings whose reserve the lag budget cut (the price has priority)
  beyondLand : Nat
  lossOther : Nat      -- units lost on a landing of none of the stated kinds: must be 0
  paidBig : Nat
  noopLand : Nat       -- landings that moved nothing and paid nothing before holdDt while Core could pay within holdDt: must be 0 (r6 #4)
  zeroPayLand : Nat    -- landings before holdDt that paid 0 while whole units were owed, not tracking-limited, inside the hold: must be 0 (G12)
  noopWaitCap0 : Nat   -- price-unchanged cranks held past minFundDt while capHold = 0 (waiting buys nothing): must be 0 (G9c)
  halvedTrkLand : Nat  -- dt = 1 landings that were a half room behind (G10): must be 0
  badHold : Nat        -- holds of a price-moving, non-halved crank that was tracking-limited / did not fit / had pCap ≥ 256: must be 0
  lagMax : Nat         -- max |mark − target| after a slot (atoms)
  lagExcess : Int      -- max (|mark − target| − B_now) : must be ≤ 0 when `trk` (T1R, per slot at the current mark)
  rawExcess : Int      -- max (|mark − raw| − (B_now + L)) : must be ≤ 0 when `trk` (T1S)
  cmpExcess : Int      -- max (|mark − raw| − |Core-alone mark − raw| − C_now) : must be ≤ 0 when `cmp`
  k2Excess : Int       -- max (|mark − raw| − |cadence-2 mark − raw| − B_now − 2·vₑ) : must be ≤ 0 when `trk`
  vT : Nat             -- running max of the target's per-slot move
  prevT : Nat
  lagBpMax : Nat       -- max lag vs target in 0.01 bp
  srcBpMax : Nat       -- max lag vs the RAW source in 0.01 bp
  srcBpSum : Nat
  maxGap : Nat
  ageOver : Nat        -- slots whose mark age exceeded the launcher's relay limit ms − ms/16: must be 0
  -- fix round 9
  farHold : Nat        -- holds at dt ≥ 1 whose target was H or more from the mark (G15), other than the bounded far tracking hold: must be 0
  farTrk : Nat := 0   -- bounded far tracking holds that fired (SA-3: their count; each costs one held slot under one half clamp < H)
  inH : Bool           -- T1H's premise held on every slot so far (target move ≤ Core's dt = 1 half clamp at the mark)
  hSlots : Nat         -- slots checked against T1H
  hExcess : Int        -- max (|mark − target| − H_now) over the T1H slots: must be ≤ 0 (T1H)
  vcExcess : Int       -- max (|mark − target| − |Core-alone mark − target| − H_now): must be ≤ 0 on non-`rev` rows (VS-CORE: a check on those named rows only, not a claim; > 0 on `rev` rows)
  hzOver : Nat         -- slots whose gap exceeded the hold horizon holdHznOf (a hold past it): must be 0 (G16)
  hOff : String        -- where T1H's premise first failed (slot, target move, fH)
  vcAt : Nat := 0      -- slot of the largest VS-CORE excess
  vcBp : Nat := 0      -- the largest VS-CORE excess in 0.01 bp of the target
  -- fix round 10 (council r10 #2): FARB, the far-regime statement. In the far scope (2·fH < fF and fH < H at the mark, holdDt ≥ 2), once a landing
  -- leaves the mark within H + fF of the target, every following slot whose target move v_t is at most fF/2 keeps landings within
  -- H + fF and held slots within H + fF + v (v = the largest move since that landing); a slot outside the premise (2·v_t > fF, or out
  -- of the far scope) disarms it until a landing is again within H + fF. Rounding slack (H + fF)/100 + 2 atoms (the bound moves with the mark).
  fArm : Bool := true
  fFarH : Nat := 0
  fHeldN : Nat := 0
  fHeldMax : Int := -1000000000000
  fV : Nat := 0
  fSlots : Nat := 0
  fEx : Int := -1000000000000
  fOff : String := ""
  fDisarm : Nat := 0
  -- the r10 statement it replaces (H + fF + 2·vT at the current slot, vT = the run's largest move, wherever 2·vT ≤ fF): reported only
  farOld : Int := -1000000000000
  farOldAt : Nat := 0
  r2Slots : Nat
  in2 : Bool           -- T1R's premise held on every slot so far, at the mark (2v ≤ fF and (v ≤ fH or B < H)); T1R / T1S / VS-K2 are
                       -- asserted only then (council r9 #5: a rising source at mm2 breaks 2v ≤ fF by one atom of rounding at the lagging mark)
  r2Off : String
  -- Core alone: Toly's adapter (same EWMA, Core's clamp on EVERY slot, no hold), funding min(owed, fundCap) with a full signed carry
  cE : Nat
  cP : Nat
  cDirC : Bool
  cC : Nat
  cPaid : Nat
  cSrcBpMax : Nat
  cSrcBpSum : Nat
  -- a cadence-2 Core keeper (council r8 Risk's reference): Toly's adapter landing every second slot (Core's full clamp)
  k2E : Nat
  k2P : Nat
  k2Dir : Bool
  k2C : Nat
  k2Paid : Nat
  k2SrcBpMax : Nat
  k2SrcBpSum : Nat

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

/-- T1S's EWMA per-slot move `vₑ = ⌈(L + v)·α/10⁴⌉` (`v` at α = 0 or α ≥ 10⁴). -/
def vEwma (alpha v L : Nat) : Nat := if alpha == 0 || alpha ≥ 10000 then v else ((L + v) * alpha + 9999) / 10000

def step (s : Scn) (r8 : Bool) (L vR : Nat) (st : St) (t : Nat) : St := Id.run do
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
  -- a cadence-2 Core keeper: lands on even slots with Core's full clamp, its EWMA blended on its landings
  let st := if t % 2 == 0 then
      let k2T := smooth s.alpha s.maxDev st.k2E raw
      let mx := st.k2P * s.maxMove / 10000
      let np2 := clampStep st.k2P k2T mx
      let rem2 := mx - dist np2 st.k2P
      let pc2 := st.k2P * (maxFundE6 * 2) / DEN
      let fc2 := min (if rem2 == 0 then 0 else pc2) rem2
      let (d2, o2) := Companions.FeedRelay.netOwed st.k2Dir st.k2C rDir (st.k2P * rate * 2)
      let pay2 := min (o2 / DEN) fc2
      { st with k2E := k2T, k2P := np2, k2Dir := d2, k2C := o2 - pay2 * DEN, k2Paid := st.k2Paid + pay2 }
    else st
  let k2Lag := dist st.k2P raw
  let st := { st with k2SrcBpMax := max st.k2SrcBpMax (bp100 k2Lag raw), k2SrcBpSum := st.k2SrcBpSum + bp100 k2Lag raw }
  -- the relay: the slot's EWMA from the STORED value (every crank, once per slot)
  let target := smooth s.alpha s.maxDev st.ewma raw
  let vT := max st.vT (if t == 1 then 0 else dist st.prevT target)
  let dt := t - st.last
  let oldP := st.oldP
  let halved := t == st.last + 1 && s.maxMove > 1
  let eff := if halved then s.maxMove / 2 else s.maxMove
  let maxAllowed := oldP * eff / 10000
  let maxFull := oldP * s.maxMove / 10000
  let dtCap := min dt 720000
  let pCap := oldP * (maxFundE6 * dtCap) / DEN
  let a := oldP * rate * dtCap
  let (oDir, o) := Companions.FeedRelay.netOwed st.cDir st.c rDir a
  let oW := o / DEN
  let oF := o % DEN
  let cW := st.c / DEN
  -- the price plan: round 8 `pricePlanU` (the function handleCrank calls) or the r8 head's verbatim
  let holdCapP := (oldP * 5 + 9999) / 10000
  let (rsvU, tgtU, trackLim) := pricePlanU (u oldP) (u target) (u maxAllowed) (u pCap) (u oW) (u holdCapP) halved false
  let np := clampStep oldP tgtU.toNat maxAllowed
  let stp := dist np oldP
  let remBudget := maxAllowed - stp
  let fundCap := min (if remBudget == 0 then 0 else pCap) remBudget
  -- fix round 9: the hold horizon (r9 head: the outer window `holdDtOf`)
  let holdDt := (if r8 then holdDtOf (u s.maxStal) else holdHznOf (u s.maxStal)).toNat
  let capHold := oldP * (maxFundE6 * min holdDt 720000) / DEN
  let carryMaxW := min capHold 0x8000000
  -- `need` as the runtime computes it: new whole units of the netted owed amount over the carry's whole units (same direction)
  let need := if oW > cW then oW - cW else 0
  -- fix round 8: a landing whose reserve the lag budget cut (or dropped beyond `maxAllowed + Λ`): the price had priority
  let beyond := rsvU.toNat < (reserveOfU (u pCap) (u oW) (u maxAllowed)).toNat
  let pNext := oldP * (maxFundE6 * min (dtCap + 1) 720000) / DEN
  let fits := pNext ≤ maxFull / 2
  let (fE0, _, _) := fundSplitU (u oW) (u oF) (u fundCap) (u carryMaxW)
  let owes := oW != 0 || oF != 0
  -- fix round 9b: plus the one bounded exception, the cadence-2 tracking hold beyond H + one full clamp where 2·half < full and half < H (`farTrackU`)
  let farT := farTrackU halved trackLim (u oldP) (u target) (u maxAllowed) (u maxFull) (u holdCapP)
  let near := nearU (u oldP) (u target) (u holdCapP) || (farT && !s.farOff)
  -- FAR-HOLD's oracle is the spec in Nat, independent of `nearU` / `farTrackU` / `holdCapP` (self-attack SA-3): a hold at dt ≥ 1 is allowed
  -- only with the target under H = ⌈5 bp⌉ of the mark, or as the bounded far tracking hold (dt = 1, tracking-limited, 2·half < full,
  -- half < H, target beyond H + full)
  let distS := if target ≥ oldP then target - oldP else oldP - target
  let hS := (oldP * 5 + 9999) / 10000
  let farSpec := halved && trackLim && decide (2 * maxAllowed < maxFull) && decide (maxAllowed < hS) && decide (hS + maxFull < distS)
  let far := !(decide (distS < hS) || farSpec)
  let refused := if r8 then holdsR9 (u dt) (u s.minFundDt) (u holdDt) (np == oldP) halved trackLim fits owes (oW != 0) (u pCap) (u remBudget) (u need) (u capHold) fE0
    else crankHoldsU (u dt) (u s.minFundDt) (u holdDt) near (np == oldP) halved trackLim fits owes (oW != 0) (u pCap) (u remBudget) (u need) (u capHold) fE0
  -- T1R's bound at THIS slot's mark (council r8 #2): B = max(T, Λ + v), T = min(full clamp, ⌈5 bp⌉), Λ = min(⌈5 bp⌉, full/2);
  --   1% + 2 atoms of slack for the bound moving with the mark
  let rsvB := min holdCapP (maxFull / 2)   -- the lag budget Λ (`pricePlanU`: min(holdCap, maxAllowed/2))
  let thrB := min maxFull holdCapP
  let vE := vEwma s.alpha vR L
  let bT := max thrB (rsvB + vT)
  let bNow := bT + bT / 100 + 2
  let bRaw := (max thrB (rsvB + vE)) * 101 / 100 + 2 + L
  let cNow := maxFull + maxFull / 100 + 2
  let lim := s.maxStal - s.maxStal / 16
  -- fix round 9: T1H per slot. Premise on this slot: the target moved at most Core's dt = 1 half clamp at the mark (`fH`, the speed
  -- Core alone keeps the mark on the target); once it failed, T1H is not asserted for the rest of the run (VS-CORE still is).
  let fH := oldP * (s.maxMove / 2) / 10000
  let inH := st.inH && (t == 1 || dist st.prevT target ≤ fH)
  let st := if st.inH && !inH then { st with hOff := s!" T1H-premise-off@t={t}(v={dist st.prevT target}>fH={fH})" } else st
  -- T1R2's premise at this slot with the run's v so far (vT): 2v ≤ fF, and v ≤ fH or A + v < H, A = max(Λ, B + v − fF)
  -- (per slot: this slot's target move vt; B, A as the run's so far; gStep_inv2 is a per-slot lemma)
  let vt := dist st.prevT target
  let aT := max rsvB (bT + vt - maxFull)
  let in2 := st.in2 && (t == 1 || (2 * vt ≤ maxFull && (vt ≤ fH || aT + vt < holdCapP)))
  let st := if st.in2 && !in2 then { st with r2Off := s!" T1R-premise-off@t={t}(v={vt},fF={maxFull},fH={fH},A={aT})" } else st
  let in2 := in2 && s.trk && holdDt ≥ 2   -- T1R's premise `2 ≤ sl.holdDt` (self-attack SA-MS: ms 2 has holdDt 1)
  let hNow := holdCapP   -- fix round 10 (self-attack): T1H / T1H-C with no rounding slack (passes on every row)
  let cLag := dist st.cP target
  let hzo := if dt > (holdHznOf (u s.maxStal)).toNat then 1 else 0
  -- fix round 10: FARB premise at this slot (see `St.fArm`)
  -- fix round 10 (self-attack SA-MS): FARB needs a hold to be possible at all: holdDt (the horizon) >= 2 (ms >= 3)
  let fScope := s.maxMove > 1 && 2 * fH < maxFull && fH < hS && holdDt ≥ 2
  let fPrem := st.fArm && fScope && 2 * vt ≤ maxFull
  let fV := if fPrem then max st.fV vt else 0
  let fRnd := (hS + maxFull) / 100 + 2   -- FARB's stated rounding term (H and fF are taken at the moving mark)
  let fOff' := if st.fArm && !fPrem && st.fOff == "" then s!" FARB-premise-off@t={t}(v={vt},fF={maxFull},fH={fH},H={hS},scope={fScope})" else st.fOff
  let fDis' := if st.fArm && !fPrem then st.fDisarm + 1 else st.fDisarm
  let st := { st with fOff := fOff', fDisarm := fDis' }
  let oldPrem := fScope && 2 * st.vT ≤ maxFull
  let vcOf (lg cl : Nat) : Int := (lg : Int) - (cl + hNow : Nat)
  if refused then
    let lg := dist oldP target
    let rl := dist oldP raw
    let bad := !halved && np != oldP && (trackLim || !fits || pCap ≥ 256) && !r8
    let nw := np == oldP && capHold == 0 && dt ≥ s.minFundDt && !halved
    return { st with ewma := target, vT, prevT := target,
                     held := st.held + 1, badHold := st.badHold + (if bad then 1 else 0),
                     noopWaitCap0 := st.noopWaitCap0 + (if nw then 1 else 0),
                     lagMax := max st.lagMax lg, lagExcess := if in2 then max st.lagExcess ((lg : Int) - bNow) else st.lagExcess,
                     rawExcess := if in2 then max st.rawExcess ((rl : Int) - bRaw) else st.rawExcess,
                     cmpExcess := max st.cmpExcess ((rl : Int) - (cRawLag + cNow : Nat)),
                     k2Excess := if in2 then max st.k2Excess ((rl : Int) - (k2Lag + bRaw + 2 * vE : Nat)) else st.k2Excess, in2,
                     r2Slots := st.r2Slots + (if in2 then 1 else 0),
                     lagBpMax := max st.lagBpMax (bp100 lg target),
                     srcBpMax := max st.srcBpMax (bp100 rl raw), srcBpSum := st.srcBpSum + bp100 rl raw,
                     ageOver := st.ageOver + (if dt > lim then 1 else 0),
                     farHold := st.farHold + (if far && dt ≥ 1 then 1 else 0), farTrk := st.farTrk + (if farSpec && refused then 1 else 0), inH,
                     hSlots := st.hSlots + (if inH then 1 else 0),
                     hExcess := if inH then max st.hExcess ((lg : Int) - hNow) else st.hExcess,
                     vcExcess := max st.vcExcess (vcOf lg cLag), hzOver := st.hzOver + hzo,
                     vcAt := if vcOf lg cLag > st.vcExcess then t else st.vcAt,
                     vcBp := if vcOf lg cLag > 0 then max st.vcBp (bp100 (lg - (cLag + hNow)) target) else st.vcBp,
                     fFarH := st.fFarH + (if fPrem && farSpec then 1 else 0), fHeldN := st.fHeldN + (if fPrem then 1 else 0), fHeldMax := if fPrem then max st.fHeldMax ((lg : Int) - (hS + maxFull + fV : Nat)) else st.fHeldMax,
                     fArm := fPrem, fV, fSlots := st.fSlots + (if fPrem then 1 else 0),
                     fEx := if fPrem then max st.fEx ((lg : Int) - (hS + maxFull + fV + fRnd : Nat)) else st.fEx,
                     farOld := if oldPrem then max st.farOld ((lg : Int) - (hS + maxFull + 2 * st.vT : Nat)) else st.farOld,
                     farOldAt := if oldPrem && (lg : Int) - (hS + maxFull + 2 * st.vT : Nat) > st.farOld then t else st.farOldAt }
  let (fE, keepW, carryStore) := fundSplitU (u oW) (u oF) (u fundCap) (u carryMaxW)
  let fE := fE.toNat
  let dropU := (oW - fE) - keepW.toNat
  let g := if need > fundCap then need - fundCap else 0
  let kindHb := dt ≥ holdDt
  let kindFit := !fits
  let kindBig := pCap ≥ 256
  let kindCap0 := capHold == 0
  let kindTrk := trackLim
  -- fix round 9: a landing at the hold distance or beyond (`far`) is the price's priority, like a tracking landing
  let other := !(kindHb || kindFit || kindBig || kindCap0 || kindTrk || halved || far)
  let lg := dist np target
  let rl := dist np raw
  return { st with
           ewma := target, vT, prevT := target,
           oldP := np, last := t, cDir := oDir, c := carryStore.toNat, paid := st.paid + fE, paidS := st.paidS + sgn oDir fE,
           dropped := st.dropped + dropU, droppedS := st.droppedS + sgn oDir dropU,
           accr := st.accr + a, accrS := st.accrS + sgn rDir a, landed := st.landed + 1, grow := st.grow + g,
           maxGrow := (if beyond then st.maxGrow else max st.maxGrow g),
           lossTrk := st.lossTrk + (if kindTrk && !kindHb && !beyond then g else 0),
           lossBeyond := st.lossBeyond + (if beyond && !kindHb then g else 0),
           beyondLand := st.beyondLand + (if beyond then 1 else 0),
           lossHb := st.lossHb + (if kindHb then g else 0),
           lossFit := st.lossFit + (if kindFit && !kindHb && !kindTrk then g else 0),
           lossBig := st.lossBig + (if kindBig && !kindHb && !kindTrk && !kindFit then g else 0),
           lossCap0 := st.lossCap0 + (if kindCap0 && !kindHb && !kindTrk && !kindFit && !kindBig then g else 0),
           lossOther := st.lossOther + (if other then g else 0),
           paidBig := st.paidBig + (if kindBig then fE else 0),
           noopLand := st.noopLand + (if np == oldP && fE == 0 && dt < holdDt && owes && capHold > 0 && near then 1 else 0),
           zeroPayLand := st.zeroPayLand + (if fE == 0 && oW != 0 && dt < holdDt && !trackLim && near && fits && pCap < 256 && capHold > 0 then 1 else 0),
           halvedTrkLand := st.halvedTrkLand + (if halved && trackLim && near && dt < holdDt then 1 else 0),
           lagMax := max st.lagMax lg, lagExcess := if in2 then max st.lagExcess ((lg : Int) - bNow) else st.lagExcess,
           rawExcess := if in2 then max st.rawExcess ((rl : Int) - bRaw) else st.rawExcess,
           cmpExcess := max st.cmpExcess ((rl : Int) - (cRawLag + cNow : Nat)),
           k2Excess := if in2 then max st.k2Excess ((rl : Int) - (k2Lag + bRaw + 2 * vE : Nat)) else st.k2Excess, in2,
                     r2Slots := st.r2Slots + (if in2 then 1 else 0),
           lagBpMax := max st.lagBpMax (bp100 lg target),
           srcBpMax := max st.srcBpMax (bp100 rl raw), srcBpSum := st.srcBpSum + bp100 rl raw, maxGap := max st.maxGap dt,
           ageOver := st.ageOver + (if dt > lim then 1 else 0),
           inH, hSlots := st.hSlots + (if inH then 1 else 0),
           hExcess := if inH then max st.hExcess ((lg : Int) - hNow) else st.hExcess,
           vcExcess := max st.vcExcess (vcOf lg cLag), hzOver := st.hzOver + hzo,
           vcAt := if vcOf lg cLag > st.vcExcess then t else st.vcAt,
           vcBp := if vcOf lg cLag > 0 then max st.vcBp (bp100 (lg - (cLag + hNow)) target) else st.vcBp,
           -- FARB: a landing under the premise is within H + fF; a landing within H + fF (premise holding at this slot) re-arms
           fArm := fPrem || (fScope && 2 * vt ≤ maxFull && lg ≤ hS + maxFull), fV := if fPrem then fV else 0,
           fSlots := st.fSlots + (if fPrem then 1 else 0),
           fEx := if fPrem then max st.fEx ((lg : Int) - (hS + maxFull + fRnd : Nat)) else st.fEx,
           farOld := if oldPrem then max st.farOld ((lg : Int) - (hS + maxFull + 2 * st.vT : Nat)) else st.farOld,
           farOldAt := if oldPrem && (lg : Int) - (hS + maxFull + 2 * st.vT : Nat) > st.farOld then t else st.farOldAt }

def vmaxOf (s : Scn) : Nat := Id.run do
  let mut v := 0
  for i in [1:s.path.size] do
    v := max v (dist s.path[i-1]! s.path[i]!)
  return v

/-- T1S's `L = ⌈(10⁴ − α)·v/α⌉` (0 at α = 0 or α ≥ 10⁴). -/
def lagL (alpha v : Nat) : Nat := if alpha == 0 || alpha ≥ 10000 then 0 else ((10000 - alpha) * v + alpha - 1) / alpha

def run (s : Scn) (r8 : Bool) : St := Id.run do
  let vR := vmaxOf s
  let L := lagL s.alpha vR
  let mut st : St := {
    oldP := s.p0, last := 0, ewma := s.p0, cDir := true, c := 0, paid := 0, paidS := 0, dropped := 0, droppedS := 0, accr := 0, accrS := 0,
    landed := 0, held := 0, grow := 0, maxGrow := 0, lossTrk := 0, lossHb := 0, lossFit := 0, lossBig := 0, lossCap0 := 0,
    lossBeyond := 0, beyondLand := 0, lossOther := 0,
    paidBig := 0, noopLand := 0, zeroPayLand := 0, noopWaitCap0 := 0, halvedTrkLand := 0, badHold := 0, lagMax := 0,
    lagExcess := -1000000000000, rawExcess := -1000000000000, cmpExcess := -1000000000000, k2Excess := -1000000000000,
    vT := 0, prevT := s.p0,
    lagBpMax := 0, srcBpMax := 0, srcBpSum := 0, maxGap := 0, ageOver := 0,
    farHold := 0, inH := true, hSlots := 0, hOff := "", in2 := true, r2Off := "", r2Slots := 0, hExcess := -1000000000000, vcExcess := -1000000000000, hzOver := 0,
    cE := s.p0, cP := s.p0, cDirC := true, cC := 0, cPaid := 0, cSrcBpMax := 0, cSrcBpSum := 0,
    k2E := s.p0, k2P := s.p0, k2Dir := true, k2C := 0, k2Paid := 0, k2SrcBpMax := 0, k2SrcBpSum := 0 }
  for t in [1:s.slots+1] do
    st := step s r8 L vR st t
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

/-- fix round 10 (council r10 Attacker): mean-reverting jumps: each slot, with probability (100 − zeroPct)%, a move of up to ±maxJ tenths of
    a bp (LCG, fixed seed); the seat's `jp` generator verbatim -/
def jpPath (p0 maxJ zeroPct seed T : Nat) : Array Nat := Id.run do
  let mut a : Array Nat := #[]
  let mut p := p0
  let mut x := seed
  for _ in [0:T] do
    a := a.push p
    x := (x * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    let r := (x / 65536) % 1000000
    if r % 100 ≥ zeroPct then
      let j := (r / 100) % (2 * maxJ + 1)
      p := if j ≥ maxJ then p + p * (j - maxJ) / 100000 else p - p * (maxJ - j) / 100000
  return a
/-- fix round 10 (council r10 Risk): a zigzag of `d` atoms per slot for `half` slots, then `−d`, repeating (floor 1); the seat's `zigPath` -/
def zigPath (p0 : Nat) (d : Int) (half T : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty T
  let mut p : Int := p0
  for t in [1:T+1] do
    p := p + (if (t / half) % 2 == 0 then d else -d)
    if p < 1 then p := 1
    a := a.push p.toNat
  return a
/-- fix round 10 (council r10 Risk): `d` atoms per slot (floor 1); the seat's `linPath` -/
def linPath (p0 : Nat) (d : Int) (T : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty T
  let mut p : Int := p0
  for _ in [1:T+1] do
    p := p + d
    if p < 1 then p := 1
    a := a.push p.toNat
  return a
/-- fix round 10: a trend of `ppb` per slot for `n` slots, then one jump back by `back` per mille of the distance travelled, flat after -/
def revertPath (p0 : Nat) (ppb : Int) (n back T : Nat) : Array Nat := Id.run do
  let tr := trendPath p0 ppb n
  let pn := tr[n-1]!
  let pb : Nat := (((pn : Int) + ((p0 : Int) - (pn : Int)) * (back : Int) / 1000)).toNat
  let mut a := tr
  for _ in [n:T] do a := a.push pb
  return a

def G (p cap : Nat) : Nat := let d := p * cap * 100; if d == 0 then 0 else (DEN + d - 1) / d

structure Res where
  ok : Bool
  line : String

/-- One scenario. `new`: assert conservation (signed), the exact per-landing bound, ≤ 1 unit per landing, no unit lost outside the stated
    landing kinds, no no-op / zero-pay / halved-tracking landing, no capHold = 0 no-op wait, holds only within one reserved step / fitting /
    below 256 units, the mark age within the launcher's relay limit, and (when `trk`) T1R against the target and T1S against the raw source;
    (when `cmp`) the raw lag within Core alone's + one clamp step at the current mark; (when `trk`) within a cadence-2 Core keeper's + B
    (VS-K2). Units left unpaid at a landing BEYOND the move budget (no reserve, round 8) are counted apart (`beyond`, carried up to the
    carry bound); every other landing leaves at most 1. `r8`: report; RED expectations are checked in `main`. -/
def check (s : Scn) (r7 : Bool) (r10c : Bool := false) : St × Res :=
  let st := run s r7
  let formula := st.accr / DEN
  let gap : Int := (formula : Int) - st.paid
  let cons := st.paidS * DEN + sgn st.cDir st.c + st.droppedS * DEN == st.accrS
  let holdDt := (if r7 then holdDtOf (u s.maxStal) else holdHznOf (u s.maxStal)).toNat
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
  -- T1R / T1S / VS-K2 need a hold to be possible (T1R premise `2 ≤ holdDt`; at ms 2 the relay is Core alone: VS-CORE still applies)
  let trk := !s.trk || holdDt < 2 || st.lagExcess ≤ 0
  let rawT := !s.trk || holdDt < 2 || st.rawExcess ≤ 0
  -- fix round 9: VS-CORE (relay lag ≤ Core-alone lag + H, every slot, no slack beyond H's rounding) on every row; fix round 10 (council
  -- r10 #1): it is NOT a general property: on a reversing source it is false (rows marked `rev`, the stated counter-examples, must show
  -- the excess). The statement is kept only as a TESTED fact about the non-`rev` rows.
  let cmp := if s.rev && !r10c then st.vcExcess > 0 else st.vcExcess ≤ 0
  -- fix round 10 (council r10 #2): FARB, the far-regime statement under its run premise (see `St.fArm`), on every row
  let farB := if r10c then st.farOld ≤ 0 else st.fEx ≤ 0
  let far := st.farHold == 0
  let tH := st.hExcess ≤ 0
  let hz := st.hzOver == 0
  let k2 := !s.trk || holdDt < 2 || st.k2Excess ≤ 0
  let bigOk := st.lossBig * 256 ≤ st.paidBig + 256
  let ok := if s.farOff && !r10c then cons && st.vcExcess > 0 else
    cons && exact && (r7 || (perLanding && kinds && noop && zp && nw && ht && holds && age && trk && rawT && cmp && k2 && bigOk && far && tH && hz && farB))
  let pm := if formula == 0 then 1000 else st.paid * 1000 / formula
  let cpm := if formula == 0 then 1000 else st.cPaid * 1000 / formula
  let pct (x : Nat) := s!"{x / 10}.{x % 10}%"
  let bpS (x : Nat) := s!"{x / 100}.{x % 100 / 10}bp"
  let fl (b : Bool) (n : String) := if b then "" else s!" {n}"
  let T := max s.slots 1
  (st, { ok, line := s!"{if ok then "ok  " else "FAIL"} {s.name} [{if r7 then "r9" else "new"}] G={G s.p0 s.capField} holdDt={holdDt} L={lagL s.alpha (vmaxOf s)} landed={st.landed} held={st.held} paid={st.paid}/{formula} ({pct pm}){if signed then s!" signed net {st.paidS}/{st.accrS / DEN}" else ""} gap={gap} drop={st.dropped} loss[trk={st.lossTrk} cut={st.lossBeyond}/{st.beyondLand}L hb={st.lossHb} fit={st.lossFit} big={st.lossBig} cap0={st.lossCap0} other={st.lossOther}] maxLoss/landing={st.maxGrow} noop={st.noopLand} zeroPay={st.zeroPayLand} cap0wait={st.noopWaitCap0} halvedTrk={st.halvedTrkLand} badHold={st.badHold} lagT<= {bpS st.lagBpMax} RAW<= {bpS st.srcBpMax} avg {bpS (st.srcBpSum / T)} T1R[{st.r2Slots}/{T}] excessT={st.lagExcess} excessRaw={st.rawExcess} T1H[{st.hSlots}/{T}]={st.hExcess} vsCore={st.vcExcess}@{st.vcAt}({st.vcBp / 100}.{st.vcBp % 100 / 10}bp){if s.rev then "[rev]" else ""}{if s.farOff then "[CTRL farOff]" else ""} FARB[{st.fSlots}/{T}]={st.fEx} armedFarHolds={st.fFarH} armedHeld={st.fHeldN} heldMargin={st.fHeldMax}{st.fOff}(disarm {st.fDisarm}) r10far={st.farOld}@{st.farOldAt} vsK2={st.k2Excess} farHold={st.farHold} farTrk={st.farTrk} hzOver={st.hzOver}{st.hOff}{st.r2Off} maxGap={st.maxGap} | core-alone paid {pct cpm} RAW<= {bpS st.cSrcBpMax} avg {bpS (st.cSrcBpSum / T)} | cadence-2 paid {pct (if formula == 0 then 1000 else st.k2Paid * 1000 / formula)} RAW<= {bpS st.k2SrcBpMax} avg {bpS (st.k2SrcBpSum / T)}{fl cons "CONSERVATION"}{fl exact "EXACT-BOUND"}{if r7 then "" else fl perLanding "LOSS>1" ++ fl kinds "LOSS-OTHER" ++ fl noop "NOOP" ++ fl zp "ZEROPAY" ++ fl nw "CAP0WAIT" ++ fl ht "HALVEDTRK" ++ fl holds "BAD-HOLD" ++ fl age "AGE" ++ fl trk "TRACKING" ++ fl rawT "RAWTRACK" ++ fl cmp (if s.rev && !r10c then "NO-COUNTER" else "VS-CORE") ++ fl farB (if r10c then "R10-FAR" else "FARB") ++ fl k2 "VS-K2" ++ fl bigOk "BIG" ++ fl far "FAR-HOLD" ++ fl tH "TRACK-H" ++ fl hz "HZN"}" })

end FundingSim

open FundingSim in
def mk (name : String) (p0 mm ms cap : Nat) (rate : Nat → Int) (minDt alpha T : Nat) (path : Array Nat) (trk := true) (maxDev := 0) (cmp := false) (rev := false) (farOff := false) : Scn :=
  { name, p0, maxMove := mm, maxStal := ms, capField := cap, rate, minFundDt := minDt, alpha, maxDev, slots := T, path, trk, cmp, rev, farOff }

open FundingSim in
/-- (scenario, RED expectation on r8: "" = none, else the failure the r8 head a46d0c9f must show) -/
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
    (mk "EW1 $100 mm5 cap5bps ms300 rate=cap alpha 100 step -3%" 100000000 5 300 5 (atCap 5) 10 100 T (stepPath 100000000 (-300) 100 T) (trk := false) (cmp := true), ""),
    (mk "EW2 $100 mm5 cap5bps ms1500 rate=cap alpha 100 step +3%" 100000000 5 1500 5 (atCap 5) 10 100 T (stepPath 100000000 300 100 T) (trk := false) (cmp := true), ""),
    (mk "EW3 $100 mm5 cap5bps ms300 rate=cap alpha 100 -2%/h" 100000000 5 300 5 (atCap 5) 10 100 T (trendPath 100000000 (-2222) T) (cmp := true), ""),
    (mk "EW4 $100 mm5 cap5bps ms300 rate=cap alpha 1000 -9%/h" 100000000 5 300 5 (atCap 5) 10 1000 T (trendPath 100000000 (-10000) T) (cmp := true), ""),
    (mk "EW5 $100 mm5 cap5bps ms300 rate=cap alpha 5000 maxDev 10 -9%/h (launcher min)" 100000000 5 300 5 (atCap 5) 10 5000 T (trendPath 100000000 (-10000) T) (maxDev := 10) (cmp := true), ""),
    (mk "EW6 $1.37 mm100 cap1% ms1500 rate=cap alpha 5000 -9%/h" 1370000 100 1500 100 (atCap 100) 10 5000 T (trendPath 1370000 (-10000) T) (cmp := true), ""),
    (mk "EW7 $100 mm5 cap5bps ms300 rate=cap alpha 10000 -9%/h" 100000000 5 300 5 (atCap 5) 10 10000 T (trendPath 100000000 (-10000) T) (cmp := true), ""),
    (mk "EW8 $3000 mm20 cap1% ms600 rate=cap alpha 7000 walk1bp" 3000000000 20 600 100 (atCap 100) 10 7000 T (walkPath 3000000000 1 88172645463325252 T), ""),
    (mk "EW9 $100 mm5 cap5bps ms300 rate=cap alpha 100 step -3% then -2%/h" 100000000 5 300 5 (atCap 5) 10 100 T
      ((stepPath 100000000 (-300) 100 (T / 2)) ++ trendPath 97000000 (-2222) (T - T / 2)) (trk := false) (cmp := true), "")]
  -- round 7 (council r7 #4): sources between Core's dt = 1 clamp (maxMove >>> 1) and half the full clamp, odd maxMove; rate 0 and rate = cap
  let fastRows := [
    (mk "V1 $100 mm5 cap5bps ms300 rate=0 -2.3bp/slot (odd maxMove)" 100000000 5 300 5 (fun _ => 0) 10 0 1500 (trendPath 100000000 (-230000) 1500), ""),
    (mk "V2 $100 mm3 cap1% ms1500 rate=cap -1.4bp/slot" 100000000 3 1500 100 (atCap 100) 10 0 1500 (trendPath 100000000 (-140000) 1500), ""),
    (mk "V3 $100 mm5 cap5bps ms300 rate=cap -2.3bp/slot" 100000000 5 300 5 (atCap 5) 10 0 1500 (trendPath 100000000 (-230000) 1500), ""),
    (mk "V4 $100 mm4 cap5bps ms300 rate=0 -1.9bp/slot (even maxMove)" 100000000 4 300 5 (fun _ => 0) 10 0 1500 (trendPath 100000000 (-190000) 1500), "")]
  let fundRows := [
    (mk "H1 $100 mm5 cap1% ms300 rate=cap -9%/h (r5 headline)" 100000000 5 300 100 (atCap 100) 1 0 T (trendPath 100000000 (-10000) T), ""),
    (mk "H2 $100 mm5 cap1% ms300 rate=0.95cap -9%/h" 100000000 5 300 100 (frac 100 95 100) 1 0 T (trendPath 100000000 (-10000) T), ""),
    (mk "H5 $100 mm5 cap1% ms300 rate=cap walk1bp" 100000000 5 300 100 (atCap 100) 1 0 T (walkPath 100000000 1 88172645463325252 T), ""),
    -- round 7 (council r7 #3, Risk): $1.37 mm4 ms1000 cap 25 bps rate = cap -9%/h; the zero-pay landings after each tracking landing
    (mk "R1 $1.37 mm4 cap25bps ms1000 rate=cap -9%/h (r7 Risk)" 1370000 4 1000 25 (atCap 25) 10 0 T (trendPath 1370000 (-10000) T), ""),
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
    (mk "B2 $0.01 mm5 cap1% ms300 flat (G=720 > maxStal: unfundable)" 10000 5 300 100 (atCap 100) 1 0 T (flatPath 10000 T), "")]
  -- round 8 (council r8 #2, Risk): a source at Core's own speed limit (2v = the full clamp) and just inside it; the r8 head gave up the reserve
  -- on every landing and drifted behind; round 8 drops the reserve beyond the move budget. #4: maxMove 100, the hold distance capped at 5 bp.
  -- #5: LTV alphas 10 and 50.
  let r8Rows := [
    (mk "RK-G4L $100 mm2 cap1% ms1500 rate=cap -1.0bp/slot 4500 slots (r8 Risk, -36%/30 min)" 100000000 2 1500 100 (atCap 100) 10 0 4500 (trendPath 100000000 (-100000) 4500) (cmp := true), ""),
    (mk "RK-G4L $100 mm4 cap1% ms300 rate=cap -2.0bp/slot 4500 slots" 100000000 4 300 100 (atCap 100) 10 0 4500 (trendPath 100000000 (-200000) 4500) (cmp := true), ""),
    (mk "RK-G4L $100 mm2 cap5bps ms300 rate=cap -1.0bp/slot 4500 slots" 100000000 2 300 5 (atCap 5) 10 0 4500 (trendPath 100000000 (-100000) 4500) (cmp := true), ""),
    (mk "G4a $100 mm2 cap1% ms1500 rate=cap -0.9bp/slot 4500 slots (inside the limit)" 100000000 2 1500 100 (atCap 100) 10 0 4500 (trendPath 100000000 (-90000) 4500) (cmp := true), ""),
    (mk "G4b $100 mm5 cap1% ms300 rate=cap -2.4bp/slot 4500 slots (odd maxMove)" 100000000 5 300 100 (atCap 100) 10 0 4500 (trendPath 100000000 (-240000) 4500) (cmp := true), ""),
    (mk "X100a $100 mm100 cap5bps ms300 rate=cap -9%/h (r8 Risk)" 100000000 100 300 5 (atCap 5) 10 0 T (trendPath 100000000 (-10000) T) (cmp := true), ""),
    (mk "X100b $1.37 mm100 cap1% ms1500 rate=cap alpha 5000 -9%/h" 1370000 100 1500 100 (atCap 100) 10 5000 T (trendPath 1370000 (-10000) T) (cmp := true), ""),
    (mk "X100c $100 mm100 cap1% ms1500 rate=cap -36%/h" 100000000 100 1500 100 (atCap 100) 10 0 T (trendPath 100000000 (-40000) T) (cmp := true), ""),
    (mk "X100d $100 mm100 cap1% ms1500 rate=cap walk1bp alpha 5000 maxDev 200" 100000000 100 1500 100 (atCap 100) 10 5000 T (walkPath 100000000 1 88172645463325252 T) (maxDev := 200), ""),
    (mk "A10 $100 mm5 cap5bps ms300 rate=cap alpha 10 -2%/h" 100000000 5 300 5 (atCap 5) 10 10 T (trendPath 100000000 (-2222) T) (cmp := true), ""),
    (mk "A50 $100 mm5 cap5bps ms300 rate=cap alpha 50 walk1bp" 100000000 5 300 5 (atCap 5) 10 50 T (walkPath 100000000 1 88172645463325252 T) (cmp := true), "")]
  -- round 9 (council r9 #1, #5): funding at the cap on fast trends at maxMove 100 / 20 (the dt = 1 halved hold kept the mark one slot's move
  -- behind: 10-49 bp vs 0 for Core alone); rising speed-limit rows; the hold horizon (launcher hand-off); G8's run-length sweep (#2)
  let bpSlot (x : Int) : Int := x * 100000   -- x bp per slot in ppb
  let r9Rows := [
    (mk "FT10 $100 mm100 cap1% ms1500 rate=cap -10bp/slot 1500 slots (r9 Attacker)" 100000000 100 1500 100 (atCap 100) 10 0 1500 (trendPath 100000000 (bpSlot (-10)) 1500), "TRACK-H"),
    (mk "FT20 $100 mm100 cap1% ms1500 rate=cap -20bp/slot 1000 slots" 100000000 100 1500 100 (atCap 100) 10 0 1000 (trendPath 100000000 (bpSlot (-20)) 1000), "TRACK-H"),
    (mk "FT45 $100 mm100 cap1% ms1500 rate=cap -45bp/slot 600 slots" 100000000 100 1500 100 (atCap 100) 10 0 600 (trendPath 100000000 (bpSlot (-45)) 600), "TRACK-H"),
    (mk "FT49 $100 mm100 cap1% ms1500 rate=cap -49bp/slot 600 slots" 100000000 100 1500 100 (atCap 100) 10 0 600 (trendPath 100000000 (bpSlot (-49)) 600), "TRACK-H"),
    (mk "FT9 $100 mm20 cap1% ms300 rate=cap -9bp/slot 1500 slots (r9 Risk)" 100000000 20 300 100 (atCap 100) 10 0 1500 (trendPath 100000000 (bpSlot (-9)) 1500), "TRACK-H"),
    (mk "FR45 $100 mm100 cap1% ms1500 rate=cap +45bp/slot 600 slots (rising)" 100000000 100 1500 100 (atCap 100) 10 0 600 (trendPath 100000000 (bpSlot 45) 600), "TRACK-H"),
    (mk "FR10 $100 mm100 cap1% ms1500 rate=cap +10bp/slot 1500 slots (rising)" 100000000 100 1500 100 (atCap 100) 10 0 1500 (trendPath 100000000 (bpSlot 10) 1500), "TRACK-H"),
    (mk "RS2 $100 mm2 cap1% ms1500 rate=cap +1.0bp/slot 4500 slots (r9 Risk rising speed limit)" 100000000 2 1500 100 (atCap 100) 10 0 4500 (trendPath 100000000 (bpSlot 1) 4500), ""),
    (mk "RS4 $100 mm4 cap1% ms300 rate=cap +2.0bp/slot 4500 slots (rising)" 100000000 4 300 100 (atCap 100) 10 0 4500 (trendPath 100000000 (bpSlot 2) 4500), ""),
    (mk "HZ1 $0.13 mm5 cap1% ms300 rate=cap flat (hand-off: hold horizon)" 130000 5 300 100 (atCap 100) 10 0 T (flatPath 130000 T), "HZN"),
    -- G between the new horizon and the old window: the r9 head holds past the horizon; the new code lands there (the capHold = 0 band
    -- widens: the stated cost of the bad-source window)
    (mk "HZ2 $0.36 mm5 cap5bps ms600 rate=cap flat (G=400)" 360000 5 600 5 (atCap 5) 10 0 T (flatPath 360000 T), "HZN"),
    (mk "HZ3 $0.1152 mm5 cap5bps ms1500 rate=cap flat (G=1250)" 115200 5 1500 5 (atCap 5) 10 0 T (flatPath 115200 T), "HZN"),
    (mk "HZ4 $100 mm5 cap5bps ms600 rate=cap flat" 100000000 5 600 5 (atCap 5) 10 0 T (flatPath 100000000 T), "")]
  let sweep := [2500, 4500, 9000, 18000].map fun n =>
    (mk s!"G8-T{n} $100 mm2 cap1% ms1500 rate=cap -1.0bp/slot (Core's speed limit)" 100000000 2 1500 100 (atCap 100) 10 0 n (trendPath 100000000 (bpSlot (-1)) n), "")
  -- fix round 10 (council r10 #1, #2, #4): the seats' rows, named. ATK = the Attacker's mean-reverting jumps (`jpPath`, every row of
  -- seats/attacker-evidence/out2.txt; `rev` where the seat measured VS-CORE false: maxMove 3-11; maxMove 100 held); CTRL = the same jumps
  -- with the far hold switched off IN THE SIM (the excess stays: it is not caused by the far hold); ZZ / TINY / LIN = the Risk seat's rows
  -- (zz.txt, far.txt); REV-L = a trend faster than Core's dt = 1 half clamp, then one jump back to about Core alone's mark (the excess grows
  -- with the trend length: no fixed bound); FARB-EDGE = the 14-atom r10 far-bound case (premise off before slot 214); G8X = the Risk
  -- seat's G8 sweep (asserted: the relay pays at least what Core alone pays, conservation).
  let atk := ((([3, 4, 5, 10, 11, 100].map fun mm => ([100000000, 123456789].map fun p =>
      ([100, 0].map fun cap => ([1, 2].map fun sd =>
        (mk s!"ATK mm{mm} p{p} cap{cap} seed{sd} jumps<=25bp" p mm 1500 cap (atCap cap) 10 0 3000 (jpPath p 250 50 sd 3000) (trk := false)
          (rev := mm != 100), "")))))))
  let atkRows := atk.flatten.flatten.flatten
  let ctrlRows := [(3, 100), (3, 0), (5, 100), (5, 0)].map fun (mm, cap) =>
    (mk s!"CTRL farOff ATK mm{mm} p100000000 cap{cap} seed1" 100000000 mm 1500 cap (atCap cap) 10 0 3000 (jpPath 100000000 250 50 1 3000)
      (trk := false) (rev := true) (farOff := true), "")
  let zzRows := [(100000000, -55001, 60), (100000000, -53751, 60), (100000000, 55001, 37), (1000000, -538, 60), (3000000000, -1650001, 60),
      (137000, -75, 37)].map fun (p, d, h) =>
    (mk s!"ZZ p{p} mm11 v{d} half{h}" p 11 1500 100 (atCap 100) 10 0 (if h == 37 then 1200 else 600) (zigPath p d h (if h == 37 then 1200 else 600))
      (trk := false) (rev := true), "")
  let tinyRows := [(150, 100, -1), (1000, 10, 1), (1000, 11, 1), (1000, 20, -2)].map fun (p, mm, d) =>
    (mk s!"TINY ZIG p{p} mm{mm} v{d} half37" p mm 1500 100 (atCap 100) 10 0 1200 (zigPath p d 37 1200) (trk := false) (rev := true), "")
  let linRows := [
    (mk "LIN p100000000 mm10 v-50000 cap1% (monotone, funding: counter-example)" 100000000 10 1500 100 (atCap 100) 10 0 1200 (linPath 100000000 (-50000) 1200) (trk := false) (rev := true), ""),
    (mk "LIN p60000000000 mm10 v-30000000 cap1% (monotone, funding: counter-example)" 60000000000 10 1500 100 (atCap 100) 10 0 1200 (linPath 60000000000 (-30000000) 1200) (trk := false) (rev := true), ""),
    (mk "FARB-EDGE LIN p137000 mm2 v14 cap1% (r10 Risk 14 atoms: premise off before slot 214)" 137000 2 1500 100 (atCap 100) 10 0 1200 (linPath 137000 14 1200) (trk := false), ""),
    (mk "FARB-EDGE LIN p137000 mm2 v-14 cap1% (falling: premise off as fF shrinks)" 137000 2 1500 100 (atCap 100) 10 0 1200 (linPath 137000 (-14) 1200) (trk := false), "")]
  let revRows := [(500, 130), (1000, 130), (2000, 130), (1000, 1000)].map fun (n, back) =>
    (mk s!"REV-L{n} back{back} $100 mm5 rate0 -2.3bp/slot for {n} slots then +{back / 10}% of the fall" 100000000 5 300 5 (fun _ => 0) 10 0 (n + 600)
      (revertPath 100000000 (-230000) n back (n + 600)) (trk := false) (rev := true), "")
  let g8xa := ((([(100000000, "$100"), (1370000, "$1.37")].map fun (p, pn) => ([2, 4, 20, 100].map fun mm => ([100, 5].map fun cap =>
      ([(-1 : Int), 1].map fun sg => ([2500, 4500, 9000, 18000].map fun n0 =>
        (mk s!"G8X {pn} mm{mm} cap{cap} {if sg < 0 then "fall" else "rise"} {mm / 2}bp/slot T={if mm ≥ 20 then n0 / 10 else n0}" p mm 1500 cap (atCap cap) 10 0
          (if mm ≥ 20 then n0 / 10 else n0) (trendPath p (sg * ((mm / 2 : Nat) : Int) * 100000) (if mm ≥ 20 then n0 / 10 else n0)), ""))))))))
  let g8x := g8xa.flatten.flatten.flatten.flatten
  -- SELF-ATTACK r10 rows (prefix "SA"): FARB-premise-respecting sources in the far scope
  let saPrices := [100000000, 123456789, 1370000, 13700]
  let saMm := [3, 5, 7, 9]
  let saF1 := (saPrices.map fun p => (saMm.map fun mm => ([(100, true), (5, false)].map fun (cap, rc) => ([(-1 : Int), 1].map fun sg =>
      (mk s!"SA-F1 lin p{p} mm{mm} cap{cap}{if rc then " rate=cap" else " rate0"} {if sg < 0 then "fall" else "rise"} fF/2" p mm 1500 cap (if rc then atCap cap else fun _ => 0) 10 0 1500
        (linPath p (sg * (((p * mm / 10000) / 2 : Nat) : Int)) 1500), ""))))).flatten.flatten.flatten
  let saF2 := (saPrices.map fun p => (saMm.map fun mm => ([1, 2, 3].map fun sd =>
      (mk s!"SA-F2 walk p{p} mm{mm} cap100 rate=cap seed{sd} |v|<=fF/2" p mm 1500 100 (atCap 100) 10 0 3000 (jpPath p (mm * 5) 0 sd 3000), "")))).flatten.flatten
  let saF3 := (saPrices.map fun p => (saMm.map fun mm => ([7, 40].map fun h =>
      (mk s!"SA-F3 zig p{p} mm{mm} cap100 rate=cap half{h} v=fF/2" p mm 1500 100 (atCap 100) 10 0 1200 (zigPath p (((p * mm / 10000) / 2 : Nat) : Int) h 1200), "")))).flatten.flatten
  let saF4 := (saPrices.map fun p => (saMm.map fun mm => ([1, 2].map fun sd =>
      (mk s!"SA-F4 walk70 p{p} mm{mm} cap100 rate=cap ms300 seed{sd} |v|<=fF/2 30% still" p mm 300 100 (atCap 100) 10 0 3000 (jpPath p (mm * 5) 30 sd 3000), "")))).flatten.flatten
  let saMs := ([2, 3, 4].map fun ms => ([5, 3].map fun mm => ([(100, true), (5, false)].map fun (cap, rc) =>
      (mk s!"SA-MS ms{ms} $100 mm{mm} cap{cap}{if rc then " rate=cap" else " rate0"} fall {mm * 10 / 2 - 1}/10 bp/slot" 100000000 mm ms cap (if rc then atCap cap else fun _ => 0) 1 0 600
        (trendPath 100000000 (-(((mm * 100000 / 2) - 10000 : Nat) : Int)) 600), "")))).flatten.flatten
  let saRows := saMs ++ saF1 ++ saF2 ++ saF3 ++ saF4
  tolyRows ++ cornerRows ++ ewmaRows ++ fastRows ++ fundRows ++ r8Rows ++ r9Rows ++ sweep ++ atkRows ++ ctrlRows ++ zzRows ++ tinyRows ++
    linRows ++ revRows ++ g8x ++ saRows

def main (args : List String) : IO UInt32 := do
  let which := args.headD "both"
  let quick := args.contains "quick"
  let mut bad := 0
  let mut redMiss := 0
  let mut g8 : Array (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := #[]
  let only := (args.find? (·.startsWith "only=")).map (·.drop 5)
  -- fix round 10: `r10claim` re-checks the fix-round-10 rows (ATK / CTRL / ZZ / TINY / LIN / REV-L / FARB-EDGE) against the r10 STATEMENTS
  -- ("relay lag ≤ Core-alone lag + H" on every slot; far bound H + fF + 2v at the current slot): each named row must FAIL them (the oracle can
  -- fail on these traces); exit 0 only if every one does
  if which == "r10claim" then
    let mut miss := 0
    let mut n := 0
    for (s, _) in scenarios true do
      let named := ["ATK ", "CTRL ", "ZZ ", "TINY ", "LIN ", "REV-L", "FARB-EDGE LIN p137000 mm2 v14 "].any (fun pre => s.name.startsWith pre)
      if !named || (s.name.startsWith "ATK mm100") then continue
      let (_, r) := FundingSim.check s false true
      n := n + 1
      IO.println s!"{r.line}{if r.ok then " [R10 CLAIM NOT FALSIFIED]" else " [r10 statement fails as expected]"}"
      if r.ok then miss := miss + 1
    IO.println s!"FUNDING SIM (r10 statements on the round-10 rows): {n - miss} of {n} rows falsify them{if miss == 0 then "" else s!", {miss} do not"}"
    return (if miss == 0 then 0 else 1)
  let mut g8x : Array (String × Nat × Nat × Bool) := #[]
  for (s, red) in scenarios quick do
    if let some pre := only then
      if !s.name.startsWith pre then continue
    if which == "new" || which == "both" then
      let (st, r) := FundingSim.check s false
      IO.println r.line
      if !r.ok then bad := bad + 1
      if s.name.startsWith "G8-T" then g8 := g8.push (s.slots, st.paid, st.cPaid, st.k2Paid, st.accr / FundingSim.DEN, st.lagBpMax, st.cSrcBpMax)
      if s.name.startsWith "G8X " then g8x := g8x.push (s!"{s.name}: relay {st.paid}/{st.accr / FundingSim.DEN} Core alone {st.cPaid} dropped {st.dropped} carryW {st.c / FundingSim.DEN}", st.paid, st.cPaid, r.ok)
    if which == "r9" || which == "both" then
      -- RED expectation: the r9 head (1269e52b) shows the named failure (the same assertion the new code passes)
      let (st, r) := FundingSim.check s true
      let shows := match red with
        | "TRACKING" => st.lagExcess > 0
        | "RAWTRACK" => st.rawExcess > 0
        | "VS-CORE" => st.vcExcess > 0
        | "TRACK-H" => st.hExcess > 0
        | "FAR-HOLD" => st.farHold > 0
        | "HZN" => st.hzOver > 0
        | "VS-K2" => st.k2Excess > 0
        | "NOOP" => st.noopLand > 0
        | "ZEROPAY" => st.zeroPayLand > 0
        | "CAP0WAIT" => st.noopWaitCap0 > 0
        | "LOSS>1" => st.maxGrow > 1
        | _ => true
      IO.println s!"{r.line}{if red == "" then "" else if shows then s!" [RED as expected: {red}]" else s!" [RED MISSING: {red}]"}"
      if !shows then redMiss := redMiss + 1
  -- fix round 9 (council r9 #2): G8 at Core's speed limit is "a lump while the lag budget fills, then 0", the same 0 as Core alone and a
  -- cadence-2 Core keeper: the relay's units paid must be the same at every run length, and never below Core alone's or cadence-2's
  if g8.size > 0 then
    let p0 := g8[0]!.2.1
    let lump := g8.all (fun e => e.2.1 == p0)
    let ge := g8.all (fun e => e.2.1 ≥ e.2.2.1 && e.2.1 ≥ e.2.2.2.1)
    let rows := g8.toList.map (fun (n, p, c, k, f, lb, cb) =>
      s!"T={n}: relay {p}/{f} ({p * 1000 / max f 1 / 10}.{p * 1000 / max f 1 % 10}%) lag<= {lb / 100}.{lb % 100 / 10}bp, Core alone {c} (RAW<= {cb / 100}.{cb % 100 / 10}bp), cadence-2 {k}")
    IO.println s!"{if lump && ge then "ok  " else "FAIL"} G8 SWEEP (lump then 0 at Core's speed limit): {String.intercalate "; " rows}{if lump then "" else " NOT-A-LUMP"}{if ge then "" else " BELOW-CORE"}"
    if !(lump && ge) then bad := bad + 1
  -- fix round 10 (council r10 #4): G8 per regime (the Risk seat's sweep): the relay pays at least Core alone on every row; units the formula
  -- owes beyond what Core's cap lets through are dropped (receivers get them neither from the relay nor from Core alone)
  if g8x.size > 0 then
    let ge := g8x.all (fun e => e.2.1 ≥ e.2.2.1)
    IO.println s!"{if ge then "ok  " else "FAIL"} G8X SWEEP ({g8x.size} rows: $100 / $1.37 x mm 2/4/20/100 x cap 1% / 5 bp x fall / rise at Core's dt = 1 half clamp x 4 run lengths): relay >= Core alone on every row{if ge then "" else " BELOW-CORE"}; rows ok {(g8x.filter (·.2.2.2)).size}/{g8x.size}"
    for e in g8x do IO.println s!"  {e.1}"
    if !ge then bad := bad + 1
  IO.println s!"{if bad == 0 then "FUNDING SIM (new): all assertions hold" else s!"FUNDING SIM (new): {bad} scenario(s) failed"}"
  if which != "new" then IO.println s!"FUNDING SIM (r9 RED): {if redMiss == 0 then "every RED expectation met" else s!"{redMiss} RED expectation(s) missing"}"
  return (if bad == 0 && redMiss == 0 then 0 else 1)
