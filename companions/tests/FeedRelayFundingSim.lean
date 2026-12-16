/-
  Long-run funding AND tracking test for `Companions.FeedRelay.handleCrank` (councils lean-feedrelay-r5 to r11).

  A keeper cranks EVERY slot (the theorems' every-slot keeper) for thousands of slots. Per scenario the sim ASSERTS only (fix round 11,
  PROD-021: no fitted or empirical bound, no slack):
  - funding: conservation `paid·DEN + carry + dropped·DEN = Σ accruals` (signed on premium flips, `fundRunB_conserve`); the shortfall
    against the formula `⌊Σ oldP·rate·dtCap / DEN⌋` within the per-landing unpaid units (`fundRunB_gap_le`); ≤ 1 unit per landing
    (`held_landing_grow`; units at a landing beyond the move budget are carried and counted apart); no unit lost outside the stated
    landing kinds; ≤ 1 unit lost per 256 paid on landings with ≥ 256 units of Core's cap (`grow_le_one`);
  - the gate rules: no no-op landing (r6 #4), no zero-pay landing in the band (G12), no capHold = 0 no-op wait (G9c), no halved
    tracking-limited landing (G10), holds only inside the band, no hold at dt ≥ 1 with the target H or more away other than the bounded far
    tracking hold (G15, checked against the spec in `Nat`), no hold at or past the horizon (G16), the mark age within the launcher's relay
    limit ms − ms/16;
  - T1R `trk_gate_run_bound`, T1S `trk_raw_bound` (α > 0), T1H `trk_hold_dist_bound`, T1H-C `relay_vs_core_alone` as EXACT instances on the
    prefix of the run: the run-constant bound is the running maximum of each slot's requirement (GSlot terms at the pre-crank mark), every
    hypothesis of the theorem is checked on every slot so far (against running minima: a sufficient form), and once one fails the oracle is
    off for the rest of the row; the line prints `NAME[n/T] max(lag-bound)=m` (m ≤ 0) and `NAME-off@t=…(reason)`, or `NAME not active`;
  - the named rows: `rev` rows (ATK maxMove 3-11, CTRL, ZZ, TINY, LIN, REV-L) must show "relay lag ≤ Core-alone lag + H" FALSE (counter-
    examples); the FALL rows (council r11, the source falls ⌊fF(mark)/2⌋ every slot) must have the relay's largest lag ≤ Core alone's
    largest lag; G8 (G8-T rows: the same units paid at every run length, ≥ Core alone and cadence-2) and G8X (128 rows: relay paid ≥ Core
    alone paid). These are facts about those rows, not general claims.
  Everything else on a line is INFO (printed, nothing asserted): lags vs the target and the raw source for the relay, Core alone (Toly's
  adapter: the same EWMA and Core's clamp on EVERY slot, no hold, funding `min(owed, fundCap)` with a full carry) and a cadence-2 Core
  keeper, and how often the relay is further from the target than Core alone. Deleted in fix round 11: FARB, the "B at the current mark
  + 1% + 2" T1R / T1S forms, VS-K2 (cadence-2 + B + 2vₑ), the "raw lag ≤ Core alone + one clamp step + 1% + 2" rows and VS-CORE on the
  non-`rev` rows (the withdrawn r9 statement asserted where it happens to hold).

  What is real and what is a model:
  - REAL: `holdDtOf`, `holdHznOf`, `gateRefusesU`, `crankHoldsU`, `nearU`, `farTrackU`, `fundSplitU`, `pricePlanU`, `reserveOfU` (the
    functions `handleCrank` calls; L1-L10 prove them equal to the `Nat` model), Toly's `Percolator.OracleAdapter.ewmaBlendU64` and the outlier
    clamp of `smoothSource` (copied), `netOwed` for the signed carry. The relay EWMA advances on every crank of the slot, held or landed.
  - MODEL: the rest of `handleCrank`'s arithmetic (`mulDiv64` as exact `Nat` division, Core's clamp / `fundCap`), written from
    `OracleAdapter.computeCrankStep` and `Core/SimpleOps.lean:211-229`; the funding rate is given per slot instead of being derived from
    fills. The same scenarios run on the ELF in `e2e/feedrelay-longrun-e2e.ts` (every landing and hold checked equal to the formula there).
  - `r9` mode runs the council r9 head (relay ELF 1269e52b @ c75fef0e): the gate without the hold-distance rule and the outer window
    `holdDtOf`; it must show the named RED failures (TRACK-H = the exact T1H instance, HZN). Its lines start `RED ` (the expected failure
    shows) or `r9  ` (a report), never `ok`: they may print a positive margin, which is the RED evidence.
  - `r10claim`: the 61 named round-10 rows must each break an r10 statement ("relay lag ≤ Core-alone lag + H" on every slot, or the r10 far
    bound H + fF + 2v); `both` runs it too (so CI does).

  Run: `lake env lean --run tests/FeedRelayFundingSim.lean [new|r9|both|r10claim] [quick] [only=PREFIX]` (exit 1 when an assertion of the
  selected mode fails, a RED expectation is missing, or an r10claim row does not break its statement).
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
  /-- fix round 10 (council r10 #1): a STATED COUNTER-EXAMPLE row (reversing source): the r9 statement "relay lag ≤ Core-alone lag + H" is
      false here, so VS-CORE must show an excess (> 0); every other assertion still holds -/
  rev      : Bool := false
  /-- fix round 10: a CONTROL row: the far tracking hold switched off in the SIM ONLY (not the runtime), to show the reversal excess does
      not come from it; only conservation and the reversal excess are asserted -/
  farOff   : Bool := false
  /-- fix round 11 (council r11 #1, the seats' FARB repro): an ADAPTIVE source: each slot the raw source falls ⌊fF(mark)/2⌋ (fF at the relay's
      mark before the slot) for `adaptN` slots, then stays flat; `path` is only a buffer of length `slots` -/
  adapt    : Bool := false
  adaptN   : Nat := 0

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
  vT : Nat             -- running max of the target's per-slot move (from slot 2; the r10 statement's `v`, r10claim only)
  prevT : Nat
  lagBpMax : Nat       -- max lag vs target in 0.01 bp
  srcBpMax : Nat       -- max lag vs the RAW source in 0.01 bp
  srcBpSum : Nat
  maxGap : Nat
  ageOver : Nat        -- slots whose mark age exceeded the launcher's relay limit ms − ms/16: must be 0
  farHold : Nat        -- holds at dt ≥ 1 whose target was H or more from the mark (G15), other than the bounded far tracking hold: must be 0
  farTrk : Nat := 0    -- bounded far tracking holds that fired
  hzOver : Nat         -- slots whose gap exceeded the hold horizon holdHznOf (a hold past it): must be 0 (G16)
  -- fix round 11 (PROD-021): the theorem oracles are EXACT instances of T1R / T1S / T1H / T1H-C on the prefix of the run so far: the
  -- run-constant bound is the running maximum of the per-slot requirement, every hypothesis of the theorem is checked on every slot of
  -- the prefix (sufficient form: against running minima), and there is no slack. Once a hypothesis fails the oracle is off for the rest
  -- of the row (all its inputs are monotone), and the row prints where and why.
  vX : Nat := 0        -- running max |x_t − x_{t−1}|, x_0 = p0 (the theorems' `v`; gChain from xPrev = p0)
  vRw : Nat := 0       -- running max |raw_t − raw_{t−1}|, raw_0 = p0 (T1S's `v`)
  mxRmF : Nat := 0     -- max over the prefix of rmF = min(fF, H) (the full-clamp hold threshold)
  mxLr : Nat := 0      -- max of lr = min(H, fF/2) (≥ lrH = min(H, fH/2))
  mxHd : Nat := 0      -- max of hd = H = ⌈oldP·5/10⁴⌉
  mnFF : Nat := 1000000000000000000000
  mnFH : Nat := 1000000000000000000000
  mnHd : Nat := 1000000000000000000000
  mnHC : Nat := 1000000000000000000000   -- min of hd + fF − fH (T1H: H + fH ≤ hd + fF)
  mnCH : Nat := 1000000000000000000000   -- min of Core alone's dt = 1 half clamp at its own mark (T1H-C: v ≤ h)
  t1rOn : Bool := true
  t1rN : Nat := 0
  t1rM : Int := -1000000000000000000000
  t1rOff : String := ""
  t1sOn : Bool := true
  t1sN : Nat := 0
  t1sM : Int := -1000000000000000000000
  t1sOff : String := ""
  t1hOn : Bool := true
  t1hN : Nat := 0
  t1hM : Int := -1000000000000000000000
  t1hOff : String := ""
  t1hcOn : Bool := true
  t1hcN : Nat := 0
  t1hcM : Int := -1000000000000000000000
  t1hcOff : String := ""
  -- the withdrawn r9 statement "relay lag ≤ Core-alone lag + H" (current-mark H, no slack): asserted FALSE on the `rev` rows (counter-examples);
  -- on every other row it is not asserted and not printed as a margin (INFO: the two lags are printed)
  vcExcess : Int := -1000000000000000000000
  vcAt : Nat := 0
  vcBp : Nat := 0
  -- INFO (fix round 11, the FALL rows): Core alone's largest lag vs the target, slots where the relay's lag exceeds Core alone's, the first one
  cLagMax : Nat := 0
  cLagSum : Nat := 0
  rLagSum : Nat := 0
  gtCore : Nat := 0
  gtCoreAt : Nat := 0
  -- the r10 far statement (H + fF + 2·vT at the current slot wherever 2·vT ≤ fF), computed for `r10claim` only (its rows must break it)
  farOld : Int := -1000000000000000000000
  farOldAt : Nat := 0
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

/-- T1S's `L = ⌈(10⁴ − α)·v/α⌉` (0 at α = 0 or α ≥ 10⁴). -/
def lagL (alpha v : Nat) : Nat := if alpha == 0 || alpha ≥ 10000 then 0 else ((10000 - alpha) * v + alpha - 1) / alpha

def step (s : Scn) (r8 : Bool) (st : St) (t : Nat) : St := Id.run do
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
  -- fix round 11 (PROD-021): the theorem oracles, exact. Per-slot GSlot terms at this slot's PRE-crank mark (the model's slot inputs):
  --   fF = maxFull, fH = Core's dt = 1 half clamp, hd = H = ⌈oldP·5/10⁴⌉, rmF = min(fF, H), lr = min(H, fF/2) (≥ lrH = min(H, fH/2)).
  let fH := oldP * (s.maxMove / 2) / 10000
  let rmF := min maxFull hS
  let lr := min hS (maxFull / 2)
  let vX := max st.vX (dist st.prevT target)            -- prevT = x_{t−1} (x_0 = p0)
  let rawPrev := if t == 1 then s.p0 else s.path[t-2]!
  let vRw := max st.vRw (dist rawPrev raw)
  let mxRmF := max st.mxRmF rmF
  let mxLr := max st.mxLr lr
  let mxHd := max st.mxHd hS
  let mnFF := min st.mnFF maxFull
  let mnFH := min st.mnFH fH
  let mnHd := min st.mnHd hS
  let mnHC := min st.mnHC (hS + maxFull - fH)
  let cH := cMax   -- Core alone's dt = 1 (half) clamp at its PRE-slot mark (`cMax` above)
  let mnCH := min st.mnCH cH
  -- T1R (`trk_gate_run_bound`) on the prefix: B = max(max rmF, max lr + v); hypotheses on every slot so far: 2v ≤ fF, (v ≤ fH ∨ B < hd),
  -- 2 ≤ holdDt; rmF ≤ B, lr + v ≤ B, lrH + v ≤ B and the start gInv (mark = x_0, so 0 + v ≤ B) hold by the choice of B
  let bR := max mxRmF (mxLr + vX)
  let pR := holdDt ≥ 2 && 2 * vX ≤ mnFF && (vX ≤ mnFH || bR < mnHd)
  let t1rOn := st.t1rOn && pR
  let t1rOff := if st.t1rOn && !t1rOn then s!" T1R-off@t={t}({if holdDt < 2 then s!"holdDt {holdDt} < 2" else if 2 * vX > mnFF then s!"2v {2 * vX} > min fF {mnFF}" else s!"v {vX} > min fH {mnFH} and B {bR} >= min H {mnHd}"})" else st.t1rOff
  -- T1S (`trk_raw_bound`, α > 0) on the prefix: v = the raw source's largest move, L = ⌈(10⁴ − α)·v/α⌉, vₑ = ⌈(L + v)·α/10⁴⌉,
  -- C = max(max rmF, max lr + vₑ); hypotheses: 2vₑ ≤ fF, (vₑ ≤ fH ∨ C < hd), 2 ≤ holdDt, raw > 0, and the target is the plain blend
  -- (`rChain`: the outlier clamp did not bind on any slot so far); conclusion: the mark within C + L of the RAW source
  let lS := lagL s.alpha vRw
  let vE := ((lS + vRw) * s.alpha + 9999) / 10000
  let cS := max mxRmF (mxLr + vE)
  let mdB := s.maxDev > 0 && st.ewma > 0 && (let md := (st.ewma * s.maxDev + 9999) / 10000; dist raw st.ewma > md)
  let pS := s.alpha > 0 && holdDt ≥ 2 && raw > 0 && !mdB && 2 * vE ≤ mnFF && (vE ≤ mnFH || cS < mnHd)
  let t1sOn := st.t1sOn && pS
  let t1sOff := if st.t1sOn && !t1sOn then s!" T1S-off@t={t}({if s.alpha == 0 then "alpha 0: T1S0 is T1R" else if holdDt < 2 then s!"holdDt {holdDt} < 2" else if mdB then "maxDev clamp binds" else if 2 * vE > mnFF then s!"2ve {2 * vE} > min fF {mnFF}" else s!"ve {vE} > min fH {mnFH} and C {cS} >= min H {mnHd}"})" else st.t1sOff
  -- T1H (`trk_hold_dist_bound`) on the prefix: H = max hd; hypotheses on every slot so far: v ≤ fH (so v ≤ fF), H + fH ≤ hd + fF;
  -- lr, lrH, hd ≤ H by the choice of H; start: mark = x_0
  let pH := vX ≤ mnFH && mxHd ≤ mnHC
  let t1hOn := st.t1hOn && pH
  let t1hOff := if st.t1hOn && !t1hOn then s!" T1H-off@t={t}({if vX > mnFH then s!"v {vX} > min fH {mnFH}" else s!"H {mxHd} > min(hd + fF - fH) {mnHC}"})" else st.t1hOff
  -- T1H-C (`relay_vs_core_alone`): T1H's hypotheses, v ≤ Core alone's half clamp at its mark on every slot, the same target (one EWMA);
  -- conclusion: the relay's mark within H of Core alone's mark
  let pHC := pH && vX ≤ mnCH && target == cTarget
  let t1hcOn := st.t1hcOn && pHC
  let t1hcOff := if st.t1hcOn && !t1hcOn then s!" T1H-C-off@t={t}({if !pH then "T1H premise" else if target != cTarget then "targets differ" else s!"v {vX} > min Core-alone half clamp {mnCH}"})" else st.t1hcOff
  let hNow := holdCapP   -- the withdrawn r9 statement's H (current mark), for the `rev` counter-example rows only
  let cLag := dist cNp target
  let hzo := if dt > (holdHznOf (u s.maxStal)).toNat then 1 else 0
  let oldPrem := s.maxMove > 1 && 2 * fH < maxFull && fH < hS && holdDt ≥ 2 && 2 * st.vT ≤ maxFull
  let vcOf (lg cl : Nat) : Int := (lg : Int) - (cl + hNow : Nat)
  let vtStep := if t == 1 then 0 else dist st.prevT target
  -- one post-slot update for held and landed slots: `npost` is the mark after the slot
  let post (npost : Nat) (st : St) : St :=
    let lg := dist npost target
    let rl := dist npost raw
    { st with
      ewma := target, vT := max st.vT vtStep, prevT := target, vX := vX, vRw := vRw, mxRmF := mxRmF, mxLr := mxLr, mxHd := mxHd, mnFF := mnFF, mnFH := mnFH,
      mnHd := mnHd, mnHC := mnHC, mnCH := mnCH,
      lagMax := max st.lagMax lg, lagBpMax := max st.lagBpMax (bp100 lg target),
      srcBpMax := max st.srcBpMax (bp100 rl raw), srcBpSum := st.srcBpSum + bp100 rl raw,
      ageOver := st.ageOver + (if dt > s.maxStal - s.maxStal / 16 then 1 else 0), hzOver := st.hzOver + hzo,
      t1rOn := t1rOn, t1rOff := t1rOff, t1rN := st.t1rN + (if t1rOn then 1 else 0), t1rM := if t1rOn then max st.t1rM ((lg : Int) - bR) else st.t1rM,
      t1sOn := t1sOn, t1sOff := t1sOff, t1sN := st.t1sN + (if t1sOn then 1 else 0), t1sM := if t1sOn then max st.t1sM ((rl : Int) - (cS + lS : Nat)) else st.t1sM,
      t1hOn := t1hOn, t1hOff := t1hOff, t1hN := st.t1hN + (if t1hOn then 1 else 0), t1hM := if t1hOn then max st.t1hM ((lg : Int) - mxHd) else st.t1hM,
      t1hcOn := t1hcOn, t1hcOff := t1hcOff, t1hcN := st.t1hcN + (if t1hcOn then 1 else 0),
      t1hcM := if t1hcOn then max st.t1hcM ((dist npost cNp : Int) - mxHd) else st.t1hcM,
      vcExcess := max st.vcExcess (vcOf lg cLag), vcAt := if vcOf lg cLag > st.vcExcess then t else st.vcAt,
      vcBp := if vcOf lg cLag > 0 then max st.vcBp (bp100 (lg - (cLag + hNow)) target) else st.vcBp,
      cLagMax := max st.cLagMax cLag, cLagSum := st.cLagSum + bp100 cLag target, rLagSum := st.rLagSum + bp100 lg target,
      gtCore := st.gtCore + (if lg > cLag then 1 else 0), gtCoreAt := if lg > cLag && st.gtCore == 0 then t else st.gtCoreAt,
      farOld := if oldPrem then max st.farOld ((lg : Int) - (hS + maxFull + 2 * st.vT : Nat)) else st.farOld,
      farOldAt := if oldPrem && (lg : Int) - (hS + maxFull + 2 * st.vT : Nat) > st.farOld then t else st.farOldAt }
  if refused then
    let bad := !halved && np != oldP && (trackLim || !fits || pCap ≥ 256) && !r8
    let nw := np == oldP && capHold == 0 && dt ≥ s.minFundDt && !halved
    return post oldP { st with
      held := st.held + 1, badHold := st.badHold + (if bad then 1 else 0),
      noopWaitCap0 := st.noopWaitCap0 + (if nw then 1 else 0),
      farHold := st.farHold + (if far && dt ≥ 1 then 1 else 0), farTrk := st.farTrk + (if farSpec && refused then 1 else 0) }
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
  return post np { st with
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
           maxGap := max st.maxGap dt }

def run (s : Scn) (r8 : Bool) : St := Id.run do
  let mut st : St := {
    oldP := s.p0, last := 0, ewma := s.p0, cDir := true, c := 0, paid := 0, paidS := 0, dropped := 0, droppedS := 0, accr := 0, accrS := 0,
    landed := 0, held := 0, grow := 0, maxGrow := 0, lossTrk := 0, lossHb := 0, lossFit := 0, lossBig := 0, lossCap0 := 0,
    lossBeyond := 0, beyondLand := 0, lossOther := 0,
    paidBig := 0, noopLand := 0, zeroPayLand := 0, noopWaitCap0 := 0, halvedTrkLand := 0, badHold := 0, lagMax := 0,
    vT := 0, prevT := s.p0, lagBpMax := 0, srcBpMax := 0, srcBpSum := 0, maxGap := 0, ageOver := 0, farHold := 0, hzOver := 0,
    cE := s.p0, cP := s.p0, cDirC := true, cC := 0, cPaid := 0, cSrcBpMax := 0, cSrcBpSum := 0,
    k2E := s.p0, k2P := s.p0, k2Dir := true, k2C := 0, k2Paid := 0, k2SrcBpMax := 0, k2SrcBpSum := 0 }
  -- fix round 11: an ADAPTIVE row (council r11 FARB repro) sets each slot's raw source from the relay's mark before the slot:
  -- raw_t = raw_{t−1} − ⌊fF(mark)/2⌋ for `adaptN` slots (floor 1), flat after; the path array holds what was used (for T1S's `v`)
  let mut s := s
  for t in [1:s.slots+1] do
    if s.adapt then
      let prev := if t == 1 then s.p0 else s.path[t-2]!
      let d := if t ≤ s.adaptN then (st.oldP * s.maxMove / 10000) / 2 else 0
      s := { s with path := s.path.set! (t-1) (if prev > d + 1 then prev - d else 1) }
    st := step s r8 st t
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

/-- One scenario. `new` asserts: conservation (signed), the exact per-landing bound (`fundRunB_gap_le`), ≤ 1 unit per landing
    (`held_landing_grow`; units at a landing BEYOND the move budget are carried and counted apart), no unit lost outside the stated landing
    kinds, no no-op / zero-pay / halved-tracking landing, no capHold = 0 no-op wait, holds only within one reserved step / fitting / below
    256 units, the mark age within the launcher's relay limit, no far hold (G15), no hold past the horizon (G16), and the exact theorem
    instances T1R / T1S / T1H / T1H-C where their hypotheses have held on every slot so far (fix round 11: no slack; the line prints each
    one's coverage and where it switched off). `rev` rows must show the withdrawn r9 statement false (counter-example). Everything else on
    the line is INFO (no bound). `r7` (the r9 head): report; RED expectations are checked in `main`. `r10c`: the row's ok is the r10
    statements only ("relay lag ≤ Core-alone lag + H" on every slot, and the r10 far bound), which every r10claim row must break. -/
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
  let tR := st.t1rM ≤ 0
  let tS := st.t1sM ≤ 0
  let tH := st.t1hM ≤ 0
  let tHC := st.t1hcM ≤ 0
  let ctr := !s.rev || st.vcExcess > 0
  let far := st.farHold == 0
  let hz := st.hzOver == 0
  -- `grow_le_one`: a landing with ≥ 256 units of Core's cap pays them and leaves ≤ 1, so ≤ 1 lost per 256 paid
  let bigOk := st.lossBig * 256 ≤ st.paidBig + 256
  let r10 := st.vcExcess ≤ 0 && st.farOld ≤ 0
  let ok := if r10c then r10 else if s.farOff then cons && st.vcExcess > 0 else
    cons && exact && (r7 || (perLanding && kinds && noop && zp && nw && ht && holds && age && tR && tS && tH && tHC && ctr && bigOk && far && hz))
  let pm := if formula == 0 then 1000 else st.paid * 1000 / formula
  let cpm := if formula == 0 then 1000 else st.cPaid * 1000 / formula
  let pct (x : Nat) := s!"{x / 10}.{x % 10}%"
  let bpS (x : Nat) := s!"{x / 100}.{x % 100 / 10}bp"
  let fl (b : Bool) (n : String) := if b then "" else s!" {n}"
  let T := max s.slots 1
  let orc (nm : String) (n : Nat) (m : Int) (off : String) : String :=
    if n == 0 then s!" {nm} not active{off}" else s!" {nm}[{n}/{T}] max(lag-bound)={m}{off}"
  let ctrTxt := if s.rev || s.farOff then s!" COUNTER-EXAMPLE (asserted > 0): relay lag - (Core-alone lag + H) up to {st.vcExcess} atoms at t={st.vcAt} ({st.vcBp / 100}.{st.vcBp % 100 / 10}bp){if s.farOff then " [CTRL farOff]" else ""}" else ""
  let info := s!" | INFO lag vs target: relay<= {st.lagMax} atoms ({bpS st.lagBpMax}) avg {bpS (st.rLagSum / T)}, Core alone<= {st.cLagMax} atoms avg {bpS (st.cLagSum / T)}, relay further than Core alone on {st.gtCore}/{T} slots{if st.gtCore > 0 then s!" (first t={st.gtCoreAt})" else ""}; RAW relay<= {bpS st.srcBpMax} avg {bpS (st.srcBpSum / T)}, Core alone<= {bpS st.cSrcBpMax} avg {bpS (st.cSrcBpSum / T)}, cadence-2<= {bpS st.k2SrcBpMax} avg {bpS (st.k2SrcBpSum / T)}; paid core-alone {pct cpm} cadence-2 {pct (if formula == 0 then 1000 else st.k2Paid * 1000 / formula)}"
  (st, { ok, line := s!"{if ok then "ok  " else "FAIL"} {s.name} [{if r7 then "r9" else "new"}] G={G s.p0 s.capField} holdDt={holdDt} landed={st.landed} held={st.held} paid={st.paid}/{formula} ({pct pm}){if signed then s!" signed net {st.paidS}/{st.accrS / DEN}" else ""} gap={gap} drop={st.dropped} loss[trk={st.lossTrk} cut={st.lossBeyond}/{st.beyondLand}L hb={st.lossHb} fit={st.lossFit} big={st.lossBig} cap0={st.lossCap0} other={st.lossOther}] maxLoss/landing={st.maxGrow} noop={st.noopLand} zeroPay={st.zeroPayLand} cap0wait={st.noopWaitCap0} halvedTrk={st.halvedTrkLand} badHold={st.badHold} farHold={st.farHold} farTrk={st.farTrk} hzOver={st.hzOver} maxGap={st.maxGap} |{orc "T1R" st.t1rN st.t1rM st.t1rOff}{orc "T1S" st.t1sN st.t1sM st.t1sOff}{orc "T1H" st.t1hN st.t1hM st.t1hOff}{orc "T1H-C" st.t1hcN st.t1hcM st.t1hcOff}{ctrTxt}{if r10c then s!" r10: vsCore={st.vcExcess} r10far={st.farOld}@{st.farOldAt}" else ""}{info}{fl cons "CONSERVATION"}{fl exact "EXACT-BOUND"}{if r7 || r10c then "" else fl perLanding "LOSS>1" ++ fl kinds "LOSS-OTHER" ++ fl noop "NOOP" ++ fl zp "ZEROPAY" ++ fl nw "CAP0WAIT" ++ fl ht "HALVEDTRK" ++ fl holds "BAD-HOLD" ++ fl age "AGE" ++ fl tR "T1R" ++ fl tS "T1S" ++ fl tH "T1H" ++ fl tHC "T1H-C" ++ fl ctr "NO-COUNTER" ++ fl bigOk "BIG" ++ fl far "FAR-HOLD" ++ fl hz "HZN"}" })

end FundingSim

open FundingSim in
def mk (name : String) (p0 mm ms cap : Nat) (rate : Nat → Int) (minDt alpha T : Nat) (path : Array Nat) (maxDev := 0) (rev := false) (farOff := false)
    (adapt := false) (adaptN := 0) : Scn :=
  { name, p0, maxMove := mm, maxStal := ms, capField := cap, rate, minFundDt := minDt, alpha, maxDev, slots := T, path, rev, farOff, adapt, adaptN }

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
    (mk "EW1 $100 mm5 cap5bps ms300 rate=cap alpha 100 step -3%" 100000000 5 300 5 (atCap 5) 10 100 T (stepPath 100000000 (-300) 100 T), ""),
    (mk "EW2 $100 mm5 cap5bps ms1500 rate=cap alpha 100 step +3%" 100000000 5 1500 5 (atCap 5) 10 100 T (stepPath 100000000 300 100 T), ""),
    (mk "EW3 $100 mm5 cap5bps ms300 rate=cap alpha 100 -2%/h" 100000000 5 300 5 (atCap 5) 10 100 T (trendPath 100000000 (-2222) T), ""),
    (mk "EW4 $100 mm5 cap5bps ms300 rate=cap alpha 1000 -9%/h" 100000000 5 300 5 (atCap 5) 10 1000 T (trendPath 100000000 (-10000) T), ""),
    (mk "EW5 $100 mm5 cap5bps ms300 rate=cap alpha 5000 maxDev 10 -9%/h (launcher min)" 100000000 5 300 5 (atCap 5) 10 5000 T (trendPath 100000000 (-10000) T) (maxDev := 10), ""),
    (mk "EW6 $1.37 mm100 cap1% ms1500 rate=cap alpha 5000 -9%/h" 1370000 100 1500 100 (atCap 100) 10 5000 T (trendPath 1370000 (-10000) T), ""),
    (mk "EW7 $100 mm5 cap5bps ms300 rate=cap alpha 10000 -9%/h" 100000000 5 300 5 (atCap 5) 10 10000 T (trendPath 100000000 (-10000) T), ""),
    (mk "EW8 $3000 mm20 cap1% ms600 rate=cap alpha 7000 walk1bp" 3000000000 20 600 100 (atCap 100) 10 7000 T (walkPath 3000000000 1 88172645463325252 T), ""),
    (mk "EW9 $100 mm5 cap5bps ms300 rate=cap alpha 100 step -3% then -2%/h" 100000000 5 300 5 (atCap 5) 10 100 T
      ((stepPath 100000000 (-300) 100 (T / 2)) ++ trendPath 97000000 (-2222) (T - T / 2)), "")]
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
    (mk "J1 $100 mm5 cap1% ms300 rate=cap crash -30bp every 500 slots" 100000000 5 300 100 (atCap 100) 10 0 T (jumpPath 100000000 30 500 T), ""),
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
    (mk "RK-G4L $100 mm2 cap1% ms1500 rate=cap -1.0bp/slot 4500 slots (r8 Risk, -36%/30 min)" 100000000 2 1500 100 (atCap 100) 10 0 4500 (trendPath 100000000 (-100000) 4500), ""),
    (mk "RK-G4L $100 mm4 cap1% ms300 rate=cap -2.0bp/slot 4500 slots" 100000000 4 300 100 (atCap 100) 10 0 4500 (trendPath 100000000 (-200000) 4500), ""),
    (mk "RK-G4L $100 mm2 cap5bps ms300 rate=cap -1.0bp/slot 4500 slots" 100000000 2 300 5 (atCap 5) 10 0 4500 (trendPath 100000000 (-100000) 4500), ""),
    (mk "G4a $100 mm2 cap1% ms1500 rate=cap -0.9bp/slot 4500 slots (inside the limit)" 100000000 2 1500 100 (atCap 100) 10 0 4500 (trendPath 100000000 (-90000) 4500), ""),
    (mk "G4b $100 mm5 cap1% ms300 rate=cap -2.4bp/slot 4500 slots (odd maxMove)" 100000000 5 300 100 (atCap 100) 10 0 4500 (trendPath 100000000 (-240000) 4500), ""),
    (mk "X100a $100 mm100 cap5bps ms300 rate=cap -9%/h (r8 Risk)" 100000000 100 300 5 (atCap 5) 10 0 T (trendPath 100000000 (-10000) T), ""),
    (mk "X100b $1.37 mm100 cap1% ms1500 rate=cap alpha 5000 -9%/h" 1370000 100 1500 100 (atCap 100) 10 5000 T (trendPath 1370000 (-10000) T), ""),
    (mk "X100c $100 mm100 cap1% ms1500 rate=cap -36%/h" 100000000 100 1500 100 (atCap 100) 10 0 T (trendPath 100000000 (-40000) T), ""),
    (mk "X100d $100 mm100 cap1% ms1500 rate=cap walk1bp alpha 5000 maxDev 200" 100000000 100 1500 100 (atCap 100) 10 5000 T (walkPath 100000000 1 88172645463325252 T) (maxDev := 200), ""),
    (mk "A10 $100 mm5 cap5bps ms300 rate=cap alpha 10 -2%/h" 100000000 5 300 5 (atCap 5) 10 10 T (trendPath 100000000 (-2222) T), ""),
    (mk "A50 $100 mm5 cap5bps ms300 rate=cap alpha 50 walk1bp" 100000000 5 300 5 (atCap 5) 10 50 T (walkPath 100000000 1 88172645463325252 T), "")]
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
  -- with the trend length: no fixed bound); FAR-EDGE = the 14-atom r10 far-bound case (r10claim: the r10 far bound breaks there; fix round 11: no far bound is stated); G8X = the Risk
  -- seat's G8 sweep (asserted: the relay pays at least what Core alone pays, conservation).
  let atk := ((([3, 4, 5, 10, 11, 100].map fun mm => ([100000000, 123456789].map fun p =>
      ([100, 0].map fun cap => ([1, 2].map fun sd =>
        (mk s!"ATK mm{mm} p{p} cap{cap} seed{sd} jumps<=25bp" p mm 1500 cap (atCap cap) 10 0 3000 (jpPath p 250 50 sd 3000)
          (rev := mm != 100), "")))))))
  let atkRows := atk.flatten.flatten.flatten
  let ctrlRows := [(3, 100), (3, 0), (5, 100), (5, 0)].map fun (mm, cap) =>
    (mk s!"CTRL farOff ATK mm{mm} p100000000 cap{cap} seed1" 100000000 mm 1500 cap (atCap cap) 10 0 3000 (jpPath 100000000 250 50 1 3000)
      (rev := true) (farOff := true), "")
  let zzRows := [(100000000, -55001, 60), (100000000, -53751, 60), (100000000, 55001, 37), (1000000, -538, 60), (3000000000, -1650001, 60),
      (137000, -75, 37)].map fun (p, d, h) =>
    (mk s!"ZZ p{p} mm11 v{d} half{h}" p 11 1500 100 (atCap 100) 10 0 (if h == 37 then 1200 else 600) (zigPath p d h (if h == 37 then 1200 else 600))
      (rev := true), "")
  let tinyRows := [(150, 100, -1), (1000, 10, 1), (1000, 11, 1), (1000, 20, -2)].map fun (p, mm, d) =>
    (mk s!"TINY ZIG p{p} mm{mm} v{d} half37" p mm 1500 100 (atCap 100) 10 0 1200 (zigPath p d 37 1200) (rev := true), "")
  let linRows := [
    (mk "LIN p100000000 mm10 v-50000 cap1% (monotone, funding: counter-example)" 100000000 10 1500 100 (atCap 100) 10 0 1200 (linPath 100000000 (-50000) 1200) (rev := true), ""),
    (mk "LIN p60000000000 mm10 v-30000000 cap1% (monotone, funding: counter-example)" 60000000000 10 1500 100 (atCap 100) 10 0 1200 (linPath 60000000000 (-30000000) 1200) (rev := true), ""),
    (mk "FAR-EDGE LIN p137000 mm2 v14 cap1% (r10 Risk 14 atoms: the r10 far bound breaks)" 137000 2 1500 100 (atCap 100) 10 0 1200 (linPath 137000 14 1200), ""),
    (mk "FAR-EDGE LIN p137000 mm2 v-14 cap1% (falling)" 137000 2 1500 100 (atCap 100) 10 0 1200 (linPath 137000 (-14) 1200), "")]
  let revRows := [(500, 130), (1000, 130), (2000, 130), (1000, 1000)].map fun (n, back) =>
    (mk s!"REV-L{n} back{back} $100 mm5 rate0 -2.3bp/slot for {n} slots then +{back / 10}% of the fall" 100000000 5 300 5 (fun _ => 0) 10 0 (n + 600)
      (revertPath 100000000 (-230000) n back (n + 600)) (rev := true), "")
  let g8xa := ((([(100000000, "$100"), (1370000, "$1.37")].map fun (p, pn) => ([2, 4, 20, 100].map fun mm => ([100, 5].map fun cap =>
      ([(-1 : Int), 1].map fun sg => ([2500, 4500, 9000, 18000].map fun n0 =>
        (mk s!"G8X {pn} mm{mm} cap{cap} {if sg < 0 then "fall" else "rise"} {mm / 2}bp/slot T={if mm ≥ 20 then n0 / 10 else n0}" p mm 1500 cap (atCap cap) 10 0
          (if mm ≥ 20 then n0 / 10 else n0) (trendPath p (sg * ((mm / 2 : Nat) : Int) * 100000) (if mm ≥ 20 then n0 / 10 else n0)), ""))))))))
  let g8x := g8xa.flatten.flatten.flatten.flatten
  -- SELF-ATTACK r10 rows (prefix "SA"): sources moving at most fF/2 per slot in the far scope (the r10 FARB premise; FARB is deleted, the rows stay)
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
  -- fix round 11 (council r11 #1, PROD-021): the seats' FARB counter-example source, kept as INFO rows (prefix "FALL"): each slot the
  -- source falls ⌊fF(mark)/2⌋ at the relay's mark (adaptive), funding at the cap. Attacker: 3000 slots at mm5 / mm7 ($100) and mm9
  -- ($123.456789); Risk (LEN): $100 mm5 / mm7 / mm9 falling 1000-8000 slots, then 200 flat. No lag bound is asserted on them; every other
  -- assertion of `new` applies, and `main` prints relay vs Core alone (the FALL summary).
  let fallA := [(100000000, 5), (100000000, 7), (123456789, 9)].map fun (p, mm) =>
    (mk s!"FALL atk p{p} mm{mm} cap100 rate=cap fall fF(mark)/2 T=3000" p mm 1500 100 (atCap 100) 10 0 3000 (Array.replicate 3000 p)
      (adapt := true) (adaptN := 3000), "")
  let fallR := ([5, 7, 9].map fun mm => [1000, 2000, 4000, 8000].map fun n =>
    (mk s!"FALL len p100000000 mm{mm} cap100 rate=cap fall fF(mark)/2 n={n} then 200 flat" 100000000 mm 1500 100 (atCap 100) 10 0 (n + 200)
      (Array.replicate (n + 200) 100000000) (adapt := true) (adaptN := n), "")).flatten
  tolyRows ++ cornerRows ++ ewmaRows ++ fastRows ++ fundRows ++ r8Rows ++ r9Rows ++ sweep ++ atkRows ++ ctrlRows ++ zzRows ++ tinyRows ++
    linRows ++ revRows ++ g8x ++ saRows ++ fallA ++ fallR

/-- fix round 10 / 11: the r10claim rows (named): ATK (the 40 rows with maxMove 3-11; the 8 maxMove 100 rows are not counter-examples), CTRL 4,
    ZZ 6, TINY 4, LIN 2, REV-L 4, FAR-EDGE v14 1 = 61 rows. Each must break an r10 statement. -/
def r10named (s : FundingSim.Scn) : Bool :=
  ["ATK ", "CTRL ", "ZZ ", "TINY ", "LIN ", "REV-L", "FAR-EDGE LIN p137000 mm2 v14 "].any (fun pre => s.name.startsWith pre) && !s.name.startsWith "ATK mm100"

def r10claimRun (quick : Bool) : IO Nat := do
  let mut miss := 0
  let mut n := 0
  for (s, _) in scenarios quick do
    if !r10named s then continue
    let (_, r) := FundingSim.check s false true
    n := n + 1
    IO.println s!"{if r.ok then "FAIL" else "ok  "} R10CLAIM {r.line.drop 5}{if r.ok then " [R10 STATEMENT NOT BROKEN]" else " [r10 statement breaks, as named]"}"
    if r.ok then miss := miss + 1
  IO.println s!"{if miss == 0 then "ok  " else "FAIL"} FUNDING SIM (r10 statements on the round-10 rows): {n - miss} of {n} rows break them{if miss == 0 then "" else s!", {miss} do not"}"
  return miss

def main (args : List String) : IO UInt32 := do
  let which := args.headD "both"
  let quick := args.contains "quick"
  let mut bad := 0
  let mut redMiss := 0
  let mut g8 : Array (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := #[]
  let only := (args.find? (·.startsWith "only=")).map (·.drop 5)
  -- `r10claim`: only the r10claim rows (fix round 11: `both` runs them too, so CI does)
  if which == "r10claim" then
    let miss ← r10claimRun true
    return (if miss == 0 then 0 else 1)
  let mut g8x : Array (String × Nat × Nat × Bool) := #[]
  let mut fall : Array String := #[]
  let mut fallPw := true      -- relay lag ≤ Core-alone lag at EVERY slot of every FALL row
  let mut fallMax := true     -- relay's largest lag ≤ Core alone's largest lag on every FALL row
  -- per-oracle coverage over the `new` rows: rows where it was active, active slots, total slots
  let mut cov : Array (String × Nat × Nat) := #[("T1R", 0, 0), ("T1S", 0, 0), ("T1H", 0, 0), ("T1H-C", 0, 0)]
  let mut nRows := 0
  let mut nSlots := 0
  for (s, red) in scenarios quick do
    if let some pre := only then
      if !s.name.startsWith pre then continue
    if which == "new" || which == "both" then
      let (st, r) := FundingSim.check s false
      IO.println r.line
      if !r.ok then bad := bad + 1
      nRows := nRows + 1
      nSlots := nSlots + s.slots
      let ns := [st.t1rN, st.t1sN, st.t1hN, st.t1hcN]
      cov := (cov.zip ns.toArray).map fun ((nm, rr, sl), k) => (nm, rr + (if k > 0 then 1 else 0), sl + k)
      if s.name.startsWith "G8-T" then g8 := g8.push (s.slots, st.paid, st.cPaid, st.k2Paid, st.accr / FundingSim.DEN, st.lagBpMax, st.cSrcBpMax)
      if s.name.startsWith "G8X " then g8x := g8x.push (s!"{s.name}: relay {st.paid}/{st.accr / FundingSim.DEN} Core alone {st.cPaid} dropped {st.dropped} carryW {st.c / FundingSim.DEN}", st.paid, st.cPaid, r.ok)
      if s.name.startsWith "FALL " then
        let T := max s.slots 1
        fall := fall.push s!"{s.name}: relay lag<= {st.lagMax} atoms ({st.lagBpMax / 100}.{st.lagBpMax % 100 / 10}bp) avg {st.rLagSum / T / 100}.{st.rLagSum / T % 100 / 10}bp; Core alone lag<= {st.cLagMax} atoms avg {st.cLagSum / T / 100}.{st.cLagSum / T % 100 / 10}bp; relay further than Core alone on {st.gtCore}/{T} slots{if st.gtCore > 0 then s!" (first t={st.gtCoreAt})" else ""}"
        if st.gtCore > 0 then fallPw := false
        if st.lagMax > st.cLagMax then fallMax := false
    if which == "r9" || which == "both" then
      -- RED expectation: the r9 head (1269e52b) shows the named failure (the same assertion the new code passes)
      let (st, r) := FundingSim.check s true
      let shows := match red with
        | "TRACK-H" => st.t1hM > 0
        | "FAR-HOLD" => st.farHold > 0
        | "HZN" => st.hzOver > 0
        | "NOOP" => st.noopLand > 0
        | "ZEROPAY" => st.zeroPayLand > 0
        | "CAP0WAIT" => st.noopWaitCap0 > 0
        | "LOSS>1" => st.maxGrow > 1
        | _ => true
      -- fix round 11 (council r11 #2): an r9 line never reads `ok` (it may print a positive T1H margin): `RED ` when the expected failure
      -- shows, `r9  ` otherwise (a report: only conservation / the exact bound are asserted on the r9 head), `FAIL` if those fail
      let ln := if r.line.startsWith "ok  " then (if red != "" && shows then "RED " else "r9  ") ++ (r.line.drop 4).toString else r.line
      IO.println s!"{ln}{if red == "" then "" else if shows then s!" [RED as expected: {red}]" else s!" [RED MISSING: {red}]"}"
      if !shows then redMiss := redMiss + 1
  -- fix round 9 (council r9 #2): G8 at Core's speed limit (named rows G8-T*): the relay's units paid are the same at every run length, and
  -- never below Core alone's or cadence-2's (a row fact on these 4 rows)
  if g8.size > 0 then
    let p0 := g8[0]!.2.1
    let lump := g8.all (fun e => e.2.1 == p0)
    let ge := g8.all (fun e => e.2.1 ≥ e.2.2.1 && e.2.1 ≥ e.2.2.2.1)
    let rows := g8.toList.map (fun (n, p, c, k, f, lb, cb) =>
      s!"T={n}: relay {p}/{f} ({p * 1000 / max f 1 / 10}.{p * 1000 / max f 1 % 10}%) lag<= {lb / 100}.{lb % 100 / 10}bp, Core alone {c} (RAW<= {cb / 100}.{cb % 100 / 10}bp), cadence-2 {k}")
    IO.println s!"{if lump && ge then "ok  " else "FAIL"} G8 SWEEP (named rows; lump then 0 at Core's speed limit): {String.intercalate "; " rows}{if lump then "" else " NOT-A-LUMP"}{if ge then "" else " BELOW-CORE"}"
    if !(lump && ge) then bad := bad + 1
  -- fix round 10 (council r10 #4): G8X (128 named rows): the relay pays at least Core alone on every row (a row fact, no bound)
  if g8x.size > 0 then
    let ge := g8x.all (fun e => e.2.1 ≥ e.2.2.1)
    IO.println s!"{if ge then "ok  " else "FAIL"} G8X SWEEP ({g8x.size} named rows: $100 / $1.37 x mm 2/4/20/100 x cap 1% / 5 bp x fall / rise at Core's dt = 1 half clamp x 4 run lengths): relay paid >= Core alone paid on every row{if ge then "" else " BELOW-CORE"}; rows ok {(g8x.filter (·.2.2.2)).size}/{g8x.size}"
    for e in g8x do IO.println s!"  {e.1}"
    if !ge then bad := bad + 1
  -- fix round 11 (council r11 #1): the FALL rows. INFO: relay vs Core-alone lag per row. ASSERTED (a fact on these named rows, no bound):
  -- the relay's largest lag is at most Core alone's largest lag. NOT asserted: relay lag ≤ Core-alone lag at every slot (it fails on
  -- early slots of every row: the count and first slot are printed).
  if fall.size > 0 then
    IO.println s!"{if fallMax then "ok  " else "FAIL"} FALL ({fall.size} named rows, source falls fF(mark)/2 a slot): relay's largest lag <= Core alone's largest lag on every row{if fallMax then "" else " NOT-ON-EVERY-ROW"}; INFO (not asserted): relay lag <= Core-alone lag at every slot: {if fallPw then "holds on every row" else "false on some slots (see the rows)"}"
    for e in fall do IO.println s!"  {e}"
    if !fallMax then bad := bad + 1
  if nRows > 0 then
    IO.println s!"ORACLE COVERAGE ({nRows} rows, {nSlots} slots; an oracle is checked only on slots where its theorem's hypotheses have held on every slot so far):"
    for (nm, rr, sl) in cov do IO.println s!"  {nm}: active on {rr}/{nRows} rows, {sl}/{nSlots} slots"
  let mut r10miss := 0
  if which == "both" then r10miss ← r10claimRun quick
  IO.println s!"{if bad == 0 then "FUNDING SIM (new): all assertions hold" else s!"FUNDING SIM (new): {bad} scenario(s) failed"}"
  if which != "new" then IO.println s!"FUNDING SIM (r9 RED): {if redMiss == 0 then "every RED expectation met" else s!"{redMiss} RED expectation(s) missing"}"
  return (if bad == 0 && redMiss == 0 && r10miss == 0 then 0 else 1)
