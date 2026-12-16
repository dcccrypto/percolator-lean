import Companions.RiskControllerCapitalV8
open Companions.RiskController.CapitalV8

-- p0 = 100 USDC (1e8), σ = 2000: up = ⌈p0·σ/1e4⌉ = 2e7 (20%).
example : upN 100000000 2000 = 20000000 := by decide

/- A1 (funding horizon). Flat mark, maximum funding at a 10%/8h cap (Core SO: maxFundE6 = 1000·100 = 1e5, SLOTS_PER_8H = 72000):
   per 30 min (4500 slots) f = p0·1e5·4500/(1e6·72000) = 625000 = 0.625% of p0. Funding in ONE direction, one `upd` per 30 min. -/
example : 100000000 * (100000 * 4500) / (1000000 * 72000) = 625000 := by decide

-- 32 half-hours = 16 h: K at −20.000%: still inside the band (hb holds).
example : Path.inBand 100000000 20000000 (Path.lock (-296000000) 100000000)
    (List.replicate 32 (Path.Ev.upd 100000000 (-625000))) := by
  simp [List.replicate, Path.inBand, Path.step, Path.lock]

-- 33 half-hours = 16.5 h (< "about 17 hours" of EXIT_WINDOW_TEXT): K at −20.625%: hb FAILS, the promise no longer applies.
example : ¬ Path.inBand 100000000 20000000 (Path.lock (-296000000) 100000000)
    (List.replicate 33 (Path.Ev.upd 100000000 (-625000))) := by
  simp [List.replicate, Path.inBand, Path.step, Path.lock]

/- A2 (label "Core's K"). Core applySidePay (SO:151-167) moves the LOSING side's kSide by ⌈oiL·Δ·K_SCALE/rL⌉ per raw unit.
   On an ADL'd side (oi = raw/2), a net update Δ = 40% of p0 (mark + funding) moves Core's kSide by only 20%·p0·K_SCALE. -/
def loserDk (oiL rL delta : Nat) : Nat := (oiL * (delta * 10000) + rL - 1) / rL
example : loserDk 500 1000 40000000 = 20000000 * 10000 := by decide
-- ...so "Core's K within ±20%" holds, while the model's k (mark + funding per EFFECTIVE unit, the one window_path needs) is at +40%:
example : ¬ Path.inBand 100000000 20000000 (Path.lock (-296000000) 100000000) [Path.Ev.upd 100000000 40000000] := by
  simp [Path.inBand, Path.step, Path.lock]

/- A3 (anchor "within 20% of its value"). Core's K is biased by K_ZERO = 2^62 and scaled by K_SCALE: 20% of the stored K0 is
   ≈ 9.2e17, i.e. 4.6e6× the proved band in K units (20%·p0·K_SCALE = 2e11). -/
example : (4611686018427387904 / 5) / (20000000 * 10000) = 4611686 := by decide
