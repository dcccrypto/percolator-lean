# REASSESSMENT lean-risk-v8c (O-LEAN-MIGRATE), 16 Dec 2026, written before any change

Input: lane lean-risk-v8b (RESULT.md, NEEDS-KHUBAIR.md §0, ROOTCAUSE.md, SELF-ATTACK.md), self-attack r4
(~/leanmig/selfattack-rcv8/r4), decision PROD-018 = option (b): no money-path change, restate the promise over price + funding.

## Why the previous rounds failed
- The exit-window class broke three times, each time because the lock and its proof bounded a smaller drain than the one Core
  actually charges the LP between two gated actions:
  - r8#3 / r9#3 / r9 veto: the window row was not the worst case (record shaping);
  - r3 OSC: the drain was bounded by move × W, but ungated covered exits move the LP leg, so the real drain is
    max|δ| × (|s| + total variation) ≤ max|δ| × L*. Fixed in 9caf1d01 by the L* loss leg and `path_drain`;
  - r4 A3-FUND: the drain was bounded by the price move, but Core UpdateOracle moves the K index by the price step plus
    fundE6 in one `applySidePay` (SO:211-249). The model `Path.Ev` had price and leg events only, so `window_path` was exact
    for a model that left out a Core charge, and two docstrings claimed funding was covered.
- The common cause: the model of "what drains the LP" was built from the RC's view (mark, records), not from Core's settle
  rule (K). Each attack found one more term Core charges.

## Implementation vs infrastructure failure
- Implementation/specification failures: OSC (wrong drain bound) and FUND (missing drain term; false docstring claim). Both
  are model/spec gaps, not code bugs in the ELF: the runtime lock equals `stressReqN` to the atom (FUND.3 vs SA4Eval).
- Infrastructure failures (not RC results): CI exit 143 on 155558fe (runner OOM in a `simp`, fixed by `simp only`);
  r4's FUND.fatal "Blockhash not found" after `surfnet_timeTravel` at update 41 (harness). The second one matters here: the
  FUND row needs ~100 funding updates, each after a clock warp, so the harness must retry a send whose blockhash a warp
  invalidated (retry only that error, never a program error).

## Unresolved requirements
1. A window statement that is TRUE on funding markets with no money-path change: a band over K (mark plus the funding paid
   to longs per unit since the lock), together with the mark band for the IM part. PROD-018 wording: "the mark stays within
   ±20% of the lock mark AND the price move plus the adverse funding the LP side has paid since the lock stays within 20%".
2. A kernel proof: `Path.Ev` gains a funding event; `path_drain` / `window_path` carry through it with K as the drained
   quantity; standard axioms only; cheap enough for the CI runner (no heavy `simp`).
3. An e2e row on the UNCHANGED ELF 9caf1d01: R9S book, maximum adverse funding (each update spends the whole maxMove budget
   left after the price step on funding against the LP), lands just inside the combined 20%, refused 107 just outside.
4. Spec, docstrings, client text and the user-doc paragraph say the new promise exactly, including "beyond the window: wait /
   P2P / wind-down" (no Park) and the LP own-leverage cap 3.83× at σ 20%.
5. CLAIMS.tsv for every always / never / bounded claim; CI rc-v8 green on the new head; RESULT.md with VETO-CLASS and CHECKLIST;
   SELF-ATTACK copied from v8b plus a short A3-only re-attack on the FUND statement.
Still residual after this lane (stated, not fixed): `window_path`'s runtime hypotheses (hUa, hDa, hbook, hfees) are assumed of
the runtime, not proved of it; per-settle / per-fee rounding (≤ about 1 atom each); a funding-only drift can still use up the
band over time (that is now part of the promise, not a hole in it); Park not built; option (c) funding-horizon dial not built.

## Why this attempt materially addresses them
- It changes the promise to the quantity Core actually drains (K), instead of adding a fourth patch to the lock. ROOTCAUSE.md
  already showed that no finite price-only lock can cover unbounded funding, so the K band is the exact statement and needs no
  ELF change. If any statement cannot be made true on 9caf1d01, the lane stops and reports instead of changing the ELF.
- The proof change is structural: the funding event is a K-step with the same loss rule s·(k − k') as a price step, so the
  summation-by-parts invariant of `path_drain` carries over unchanged and `hbook` stops being materially false on funding
  markets (it now includes funding in the modelled loss).
- The FUND row is calibrated before it is run: the r4 Lean walk (SA4Fund.lean) matched the ELF to the atom at 40 updates, and
  predicts landing at ≤ 20% combined and the first refusal at about 21.2% combined for the half-price / half-funding path.
- The harness fault is handled explicitly (blockhash-only retry) and recorded, so an infrastructure fault is not mistaken for
  an RC result in either direction.
