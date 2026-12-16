# RiskController v8b: reassessment (lane lean-risk-v8b, after council lean-risk-r10c FAIL 7.29, no veto)
Written 16 Dec 2026 before any code change. Inputs: ~/audit2/council/lean-risk-r10c/RESULT.md, the r10c verdict and seat
evidence (seats/risk-evidence/derivations.txt), prior lane ~/leanmig/lanes/lean-risk-v8 (DESIGN.md, RESULT.md, ROOTCAUSE.md),
owner decision PROD-016, Core a653dcf source (Kernels.lean, TradeAndLiqOps.lean, VaultOps.lean).

## Why the previous rounds failed
- **r5-r9: lock classes.** The dust lock (r5-r7) was Core's and was fixed by Toly's #192. The window that outsiders could shape
  (r8/r9, v7b books) was ours and was removed by the v8 single LP.
- **r10c (FAIL 7.29, no veto, no funds lost): two kinds of gap.**
  1. *The claim was worded beyond what was proven (G2, all 4 seats).* `solo_exit_v8` has no capital, oracle, record or
     receiver-gate fields, yet the goal, spec:428 and DESIGN.md:76 said "with capital hypotheses". No per-case landing table existed.
  2. *The past-window cost was understated (Risk).* The window itself was correct (9.51% at pad 1000; it held on the binding short
     side by the convener's R9S run). What was wrong was the text "No funds are lost / until anyone deposits". Past the window, the
     last same-side holder's hand-off needs a deposit sized by the **LP's** leg, which becomes LP-owner equity: 5,635 USDC against
     a 115 USDC notional at +15%. Owner decision PROD-016 now rules that out: no holder may need to deposit more than her own
     position's IM.
- **Smaller items:** the client `rxTopUp` dropped receiver debt (liveness); lpAuth could withdraw holder top-ups after a Drain;
  the Refine theorems are one-directional and this was not said exactly; no shipped short-side window row; stale-plan rows were
  info-only.

## Implementation vs infrastructure failure
- **Infrastructure (Toly Core a653dcf, unchanged under TECH-025). These facts bound every design:**
  - A hand-off buyer must pass full portfolio IM after paying the fee (K:1102-1112; 107/108).
  - Withdrawal needs `capital + lockedMm − amount ≥ totalIm` (VaultOps:94-96). Capital cannot leave a portfolio below IM.
  - IM is per portfolio and subadditive with its ceilings and minMm floor, so splitting capital across portfolios never lowers the total requirement.
  - Liquidation of a solvent portfolio (mode 1, TL:340-360) is a takeover by a third party with IM. Mode 0 needs a shortfall (bankruptcy) and runs ADL on the opposite side, or WINDDOWN (TL:362-380).
  - So the r10c past-window deposit is not a bug in Core. It follows from per-portfolio IM: once the LP's equity is below IM(its leg + hers) at the current mark, only new capital lands a same-side hand-off.
- **Implementation (ours):**
  - (a) The lock's size was a dial (pad 1000 ⇒ 9.51%). The owner now wants ≥ 20%.
  - (b) We wrote claims beyond the theorems (G2).
  - (c) The client sizing ignored debt.
  - (d) Holder-funded receiver equity was not separated from lpAuth's.
  - (e) Evidence rows were missing on the binding side.

## Unresolved requirements (what this lane must close, and what it can prove impossible)
1. **≥ 20% no-gift window at the max leverage the RC admits (PROD-016).**
   - *Achievable.* Replace the flat pad by a **stress lock** on every gated action (opens, uncovered fills, LpWithdraw, Drain; never an exit). The lock is the LP's settled equity ≥ Core buyer IM (ADL-dust bound, minMm floor) + fee on W at the stressed mark p₀(1+σ), plus the mark-to-market loss W·p₀·σ, with σ ≥ 2000 bps.
   - Then every same-side hand-off into the LP lands while (price total variation + funding + rounding) since the last gated action is ≤ σ, on either side. Opposite-side mode-1 exits land to ≈ 26.1%, when the LP's settle turns bankrupt.
   - *Cost, exact.* LP exposure ≤ C/(σ + (1+σ)(im+fee)) = **3.83× capital** at im 5% / fee 0.1%. Today it is 6.62× (pad 1000). The λ dial allows 10×.
     - Trader leverage (tiers, dynamic IMR, ratchet, LevGuard) is unchanged.
     - Every λ ≤ 3.83× is unchanged, including v2.2's default 1× and its depth tiers 1/1/2/3×.
     - λ in (3.83×, 10×] is capped by the lock, as λ in (6.62×, 10×] already was at pad 1000; r10c held PROD-004 kept at that point.
   - *Impossible:* ≥ 20% at a true 10× LP. There W·p₀ = 10·C, so the LP is insolvent at a 10% move and no design without outside capital gives a same-side exit past it. Achievable at 10×: 4.66% (IM-bound) and 10% (solvency).
   - My call: the stress lock is a tighten-only overlay of the same kind as the existing lock and LevGuard, so PROD-004 holds. Flagged to Khubair, non-blocking.
2. **A defined path beyond the window that needs no gift.**
   - To be proven here: no reallocation of RC capital (LP ↔ receivers ↔ a reserve portfolio, by any keeper) lands a same-side exit that the LP could not take itself. This is Core IM subadditivity plus the withdraw rule.
   - Core liquidation of the LP doesn't give same-side holders an exit:
     - At ≈ 23% the LP's MM fails. A takeover by a third party moves the LP's leg away, which strands the opposite holders.
     - At ≈ 26% the LP is bankrupt. Mode-0 ADL scales the opposite side down and leaves the LP flat with about 0 equity.
     - The same-side holder still needs a buyer with IM(q) + fee.
     - Only a Core WINDDOWN (buffer exhausted / ADL floor) frees everyone without capital, and the RC can't trigger it.
   - So the brief's suggested paths (Core liquidation/ADL of the LP; keeper recapitalisation from LP capital) can't be made gift-free in Core as written.
   - The PROD-016-compatible path is a **Park**: the holder hands her whole leg into her side's receiver after posting ≤ IM(q) + fee(q) of her own, as a refundable claim senior to lpAuth.
     - Its residual is real: until a Drain the parked leg's further loss falls on the claims, and claims are impaired if the LP never recovers.
     - That is a new money mechanism with its own residual. I'll state it exactly with numbers and **stop for Khubair's decision** on it, not build it unasked.
3. **G2.** State `solo_exit_v8` exactly as a theorem **without** capital. Add a separate kernel-checked capital layer:
   - the window theorem for LP-buyer steps;
   - the receiver gate for Split steps;
   - a per-case 0-5 landing table (capital, oracle freshness, record coverage, receiver gate, holder settle).
   Fix spec §2.10 (":428") and DESIGN wording.
4. **rxTopUp debt** (client): include the receiver's settle debt.
5. **Holder top-ups not withdrawable by lpAuth**: cfg tracks holder-funded receiver equity; LpWithdraw from a receiver keeps it.
6. **Refine**: state the one-directional refinement exactly (runtime `.ok` ⇒ value = model; model ⇒ runtime `.ok` is grid-tested only), including V8Link case 4 `∃ q2`.
7. **Rows**: a shipped short-side window-edge row, long-side rows at the new edge, and the stale-plan rows RXF.3/DRF.3 as asserted rows.

## Why this attempt materially addresses them
| r10c finding / owner ask | this lane | evidence planned |
|---|---|---|
| PROD-016: past-window gift 49× notional | stress lock σ ≥ 20%: no deposit at all inside 20% on either side; past it, exact statement plus a decision on Park | window theorem (Lean, kernel); e2e short +19% lands / past edge 107 on head, RED on 450063d1; long side the same |
| #2 cost understated | user story with the exact deposit past the window, and the impossibility theorem for gift-free RC-internal paths | Lean `realloc_no_gain`; derivations |
| #1 G2 | theorem without capital stated exactly; capital layer separate; per-case table | spec/DESIGN diffs; new Lean file |
| #3 rxTopUp debt | client adds debt; row with a receiver in debt | client row RED on old client, GREEN at head |
| #4 top-ups to lpAuth | rxHeld per side; LpWithdraw keeps it | e2e row RED on 450063d1 (withdraw lands), GREEN 1037 |
| #5 Refine one-directional | exact statement (no new proof claim) | spec §2.10, RESULT |
| #6 no short-side row | shipped rows at both edges | e2e |
| #7 info-only rows | asserted codes | e2e |
