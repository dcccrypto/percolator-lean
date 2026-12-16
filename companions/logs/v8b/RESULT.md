# RESULT lean-risk-v8b (O-LEAN-MIGRATE), 16 Dec 2026

**Outcome: STOPPED by the stop rule (checklist item 15). A decision from Khubair is needed (NEEDS-KHUBAIR.md §0).**

On markets with fundingCfg = 0, the 20% no-gift window is built, proved and tested at the shipped config:
- it is the one-way move the brief asked for, and it holds on any path and in any exit order;
- PROD-004 is kept, and the LP's own leverage is capped at 3.83×.

Self-attack r4 then found that the lock has no funding term (A3-FUND). With an R9S-shaped book and maximum adverse funding, the
first refusal comes at a +10.6% mark, not +20.7%. That is the 2nd BROKE in the window class (r3 OSC was the 1st, fixed), so no 3rd fix was built.
The docs and docstrings now say that funding is not covered; this is doc-only and the ELF is unchanged.

VETO-CLASS: A3 (no-gift window class: the lock bounds a smaller drain than Core charges; r3 OSC fixed, r4 FUND open)

- Code: local companions risk-v8 **1aa43cb1** (84e8d5e0 = v8b, plus doc fix and evidence). It is synced into plean feat/rc-v8 companions/
  (see the CI line in CHECKPOINT.md). PR #3 stays held. Not synced to feat/companions-1216. Core a653dcf is unchanged (TECH-025).
- **RC ELF 9caf1d01bafb37960a890ccd332718dbad89c31f422338f25be3294b2e199f37, 95,312 B.**
  - 4 certify stages CERTIFIED. It is rebuilt reproducibly to the same hash 3 times (logs/build-risk-v8b-3/-4/-5.log; -5 is after the doc-only edit).
  - Pinned in ci/risk-elf-hashes.txt and e2e/risk-elf.sha256.
  - Reviewed ELF: 450063d1. Intermediate: 3674f773, superseded by the OSC fix and kept for the OSC RED.

## The answer to the design ask (numbers at im 5%, mm 2.5%, fee 0.1%, σ = 20%)
- **Lock (opens, LP withdraws and Drains only; exits are never gated):**
  `stressReq(W, L*) = IM(W at 1.2·mark) + fee + ⌈L*·0.2·mark⌉`, where W = max(wL, wS) and L* = max(wL + aL, wS + aS).
  - That is $26.12 per unit at $100 (`lock_numbers`).
  - It caps the LP's own leverage at 3.83× (`lev_cap`; σ 25% gives 3.18×).
- **Window (PROVEN, `CapitalV8.window_path`, standard axioms; its runtime hypotheses are listed under PROP below):**
  while the mark stays within ±20% of the lock mark, every same-side hand-off exit lands with no deposit, on any path and in any order.
- **Edge (TESTED, GREEN on 9caf1d01, RED on 450063d1):**
  - short side: +20% and +20.5% land, +21% is refused 107;
  - long side: −22% lands, −23% is refused 107;
  - ±8% and ±20% two-way paths land (OSC8 / OSC20).
- **Beyond the window:** no gift-free same-side exit exists in Core (`pool_dominates`; liquidation of the LP frees no same-side holder).
  The paths are: wait, P2P, or wind-down plus ClearDeadLeg. Park (a refundable ≤ IM + fee claim) is not built; see the Khubair decision §1.
- **Funding (A3-FUND, open):** the band is consumed by price plus adverse funding. NEEDS-KHUBAIR §0 recommends (b): state the window over K, with no money-path change.

## User stories
- Alice and Bo are each short 2 at $100. An outsider leaves the LP short 296, so W = 300, L* = 304 and the lock is $7,916.
  - At +20%: the LP has $1,996 and Alice needs $1,788.24, so she lands; Bo then needs $1,800.24 and lands. Neither deposits anything.
  - At +21%: the LP has $1,700 against $1,803.14, refused 107.
  - Outsider cost: open fee, spread and P2P fee, about 0.3% of 300 notional.
- OSC: Alice is short 5. The LP is long 105 with mallory's 200 short, so the lock is $6,742.60.
  The mark goes −20%, mallory flips the LP, then the mark goes +20%. The LP has $835 against $600.60, so Alice exits with no deposit.
- r10c story: the LP is short 999 and one holder is short 1, at +15%. The LP has $11,155 against $5,750 needed, so it lands.
  Under v8 this cost the holder 5,635 USDC.
- Case 5 (|q − c| = 1): the RC tops her receiver up from her own tokens inside Split.
  The top-up is ≤ IM(j + 1 atoms) + fee + the receiver's debt: 70 atoms in TOPD.3.
  It is never refundable (A6-STRAND), so each case-5 holder loses up to about minMm (1 USDC on the test market).
- **Residual A3-FUND:** the same R9S book on a market whose funding runs at its cap against the LP. Alice is refused 107 at +10.6%.
  With funding alone (no price move) she is stranded once accrued funding reaches about 21.7%: about 17 h at 10%/8h, about 7 days at 1%/8h.
  No attacker is needed beyond the R9S shaping.

## PRE-COUNCIL CHECKLIST
1. **Findings.** FINDINGS-DISPOSITION.md: r10c #1-#7 are each FIXED, or STATED EXACTLY (#5).
   The self-attack items are in SELF-ATTACK.md. None was dropped.
2. **Fail-first.** The final test files (sha256 risk-v8-e2e ef1664c8…, main 542e8a97…, adl 667a2e51…, sa2 3f94fcea…) run against both ELFs.
   - **RED on the reviewed ELF 450063d1** (logs/red2-450063d1-*.log):
     - exits 164 ok / 30 FAIL: RXG.4/5, LOCK2b/2c/3/4, R9*.3, R9X12.5/6, R9L22.5/6, R9S20/205.5/6, OSC8.7, OSC20.5, TOPD.3/3b/5a/5;
     - main 71 / 3: I0.pad-below-20pct, I1, D2.pad-below-20pct;
     - ADL 21 / 2: ADL5.6 / 5.7;
     - sa2 27 / 3: PX, the pre-existing oracle error.
   - **RED OSC on 3674f773:** OSC8.7 / OSC20.7 refused 107 (logs/red-osc-3674f773.log).
   - **GREEN on 9caf1d01** (logs/green1-9caf1d01-*.log): exits 194 / 0, main 74 / 0, ADL 24 / 0, sa2 27 / 3 (PX only, unchanged).
   - Rows assert exact codes (1029 / 1035 / 1037 / 107 / 1023).
3. **Regressions.**
   - All earlier attack suites are in the run: sa, sa2 RXF / DRF now asserted, sa3 OSC rows folded into risk-v8-e2e, and sa4.
   - Every exit-lands row is GREEN.
   - The sa2 PX rows fail identically on all ELFs; it is a test-oracle error documented in SELF-ATTACK-r2 and not changed here.
4. **Self-attack.** SELF-ATTACK.md, from two fresh Opus/high rounds:
   - r3: BROKE A1/A3 OSC, fixed;
   - r4: BROKE A3-FUND, which hit the stop rule;
   - all other classes HELD.
5. **Siblings.** Each stress-lock guard site, with its mutant and the killing row:
   - opens / uncovered fills (`lpCovers` → 1035): Rc8NoLpLock → LOCK1, Rc8NoStress / NoStressLoss → LOCK2c, Rc8LossW → OSC8.7;
   - LpWithdraw LP (1029): Rc8NoLpwLock → LOCK3;
   - Drain (1035): Rc8DrainNoLock → DRLOCK.5;
   - receiver LpWithdraw (`rxWdOk`, 1037): Rc8NoRxWdGate → LPW.3, Rc8NoRxSWdGate → LPW.5, Rc8NoHeld → TOPD.5;
   - Split top-up: Rc8NoTopUp / NoDebt → TOPD.3, Rc8SplitNoRxGate → RXG.2;
   - pad floor: Rc8PadMin, killed by proof (ci/check-risk-mutants.sh).
6. **Grid. PARTIAL, unchanged from v8.** check-risk-grids OK: simM1 0 / 29,504 mismatches; F has 3 partial-path cases.
   - Covered: edge rows at σ 20% for both sides.
   - Not run: a ≥ 2,000-crank long run, the σ min/max × regime grid, and funding cadences.
7. **Core-alone baseline.** ROOTCAUSE.md. Core alone gives 0% guaranteed window (with or without funding).
   - Every RC residual is a strict improvement on the same scenario.
   - Top-up stranding: Core alone has no receiver, and the |q − c| = 1 lock is stuck (`witness_stuck_without_receiver`).
8. **Mutants.** 17/17 ELF mutants KILLED, each by its named row with the expected code (e2e/out/mutants-v8.txt, sha256 dd1efc08…).
   The 4 proof mutants are killed (CaseNo5, SplitJ, Flags4, PadMin).
9. **Claims.**
   - axioms-risk: "212 RC theorems, standard axioms only".
   - Every count above is from a log line.
   - The false "covers funding" claims were corrected (RC PAD_MIN / stressReq docstrings, spec §2.11).
   - `window_handoff` is noted as close to a restatement of its hypotheses. `window_path`'s runtime hypotheses (hUa, hDa, hbook, hfees) are not proved of the runtime.
     `hbook` is literally false while LP gains are pending, though the conclusion still holds (r4 PROP).
10. **Evidence binding.** Every e2e log prints the sha256 of the RC ELF, Core a79323f1…, the deps and the test file. The mutant rows print the elf / core / test sha256.
    Logs: green1 exits fd1cee3d…, main 187f36b0…, adl c3f659ed…, sa2 7d6c9b48…; red2 exits ec0ef811…, main e1bafa34…, adl 8476cefe…, sa2 d9d3555e…; red-osc 78ad3d43….
11. **Identity.** Receivers come from the cfg (`checkRx`), and InitReceiver runs once per side (1033). The top-up depositor = holderOwner (signer), with Core validating the mint, vault and token program.
    A v5 cfg is refused by its version byte, and there is no in-place migration (residual).
12. **Exits.** No new check on any exit path. The Split top-up runs only on the holder's own case-5 Split.
    Solo-exit cost: $0 for cases 0 / 1 / 3 / 4 inside the window. Case 5 costs ≤ IM(j + 1 atoms) + fee + debt (70 atoms in TOPD.3), which is never refundable.
13. **User stories.** See above, with the attacker's cost.
14. **Upstream (Toly a653dcf).**
    - buyer IM / fee checks: K:420-423 (requirePortfolioIm), K:1102-1114;
    - settle and funding: K:793-820, SO:217-249 (K moves by price plus funding within the maxMoveBps budget);
    - winner realisation: K:655-669;
    - ADL dust: computeMarginWithAdlFloor.
    The RC relies on these and does not change Core.
15. **Stop rule. TRIGGERED.**
    - r3 OSC and r4 FUND are both in the window class.
    - ROOTCAUSE.md has the analysis, the Core-alone baseline and the can-any-design-work answer: a pure price band is impossible on funding markets over unbounded time, while a K band is exact.
    - The lane stops for Khubair's decision (NEEDS-KHUBAIR.md §0).

## Residuals (all disclosed in spec §2.11 or here)
- A3-FUND: funding uses up the band. Open decision.
- Atom-level: the `hfees` buyer-fee ceiling and per-settle rounding cost at most about 1 atom per hand-off or settle.
- rxHeld only grows: lpAuth's receiver withdrawals are over-locked (LP liveness only). Holder top-ups are never refundable.
- A v5 cfg has no migration.
- The oracle notional cap near maxOi is not sized (Core).
- Park is not built.
- The λ > 3.83× flag: a non-blocking capacity note.
