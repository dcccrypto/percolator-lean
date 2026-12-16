# RESULT lean-risk-v8c (O-LEAN-MIGRATE), 16 Dec 2026

**Outcome: DONE. PROD-018 (option b) is built with no money-path change. The exit promise is now the funding-inclusive statement,
it is proved over K (price + funding), and the FUND rows are GREEN on the unchanged ELF 9caf1d01.**

Promise (user terms): while, since the last landed lock check (an open or uncovered fill through the RC, an LP withdrawal from
the LP's own account, a Drain of case 0/4), the mark stays within ±20% of the lock mark AND the price move against the LP plus the
net funding the LP side has paid stays within 20%, every same-side holder exits in one transaction with no deposit, on any path
and in any exit order. A case-3 or qty-0 Drain and a receiver withdrawal do not restart the window (self-attack r5 A3-RANCH).
Beyond the window: wait / P2P / wind-down (Park not built). LP own-leverage cap: 3.83× at σ 20% (3.18× at 25%).

VETO-CLASS: none open. A3 window class: r4 A3-FUND closed by restatement (PROD-018) and proof; r5 A3-RANCH (the anchor wording:
non-checking Drains / receiver withdrawals do not re-arm) BROKE the text, not the theorem, and is fixed in the text (no ELF change).

- Code: local companions risk-v8 **695ecb5f** (01a9f27e = proof, rows, docs; 695ecb5f = r5 anchor wording + RANCH rows; on 39b2d630), synced into plean feat/rc-v8 companions/ at the commit that adds this file.
  PR #3 stays held (auto-merge.deny: hold:khubair). Core a653dcf unchanged. Not synced to feat/companions-1216.
- **ELF unchanged: 9caf1d01bafb37960a890ccd332718dbad89c31f422338f25be3294b2e199f37, 95,312 B.** Rebuilt after the docstring edits:
  4 stages CERTIFIED, same hash (logs/ci-local-1.log). The changes in RiskController.lean are docstrings only.
- CI rc-v8: recorded in the lane RESULT.md (~/leanmig/lanes/lean-risk-v8c) after the push.

## What changed
- Lean (Companions/RiskControllerCapitalV8.lean):
  - `Path.Ev` gained `fund f` (K moves by f, the mark stays) and `upd p f` (one Core UpdateOracle: the mark moves to p and K moves by
    the price step + f in ONE step, as Core nets them in one `applySidePay`, SO:235-249). `PS` gained `k` (K in price units, k = p0 at
    the lock). Every K step charges the leg `s·(k − k')`, which is Core's settle rule.
  - `inBand` is now on K after every event. `path_drain`, `inv_run` and `window_path` carry through all four events.
    K is the drained quantity.
  - New: `Path.k_sub_p` (K − p0 = (mark − p0) + Σ funding), `band_20pct` (a 20% price + funding move is inside the σ = 2000 band),
    `fund_edge_instance` (all `window_path` hypotheses hold at the FUND edge: mark +10%, funding 10%, K +20%, the hand-off lands),
    `upd_net_instance` (funding to +20%, then one netted update of mark +5% / funding −5%: Core's K never leaves the band, while a
    px-then-fund model would have passed through +25%. It lands).
  - ci/axioms-risk.sh: **217 RC theorems, standard axioms only** (was 212). The new names are listed explicitly. Kernel time ~2 s.
- Docs: RC `PAD_MIN` and `stressReq` docstrings; client risk.ts (σ, stressReq) and risk-exit.ts header + **`EXIT_WINDOW_TEXT`**
  (the user-doc paragraph); spec §2.11 (lane spec-2.11.md → plean companions/logs/v8c/): the K model, the window, the FUND rows,
  and "beyond the window: wait / P2P / wind-down" (no Park, no funding-horizon dial).
- Test: e2e/v8/risk-fund-e2e.ts (helpers from sa4; `send` retries only "Blockhash not found" after a clock warp, never a program error).

## FUND rows (R9S book on a funding market, cap 10%/8h; each update: mark +0.1% + maximum adverse funding = the whole remaining maxMove budget)
| row | updates | mark | K move (price + funding) | result |
|---|---|---|---|---|
| FUND20 | 95 | +9.96% | **+19.92%** | alice and bo both exit, case 0, no deposit (FUND20.5/6/7) |
| FUND21 | 102 | +10.73% | **+21.46%** | alice refused **107** (FUND21.5) |
- FUND*.4b: the LP's settled-equity drop = 296 × the K move **to the atom** (5,896.700656 / 6,353.746264). Core charges price and funding
  through K exactly as the model does.
- Calibration (Lean, Core integer rules, scratch/FundWalk.lean): lands through 100 updates (K +21.02%), first refusal at 101 (+21.24%).
- Teeth: FUND20 on mutant Rc8NoStressLoss (lock without the loss term, ELF e84fdafd): FUND20.5/6 refused 107, i.e. KILLED
  (logs/fund-mut-nostressloss.log).

## User stories
- Alice and Bo are each short 2 at $100 through the RC. An outsider leaves the LP short 296 (W 300, L* 304), and the LP sits at its lock
  of $7,916. On a funding market the price drifts up 9.96% while shorts pay the maximum funding (another 9.96%), so K is +19.92%.
  The LP has $2,019.43. Alice's hand-off needs about $1,638.6 and lands; then Bo's lands. Neither deposits anything.
- Same book, 102 updates: the mark is only +10.73%, but price + funding is +21.46%, past the promise. Alice is refused 107. Her
  options: wait, close P2P, or (stale oracle) wind down. Funding alone (no price move) uses up the band at about 21.7% accrued:
  about 7 days at a 1%/8h cap, about 17 h at 10%/8h. A full day of maximum funding at 1%/8h uses about 3 (at most 3.6) of the 20 points.
- Attacker cost: none beyond the R9S shaping (≈ 0.3% of notional). Funding is set by the oracle authority/adapter, not an outsider.

## PRE-COUNCIL CHECKLIST
1. **Findings.** r4 A3-FUND → restated (PROD-018) and proved (`window_path` over K), GREEN rows FUND20/21. The false "covers funding"
   docstrings were already corrected in v8b; they now state the K promise. No v8b finding dropped (v8b FINDINGS-DISPOSITION unchanged).
2. **Fail-first.** No runtime fix in this lane (the ELF is unchanged by design), so there is no "fails on original" pair for a code fix.
   The row's discrimination is shown instead by the mutant: FUND20 passes on 9caf1d01 and fails (107) on Rc8NoStressLoss.
   FUND21 asserts the refusal just outside the band (exact code 107).
3. **Regressions (ELF 9caf1d01):** exits 194/0, main 74/0, ADL 24/0 (logs/v8c-*-9caf1d01.log; same counts as v8b GREEN1).
   FUND x4: fund1 29/0 (pre-text client), fund2 29/0, fund3 29/0 (01a9f27e client), fund4 29/0 (final 695ecb5f client, risk-exit.ts
   bd16fb63…). The exits/main/ADL suites ran on the 01a9f27e client; 695ecb5f changes only a string constant and comments there.
   Infra: the first fund2/fund3/main attempt hit a surfpool port clash (ws port = rpc + 1); logs kept as logs/infra-*-portclash.log.
4. **Self-attack.** SELF-ATTACK.md: v8b r3/r4 copied, plus r5 (fresh Opus, A3 only, on the FUND statement; ~/leanmig/selfattack-rcv8/r5).
   Verdict PARTIAL: the theorem HELD against netting, sign, halving, catch-up and stale oracle. The text BROKE on the anchor
   (A3-RANCH: after a no-op Drain at K +18.8%, a hand-off at K +2.8% past that Drain is refused 107; RANCH rows, sa5 23/0).
   FIXED in the text, plus two LOW wording fixes (sign for a long LP; both funding caps). A3-9 ADL ceil dust is UNRESOLVED (~0.03 atom/update).
5. **Siblings.** No new guard site. The lock sites and their mutants are unchanged from v8b (17/17 ELF mutants KILLED there).
   New: FUND20 also kills Rc8NoStressLoss.
6. **Grid.** Unchanged from v8b (PARTIAL; check-risk-grids OK in ci-local-1). Funding cadences: one cadence (1500 slots, max funding)
   tested; others not run.
7. **Core-alone baseline.** Unchanged: Core alone guarantees no window (ROOTCAUSE-v8b.md). With funding the RC's window is 20% of K.
8. **Mutants.** Proof mutants 4/4 killed (ci-local-1). ELF mutants unchanged (ELF unchanged).
9. **Claims.** CLAIMS.tsv (15 rows: PROVEN / TESTED / ASSUMED / ARGUED per claim). The residual hypotheses are unchanged: hUa, hDa,
   hbook, hfees are assumed of the runtime. hbook now includes funding in the modelled loss, so it is no longer materially false on
   funding markets; it is still literally false while LP gains are pending.
10. **Evidence binding.** Every e2e log prints the sha256 of the RC ELF, Core a79323f1…, the deps, the test file and the client.
11. **Identity.** Unchanged (v8b).
12. **Exits.** No new check on any exit path (ELF unchanged).
13. **User stories.** Above.
14. **Upstream (Toly a653dcf).** UpdateOracle funding: SO:211-249 (maxMove budget shared by price and funding, `fundCap`, netted
    `applySidePay`). Settle: K:793-820. Nothing changed in Core.
15. **Stop rule.** Not triggered: every statement was made true without an ELF change. r5 is the 3rd window-class finding, but its
    root cause is different (the anchor event, a text defect), not a drain bound.

## Residuals
- The runtime hypotheses of `window_path` (hUa, hDa, hbook, hfees) are not proved of the runtime. Per-settle / per-fee rounding is
  ≤ about 1 atom each.
- Funding uses up the band over time with no gated action. That is now part of the promise; option (c), a funding-horizon lock dial,
  is not built.
- The lock anchor (mark, K, slot of the last passing lpCovers) is not stored or emitted on chain, so a client cannot show the exact
  window start. Queued for the next ELF change (decided here; no ELF change in this lane).
- Park is not built. rxHeld only grows (A6-STRAND). A v5 cfg has no migration. The oracle notional cap near maxOi is not sized (Core).
