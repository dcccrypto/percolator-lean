# RESULT lean-risk-v8f (O-LEAN-MIGRATE), 16 Dec 2026

**Outcome: DONE. SetDials can no longer break the window. A σ raise is now a lock check at the new σ (1035), and a lowering
is safe by a new kernel-checked lemma (`CapitalV8.lock_lowered`). The council r13 attacker's sigma-raise scenario is a named
row: RED on 9caf1d01, GREEN on the new ELF dddc00ba. Three guard mutants are killed by named rows. All window text in
companions/ now matches the spec. CI rc-v8 green on code head 164cf84f (push 49852733520, pull_request 49852765404; CI rebuilt dddc00ba == pin).**

VETO-CLASS: none at r13 (FAIL 7.0, no veto). Finding 1 (MED PROP, a real code gap) is fixed in code: an ELF change, the first since v8b.
Findings 2-6 are fixed in text, and the NOTE items in the spec.

## What changed
Code (logs/code-diff.log: comments stripped, the only runtime change is this block):
- `handleSetDials` (RC.lean): after `padOk`, if `oldPad < pad`:
  - require `n >= 6`, else 1035;
  - take `[lp, rxL, rxS]` (`requireNonDup`, `checkLp`, `checkRx`);
  - store the new σ and require `lpCovers` at it (1035).
  A lowering or the same σ is unchanged: no accounts, no check.
- `CapitalV8`: `upN_mono_sigma`, `pSigN_mono_sigma`, `imMaxN_mono_p`, `lossN_mono_sigma`, `stressReqN_mono_sigma`, and
  `lock_lowered` (hlock at σ and σ' ≤ σ give hlock at σ'). There were 10 pre-existing lint warnings (unused simp args, `_hU` / `_hD`);
  they are removed, so `lake build --wfail` passes.
- `client/risk.ts` `setDials`: an optional `lock: { lpPortfolio, rxLong, rxShort }` (read-only metas).
- ELF: build/risk_controller.so **dddc00ba478079628575ec5b4c6fb66a1b2bae2663b06630589a7dc4b7cfdee4**, 97,024 B, 4 stages
  CERTIFIED. It was rebuilt after the last docstring edit, with the same hash (logs/elf-v8f.log, logs/elf-v8f-final.log). It is pinned in
  ci/risk-elf-hashes.txt and e2e/risk-elf.sha256.

Product call (lane): an uncovered raise is refused rather than deferred. Deferring needs a new cfg field (an ABI and
version change of the 552 B cfg), and it would let `padBps` and the window σ disagree in between. A risk authority that
wants to tighten while the LP is thin can use λ / utilMax, or ask the LP to deposit first. Before both receivers exist, a raise is refused
1021 (no RC position can exist then; set σ at InitRisk).

## New rows (e2e/v8/risk-fund-e2e.ts, sections SD / SDC; R9S book W 300, L* 304, locked at σ 2000: settled $7,916.13 vs lock $7,916.00; at σ 3000 the lock is $11,109.00)
| row | what | 9caf1d01 (RED) | dddc00ba (GREEN) |
|---|---|---|---|
| SD.4 | SetDials at the same σ 2000, no accounts | lands | lands |
| SD.5 | raise to 3000 with [lp, rxL, rxS], LP covers only 2000 | **LANDS (FAIL)** | refused 1035 |
| SD.6 | raise to 3000, no accounts | **LANDS (FAIL)** | refused 1035 |
| SD.6b | σ after SD.4-6 | **3000 (FAIL)** | 2000 |
| SD.7-8 | mark +25%, alice's exit refused 108; the refusal is outside the stored σ's band (hp false) | **σ 3000: band top 130, refusal INSIDE it (FAIL): the r13 gap on the ELF** | σ 2000: band top 120, outside |
| SDC.5 | raise with RX_L in the LP slot | **LANDS (FAIL)** | refused 1021 |
| SDC.6 | raise, no accounts, LP topped up to cover 3000 | **LANDS (FAIL)** | refused 1035 |
| SDC.7 / 7b | covered raise with accounts: lands, σ 3000, settled ≥ lock(3000) (an anchor) | lands | lands |
| SDC.8 / 8b | lowered to 2000, no accounts: lands; lock(2000) ≤ lock(3000) ≤ settled (`lock_lowered` instance) | lands | lands |

Mutants (make-variants-risk-v8.sh; test-only ELFs, local simnet), each killed by a named row:
- Rc8DialsNoLock (no check): 6 FAIL (SD.5, SD.6, SD.6b, SD.8, SDC.5, SDC.6; ELF b4956c01);
- Rc8DialsOldPad (checked at the OLD σ): 4 FAIL (SD.5 lands at the old σ, then SD.6 / SD.6b / SD.8; ELF 9994884b);
- Rc8DialsLe (`<=`: the same σ needs accounts): 1 FAIL (SD.4 refused 1035; ELF 575e8a20).
Logs: logs/v8f-sd-{red,mNoLock,mOldPad,mLe}.log (final, bound to the frozen tree).

## Text (council r13 #2-#6 and NOTE)
- (2) e2e/v8/risk-fund-e2e.ts:
  - the header no longer states a promise. It says which binders the rows test, and that FUND23 is NOT inside the risk
    window (`hbook` false);
  - FUND22 / FUND23 comments and labels: "`hb` false: outside the risk window" / "`hb` holds; `hbook` false: not inside the
    risk window, ELF evidence only". The FUND23 trough and exit labels print this in the log (v8f fund log);
  - "window edge" → "band edge" / "refusal edge"; "the window starts here" → "the anchor"; `HF*.6.window` →
    `HF*.6.band-hb-hp`.
  Also: risk-main-v8.ts ("no-gift window" → "band σ"), risk-v8-e2e.ts ("guaranteed 9.51% window" → v8-era band; "window edge"
  → "refusal edge"), sa4 / sa5 labels (marked as old wording or a wrong re-anchoring), and the v7 suite's WN4 label. Full RC-scope grep:
  logs/grep-window.txt. Hits outside the RC scope (btranche, feedrelay, launcher, custody) are unrelated windows.
- (3) Docstrings: `stressReq` now points to `CapitalV8.stressReqN` and to spec §2.11 only. `lpCovers` states the v8b lock
  (stressReq on W and L* at σ = padBps), lists its callers including the SetDials raise, and no longer states hpost or hUa / hDa as
  fact. The in-body comment says those premises are not checked.
- (4) hbook, stated exactly, in the spec row, the `window_path` docstring, PAD_MIN and the risk-exit.ts header:
  `1e6·E0 ≤ 1e6·(E1 + feesPrev) + loss`, with `loss` the MODEL's exact, unrounded Σ s·ΔK. Core ceils each LP loss-settle
  (K:806-809), so the real drop exceeds it by < 1 atom per settle. With E0 = the settled equity at the lock, hbook is false
  by those atoms, and the theorem still applies with E0 lowered by them where hlock holds there.
- (5) CLAIMS C1: PROVEN for a same-side hand-off with post ≤ W. Cases 0 / 1 use `route_of_case`. Case 4 is only ∃ q2, with q2
  tied to the runtime by grids, so it is TESTED. C10 now states `split_topup_ok`'s `he` / `hE`; that the runtime reaches hE is
  TESTED. New rows C16 (σ guard) and C17 (accounts).
- (6) risk-exit.ts header: "offers wait / P2P / wind-down" → the client builds the wind-down route only once the oracle is stale.
- NOTE: the spec says the risk window is per exit (`hp`, `hfees` and `hpost` depend on the exit), and the `window_path` line cite is
  now 576-585.
- Spec §2.11 v8f (lane spec-2.11.md):
  - the Lock paragraph and the gated-action list name the SetDials raise;
  - **the σ row** (who sets σ, and why `hlock` survives each change);
  - **"The anchor" names SetDials** (a raise is an anchor; a lowering or the same σ is not);
  - SD / SDC under measured rows;
  - the evidence section now gives the new ELF.
  The quote equals the source, with all 11 binders (logs/check-quote.log).

## PRE-COUNCIL CHECKLIST
1. REASSESSMENT.md (4 headings), written before any edit: DONE.
2. Code gap fixed: a σ raise is a lock check, and a lowering is safe by `lock_lowered`. DONE.
3. Attacker scenario as named rows, RED on 9caf1d01 and GREEN on dddc00ba: SD.5 / SD.6 / SD.6b / SD.8 (+ SDC.5 / SDC.6). DONE: 9caf1d01 28 ok / 6 FAIL (logs/v8f-sd-red.log); dddc00ba all SD / SDC GREEN inside the final FUND log.
4. Mutants of the new guard, each killed by a named row (NoLock, OldPad, Le). DONE: NoLock 6 FAIL, OldPad 4 FAIL, Le 1 FAIL (logs/v8f-sd-m*.log, each bound start == end to the frozen test and client).
5. `lake build --wfail` of the 7 RC modules: EXIT 0 (logs/build-wfail-v8f.log). DONE.
6. Axioms: 223 RC theorems, standard only, with `stressReqN_mono_sigma` and `lock_lowered` named in ci/axioms-risk.sh
   (logs/axioms-v8f.log). DONE.
7. Proof-killed mutants OK (logs/mutants-proof-v8f.log) and grids OK (logs/grids-v8f.log), locally. DONE.
8. RC ELF rebuilt (4 CERTIFIED), certified == the pin (logs/check-elf-v8f.log), and pinned in both files. DONE.
9. Regressions on dddc00ba, bound start == end to the frozen tree (logs/frozen-hashes.txt): DONE: FUND 111/0 (FUND20-23, HF1/HFC, SD/SDC), exits 199/0, main 74/0, ADL 24/0, sa2 28/0 (logs/v8f-*-dddc00ba.log, each EXIT 0); each log binds 12 pins, start == end, == logs/frozen-hashes.txt (test 7e940f06…, risk.ts 5067a35a…, risk-exit.ts 1679472c…).
10. Window text in sync: the RC-scope grep (logs/grep-window.txt), the spec, the docstrings and the client. DONE.
11. SELF-ATTACK.md (A1.1-A1.8, P1-P7 on the new guard): DONE, residuals R1-R3 stated.
12. CI rc-v8: success on code head 164cf84f (push 49852733520, pull_request 49852765404; 223 axioms OK, proof mutants OK, grids OK, 4 CERTIFIED, dddc00ba == pin). Evidence head: see the lane RESULT.md (the PR copy predates that run).
13. PR #3 stays held (auto-merge.deny: hold:khubair). Nothing merged.

## Residuals (stated, not claimed)
- The `lpCovers` wrapper is TESTED, not proved, at every anchor (unchanged).
- Case 3 inside the risk window is ARGUED + TESTED, not a theorem. The case-5 top-up has no proved bound (unchanged from v8e).
- e2e/risk-exits-e2e.ts PF6 (v7 suite, not run on v8) raises σ with no accounts. v8f would refuse it, and the file is left unchanged.

## Needs Khubair
- No new decisions. The v8e items remain open: accept the 3 PROD-022 wording deviations (recommendation: accept), and
  queue option (i) for a later ELF change. v8f is that later change, but it covers σ only. The lock check on hand-offs above
  the band (`hfees`) and the stored anchor are still queued; recommendation: do them in a separate lane after this council.
