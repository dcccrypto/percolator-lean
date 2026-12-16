# REASSESSMENT lean-risk-v8d (O-LEAN-MIGRATE), 16 Dec 2026, written before any change

Input: council lean-risk-r11 (lite) on percolator-lean#3 42cbd443: FAIL 6.8, 1 veto (PROP / A3, upheld as a text defect);
prior lane ~/leanmig/lanes/lean-risk-v8c; owner decision PROD-020 (the window is TWO-SIDED, exactly as window_path proves).

## Why the previous rounds failed
- r11 failed on wording, not on the ELF or the proof. `window_path` proves the guarantee only while |K − p0| <= up after every
  event (a band on both sides of the lock K). Every statement (goal, EXIT_WINDOW_TEXT client/risk-exit.ts:46-49,
  spec-2.11.md:71 and :130, RC.lean:141) promised a one-sided net bound: "the price move against the LP plus the net funding the
  LP side has paid stays within 20%". Funding paid TO the LP's side can push K below p0 − 20% (outside the proved band) while the
  one-sided text still reads "within the window"; covered hand-offs return before lpCovers (RC:1748-1750) so they do not re-anchor;
  when the mark comes back to +19% a 1-unit holder is refused 107 (needs 752 USDC vs her ~6 USDC IM). Pure-Lean, faithful, reachable.
- The v8c text was derived from the attacker's adverse-direction story (A3-FUND), not read off the theorem's hypothesis. The same
  pattern caused r5 A3-RANCH (anchor wording). Root cause of both: the statement was written from the drain intuition, then the
  theorem was checked against it, instead of the text being a transcription of the theorem's hypotheses.
- Secondary (LOW) items were left from v8c because they were not on the veto path: hfees missing from the docstring/spec
  hypothesis list, the runtime hypotheses not labelled "assumed of the runtime", the double hand-off fee ceil not in the residual,
  RXF.3/DRF.3 asserted but green on 450063d1 too (no teeth) inside a RED sa2 suite (PX.1b/PX.2/PX.2b), exits/main/ADL logs binding
  the pre-final client hash, claim D4 citing a row (TOPD.6) that never ran, cfg size 536 B in a comment where the code needs 552 B.

## Implementation vs infrastructure failure
- Specification/text failure: the veto (one-sided text vs two-sided theorem) and the hypothesis-list omissions. No ELF or proof
  defect was found; the ELF 9caf1d01 is certified and its lock equals stressReqN; the theorem is kernel-checked.
- Evidence-hygiene failure (infrastructure of the evidence, not the RC): logs bound to an older client hash; a claim citing a row
  that is emitted only when wdMax > 0; a suite left RED with a known test-oracle error (PX) instead of being fixed or scoped out.
- No infrastructure fault (runner, RPC, port) caused the r11 FAIL.

## Unresolved requirements
1. Every statement = the proved window, two-sided: the guarantee holds while K (the LP-side drained quantity, price + funding)
   stays within ±20% of its value at the last landed lock check; a K excursion beyond 20% in EITHER direction ends it, including
   one caused by funding paid to the LP's side; afterwards wait / P2P / wind-down. Sites: client/risk-exit.ts EXIT_WINDOW_TEXT and
   header, spec-2.11.md (:48-56 hypotheses, :71, :130), RC.lean:141 docstring, user docs, CLAIMS.tsv, the goal text for r12.
2. A named e2e row for the favourable-funding excursion asserting the guarantee is NOT claimed there (K beyond −20%, then the mark
   returns inside +20%: refused 107 is allowed and recorded as "outside the window"), plus a control just inside (K stays above
   −20%, same return: lands with no deposit). On the unchanged ELF 9caf1d01.
3. Docstring and spec list all window_path hypotheses (hUa, hDa, hbook, hfees, hpost) as assumed of the runtime, not proved of it.
4. Residual adds the double hand-off fee ceil (~2 atoms per hand-off).
5. RXF.3/DRF.3: either RED on 450063d1 (meaningful) or relabelled info; sa2 suite GREEN (fix PX.1b/PX.2/PX.2b oracle).
6. exits / main / ADL re-run GREEN with logs binding the JUDGED (final) risk-exit.ts hash.
7. Claim D4: make TOPD.6 run (wdMax > 0) or drop the claim.
8. RC.lean:79 cfg size 552 B.
9. CI rc-v8 green on the new head; RESULT.md (VETO-CLASS + CHECKLIST); SELF-ATTACK.md with a short PROP-only re-attack on the
   new wording.
Stop rule: no ELF change. If a statement cannot be made true on 9caf1d01, stop and report.

## Why this attempt materially addresses them
- The owner decided the semantic question (PROD-020: two-sided), so the fix is a transcription: each statement is rewritten from
  window_path's hypothesis |K − p0| <= up (CapitalV8:335-338, :499-509), not from an attack story. The new text says "either
  direction" and names funding received by the LP's side explicitly, which is exactly the r11 path.
- The r11 path becomes a named row that the text does NOT claim (asserted outside the window), with a control just inside, so a
  reviewer can check text vs behaviour on the attacker's own scenario on the real ELF.
- The hypothesis list is copied mechanically from the theorem signature (every `h*` binder), so nothing can be left out again.
- The LOW evidence items are each closed by a concrete artifact (RED/GREEN log pair or relabel, sa2 GREEN log, hash-bound reruns
  on the final client, TOPD.6 log or claim removed), with the final client hash recorded before the reruns start and checked after.
- A fresh PROP-only self-attack reads the new wording against the theorem before RESULT.md, so a text-vs-theorem gap is caught here
  rather than at r12.
