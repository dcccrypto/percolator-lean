# RESULT lean-risk-v8e (O-LEAN-MIGRATE), 16 Dec 2026

**Outcome: DONE. Root cause written (STOP RULE). The exit promise is now minimal (PROD-022): "inside its risk window". The risk window
is DEFINED in the spec as every hypothesis of `CapitalV8.window_path`, quoted verbatim, with what each means at runtime and who
ensures it. The r12 veto path is a named row the text does not claim (HF1, refused 107), with a control (HFC, lands). ELF
unchanged: 9caf1d01. CI rc-v8 green.**

VETO-CLASS: PROP (r11 + r12), closed by claim minimisation (PROD-022).
- The user text no longer paraphrases any hypothesis.
- "Risk window" is defined in the spec as the conjunction of every `window_path` binder. The theorem is quoted verbatim, and a
  script checks the quote byte for byte against the source, with all 11 binders listed (logs/check-quote.log).
- The r12 path is a named row on the ELF that the text does not claim (HF1), with a control (HFC).
- ELF unchanged: 9caf1d01. No money-path change.

## Stop rule (2nd PROP veto)
ROOTCAUSE.md:
- **Core-alone baseline.** On a live market Core gives no exit without a signing counterparty. It proves the stale-oracle exit
  (`can_always_exit_stale_market_bounded`). An RC refusal leaves the holder at that baseline, with nothing lost or locked.
- **Can any design work?** No plain-language window equals `window_path` without restating it. `hfees` depends on other
  holders' hand-off marks and on rounding. The options:
  - (i) a lock check on hand-offs above the band: a money-path and ELF change, and it would still leave runtime hypotheses.
    Queued for the next ELF change, with the stored anchor;
  - (ii) the minimal promise: possible on 9caf1d01. Implemented.

## User text (client `EXIT_WINDOW_TEXT`; spec user doc paragraph)
"While the pool is inside its risk window and your own position is solvent, you can close your whole position with no deposit
from anyone. One exception: if your position and the pool's differ by a single atom, the close may first move a top-up, sized
on-chain, from your own wallet. Outside the window, for example in extreme moves, you may have to wait, trade peer-to-peer, or
use wind-down."

**Deviations from the PROD-022 wording.** These are lane product calls, each made to keep the text true; flagged for Khubair:
1. "and your own position is solvent": Core settles the holder first, and a bankrupt settle refuses.
2. The case-5 sentence: a needed Split draws a top-up from the holder's own wallet. "Small" is omitted because no bound is
   proved.
3. "Outside the window, for example in extreme moves," instead of "In extreme moves,": HF1's window ends through OTHER holders'
   hand-offs, not only through an extreme move against you.

## What changed (text only; logs/comment-only.log: all 23 Lean files code-identical to HEAD)
- `client/risk-exit.ts`:
  - the header: risk window = all `window_path` binders; which hypotheses fail at runtime;
  - `EXIT_WINDOW_TEXT` as above.
- `client/risk.ts`: the PAD comment (3.83× with its im / fee condition).
- `Companions/RiskController.lean`:
  - the header (:59);
  - the PAD_MIN docstring: every binder, and who ensures it (runtime / nobody); `hfees` FALSE on HF1; the ADL loser-K ceil and
    winner-K floor; Core's rounding effects shown to be failures of `hbook`;
  - the lpCovers comment, now over K.
- `Companions/RiskControllerCapitalV8.lean`:
  - the header and `window_handoff`;
  - a citation of the nonexistent `fee_add_le`, removed;
  - `cdivN_add_ge` (one ceil level, stated exactly);
  - `window_path`: title "under EVERY hypothesis below", each binder "NOT checked by the runtime" or checked (hlock, hwL, hwS,
    hl: wrapper TESTED); the risk window defined.
- 21 variants regenerated (GEN_ONLY).
- spec §2.11 v8e (lane spec-2.11.md):
  - the risk window: the verbatim theorem plus the binder table;
  - measured rows, incl. HF1 / HFC;
  - FUND23 relabelled as inside the BAND (`hbook` is literally false there);
  - "Outside the risk window" and the Core-alone baseline;
  - the user-doc route map: cases 0/1/4 proved in the model; case 3 ARGUED + TESTED; q = 0 and wind-down from Core; case 5
    the exception;
  - receiver top-up stated exactly: `split_topup_ok` states no bound; the old bound is false; the dust residual is exact.
- Deleted everywhere: "any path, any exit order", "~2 atoms" / "≤ 2 atoms per hand-off", "one-unit", "small".
- CLAIMS.tsv: 17 rows (was 23).
  - C11 is now UNRESOLVED (no bound on the top-up);
  - C10 is exactly `split_topup_ok`;
  - C15 is labelled "TESTED on v8c client, same ELF";
  - D8 names its rows verbatim.

## New rows (e2e/v8/risk-fund-e2e.ts, ELF 9caf1d01; council r12 Risk seat's HF test, merged in)
Book: an outsider's RC long of 1000.1 closed P2P leaves the LP flat with W 1000.1 and L* 2000.2, at its lock of $46,124.61. The
LP's settled equity is $46,124.89. Alice is short 0.1 and mallory short 1000 through the RC. Funding market: cap 10%/8h, maxMove
0.4%.

| row | mallory hands 1000 off at | then | alice at mark +20% (K +20%) |
|---|---|---|---|
| HF1 | mark +40%, K at −20% (fee $140) | every update in band (374); `hb` / `hp` / no-ADL hold; `hfees` FALSE | **refused 107**, not claimed (LP $5,984.89 vs need ≈ $6,000.60) |
| HFC | mark +20%, K at −20% (fee $120) | every update in band (226); `hfees` holds with equality | **lands, no deposit** (LP $6,004.89) |

The two rows differ only in the hand-off mark. The LP's gap between them ($20.00) is exactly the fee difference. Probe:
logs/hfprobe.log 30/0. Final pass: below.

## PRE-COUNCIL CHECKLIST
1. ROOTCAUSE.md with "## Core-alone baseline" and "## Can any design work?": DONE.
2. REASSESSMENT.md (4 headings), written before any change: DONE.
3. User text minimal (PROD-022 plus 3 flagged truth-keeping deviations): DONE.
4. The spec quotes `window_path` with ALL binders (hlock hb hp hwL hwS hl hUa hDa hbook hfees hpost, plus no ADL) and their
   runtime meaning: DONE, checked mechanically (logs/check-quote.log).
5. No unbacked PROVEN label:
   - every PROVEN row in CLAIMS names a theorem whose conclusion is the row;
   - C11 → UNRESOLVED, C9 conditioned (im / fee), C1 "PROVEN (Nat model of Core's checks)";
   - `fee_add_le` removed; hlock / hwL / hwS / hl wrapper TESTED;
   - case 3 ARGUED + TESTED.
   DONE.
6. Deleted: "any path, any exit order" and every fee approximation; grep is 0 (SELF-ATTACK P12). DONE.
7. Rows HF1 (refused, not claimed) and HFC (lands) on the ELF: DONE (final: HF1.7.alice-exit-not-claimed refused 107, HFC.7.alice-exit landed, HFC.8 no deposit; logs/v8e-fund-9caf1d01.log).
8. r12 #2-#7: C11 deleted and exact; dust residual exact; winner-K floor; 3.83× conditioned; "one atom"; D8 names; C16 → C15
   label; "no liquidation or ADL" wording identical; lpCovers comment over K. DONE.
9. No ELF change: rebuilt after the edits: 9caf1d01bafb3796…, 95,312 B, 4 stages CERTIFIED (logs/elf-v8e.log); CI rebuilt it too (run 49836771975: 4 CERTIFIED, == pin). DONE.
10. Axioms: 217 RC theorems, standard axioms only (logs/axioms-v8e.log); CapitalV8 + Refine build OK (logs/build-capv8.log). DONE.
11. Regressions bound to the final client: FUND 81/0 (FUND20-23 + HF1/HFC), exits 199/0, main 74/0, ADL 24/0, sa2 28/0 (logs/v8e-*-9caf1d01.log; each EXIT 0).
    Every log binds 12 pins (Core, 5 deps, RC 9caf1d01, test, 4 client files), and start == end. risk-exit.ts f5196914…
    == logs/frozen-hashes.txt, and the tree still matches the frozen set after the runs. DONE.
12. CI rc-v8: success on code head 5265b394 (push 49836771975, pull_request 49836802795). Final evidence head: FINAL_CI.
13. SELF-ATTACK.md (PROP only): PARTIAL. P1-P8 fixed in text; P10 open LOW (case 3 argued, not a theorem; labelled as such).
14. PR #3 stays held (auto-merge.deny: hold:khubair). Nothing merged.

## Residuals (stated, not claimed)
- Case 3 inside the risk window is ARGUED + TESTED, not a theorem (SELF-ATTACK P10).
- The case-5 top-up has no proved bound. A needed Split above the holder's own IM was seen only with a prior ADL, dust legs
  and minMm ≤ ~22 atoms (r12 veto-check grid).
- (i) the lock check above the band plus the stored anchor are queued for the next ELF change.

## Needs Khubair
- Accept the 3 deviations from the PROD-022 wording (recommendation: accept; without them the text is false for an
  insolvent holder, for case 5, and for HF1-style paths).
- Consider option (i) for the next ELF change, to make the window observable (recommendation: queue it; not urgent, since
  refusal-only).
