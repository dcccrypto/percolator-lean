# RESULT lean-risk-v8g (O-LEAN-MIGRATE), 16 Dec 2026

**Outcome: text fixes done, ELF dddc00ba byte-identical, every CI step green locally. GitHub CI could not run: the account's Actions billing is blocked
("recent account payments have failed or your spending limit needs to be increased"), so rc-v8 on 9e616f04 failed in 3 s without starting a step
(push 49869153018, pull_request 49869183426). That is a spending decision for Khubair, not a defect in the push. PR #3 is held.**

VETO-CLASS: none (r14: FAIL 8.0, no veto, 3/3 PASS 8 and would ship; the only FAIL cause was the Clerk goal part "all window text matches the spec": PARTIAL).

Heads: companions-v8 `risk-v8` 61c3c8e5; plean `feat/rc-v8` 9e616f04 (code / text, pushed) + the evidence commit logs/v8g (see the end of this file).

## What changed (text only)
Rule applied: ONE statement per guarantee, in `docs/risk-spec-2.11.md` (new in companions/, tracked; before this the spec lived only in lane logs, so
pointers to "spec §2.11" pointed at a file outside the tree). Everything else is a pointer or deleted, not re-worded.
| guarantee | the one statement | copies replaced by a pointer or deleted |
|---|---|---|
| what the risk window is; who ensures each binder | spec "The risk window" + binder table | RC.lean header (:57-61), PAD_MIN docstring (was 30 lines restating the binder list), stressReq / lpCovers docstrings, the lpCovers body comment; CapitalV8 module header, `window_handoff` / `window_path` / `lock_lowered` / `band_20pct` / `pSig_covers_20pct` / `pool_dominates` docstrings and the `Path` header; client/risk-exit.ts header (hfees / hbook / hb restated), client/risk.ts PAD docs and `setDials` doc; risk-fund-e2e.ts header and the HF1 / SD comments; risk-v8-e2e OSC comment; sa3 / sa4 headers and labels |
| where the window is anchored | spec "The anchor" | **sa5-attack-e2e.ts :4-7 (header), :262 ("inside the text's 20%/20%"), :264, :266 ("text holds here" / "text's re-anchored window not backed")** (r14 #1); RC.lean `lpCovers` (callers list), SetDials docstring and body comment, ABI line |
| σ after the lock | spec σ row + "The anchor" | RC.lean SetDials ABI / docstring / comment, client `setDials` doc, CapitalV8 `lock_lowered` |
| hlock at the lowered E0 | spec hbook row (now says it) | **RC.lean PAD_MIN docstring :154-157** (r14 #2): deleted with the rest of the restatement. The spec hbook row now reads: applies with E0 lowered ONLY where `hlock` holds at the lowered E0, and the runtime does NOT ensure it |
| formal statement | `CapitalV8.window_path` signature (unchanged, kernel-checked) | its docstring says only that the signature is the statement |
Also: spec drift fixed (RC.lean:1765-1767 cite, `exitQty` line cite, `window_path` line cite: no more line cites into Lean), spec v8g entry and a
"Single source" section. `EXIT_WINDOW_TEXT` (the user text) is byte-identical to f5ee5a74 (`git diff` of the string: 0 lines) and is the one allowed restatement.
sa5 printed ids renamed so that no printed row says "anchor" / "window" where nothing anchors: RANCH.3.anchor -> RANCH.3.after-funding, RANCH.7b.post-anchor -> RANCH.7b.post-drain, RANCH.8.window -> RANCH.8.moves (no source cites them; old e2e/out logs are rebuildable output).
`Companions/Variants/Rc8*.lean` are generated from RC.lean (make-variants-risk-v8.sh) and were regenerated, so they carry the same pointers.
New `ci/check-single-source.sh` (phrase check; step added to rc-v8): RED on f5ee5a74's sources (96 hits), GREEN now (0): logs/check-single-source.log.

## ELF unchanged (no code change)
- Rebuilt with `build-risk.sh` after the last RC.lean edit: sha256 **dddc00ba478079628575ec5b4c6fb66a1b2bae2663b06630589a7dc4b7cfdee4**, 97,024 B,
  4 stages CERTIFIED; `cmp` against the pre-edit copy: BYTE-IDENTICAL (logs/elf-v8g.log). `ci/check-risk-elf.sh` OK (vendor pins, grids, rebuilt == ci/risk-elf-hashes.txt == e2e/risk-elf.sha256: logs/check-elf-v8g.log).
- Comment-stripped code of RiskController.lean and RiskControllerCapitalV8.lean vs HEAD: SAME-CODE x2 (logs/code-diff.log; strip-comments.py).
- `lake build --wfail` of the 7 RC modules EXIT 0 (logs/build-wfail-v8g.log); axioms: 223 RC theorems, standard only (logs/axioms-v8g.log);
  proof-killed mutants OK (logs/mutants-proof-v8g.log); grids OK (logs/vendor-grids-v8g.log); spec quote == source, 11 binders, none missing (logs/check-quote.log).

## CHECKLIST
1. REASSESSMENT.md (4 headings) written before any edit: DONE (this lane dir; logs/v8g copy).
9. Regressions on dddc00ba, every log bound start == end to the frozen tree (logs/frozen-hashes.txt; the binding lines list ELF + test + 4 client hashes; start == end checked for all 8 logs, and the final files equal the bound hashes):
   - FUND 111/0 (FUND20-23, HF1/HFC, SD/SDC), exits 199/0, main 74/0, ADL 24/0, sa2 28/0, **sa5 23/0 (RANCH.4-9 on dddc00ba: closes r14 NOTE 4 / C15)**, all EXIT 0 (logs/v8g-{fund,exits,main,adl,sa2,sa5}-dddc00ba.log).
   - sa3 and sa4 were also run. They are the r3 / r4 self-attack scripts; v8f's regression set did not include them (it was fund, exits, main, ADL, sa2).
     sa3: 23 ok / 2 FAIL (OSC.7: the row expects a 107 / 108 refusal and the exit LANDS; the spec records that OSC8 was refused only on the v8b-1 ELF 3674f773, so this row is the RED of that ELF.
     TSUB.3: honest top-up Split refused 1; cause not investigated, pre-existing). The same 2 FAIL occur with the committed HEAD text of sa3 on the same ELF
     (logs/v8g-sa3-HEADtext-dddc00ba.log), so this round did not cause them (the sa3 diff is one comment line and one label string).
     sa4: FUND.fatal "Blockhash not found" after the clock warp, twice (logs/v8g-sa4-dddc00ba.attempt1-blockhash-infra.log and the rerun log): sa4's `send` has no retry
     (risk-fund-e2e's has, and its FUND20-23 rows are the maintained version). Harness fault, not a result about the ELF.
   - First attempt at fund and sa3 failed at the deploy step with "fetch failed" (8 suites starting at once): infra; relaunched alone, passed (fund) / same as above (sa3).
10. Window text in sync, with the proof below.

## Grep proof (single source)
Command (repeatable): `~/leanmig/lanes/lean-risk-v8g/grep-single-source.sh ~/leanmig/companions-v8` (copy in logs/grep-single-source.txt; full with generated Variants: logs/grep-single-source-all.txt).
Scope: every tracked file under companions/ matching Companions/RiskController*, Companions/Variants/Rc*, client/risk*, e2e/v8/*, e2e/risk-*, e2e/e2e-risk*, ci/*risk* / rc-v8*,
build-risk*, make-variants-risk*, tests/risk*, README / docs / beta-gate README. Excluded: e2e/out (rebuildable output), logs/ (frozen evidence of earlier rounds, not live text).
Key words (case-insensitive): `window | anchor | promise | no deposit | re-anchor | last (open|drain|LANDED) | 20% | hlock | hbook | hfees | lowered | lpCovers | EXIT_WINDOW | inside the (text|band|risk) | text holds | PAD_MIN`.
Result: 276 hits outside the generated Variants (960 more in the 24 generated copies of RC.lean, same text), all classified:
- 106 pointers (the line contains `docs/risk-spec-2.11.md`).
- 21 docs/btranche-design.md: the buffer tranche's own windows, unrelated.
- 12 RiskControllerExit.lean: `hbook` is a hypothesis NAME in v7 netting lemmas (`(w.leg e true).side ≠ 2`), unrelated.
- RiskController.lean (24) and CapitalV8 (32): identifiers (`lpCovers`, `hlock`, `hbook`, `hfees` as theorem binders / call sites / ELF-facing code, `PAD_MIN`), theorem and module labels that name `window_path`, the unrelated v7 history line (RC.lean:52), and arithmetic facts (`band_20pct`, `pSig_covers_20pct`: 20% is the number, not a promise).
- e2e (risk-fund 34, risk-v8 9, risk-exits 7, sa4 3, sa5 3, main 3): test parameters ("K move <= 20%"), row facts, and row classifications ("outside the risk window, not claimed", "NOT inside the risk window: hbook literally false") that APPLY the spec to one row and name the binder that fails; the v7 "WN" rows say "V7-R1 window ... not the v8 risk window". No definition, anchor list or binder status is restated.
- client/risk-exit.ts (6): the pointer comment and the user text `EXIT_WINDOW_TEXT` (the one allowed restatement, minimal, unchanged); client/risk.ts (6): PAD constants and `lpCovers` model comments.
- make-variants-risk*.sh, ci/axioms-risk.sh: variant / theorem NAMES (`window_path`, `window_handoff`, `PAD_MIN` mutant).
Phrase check (the restatement phrases `anchors the window`, `re-anchored`, `text holds`, `EVERY hypothesis`, `NOT checked by the runtime`, `lands with no deposit when`, ...): `ci/check-single-source.sh`: **0 hits** (HEAD f5ee5a74: 96).
Proof that the two r14 sites are gone: `grep -n "anchors the window\|inside the text\|text holds\|re-anchored window\|unless E0 is read" companions/ -r` (excluding logs/, e2e/out) returns nothing except the check script's own pattern list (ci/check-single-source.sh:8,10); sa5 :1-12 now points to the spec, and the PAD_MIN docstring is 3 lines.

## Residuals (stated, not changed)
- The anchor is not stored on chain (O14): spec "The anchor".
- C17 "never with other accounts" is TESTED for the LP slot (SDC.5) only; receiver / duplicate slots are code-read: CLAIMS C17 now says so (r14 NOTE 3).
- The guard-mutant kills (NoLock, OldPad, Le) are the v8f builder-local logs; the guard code is identical (SAME-CODE), so they were not re-run (r14 NOTE 5).
- RC.lean code line shifts: none matter, the ELF is byte-identical.

## CLAIMS
~/leanmig/lanes/lean-risk-v8g/CLAIMS.tsv (C1 = pointer-form, C13 ELF unchanged in v8g, C15 now on dddc00ba, C17 wording exact, new C18 single source); SELF-ATTACK.md (A1-A6 / R NOT APPLICABLE with evidence, PROP P1-P7).

## CI
Local equivalents of every rc-v8 step: green (above). GitHub: rc-v8 did not start (billing). Re-run when the Actions spending limit is lifted:
`gh run rerun 49869153018 -R dcccrypto/percolator-lean` (or push any commit). The earlier green runs on f5ee5a74 (49855871025 / 49855895303) cover the unchanged ELF.
