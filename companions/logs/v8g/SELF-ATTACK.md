# SELF-ATTACK lean-risk-v8g: text-only round (council r14 sa5 / PAD_MIN), 16 Dec 2026

Scope: text only. ELF dddc00ba is unchanged: the rebuilt ELF is byte-identical (`cmp` against the pre-edit copy: BYTE-IDENTICAL; sha256
dddc00ba478079628575ec5b4c6fb66a1b2bae2663b06630589a7dc4b7cfdee4, 97,024 B, 4 stages CERTIFIED; logs/elf-v8g.log). The comment-stripped
code diff of `Companions/RiskController.lean` and `RiskControllerCapitalV8.lean` against HEAD is 0 lines (logs/code-diff.log: SAME-CODE x2).
Standard axioms, 223 RC theorems (logs/axioms-v8g.log). `lake build --wfail` of the 7 RC modules EXIT 0 (logs/build-wfail-v8g.log).

## A1-A6, R: NOT APPLICABLE (no runtime change)
- A1 authorisation / account substitution: NOT APPLICABLE. No handler, account check or signer check changed; ELF identical, 0-line stripped code diff.
- A2 arithmetic / overflow: NOT APPLICABLE. No arithmetic changed; ELF identical, 0-line stripped code diff.
- A3 timing / ordering / re-anchor: NOT APPLICABLE. No ordering or anchor logic changed. sa5 (RANCH) was re-run on dddc00ba after its label edit
  (logs/v8g-sa5-dddc00ba.log, bound to the ELF hash), which also closes r14 NOTE 4 (C15 was bound to the v8c log).
- A4 state / invariant breaks: NOT APPLICABLE. No state layout or writer changed; ELF identical.
- A5 CPI / external calls: NOT APPLICABLE. No CPI changed; ELF identical.
- A6 receiver / rent / dust: NOT APPLICABLE. No receiver code changed; ELF identical.
- R regression: NOT APPLICABLE as a new attack. The existing regression suites were re-run on the same ELF with the edited test / client text:
  fund, exits, main, ADL, sa2, sa3, sa4, sa5 (logs/v8g-*-dddc00ba.log, each hash-bound at start and end to logs/frozen-hashes.txt).

## PROP: do the new pointers and the changed sentences say anything the spec does not?
- P1 PAD_MIN docstring (RC.lean:138-140). HELD. It states the constant's meaning (σ in bps, the band of `lpCovers`) and points to the spec
  ("The risk window", "The anchor"); the hlock-at-lowered-E0 clause (r14 #2) now lives only in the spec hbook row, where it reads: applies
  with E0 lowered ONLY where `hlock` holds at the lowered E0, and the runtime does not ensure that. No copy can omit it, because no copy
  restates the hbook row (ci/check-single-source.sh).
- P2 sa5 header and labels (r14 #1). HELD. The header asks the r5 question (do the no-op Drain, the case-3 Drain and a receiver LpWithdraw
  land without a lock check) and points to the spec "The anchor" for which calls are anchors. The old "anchors the window at the last open
  through the pool, LP withdrawal or drain" sentence is gone, as are "inside the text's 20%/20%", "text holds here" and "text's re-anchored
  window not backed". Printed ids and labels renamed: RANCH.8.window -> RANCH.8.moves, RANCH.3.anchor -> RANCH.3.after-funding,
  RANCH.7b.post-anchor -> RANCH.7b.post-drain. The spec cites RANCH.5-9 only; no other file cites the renamed ids (grep).
- P3 EXIT_WINDOW_TEXT (user text). HELD: byte-identical to f5ee5a74 (`git diff` of the string: 0 lines; only the doc comments around it changed).
- P4 Pointers resolve. HELD: every pointer names docs/risk-spec-2.11.md and a heading that exists ("The risk window", "The anchor",
  "Outside the risk window", "Why L*"); the file is tracked in companions/docs and in the PR tree.
- P5 Did a pointer replace a guarantee that is NOT in the spec? HELD, checked per deletion: the binder statuses (hlock..hpost, no-ADL), the
  anchor list, the σ rule and the hbook rounding note were all in the spec table / "The anchor" already (spec-2.11 v8f, check-quote:
  quote == source, 11 binders, none missing: logs/check-quote.log). Deleted prose that was NOT in the spec: the 3.83x leverage cap
  (kept: CapitalV8.lev_cap docstring and client/risk.ts, and the spec "Lock" section) and nothing else.
- P6 Does the check catch a new restatement? HELD. ci/check-single-source.sh is RED on the pre-edit tree (HEAD f5ee5a74 sources: 96 hits, among them RC.lean:60 / :150 / :166,
  CapitalV8 :16 / :537-567 and the Variants copies) and GREEN after (0). It is a phrase list, not a proof; the key-word grep in RESULT is the broader sweep.
- P7 Variants. HELD. Companions/Variants/Rc*.lean are generated from RiskController.lean (make-variants-risk-v8.sh); they were regenerated, so
  they carry the pointer text, and `ci/check-single-source.sh` covers them.

Residuals (not text): the anchor is still not stored on chain (O14, spec "The anchor"); C17's "never with other accounts" is TESTED for the LP slot
(SDC.5) and code-read for the receiver / duplicate slots (r14 NOTE 3): stated in CLAIMS C17 below, not changed by this round.
