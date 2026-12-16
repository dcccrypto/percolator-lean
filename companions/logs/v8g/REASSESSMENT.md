# REASSESSMENT lean-risk-v8g (O-LEAN-MIGRATE), 16 Dec 2026, written before any edit

Input: council r14 at f5ee5a74, FAIL 8.0, no veto, 3/3 seats PASS 8 and would ship, no fund path, ELF dddc00ba CI-certified.
~/audit2/council/lean-risk-r14/RESULT.md. The only FAIL cause is the Clerk goal part "all window text in companions/ (incl. e2e test text)
matches the spec": PARTIAL.

## Why the previous rounds failed
- r11 / r12 (PROP vetoes): user and spec text promised more than `CapitalV8.window_path` proves. Fixed by claim minimisation in v8e.
- r13 (FAIL 7.0): one real code gap (SetDials sigma raise, fixed in v8f with an ELF change) and text drift outside the grep scope.
- r14 (FAIL 8.0): the code gap is closed. What is left is two more copies of the same guarantee:
  1. `e2e/v8/sa5-attack-e2e.ts:4-7`, `:262`, `:266` still restate the OLD EXIT_WINDOW_TEXT anchor ("anchors the window at the last open
     through the pool, LP withdrawal or drain") and a "20%/20%" promise. The current text (risk-exit.ts:58-62) states neither.
  2. The PAD_MIN docstring (RiskController.lean:154-157) restates the hbook caveat in its own words and leaves out that `hlock` must
     hold at the lowered E0, which the spec (row hbook) and CapitalV8 (window_path docstring) say.
- Root cause across r11-r14 (the reviewers'): the same guarantee (what the window is, where it is anchored, what each binder needs) lives in
  several hand-kept copies: the RC.lean header and docstrings, CapitalV8 docstrings, the client text, e2e headers and printed labels, and the
  spec. Each round fixed the copies the last council had named and missed the others. The fixes were per-sentence, not per-guarantee.

## Implementation vs infrastructure failure
- Implementation: text only. Two stale restatements (sa5 header / labels, PAD_MIN docstring) and, behind them, the habit of restating the
  binder table in prose in more than one place. No runtime fault: the r14 seats found none, and no code is touched in this round.
- Infrastructure: none. CI rc-v8 x2 green at f5ee5a74, ELF dddc00ba CI-certified == pin, pregate GO. The grep scope in v8f was RC-scope
  only and its output was not a pass/fail rule; this round states the key-word set and the exclusions, and keeps the grep as a repeatable script.

## Unresolved requirements
- R1. e2e/v8/sa5-attack-e2e.ts:4-7, :262, :266 carry no restated anchor or window promise; they point to the spec section "The anchor".
- R2. PAD_MIN docstring (RC.lean:154-157) says no more than the spec and states the missing clause by pointer: hlock must hold at the lowered
  E0, and the runtime does not ensure it (spec row hbook; CapitalV8 window_path).
- R3. One canonical statement per guarantee (the spec sections: "The lock", binder table, "The anchor", "Outside the risk window"); every other
  copy under companions/ (RC.lean header and docstrings, CapitalV8 docstrings, client risk*.ts, e2e headers / labels / printed strings,
  CLAIMS.tsv) is a pointer or deleted. Proof by a grep over ALL text with the guarantee's key words, pasted in RESULT.
- R4. ELF dddc00ba byte-identical after the edit (rebuild, hash, `ci/check-risk-elf.sh`). No code change (stripped diff = 0 lines).
- R5. Open r14 NOTES that are text-checkable: C15 bound to the v8c log (sa5 edited -> re-run sa5 on dddc00ba, bind its hash); C17 wording
  ("never with other accounts" is TESTED for the LP slot only; receiver / duplicate slots by code read); the spec cite RC.lean:1765-1767 drifted.
- R6. SELF-ATTACK.md: A1-A6 / R NOT APPLICABLE with evidence (identical ELF, 0-line code diff), PROP pass done.
- Gates: lake build --wfail of the RC modules, axioms standard, CI rc-v8 green on the pushed head.

## Why this attempt materially addresses them
- It works per guarantee, not per sentence. The spec is named as the single source for each guarantee; every other copy is reduced to a
  pointer or deleted, rather than re-worded. A re-worded copy can drift again; a pointer cannot say anything different.
- The grep is run over every text surface under companions/ (comments, client strings, e2e headers / labels / printed strings, CLAIMS.tsv,
  docs, README, and the scripts that print labels), with a fixed key-word set, and the residual hits are each classified (pointer / unrelated
  window / frozen historical log). The grep is stored as a script so the next round can re-run it.
- It changes no code. Comment-only edits are verified by a stripped diff of the .lean files and a rebuild of dddc00ba (same hash; r14 noted a
  `/-! -/` removal once changed an ELF in another lane, so the hash is checked after every docstring edit, not once).
- sa5 is re-run on dddc00ba after the label edit, which closes r14 NOTE 4 (C15) instead of leaving it bound to the v8c log.
