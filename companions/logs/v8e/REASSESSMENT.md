# REASSESSMENT lean-risk-v8e (O-LEAN-MIGRATE), 16 Dec 2026, written before any change

Input: council lean-risk-r12 (lite) on percolator-lean#3 1e24299e: FAIL 6.0, 1 veto (PROP, upheld as a text defect);
ROOTCAUSE.md (this lane); owner decision PROD-022 (claim minimisation, no money-path change, ELF 9caf1d01 unchanged).

## Why the previous rounds failed
- r11 and r12 failed on the same class (PROP: stated window wider than proved). r11 was a one-sided band where the theorem has a
  two-sided one. In r12 the text restated `hb` + `hp` and left `hfees` as "assumed, ~2 atoms per hand-off". `hfees` is false by
  USDC when others hand off at a mark above +20% while funding holds K in band (Risk seat, pure-Lean on runtime functions).
- Each round paraphrased part of `window_path` and labelled the rest "assumed". A plain-language promise that drops one
  hypothesis is wider than the theorem (ROOTCAUSE.md "Can any design work?": no paraphrase works on 9caf1d01).
- The same habit gave labels that were not backed by their theorem:
  - C11: `split_topup_ok` states no top-up bound, and the stated bound is false (17 > 13);
  - "≤ 2 atoms": `cdivN_add_ge` bounds one ceil level only;
  - "3.83×": true only at im 5% / fee 0.1%;
  - the case-5 "not proved" residual, where a counterexample exists on an ADL'd side;
  - the missing winner-K floor.

## Implementation vs infrastructure failure
- Specification and text failure only. The theorem is kernel-checked (217 RC theorems, standard axioms). ELF 9caf1d01 is
  CI-certified and unchanged. No code path was found that loses or locks funds: the r12 path is a refusal (107), and the holder
  keeps the Core baseline (P2P, wind-down).
- Evidence gaps (not infrastructure faults):
  - the HF1/HFC rows were written by the Risk seat but never run (the heavy queue was full);
  - D8 cites row names that do not appear verbatim in the log;
  - C16's sa5 log binds an older risk.ts.
- No runner, RPC or port fault caused the r12 FAIL.

## Unresolved requirements
1. The user text is minimal (PROD-022) and true: "While the pool is inside its risk window, you can close your whole position with
   no deposit from anyone. In extreme moves you may have to wait, trade peer-to-peer, or use wind-down." It must also stay true
   for the two route facts outside `window_path`: holder solvency, and the case-5 top-up from the holder's own wallet. Each of
   those gets the fewest words that keep it true, recorded as a product decision.
2. The spec quotes `window_path` verbatim with ALL its binders (hlock, hb, hp, hwL, hwS, hl, hUa, hDa, hbook, hfees, hpost, plus
   the no-ADL premise that has no binder). For each one it says what it means at runtime and who ensures it (the runtime checks
   it, or nothing does). "Risk window" is defined as exactly that conjunction.
3. Delete everywhere:
   - "any path, any exit order";
   - every fee approximation ("~2 atoms", "≤ 2 atoms per hand-off");
   - every PROVEN label whose theorem does not state exactly that claim.
   Specifically:
   - C11 top-up bound: deleted, replaced by what `split_topup_ok` states;
   - case-5 dust residual: stated exactly (needed Split on an ADL'd side with dust legs, top-up 11 vs own IM 5 atoms at
     minMm ≤ ~22 atoms; no bound proved);
   - winner-K floor: added to the residual;
   - 3.83×: given only with im 5% / fee 0.1%;
   - "one-unit" → "one atom".
4. Named rows HF1 (others hand off at +40% with K at the band bottom; alice at +20% is refused 107/108: the minimal promise does
   not claim it, since `hfees` fails) and HFC (the hand-off at +20%: alice lands, no deposit). They come from risk-hf-e2e.ts and
   run on ELF 9caf1d01.
5. LOW items: D8 row names verbatim; C16 labelled "TESTED on v8c client, same ELF"; "no liquidation / ADL" wording identical at
   every site; RC.lean lpCovers comment over K, not the mark; 21 variants.
6. No ELF change: rebuild == 9caf1d01, 4 stages CERTIFIED; axioms standard; CI rc-v8 green on the new head; RESULT.md (VETO-CLASS
   + CHECKLIST), short CLAIMS.tsv, SELF-ATTACK.md (PROP only).

## Why this attempt materially addresses them
- It removes the class instead of patching the next hypothesis. The user text no longer paraphrases any hypothesis, so it
  cannot be wider than the theorem. The exact window lives in one place, the spec, as the theorem's own binders, and "risk
  window" is defined as their conjunction. A reviewer can check text against theorem mechanically: binder list vs signature
  (CapitalV8.lean:518-526).
- Every remaining PROVEN label is checked against the conclusion of a named theorem. Labels that fail the check are deleted or
  downgraded to TESTED, ASSUMED or ARGUED, and CLAIMS.tsv shrinks to claims that can each be checked.
- The attacker's own scenario becomes evidence on the real ELF (HF1 refused, recorded as NOT claimed; HFC lands), so the
  non-claim is demonstrated, not argued.
- A PROP-only self-attack reads every site against the theorem before RESULT.md.
