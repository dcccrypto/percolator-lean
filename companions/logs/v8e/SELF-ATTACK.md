# SELF-ATTACK lean-risk-v8e: PROP only (stated ≠ proved), 16 Dec 2026

Scope: every statement site after the PROD-022 rewrite:
- client/risk-exit.ts (header + `EXIT_WINDOW_TEXT`) and client/risk.ts;
- RiskController.lean (header, PAD_MIN, the lpCovers comment);
- RiskControllerCapitalV8.lean (header, window_handoff, cdivN_add_ge, window_path);
- spec-2.11.md (v8e) and CLAIMS.tsv.
Method: read each claim against the conclusion and binders of the theorem it cites. Then try to build a path where the text
holds and the theorem does not, or the reverse.

Mechanical check: the spec's quote of `window_path` is byte-identical to the source, and all 11 `h*` binders are in the
risk-window table (logs/check-quote.log).

| # | attack | finding | status |
|---|---|---|---|
| P1 | Is the user promise wider than `window_path` through the "not in the model" residual (settle atom, ADL loser-K ceil / winner-K floor)? | YES in the first draft: it called these "not covered even when every row holds", so "inside the risk window ⇒ close" would have been wider by those atoms. `hbook` is stated on the REAL settled equity E1 (the same E1 Core checks in the conclusion), so any of these effects that matters makes `hbook` false. Reworded at all 3 sites (RC PAD_MIN, CapitalV8 window_path, spec) | FIXED |
| P2 | "a small top-up" | No theorem bounds the top-up (old C11 bound is false). "small" deleted from the user text; spec and CLAIMS C11 say UNRESOLVED (no bound proved) | FIXED |
| P3 | "In extreme moves you may have to wait …" implies the window only ends in extreme moves | HF1's trigger is OTHER holders' hand-offs above +20%; rounding can also break `hfees`. Now "Outside the window, for example in extreme moves, …" (lane product call, noted in RESULT) | FIXED |
| P4 | FUND23 called "inside the window" | `hbook` is literally false there (LP funding gain pending), so FUND23 is not inside the risk window as now defined; it is inside the BAND. Relabelled; the spec states that a landing row is not evidence that every hypothesis held | FIXED |
| P5 | HFC "hfees holds up to rounding" | Computed exactly: 120,000,000 + 12,000 atoms = mReqN(1000.1 units at 120) (mReqN is Core's two-ceil fee). Equality stated | FIXED |
| P6 | Citations to lemmas that exist | `fee_add_le` (CapitalV8 window_handoff docstring) does not exist; removed. `cdivN_add_ge` is one ceil level; its docstring now says exactly that | FIXED |
| P7 | `hlock` / `hwL` / `hwS` / `hl` "checked by the runtime" | The kernel is ≥ the model (`stressImFee_sound`), but the wrapper (getters, `up`, loss term, L*) is TESTED, not proved. Now stated at all sites | FIXED |
| P8 | Uncovered position | A hand-off of a position NOT covered by the holder's RC record is an uncovered fill, gated 1035. "Your position" now means one opened through the pool and covered by the RC record (spec, client header) | FIXED |
| P9 | "close your whole position" over every route | cases 0/1/4: `window_path` (model); q = 0: `solo_exit_v8` route, no capital; stale/WINDDOWN: `can_always_exit_stale_market_bounded`; case 5: the stated exception | HELD (labelled per route in the spec) |
| P10 | case 3 (LP opposite) inside the risk window | No theorem maps "LP settled equity ≥ IM + fee" to Core's mode-1 bankruptcy check. The spec labels it ARGUED + TESTED, not a theorem | OPEN (LOW): text relies on an argued route; labelled, not claimed as proved |
| P11 | "3.83×" | stated only with σ 20%, im 5%, fee 0.1% (lev_cap: 1e8 / 2.612e7 = 3.828); not in the user text | HELD |
| P12 | "any path, any exit order", "~2 atoms", "≤ 2 atoms per hand-off" | grep over RC.lean, CapitalV8, client/*.ts, spec: 0 hits (path_drain's "any path … whose K values stay in the band" is the theorem's own ∀) | HELD |
| P13 | holder solvency | Added to the user text. It narrows the promise (Core settles the holder first; a bankrupt settle refuses) | HELD |
| P14 | the user text vs the owner's PROD-022 wording | Three deviations, each to keep the text true: "and your own position is solvent", the case-5 sentence (no "small"), "Outside the window, for example in". Recorded for Khubair in RESULT | HELD (flagged) |

Result: PARTIAL → all items but P10 FIXED in text. P10 is a labelled LOW residual: case 3 is argued and tested, not
proved. No ELF or theorem change.
