# SELF-ATTACK: RC v8b (lane lean-risk-v8b)

Two fresh Opus/high self-attack agents ran. Each was given only the goal, the diff and the prior findings, and covered classes A1-A6, R and PROP.
- r3: ~/leanmig/selfattack-rcv8/r3/SELF-ATTACK.md (sha256 256c5c9c…), on ELF 3674f773 (v8b-1).
- r4: ~/leanmig/selfattack-rcv8/r4/SELF-ATTACK.md (sha256 2a5ec6e3…), on ELF 9caf1d01 (v8b-2, the L* fix). Its test file
  e2e/v8/sa4-attack-e2e.ts and its log r4/work/sa4.log (11 ok / 1 harness FAIL "Blockhash not found") are kept.

| class | r3 (3674f773) | r4 (9caf1d01) | disposition |
|---|---|---|---|
| A1 outsider shaping | **BROKE**: OSC, an 8%-each-way path strands a holder (the lock bounded \|W\|, not the leg's total variation) | HELD (R9S shape: the lock matches the Lean model to the atom, 7,916,000,150) | fixed in 9caf1d01: L* loss leg, path_drain / tv_le_lstar, OSC8 / OSC20 rows (RED 107 on 3674f773, GREEN on 9caf1d01) |
| A2 OI / capacity | HELD | HELD | UpdateOracle notional cap near maxOi not sized (Core) |
| A3 oracle / timing / funding | **BROKE** (the same OSC finding); funding UNRESOLVED | **BROKE**: A3-FUND, funding is not in the lock; refused at +10.6% vs +20.7% | **STOP RULE**: the 2nd BROKE in the window class. Not fixed; ROOTCAUSE.md and NEEDS-KHUBAIR §0 |
| A4 identity / re-creation | HELD (holderTok by argument) | HELD | a v5 cfg is refused by its version byte; there is no in-place migration (residual) |
| A5 boundary arithmetic | HELD | HELD, with a note: `hfees` is false at the atom level (≤1 atom per hand-off); per-settle rounding is ≤1 atom | residual, atom-level |
| A6 exit lock / dust / receivers | HELD, with a LOW note: rxHeld never decreases | HELD, with a note: holder top-ups (≤ about minMm each) are never refundable | residual; stated in the user story |
| R regressions | HELD | HELD (spot checks) | — |
| PROP | PARTIAL | PARTIAL: window_handoff is close to a restatement; window_path's `hbook` is literally false while LP gains are pending (the conclusion still holds); the runtime lock equals the model to the atom | residual: the runtime hypotheses (hUa, hDa, hbook, hfees) are not proved of the runtime |

The rule says: any BROKE → fix or record as a residual; two BROKE in the same class → stop rule.
- r3 A1/A3 OSC was fixed.
- r4 A3-FUND is the second BROKE in the window class, so the lane stopped without building a fix.
