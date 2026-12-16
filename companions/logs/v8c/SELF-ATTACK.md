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

## v8c re-attack r5 (A3 only, on the PROD-018 FUND statement)
A fresh Opus agent ran r5 with only the goal, the v8c diff, the FUND test and the prior findings (no lane files). The report is
~/leanmig/selfattack-rcv8/r5/SELF-ATTACK.md. It made one e2e run, e2e/v8/sa5-attack-e2e.ts (log r5/work/sa5.log, 23 ok / 0
failed, exit 0, ELF 9caf1d01 and Core a79323f1 checked on chain), and a kernel scratch file, r5/work/Ranch.lean (copied to
scratch/Ranch-r5.lean).

| item | r5 verdict | disposition (v8c) |
|---|---|---|
| A3-RANCH: the window anchor. The text said "since the last open, LP withdrawal or drain", but a case-3 Drain, a qty-0 Drain (both permissionless) and a receiver LpWithdraw (src 1/2) never check `lpCovers` (RiskController.lean:2599-2620, :2302-2309). | **BROKE (text; the theorem holds)**. After a no-op Drain at K +18.8%, a hand-off at K +2.8% past that Drain (+21.9% past the real lock) is refused 107 (RANCH.5-9) | **FIXED (text)**. EXIT_WINDOW_TEXT, the RC PAD_MIN docstring, the window_path docstring, the risk-exit header and spec §2.11 "The anchor" now list only the lock-checked actions (open / uncovered fill, LpWithdraw src 0, Drain case 0/4) and say the others do not restart the window. RANCH rows kept as e2e/v8/sa5-attack-e2e.ts. No ELF change. The anchor is not on chain; emitting the lock mark, K and slot is queued for the next ELF change |
| A3-2 funding sign vs "adverse" | HELD; LOW wording: "price move" must mean the move against the pool (long pool) | FIXED (text): "the price move against the pool plus the net funding the pool's side has paid" |
| A3-3 netted price + funding in one update | HELD (`Ev.upd`, upd_net_instance) | — |
| A3-4 K excursion and return | HELD (the promise excludes it; the two-sided band) | — |
| A3-5 maxMove halving, dtCap funding catch-up | HELD | — |
| A3-6 stale oracle / wind-down | HELD (outside the preconditions) | — |
| A3-7 "mark within ±20%" vs `hp` | HELD (conservative) | — |
| A3-8 the funding-cap example | LOW: the RC accepts any cap up to 10%/8h; there about 16 h of flat-price max funding uses the window | FIXED (text): both caps are stated (about 7 days at 1%/8h, about 16 h at 10%/8h) |
| A3-9 ADL loser ceil dust per update | UNRESOLVED magnitude (about 0.03 atom/update for 301 units) | residual, same family as the r4 A5 rounding |

This is the third finding in the window class, after r3 OSC and r4 FUND. Its root cause differs from those two: the anchor
event, not the drain bound. It is a statement defect, and the statement is made true by text alone, so the brief's stop rule
(stop only if a statement cannot be made true without an ELF change) does not fire.
