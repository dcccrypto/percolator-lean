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

## v8d re-attack r6 (PROP only, on the PROD-020 two-sided wording)
A fresh Opus agent ran r6 with only the goal (~/leanmig/selfattack-rcv8/r6/in/goal.md), the v8d diff, the r11 findings and the
FUND22/23 log (no lane notes). Report: ~/leanmig/selfattack-rcv8/r6/SELF-ATTACK.md. No e2e run (machine loaded); a scratch Lean
file checked with `lake env lean`, exit 0 (r6/work/R6Window.lean, copied to R6Window-r6.lean).

**PROP verdict r6: PARTIAL** (the r11 veto is fixed; every site states hb + hp two-sided; all 11 binders listed). One user number
wider than proved (LOW-MED) and four LOW wording items. All fixed in text before the final evidence pass; no ELF or theorem change.

| item | r6 verdict | disposition (v8d) |
|---|---|---|
| A1 "about 17 hours at 10%/8h" (and "about 7 days") is the lock's measured edge (21.7%), not the 20% window | BROKE, LOW-MED (introduced in this diff) | FIXED: "about 6.5 days at 1%/8h, or 16 hours at 10%/8h" (client EXIT_WINDOW_TEXT, spec user doc); spec funding bullet and C13 label 21.7% / 17 h as the measured lock edge |
| A2 "within 20% of its value at that check" (Core's stored K is biased 2^62 and scaled) | LOW | FIXED: user text "has moved by no more than 20% of the price at that check, up or down"; dev sites "K move ... within ±⌈p0·σ/1e4⌉ (20% of the lock mark)" |
| A3 "Core's K" label wrong on an ADL'd side (oi < raw: kSide moves oi/raw of mark + funding) | LOW | FIXED: "the K move in price units per effective unit (mark move + funding paid to longs; = Core's kSide move only while oi = raw)" in RC.lean, risk-exit.ts, risk.ts, spec, FUND header |
| A4 "after every price update" ambiguous for funding-only updates | LOW | FIXED: "after every oracle update (including ones that only charge funding)" |
| A5 "the next lock check restarts the window" | LOW | FIXED: "the next lock check that passes restarts the window" |
| A9 gap: the model has no liquidation / ADL event | LOW | FIXED (stated): "no liquidation / ADL on the market since the lock" added to the ASSUMED list (window_path docstring, RC PAD_MIN, client header, spec table, C1) and to the user text; per-update loser-K ceil on an ADL'd side added to the residual |
| not covered: case-5 top-up vs "without depositing anything" | (noted) | FIXED in text: "without anyone else depositing anything ... in one rare case (a one-unit mismatch) the close first tops up a small helper account from your own wallet" (C20) |
| A6 mark condition, A7 sign, A8 band rounding, A10 FUND22/23 discriminate the trough only | HELD | - |

UNRESOLVED (carried, stated): hbook while LP gains are pending is not proved (Core burns posPnl first against later losses,
K:757-782; FUND22/23 exercise it: the LP's funding gain stays pending at the trough and the control still lands); an ADL inside
the window is assumed away, not tested against the window; no long-LP mirror of FUND22.
