# Self-attack r6, class PROP: RC v8b exit-window statements vs `CapitalV8.window_path` (ELF 9caf1d01, lane v8d)

**Verdict: PARTIAL.** The r11 veto is fixed. Every site now states the window as two-sided on K, with the mark condition at
the exit and the five runtime hypotheses ASSUMED. That matches `hb` + `hp` and the binder list of `window_path`
(RiskControllerCapitalV8.lean:515-526). One user-facing number is still wider than the proof (A1, LOW-MED, and it was
introduced in this diff). Four wording items are LOW (A2-A5). None needs an ELF or theorem change.

Evidence: scratch Lean file ~/leanmig/selfattack-rcv8/r6/work/R6Window.lean, checked with `lake env lean` (exit 0, no
output, see R6Window.out).

## Attacks

**A1 (g/e, funding horizon): BROKE, LOW-MED.**
- Sites: client/risk-exit.ts:59 and spec-2.11.md:154 say "about 17 hours at 10%/8h". The previous text said 16. spec-2.11.md:95
  and CLAIMS C13 say "17 h" too.
- What is proved: with a flat mark and maximum one-way funding at a 10%/8h cap, K moves 1.25% of p0 per hour
  (Core SO: maxFundE6 = 1e5, SLOTS_PER_8H = 72000). It leaves `[p0 − up, p0 + up]` after 16 h.
  - R6Window.lean: 32 half-hour updates are `inBand`.
  - 33 half-hour updates (16.5 h) are `¬ inBand`.
- Where 17 h comes from: it is the time to the lock's measured breaking point (21.7%, C13: the lock's slack, which is not
  promised). It is not the time to the 20% the text calls "the whole window".
- User story: Alice holds a position with a pool that is short. The price is flat, and longs pay the 10%/8h maximum to shorts.
  The text tells her she has about 17 hours. At 16.5 h the guarantee has already ended. If a hand-off into the pool happened at
  the trough, her close can be refused 107 (the FUND22 mechanism).
- The 1%/8h figure has the same issue: the proof gives 160 h = 6.7 days, and the text rounds up to "about 7 days".
- Fix in words: "uses the whole window in about 6.5 days on a market capped at 1%/8h, or 16 hours at 10%/8h". Or say
  "in under 7 days / 16 hours". In spec:95 and C13, keep 21.7% / 17 h, but label it as the measured lock edge, not the window.

**A2 (f, anchor "within 20% of its value at that check"): LOW, wider by wording.**
- Sites: risk-exit.ts:24 and :52-53 (user text), RiskController.lean:59-60, spec-2.11.md:77 and :148, CLAIMS C1.
- What is proved: |k − p0| ≤ ⌈p0·σ/1e4⌉, where k − p0 = (mark − p0) + Σ funding since the lock (`k_sub_p`). The bound is 20% of
  the LOCK MARK.
- Why "20% of its value" is wrong:
  - Core's stored K is biased by K_ZERO = 2^62 and scaled by K_SCALE. 20% of the stored K0 is about 4.6e6× the proved band
    (R6Window.lean A3).
  - Read as "mark + cumulative funding", K0 ≠ p0 once any funding has accrued before the lock.
- The PAD_MIN docstring (RC.lean:145-147) and the theorem docstring are exact: "±⌈p0·σ/1e4⌉ of K0".
- Fix in words: "has moved by no more than 20% of the price at that check (up or down)". In the developer sites: "K's move
  since that check, in price units, within ±⌈p0·σ/1e4⌉".

**A3 (d/f, the label "Core's K"): LOW, wider under ADL.**
- Sites: RC.lean:59 and :143, risk-exit.ts:24, risk.ts:25, goal.md.
- Core has two indices, kLong and kShort (SO:151-167). A short LP's kShort moves opposite to "mark + funding paid to longs".
  The band is symmetric, so the direction is harmless.
- The scaling is not harmless. On a side with oi < raw (after a bankrupt liquidation shrinks OI, TradeAndLiqOps:340-375), the
  loser's kSide moves by oi/raw·Δ per raw unit.
- `window_path`'s k is the per-EFFECTIVE-unit drain, i.e. mark + funding. lpCovers sizes L*/W in effective units:
  `sideEff`, RC:890-904, :1515-1530.
- At oi/raw = 1/2, Core's kSide moves 20% while mark + funding moves 40%. The statement as written holds, but `hb` fails
  (R6Window.lean A2: `loserDk 500 1000 4e7 = 2e7·K_SCALE`, and `¬ inBand` at +40%).
- The parentheticals ("mark plus funding paid to longs") are right. The user text says "price-plus-funding index" and is fine.
- Fix in words: replace "Core's K" with "the LP's K move in price units per effective unit (= mark move + funding paid to longs
  since the lock; equals Core's kSide move only while the side's oi = raw)".

**A4 (e, "after every price update"): LOW, ambiguous.**
- Sites: risk-exit.ts:52 and spec:147 (user text).
- `inBand` must hold after every event. That includes UpdateOracles that only charge funding with an unchanged price, which is
  exactly what FUND22/23 use.
- A reader may not count those as "price updates". The developer sites say "oracle update" and are right.
- Covered exits / `leg` events do not move K (`step_leg_kp`), and only UpdateOracle calls `applySidePay` in Core. So no other
  event needs to be named.
- Fix: "after every oracle update (including ones that only charge funding)".

**A5 (b, "the next lock check restarts the window"): LOW, wider.**
- Site: risk-exit.ts:60 and spec:155.
- Only a LANDED `lpCovers` re-anchors. A check fails while the LP is under its lock, and then nothing restarts. The spec:136-138
  wording "(it lands only if the LP then covers its lock)" is right.
- Fix: "the next lock check that passes restarts the window".

**A6 (c, mark condition): HELD.** The user text says "when you close, the price is at most 20% above the price at that check",
which is `hp` (p1 ≤ p0 + ⌈p0·σ/1e4⌉) taken at the exit only. That is right: K, not the mark, is what is checked during the window.
`pSig_covers_20pct` gives the 20% to σ-edge direction. Rounding is conservative (it is a ceiling).

**A7 (d, sign convention): HELD.** In `Path.step`, `fund f` / `upd p f` add f to k, and f > 0 means shorts pay longs. So "funding
paid by shorts pushes it up, … whichever side the pool is on" is right for the model index (see A3 for Core's per-side indices).

**A8 (g, band rounding): HELD.** "Within 20%" means 5|x| ≤ p0, which `band_20pct` places inside ⌈p0/5⌉. This is narrower by
< 1 atom and conservative. With σ > 2000, or a SetDials change after the lock, the lock σ stays ≥ 2000, so the 20% text remains
conservative.

**A9 (h, binder completeness): HELD for binders, with a gap noted.**
- All 11 binders are listed with their status in the docstring (RiskControllerCapitalV8.lean:495-526), the spec table
  (spec:49-58) and C19.
- The gap: the model has no liquidation/ADL event. An ADL that shrinks the LP's effective leg would count as U/D in the model
  and can break `hUa`/`hDa` formally, even though it is conservative in substance.
- Fix in words: add "no liquidation/ADL on the LP's market since the lock (or: ADL leg moves are assumed covered)" to the
  ASSUMED list. Or narrow "any path" to "any path of oracle updates and covered exits".
- The residual "1 atom per settle" also omits the per-update loser-K ceil on an ADL'd side (≤ 1 K-unit per raw per update,
  SO:145-147, :164). Add it to the residual.

**A10 (i, FUND22/FUND23): HELD.**
- The only difference between the two runs is n1, the trough depth (115 updates gives −23%, 99 gives −19.8%). Both have the same
  hand-off (100 units), Σ funding back to 0, and the same 91 price updates to +19.9% (log :54-57, :69-72).
- FUND22 is refused 107, FUND23 lands, and alice's balance is unchanged in both. 30 ok / 0 failed on 9caf1d01 (log :7, :44, :78).
- Limits:
  - Row 6 computes K = p0 + Σprice + Σfunding in the harness. It does not read Core's kSide. That is fine here, because oi = raw
    on this book.
  - Only the lower (favourable-to-a-short-LP) edge is exercised. There is no long-LP mirror row.

## Lists

- **PROVEN** (kernel, scratch): the 16 h / 16.5 h in/out of the band at 10%/8h; at oi/raw = 1/2, Core's kSide moves half of
  mark + funding, and `¬ inBand` at +40%; the K_ZERO/K_SCALE scale of "20% of K0". Already in the repo: `window_path`,
  `band_20pct`, `pSig_covers_20pct`, `k_sub_p`, `step_leg_kp`.
- **TESTED** (read from the log, not re-run): FUND22 refused 107 and FUND23 lands, 30/0 on 9caf1d01.
- **ASSUMED:** hUa, hDa, hbook, hfees, hpost (as stated); that the model k corresponds to Core per-effective-unit drain with no
  ADL in the window (unstated, see A3/A9); that the Variants/*.lean and RC.lean diffs are comment-only (checked by reading, ELF
  not rebuilt).
- **UNRESOLVED:** whether `hbook` ("conservative" while gains are pending) holds in every case. Pending gains burn first against
  later losses (K:757-782), but this was not proved. Whether an ADL during the window can actually refuse an in-band exit was not
  tested.
- **Not covered:** case 3/5 exits (the text's "you can close it" also covers holders whose exit does not hand off into the LP);
  fee rounding beyond the stated 2 atoms; the e2e was not re-run (as instructed); the Variants were not built.
