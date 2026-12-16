# feed-relay (companion index)

The FeedRelay companion follows the reference layout (one Lean file per program under `Companions/`), so its files live in the shared package, not in this directory:

| what | path (under ~/leanmig/companions) |
|---|---|
| program (Lean, theorems, runtime) | `Companions/FeedRelay.lean` (module `Companions.FeedRelay`) |
| TS client (builders + parsers) | `client/feedrelay.ts` |
| build + certify ELF (lean-svm 4adb202, `--certify`) | `build-feedrelay.sh` -> `build/percolator_feed_relay.so` |
| RED mutants | `make-variants-feedrelay.sh` -> `build/feedrelay_*.so` |
| e2e harness (own port 19299) | `e2e/e2e-feedrelay.sh`, scenario `e2e/feedrelay-e2e.ts` |
| logs / evidence | `logs/elf-feedrelay-*.log`, `logs/axioms-feedrelay.log`, `e2e/out/feedrelay-*/` |
| spec (contract) | ~/orch-lab/kb/lean/specs/feed-relay.md |
| result (latest round) | ~/leanmig/lanes/lean-feedrelay-fix11/RESULT.md (claims with evidence ids: CLAIMS.tsv in the same directory) |
| proofs kept out of the ELF | `Companions/FeedRelayVerify.lean` (a theorem in FeedRelay.lean changes the ELF) |
| long-run sim | `tests/FeedRelayFundingSim.lean` (`new`, `r9`, `both` = new + r9 + r10claim, `r10claim`) |

## What the relay claims now (fix round 11, no runtime change since round 10)
Each line names its evidence; anything not listed here is not claimed. There is no fitted or empirical bound (PROD-021). Round history
(r1-r11) is in git and in each round's RESULT.md (`~/leanmig/lanes/lean-feedrelay-fix*/RESULT.md`).
- Proven (Lean kernel, run model `gStep`, an every-slot keeper; a keeper that misses a slot is outside all of them). No lemma says
  `handleCrank`'s state step is `gStep`; the runtime pieces equal the model (`gateRefusesU_eq`, `pricePlanU_eq`, `crankHoldsU_eq`,
  `nearU_eq`, `holdHznOf_eq`, `farTrackU_eq`).
  - T1H `trk_hold_dist_bound`: with one run constant `H` at least every slot's `⌈oldP·5/10⁴⌉`, if the mark starts within `H` of the target,
    the target moves at most `v` per slot with `v ≤ fH` (Core's dt = 1 half clamp at the mark) and `v ≤ fF`, and on every slot `hd ≤ H`,
    `H + fH ≤ hd + fF` and the lag budgets `lr, lrH ≤ H` (true with the runtime terms), then the mark is within `H` of the target after
    every slot (the full statement: FeedRelay.lean, `trk_hold_dist_bound`).
  - T1H-C `relay_vs_core_alone`: under T1H's premise, with Core alone starting on the target and `v` at most its own half clamp, Core alone
    stays on the target and the relay is within `H` of it.
  - T1R `trk_gate_run_bound` and T1S `trk_raw_bound`: a run-constant bound under the hypotheses at each theorem.
  - `far_hold_cost`: a hold at a halved slot leaves the mark at most one floored half clamp further from the target than landing at that
    slot would.
- Not claimed: any bound on the relay's lag outside those premises, against the target or against Core alone. FARB (round 10) is deleted.
- Named rows that assert something about the lag (facts about those rows, not general claims):
  - Counter-examples: "relay lag ≤ Core-alone lag + H" is FALSE on sim rows ATK (maxMove 3-11), CTRL, ZZ, TINY, LIN, REV-L (61 rows
    with FAR-EDGE in `r10claim`, also inside `both`), every slot. The REV-L rows print an excess of 145.9 / 291.9 / 572.4 bp after 500 /
    1000 / 2000 slots. The e2e prints the same quantity as a NOTE (`*.vs-core-alone-h-counter` on REV5, REV3, ZZ11, TINY, REVL) and does
    not assert it: its keeper misses executed slots under load, and the counter-example needs one that lands every slot.
  - FALL rows (council r11): the source falls `⌊fF(mark)/2⌋` every slot. The relay's largest lag ≤ Core alone's largest lag (sim 15 rows,
    e2e FALL5 / FALL7 / FALL9 `max-lag-le-core-alone`). The per-slot form is NOT claimed: it fails on 3-5 early slots of every row.
- Funding: conservation `fundRunB_conserve` (e2e `*.conservation`), per-landing shortfall `fundRunB_gap_le` (e2e `*.gap-exact-bound`),
  ≤ 1 unit per landing `held_landing_grow` (e2e `*.loss-per-landing`). G8 / G8X (sim, named rows): the relay collects at least what Core
  alone collects on every row (0% to 99.9% of the formula by row).

## Oracles: what each check checks and when it is switched off
"Off" means not checked for the rest of the row. Every line prints how many slots / attempts it covered and the reason it stopped. An
oracle that never switched on prints `not active` (sim) or a `NOTE … not checked` line (e2e), never an ok. No check has slack, and none
prints a positive margin and reads ok: a positive `max(lag-bound)` is a FAIL.

| oracle | sim (`tests/FeedRelayFundingSim.lean`) | e2e long (`e2e/feedrelay-longrun-e2e.ts`) | switched off |
|---|---|---|---|
| T1R `trk_gate_run_bound` | `T1R[n/T] max(lag-bound)` per row: mark vs target ≤ B, B = max over the prefix of max(rmF, lr + v) | row `<id>.T1R`, same bound, per attempt | at the first slot where `2v > min fF`, or `v > min fH` and `B ≥ min H`, or holdDt < 2, or the start condition fails; e2e also at the first missed slot (see below) |
| T1S `trk_raw_bound` (α > 0) | `T1S[…]`: mark vs RAW source ≤ C + L | row `<id>.T1S` | as T1R with vₑ = ⌈(L+v)α/10⁴⌉, plus the first slot where the maxDev clamp binds; at α = 0 it is T1R (the target is the raw source) |
| T1H `trk_hold_dist_bound` | `T1H[…]`: mark vs target ≤ H = max ⌈5 bp⌉ over the prefix | row `<id>.T1H` | first slot with the target's largest move `v > min fH`, or `H > min(hd + fF − fH)`, or the start more than H away; e2e also at the first missed slot (see below) |
| T1H-C `relay_vs_core_alone` | `T1H-C[…]`: relay mark vs Core alone's mark ≤ H | row `<id>.T1H-C` | T1H off, or `v` above Core alone's own half clamp, or the targets differ, or Core alone does not start on the target |
| counter-example (`rev` rows) | `COUNTER-EXAMPLE (asserted > 0)`: relay lag − (Core-alone lag + H) | NOTE `<id>.vs-core-alone-h-counter` (INFO: the excess on the every-slot prefix and over the whole row; not asserted) | never (sim); not a check (e2e) |
| FALL rows | `FALL (…)` summary: largest lag relay ≤ Core alone | `<id>.max-lag-le-core-alone` | never |
| funding, gate rules | conservation, EXACT-BOUND, LOSS>1, LOSS-OTHER, NOOP, ZEROPAY, CAP0WAIT, HALVEDTRK, BAD-HOLD, AGE, BIG, FAR-HOLD, HZN | conservation, every-landing-exact, mark-step-reserved, every-hold-exact, holds-write-only-ewma, ewma-advances, gap-*, loss-per-landing, no-noop-landing, zero-pay-landings, no-hold-outside-band, no-far-hold, within-horizon | never |
| INFO | lags vs target / raw for relay, Core alone, cadence-2; slots where relay > Core alone | NOTE `<id>.lag-info` (also the keeper's missed slots) | not a check |
| deleted in fix round 11 | FARB, T1R / T1S "at the current mark + 1% + 2", VS-K2, the cmp rows, VS-CORE on non-`rev` rows | `far-regime-bound`, `tracking-bound` / `raw-tracking` / `hold-dist-bound` / `vs-core-alone-h` with slack, `vs-core-alone`, NOTE `vs-core-alone-h-out` | - |

"Missed slot" in the e2e (self-attack P2, fix round 11): an attempt whose slot as read by the keeper, or whose EXECUTED slot (a hold's
transaction slot, a landing's Core `lastOracleSlot`), is not exactly one after the previous attempt's, or an attempt the harness skipped
(0x7e, 0x12c). All four theorem oracles switch off there, because every theorem assumes a crank in every slot.

Per-row coverage of the council-named rows on the final long runs (`<n>/2500` = attempts on which the oracle was checked, then why it
switched off). An oracle stops either where the theorem's premise fails (E1 / E2 at attempt 99: `2v > fF`; RS2 / V1 / G4L / FALL: the
source moves faster than `fH` or than `fF / 2` from the start) or at the first missed slot (E6, E8, REV5 here). Nothing is claimed for an
attempt after the switch-off.

Long run g5 (`e2e/out/feedrelay-fix11-long-g5`; g6 is the same except where a missed slot falls):

| row | T1R | T1S | T1H | T1H-C |
|---|---|---|---|---|
| E1 | 99/2500 (off: 2v 60000 > min fF 50000) | 99/2500 (off: 2ve 6000000 > min fF 50000) | 99/2500 (off: target move 30000 > min fH 20000) | 99/2500 (off: T1H off: target move 30000 > min fH 20000) |
| E2 | 99/2500 (off: 2v 60000 > min fF 50000) | 99/2500 (off: 2ve 6000000 > min fF 50000) | 99/2500 (off: target move 30000 > min fH 20000) | 99/2500 (off: T1H off: target move 30000 > min fH 20000) |
| E6 | 179/2500 (off: a missed slot (attempt 179: 1 slot(s) missed so far)) | 179/2500 (off: a missed slot (attempt 179: 1 slot(s) missed so far)) | 179/2500 (off: a missed slot (attempt 179: 1 slot(s) missed so far)) | 179/2500 (off: T1H off: a missed slot (attempt 179: 1 slot(s) missed so far) |
| E8 | 32/2500 (off: a missed slot (attempt 32: 2 slot(s) missed so far)) | 32/2500 (off: a missed slot (attempt 32: 2 slot(s) missed so far)) | 32/2500 (off: a missed slot (attempt 32: 2 slot(s) missed so far)) | 32/2500 (off: T1H off: a missed slot (attempt 32: 2 slot(s) missed so far)) |
| REV5 | 2/2500 (off: a missed slot (attempt 2: 1 slot(s) missed so far)) | - (α = 0: T1S is T1R) | 2/2500 (off: a missed slot (attempt 2: 1 slot(s) missed so far)) | 2/2500 (off: T1H off: a missed slot (attempt 2: 1 slot(s) missed so far)) |
| RS2 | 1/2500 (off: 2v 20002 > min fF 20000) | - (α = 0: T1S is T1R) | 1/2500 (off: target move 10001 > min fH 10000) | 1/2500 (off: T1H off: target move 10001 > min fH 10000) |
| V1 | 1/2500 (off: v 23010 > min fH 19995 and B 50000 >= min H 49989) | - (α = 0: T1S is T1R) | 0 (off at 0: target move 23010 > min fH 20000) | 0 (off at 0: T1H off: target move 23010 > min fH 20000) |
| G4L | 0 (off at 0: 2v 20020 > min fF 20000) | - (α = 0: T1S is T1R) | 0 (off at 0: target move 10010 > min fH 10000) | 0 (off at 0: T1H off: target move 10010 > min fH 10000) |
| FALL5 | 1/2500 (off: 2v 50000 > min fF 49987) | - (α = 0: T1S is T1R) | 0 (off at 0: target move 25000 > min fH 20000) | 0 (off at 0: T1H off: target move 25000 > min fH 20000) |
| FALL7 | 0 (off at 0: v 35000 > min fH 30000 and B 70000 >= min H 50001) | - (α = 0: T1S is T1R) | 0 (off at 0: target move 35000 > min fH 30000) | 0 (off at 0: T1H off: target move 35000 > min fH 30000) |
| FALL9 | 0 (off at 0: v 55555 > min fH 49382 and B 111110 >= min H 61729) | - (α = 0: T1S is T1R) | 0 (off at 0: target move 55555 > min fH 49382) | 0 (off at 0: T1H off: target move 55555 > min fH 49382) |

All 52 long rows, g5: T1R checked on 46 of 52 rows, 5955 attempts; T1S checked on 12 of 52 rows, 1196 attempts; T1H checked on 42 of 52 rows, 5803 attempts; T1H-C checked on 42 of 52 rows, 5803 attempts (of 130000 attempts). g6: T1R checked on 46 of 52 rows, 4446 attempts; T1S checked on 12 of 52 rows, 885 attempts; T1H checked on 42 of 52 rows, 4366 attempts; T1H-C checked on 42 of 52 rows, 4366 attempts. The sim, which cranks every slot, checks the same four theorems on 2,599,471 (T1R), 317,097 (T1S), 2,335,399 (T1H) and 2,335,343 (T1H-C) of 3,999,700 slots (evidence: sim `both`, ORACLE COVERAGE). The e2e keeper cranks 52 markets at once and misses EXECUTED slots within the first few hundred attempts on most rows, so its theorem checks are short prefixes; that is the honest coverage, not a claim beyond them.
