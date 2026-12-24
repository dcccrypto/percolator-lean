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
| spec (contract; the ONE statement of every guarantee: §Theorems, §Named-row facts) | docs/feed-relay-spec.md |
| result (latest round) | ~/leanmig/lanes/lean-feedrelay-fix12/RESULT.md (claims with evidence ids: CLAIMS.tsv in the same directory) |
| proofs kept out of the ELF | `Companions/FeedRelayVerify.lean` (a theorem in FeedRelay.lean changes the ELF) |
| long-run sim | `tests/FeedRelayFundingSim.lean` (`new`, `r9`, `both` = new + r9 + r10claim, `r10claim`) |

## What the relay claims now (fix round 12, no runtime change since round 10)
Single source (fix round 12): every guarantee has exactly ONE statement, in the spec (`docs/feed-relay-spec.md`): **§Theorems**
(each kernel-checked theorem, its Lean signature copied verbatim with every premise, and its scope) and **§Named-row facts** (what named sim / e2e rows
assert, with the row selection, and what is not claimed). This README, FeedRelay.lean, the client, the e2e and the sim name a theorem and
point there; none restates it. Anything not in those two sections is not claimed. There is no fitted or empirical bound (PROD-021). Round
history (r1-r12) is in git and in each round's RESULT.md (`~/leanmig/lanes/lean-feedrelay-fix*/RESULT.md`).
- Theorems (names only; statements: spec §Theorems): T1H `trk_hold_dist_bound`, T1H-C `relay_vs_core_alone`, T1R `trk_gate_run_bound`,
  T1R-C `trk_gate_run_bound_C`, T1S `trk_raw_bound`, T1S0 `trk_raw_bound_alpha0`, G10 `gate_halved_tracking_held`, G15 `crankHolds_near`,
  G16 `hold_tolerance`, `far_hold_cost`, R2 `held_landing_grow`, R-GROW `grow_le_one`, R-CONS `fundRunB_conserve`, R-GAP `fundRunB_gap_le`.
- Named rows (spec §Named-row facts): the counter-example rows (sim `r10claim`, also inside `both`), the FALL rows, G8X.
- e2e evidence rows for the funding theorems: `*.conservation`, `*.gap-exact-bound`; `*.loss-per-landing` is a named-row check on landings that are not `cut`.
- Not claimed: anything outside §Theorems' premises and §Named-row facts' rows (spec §Named-row facts).

## Oracles: what each check checks and when it is switched off
"Off" means not checked for the rest of the row. Every line prints how many slots / attempts it covered and the reason it stopped. An
oracle that never switched on prints `not active` (sim) or a `NOTE … not checked` line (e2e), never an ok. No check has slack, and none
prints a positive margin and reads ok: a positive `max(lag-bound)` is a FAIL.

| oracle | sim (`tests/FeedRelayFundingSim.lean`) | e2e long (`e2e/feedrelay-longrun-e2e.ts`) | switched off |
|---|---|---|---|
| T1R `trk_gate_run_bound` | `T1R[n/T] max(lag-bound)` per row: the theorem's conclusion with B = max over the prefix of max(rmF, lr + v) | row `<id>.T1R`, the same B, per attempt | the first slot where a hypothesis of the theorem fails (the printed reason names it; spec §Theorems T1R); e2e also at the first missed slot (see below) |
| T1S `trk_raw_bound` (α > 0) | `T1S[…]`: the theorem's conclusion, with the free constants chosen as in the e2e column | row `<id>.T1S` (v = the raw source's largest move, L = ⌈(10⁴ − α)·v/α⌉, vₑ = ⌈(L + v)·α/10⁴⌉, C = max over the prefix of max(rmF, lr + vₑ)) | as T1R with vₑ for v, plus the first slot where the outlier clamp binds; at α = 0 it is T1S0 / T1R (spec §Theorems T1S) |
| T1H `trk_hold_dist_bound` | `T1H[…]`: the theorem's conclusion with H = max over the prefix of hd | row `<id>.T1H`, the same H | the first slot where a hypothesis of the theorem fails (spec §Theorems T1H); e2e also at the first missed slot (see below) |
| T1H-C `relay_vs_core_alone` | `T1H-C[…]`: the theorem's conclusion (relay mark vs Core alone's mark) | row `<id>.T1H-C` | T1H off, or a hypothesis of the theorem fails (spec §Theorems T1H-C) |
| counter-example (`rev` rows) | `COUNTER-EXAMPLE ROW` line: asserted in `new` mode (spec §Named-row facts) | NOTE `<id>.vs-core-alone-h-counter` (INFO; not asserted) | never (sim); not a check (e2e) |
| FALL rows | `FALL (…)` summary (spec §Named-row facts: row selection, what is and is not asserted) | `<id>.max-lag-le-full-step` | never |
| funding, gate rules | conservation, EXACT-BOUND, LOSS>1, LOSS-OTHER, NOOP, ZEROPAY, CAP0WAIT, HALVEDTRK, BAD-HOLD, AGE, BIG, FAR-HOLD, HZN (funding theorems: spec §Theorems R-CONS, R-GAP; LOSS>1 / loss-per-landing is a named-row check on landings that are not `cut`, motivated by R2, R-GROW) | conservation, every-landing-exact, mark-step-reserved, every-hold-exact, holds-write-only-ewma, ewma-advances, gap-*, loss-per-landing, no-noop-landing, zero-pay-landings, no-hold-outside-band, no-far-hold, within-horizon | never |
| INFO | lags vs target / raw for relay, Core alone, cadence-2; slots where relay > Core alone | NOTE `<id>.lag-info` (also the keeper's missed slots) | not a check |
| deleted in fix round 11 | FARB, T1R / T1S "at the current mark + 1% + 2", VS-K2, the cmp rows, VS-CORE on non-`rev` rows | `far-regime-bound`, `tracking-bound` / `raw-tracking` / `hold-dist-bound` / `vs-core-alone-h` with slack, `vs-core-alone`, NOTE `vs-core-alone-h-out` | - |

"Missed slot" in the e2e (self-attack P2, fix round 11): an attempt whose slot as read by the keeper, or whose EXECUTED slot (a hold's
transaction slot, a landing's Core `lastOracleSlot`), is not exactly one after the previous attempt's, or an attempt the harness skipped
(0x7e, 0x12c). All four theorem oracles switch off there (the scope of the theorems: spec §Theorems).

Per-row coverage of the council-named rows on the final long runs (`<n>/2500` = attempts on which the oracle was checked, then why it
switched off). An oracle stops either where a hypothesis of the theorem fails or at the first missed slot; the reason is printed in each cell.
Nothing is claimed for an
attempt after the switch-off.

Long run g1 (`e2e/out/feedrelay-fix12-long-g1`; g2 is the same ELF and file on a second run: the keeper's missed slots fall elsewhere, so the prefixes differ).
These runs are from before the exact half step (upstream issue #405, 23 Dec 2026): at an odd maxMove `fH` is now half of the full step (25000 at $100 and
maxMove 5, not 20000).

| row | T1R | T1S | T1H | T1H-C |
|---|---|---|---|---|
| E1 | 18/2500 (off: a missed slot (attempt 18: 3 slot(s) missed so far)) | 18/2500 (off: a missed slot (attempt 18: 3 slot(s) missed so far)) | 18/2500 (off: a missed slot (attempt 18: 3 slot(s) missed so far)) | 18/2500 (off: T1H off: a missed slot (attempt 18: 3 slot(s) missed so far)) |
| E2 | 8/2500 (off: a missed slot (attempt 8: 3 slot(s) missed so far)) | 8/2500 (off: a missed slot (attempt 8: 3 slot(s) missed so far)) | 8/2500 (off: a missed slot (attempt 8: 3 slot(s) missed so far)) | 8/2500 (off: T1H off: a missed slot (attempt 8: 3 slot(s) missed so far)) |
| E6 | 1/2500 (off: a missed slot (attempt 1: 1 slot(s) missed so far)) | 1/2500 (off: a missed slot (attempt 1: 1 slot(s) missed so far)) | 1/2500 (off: a missed slot (attempt 1: 1 slot(s) missed so far)) | 1/2500 (off: T1H off: a missed slot (attempt 1: 1 slot(s) missed so far)) |
| E8 | 99/2500 (off: 2v 100000 > min fF 50000) | 99/2500 (off: the maxDev outlier clamp binds (the target is not the plain ) | 99/2500 (off: target move 50000 > min fH 20000) | 99/2500 (off: T1H off: target move 50000 > min fH 20000) |
| REV5 | 2/2500 (off: 2v 194000 > min fF 50000) | - (α = 0: T1S is T1R) | 2/2500 (off: target move 97000 > min fH 20000) | 2/2500 (off: T1H off: target move 97000 > min fH 20000) |
| RS2 | 1/2500 (off: 2v 20002 > min fF 20000) | - (α = 0: T1S is T1R) | 1/2500 (off: target move 10001 > min fH 10000) | 1/2500 (off: T1H off: target move 10001 > min fH 10000) |
| V1 | 1/2500 (off: v 23010 > min fH 19995 and B 50000 >= min H 49989) | - (α = 0: T1S is T1R) | 0 (off at 0: target move 23010 > min fH 20000) | 0 (off at 0: T1H off: target move 23010 > min fH 20000) |
| G4L | 0 (off at 0: 2v 20020 > min fF 20000) | - (α = 0: T1S is T1R) | 0 (off at 0: target move 10010 > min fH 10000) | 0 (off at 0: T1H off: target move 10010 > min fH 10000) |
| FALL5 | 1/2500 (off: 2v 50000 > min fF 49987) | - (α = 0: T1S is T1R) | 0 (off at 0: target move 25000 > min fH 20000) | 0 (off at 0: T1H off: target move 25000 > min fH 20000) |
| FALL7 | 0 (off at 0: v 35000 > min fH 30000 and B 70000 >= min H 50001) | - (α = 0: T1S is T1R) | 0 (off at 0: target move 35000 > min fH 30000) | 0 (off at 0: T1H off: target move 35000 > min fH 30000) |
| FALL9 | 0 (off at 0: v 55555 > min fH 49382 and B 111110 >= min H 61729) | - (α = 0: T1S is T1R) | 0 (off at 0: target move 55555 > min fH 49382) | 0 (off at 0: T1H off: target move 55555 > min fH 49382) |

All 52 long rows, g1: T1R checked on 46 of 52 rows, 31389 attempts; T1S checked on 12 of 52 rows, 12636 attempts; T1H checked on 42 of 52 rows, 30897 attempts; T1H-C checked on 42 of 52 rows, 30897 attempts (of 130000 attempts). g2: T1R checked on 45 of 52 rows, 33433 attempts; T1S checked on 11 of 52 rows, 14667 attempts; T1H checked on 41 of 52 rows, 32941 attempts; T1H-C checked on 41 of 52 rows, 32941 attempts. The sim, which cranks every slot, checks the same four theorems on 2,599,471 (T1R), 317,097 (T1S), 2,335,399 (T1H) and 2,335,343 (T1H-C) of 3,999,700 slots (evidence: sim `both`, ORACLE COVERAGE). The e2e keeper cranks 52 markets at once and misses EXECUTED slots on most rows, so its theorem checks are prefixes of the row, short where the machine is loaded; that is the honest coverage, not a claim beyond them.
