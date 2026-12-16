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
| result (latest round) | ~/leanmig/lanes/lean-feedrelay-fix10/RESULT.md (claims with evidence ids: CLAIMS.tsv in the same directory) |
| proofs kept out of the ELF | `Companions/FeedRelayVerify.lean` (a theorem in FeedRelay.lean changes the ELF) |
| long-run sim | `tests/FeedRelayFundingSim.lean` (`new`, `r9`, `both`, `r10claim`) |

## What the relay claims now (fix round 10)
Each line names its evidence; anything not listed here is not claimed. Round history (r1-r10) is in git and in each round's RESULT.md
(`~/leanmig/lanes/lean-feedrelay-fix*/RESULT.md`); it is not restated here.
- Proven (Lean kernel, run model `gStep`): T1H `trk_hold_dist_bound`: while the target moves at most Core's dt = 1 half clamp per slot,
  the mark is within `H = ⌈oldP·5/10⁴⌉` atoms of the target after every slot. T1H-C `relay_vs_core_alone`: under the same premise Core
  alone is on the target, so the relay is within `H` of it. `far_hold_cost`: a hold at a halved slot leaves the mark at most one floored
  half clamp further from the target than landing at that slot would. No lemma says `handleCrank`'s state step is `gStep`; the runtime
  pieces equal the model (`gateRefusesU_eq`, `pricePlanU_eq`, `crankHoldsU_eq`, `nearU_eq`, `holdHznOf_eq`, `farTrackU_eq`).
- Not a property (stated counter-examples): outside T1H's premise the relay's lag is not bounded by Core alone's lag + `H`. On a source
  that reverses, the relay (faster than Core alone on the way out) can be further from the returned target; the excess has no fixed
  bound (sim REV-L: 145.8 / 291.9 / 572.3 bp after a 500 / 1000 / 2000-slot trend). Sim rows ATK, CTRL, ZZ, TINY, LIN, REV-L; e2e
  `*.vs-core-alone-h-counter` rows REV5, REV3, ZZ11, TINY, REVL. These e2e rows need a keeper that lands every slot: with about 10% of
  slots missed, Core alone is slowed too and the excess can vanish (fix10 RED runs under load), so they are never counted as mutant kills.
- Tested (sim FARB, e2e `*.far-regime-bound`): in the far scope (`2·fH < fF`, `fH < H`, `maxStaleness ≥ 3`), once a landing is within
  `H + fF` of the target, landings stay within `H + fF` and held slots within `H + fF + v`, plus `(H + fF)/100 + 2` atoms of rounding,
  while each slot's target move is at most `fF/2`.
- Funding: conservation `fundRunB_conserve` (e2e `*.conservation`), per-landing shortfall `fundRunB_gap_le` (e2e `*.gap-exact-bound`).
  G8 per regime: sim `G8X SWEEP` (128 rows): the relay collects at least what Core alone collects on every row (0% to 99.9% of the formula by
  row); units above the carry bound are dropped and counted in the conservation identity.
