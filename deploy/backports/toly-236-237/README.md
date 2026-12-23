# Backport: full close refused after an ADL (Toly #236, #237)

Adopted by the release set (`deploy/release.json`, PR #47): Core `19499573`. The vault is unchanged (`593c60c7`); Toly's #194 (vault Op 9) is not in the set.

**Bug in the release** (`percolator.so` a79323f1, Toly a653dcf). Alice is long against the AMM. An ADL has hit the short side. Alice
closes her whole position and gets 103: her close would leave the AMM's short leg with a remainder too small to close, and
`bilateralReduceCore` refuses that (`Core/Kernels.lean:921-927`). She is stuck until other trades change the AMM's leg.
Smallest case: long side oi 4 / raw 4, short side oi 4 / raw 6, Alice raw 1, AMM raw 3.

**Fix**: Toly's `1f5b322` (#236) and `5803a0d` (#237), program and test only (`fix.patch`). Proof repair in `proofs.patch`. A full close goes through, and a counterparty remainder
with close cap 0 is cleared in the same instruction. #237 is needed because #236 alone leaves the AMM with a leg that blocks the next
opposite trade. A partial close that leaves such a remainder still fails 103.

| | sha256 | bytes |
|---|---|---|
| release | a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26 | 113664 |
| backport | 19499573dcb5d06a0afaf599acbd2cb8b6f9d45f40eefd24b3db7dc9c99d1568 | 114000 |

**Tests** (in `fix.patch`, run by `verify.sh` with the filter `boring_97`, four tests; all four fail 103 on the release ELF and pass on the backport ELF):
- `boring_97_issue236...` (Toly's: the short side is the ADL'd counterparty);
- `boring_97b_issue236_mirror...` (ours: the long side is the counterparty);
- `boring_97c_issue236_other_holder_effective_size` (ours: the size change of the holder who is not cleared, see Known limits);
- `boring_97d_issue236_mode4_one_atom_overshoot` (ours: pins the mode 4 one-atom overshoot, see Known limits).

    deploy/backports/toly-236-237/verify.sh /path/to/clone

rebuilds both ELFs from source, checks both hashes, and requires the four tests to fail on release / pass on backport. CI runs the same script.

**Proofs** (`proofs.patch`, 19 files under `Percolator/Verify` plus 3 doc files, on top of base 6e14984). The new kernel picks the reduction
amount from {requested, leg raw basis}, so the old statements about `bilateralReduceCore` are false. Restated: `reduction_prefix`,
`bilateralReduceCore_checked_sides`, `bilateralReduceCore_book`, and two private helpers; new file `ConjAssumption.lean` (tactic, no axioms).
No new axiom, sorry, admit or native_decide. The whole library (`lake build Percolator`) is built on the release pin by the `proofs` workflow on branch `ci/proofs-bp236-full` (six chained groups); the run link and its result are in the PR description, not here, because the run outlasts the PR checks.

**Known limits**
- Other holders' size changes. Clearing the dead remainder removes it from the short side's raw total, so the other holders' effective size (raw x oi / market raw) rises. In `boring_97` s_other holds raw 3: effective 3*4/6 = 2 before the close, 3*3/3 = 3 after; its raw basis, side and capital are untouched. In the council's cases the floored sizes rise by exactly 2 atoms for one holder and by 3 in total across three holders (about $0.003 at $1,000 per unit; 3 atoms is the council's example, not a ceiling); in `boring_97` oi equals the effective size of the single remaining holder; with several holders the sum of their floored effective sizes can be below oi. `boring_97c` pins the 2 -> 3 case of `boring_97`; it does not pin a general bound. Pinned by `boring_97c`.
- Mode 4 can overshoot by one atom. The AMM is short raw 3 = 2 effective, the taker is long 1, and the AMM buys 2 in mode 4: step 1 closes 1 and clears the AMM's other atom, the last 1 is opened fresh, so the AMM ends long 1 instead of flat and oi is 4/4 instead of 3/3. Under 2 atoms of drift; no funds lost or stuck; it needs the holder's signature or its matcher, and our OracleAmmMatcher refuses mode 4 while an ADL is active. The release ELF refuses this trade with 103. Pinned by `boring_97d`.
- Proof gap. The restated theorems say what the new kernel reduces by, but not when the whole leg is cleared (only if the other side is fully closed and the close cap is 0). The kernel obeys it (brute force over 248,842 states with oi 1-8 and 1.2M random states in the council, plus a cap-1 LiteSVM case) but no theorem or mutant pins it (`TypedKernelInvPfl.lean:364-376`, `TypedPnlSolvent.lean:589-604`).
- Kernel mutants (11 plus a control, `ci/mutants-236`): 7 killed by the tests; 4 survive (K01, K02, K06 defensive guards; K09 `requirePosRemEff`, whose only caller passes true).
- A partial close that leaves such a remainder still fails 103.
- This does not clear a leg that the ADL itself left with close cap 0 on its own. Op 13 does, and a653dcf already accepts it with cap 0 on an active market (`Kernels.lean:498-500`).
- RiskController copies this kernel on chain (`RiskController.lean` `simM1`) and in its proofs (`RiskControllerExitV8.lean` `m1`). Its copy keeps the old refusal, so it stays stricter than Core. The RC v8 e2e ran on both the release Core and this Core: 212/0 exits and 74/0 main on each. No scenario has an RC-held leg as the counterparty that gets auto-cleared (untested).
- The program grows by 336 bytes; the devnet upgrade that was run (with its log) is in `deploy/UPGRADE-devnet-bp1222.md`.

Note on the two test comments: `fix.patch` was corrected (the `boring_97c` assert message and the `boring_97d` doc comment no longer say "< 2 atoms"). The same two lines in the pin tree `release-src/core-236-1222` @ `fa4e408f4` (`svm-runner/src/boring_tests.rs`) still read "< 2 atoms": they are test text, no program byte depends on them, and changing the pin tree would move `coreRev`.
