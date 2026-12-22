# Backport: full close refused after an ADL (Toly #236, #237)

Adopted by the release set in #47. This folder alone changes no program and does not touch `release.json`.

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

**Tests** (in `fix.patch`): `boring_97_issue236...` (Toly's: the short side is the ADL'd counterparty) and `boring_97b_issue236_mirror...`
(ours: the long side is the counterparty). Both fail 103 on the release ELF and pass on the backport ELF.

    deploy/backports/toly-236-237/verify.sh /path/to/clone

rebuilds both ELFs from source, checks both hashes, and requires both tests to fail on release / pass on backport. CI runs the same script.

**Proofs** (`proofs.patch`, 19 files under `Percolator/Verify` plus 3 doc files, on top of base 6e14984). The new kernel picks the reduction
amount from {requested, leg raw basis}, so the old statements about `bilateralReduceCore` are false. Restated: `reduction_prefix`,
`bilateralReduceCore_checked_sides`, `bilateralReduceCore_book`, and two private helpers; new file `ConjAssumption.lean` (tactic, no axioms).
No new axiom, sorry, admit or native_decide. Whole library (`lake build Percolator`) is green in CI, see the PR.

**Known limits**
- Kernel mutants (11 plus a control, `ci/mutants-236`): 7 killed by the tests; 4 survive (K01, K02, K06 defensive guards, K09 `requirePosRemEff` condition).
- A partial close that leaves such a remainder still fails 103.
- This does not clear a leg that the ADL itself left with close cap 0 on its own. Op 13 does, and a653dcf already accepts it with cap 0
  on an active market (`Kernels.lean:498-500`), so the keeper `deadleg` job needs no further program change.
- RiskController copies this kernel on chain (`RiskController.lean` `simM1`) and in its proofs (`RiskControllerExitV8.lean` `m1`). Its copy
  keeps the old refusal, so it stays stricter than Core. The RC v8 e2e was run on both the release Core and this Core: 212/0 exits and
  74/0 main on each. No scenario has an RC-held leg as the counterparty that gets auto-cleared (untested).
- The program grows by 336 bytes: `solana program extend` first (see UPGRADE).
