# Backport: full close refused after an ADL (Toly #236, #237)

Not adopted yet: `release.json` is unchanged. Merging this folder changes no program.

**Bug in the release** (`percolator.so` a79323f1, Toly a653dcf). Alice is long against the AMM. An ADL has hit the short side. Alice
closes her whole position and gets 103: her close would leave the AMM's short leg with a remainder too small to close, and
`bilateralReduceCore` refuses that (`Core/Kernels.lean:921-927`). She is stuck until other trades change the AMM's leg.
Smallest case: long side oi 4 / raw 4, short side oi 4 / raw 6, Alice raw 1, AMM raw 3.

**Fix**: Toly's `1f5b322` (#236) and `5803a0d` (#237), program and test only. A full close goes through, and a counterparty remainder
with close cap 0 is cleared in the same instruction. #237 is needed because #236 alone leaves the AMM with a leg that blocks the next
opposite trade. A partial close that leaves such a remainder still fails 103.

| | sha256 | bytes |
|---|---|---|
| release | a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26 | 113664 |
| backport | 19499573dcb5d06a0afaf599acbd2cb8b6f9d45f40eefd24b3db7dc9c99d1568 | 114000 |

**Test**: `boring_97_issue236...` (in `fix.patch`).

    deploy/backports/toly-236-237/verify.sh /path/to/clone

rebuilds both ELFs from source, checks both hashes, and requires fail on release / pass on backport. CI runs the same script.

**To adopt**
- Proofs: not ported, and the change breaks some. Of the 28 a653dcf proof files that name `bilateralReduceCore`, at least
  `TypedPnlSolvent` (line 581) and `TypedKernelInvPfl` (line 360) stop building; files that import them were not reached
  (https://github.com/dcccrypto/percolator-lean/actions/runs/50989271152). Port Toly's later proofs or repair these before adopting.
- Keeper: this does not clear a leg that the ADL itself left with close cap 0. That still needs Op 13, which our keeper never sends.
- RiskController copies this kernel on chain (`RiskController.lean` `simM1`) and in its proofs (`RiskControllerExitV8.lean` `m1`). Its copy
  keeps the old refusal, so it stays stricter than Core. Rerun the RC v8 e2e on the new Core before adopting; update the copy later.
- The Core hash is pinned in `release.json`, `companions/ci/check-elf.sh` and the e2e runners (`git grep a79323f1`).
- The program grows by 336 bytes: `solana program extend` first.
- Lite council.
