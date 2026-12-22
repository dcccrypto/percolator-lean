# UPGRADE.md: devnet upgrade of the Core to 19499573 (NOT executed)

Status: prepared, nothing sent. Sending needs a keyed connection and the upgrade authority; this lane does not deploy. Mainnet is out of scope: mainnet still has Toly's a653dcf bytes and needs its own decision.

`CORE_REV` = percolator-lean `release-src/core-236-1222` SHA in `deploy/release.json` `coreRev` (fa4e408f4, set by PR #47). The ELF to upload is the one built from that SHA (rebuilt on Linux CI and on a Mac, hashes agree).

## What changes on devnet

One program changes. The vault is NOT touched (Toly #194 / vault Op 9 is not in this set). Account layouts are unchanged (`Percolator/Layout.lean` has no diff): no account migration, no re-init.

| program | id (devnet) | now (sha256, bytes) | after (sha256, bytes) | change | what it fixes |
|---|---|---|---|---|---|
| percolator (Core) | `ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT` | `a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26`, 113664 | `19499573dcb5d06a0afaf599acbd2cb8b6f9d45f40eefd24b3db7dc9c99d1568`, 114000 | +336 B | Toly #236/#237: a full close against the AMM no longer fails with 103 after an ADL |

Unchanged (hash and bytes as on devnet today): percolator_vault `9WMBu7CpDBv6bAnDjzJPH6p5kEiQTgqffZfDUcrpkuDC` (593c60c7), oracle_adapter `CdMvnHBwjEsmRNTJoNqq4txLGkLKUfWXuK9qSgCZ5NMa` (2b4c1e5a), reward_module `7tayXVJQLWK4Rx3H6Y5Z6yG8ndKHZ9YnBvsUfK1TLUrg` (90d26feb), insurance_module `2A8UFukf12jpqD3SSrxSLmtVD4tLrKriSirho9XcKGCY` (6602dad3), oracle_amm_matcher `ETWjNLCCfc6XNJYHrdbRwZ1Ds43tMdTseA5GkRfbHJjf` (763e3465), and the companions. The companions' certified hashes are re-checked by the CI of percolator-lean#47; if any moves, this file is wrong and the plan must be redone.

Devnet facts read on 22 Dec (read-only; `solana program show` and `solana program dump`): the Core is upgradeable (BPFLoaderUpgradeab1e), upgrade authority `D7nJbvUtW5hpWkUHY2qf4Xb69WLG72bUkoNjparfeYMm`, programdata `7v4SBkhvw7todTKBHkKDTyT6s54B24n5Fjj5Efua76dz`, length = ELF length = 113664, so there is NO slack: extend first. The dumped devnet Core is byte-identical to the release Core (sha256 `a79323f1...`).

## Prerequisites

1. Tooling: agave `solana` CLI >= 4.x. CLI 3.1.15 (the one on this Mac) rejects the certified SBPFv3 ELFs client-side (`deploy/rehearsal/cli-3.1.15-rejects-sbpfv3.log`).
2. The release ELFs from CORE_REV in one directory `ELF_DIR`, checked: `node deploy/check-release.mjs --pin-dir <pin checkout of CORE_REV>`, then `deploy/build-certified.sh --use-built ELF_DIR` (prints MATCH for all). The ELF to upload is `ELF_DIR/percolator.so`.
3. Keys: the upgrade authority keypair `D7nJbv...` (`AUTH`) and a funded devnet payer (`PAYER`, may be the same). SOL: extend costs about 0.001 SOL; the buffer holds the full ELF rent (about 0.29 SOL) and is refunded by the upgrade. Plan on 0.5 SOL free.
4. Nothing to stop: an upgrade is atomic for the program. The keeper clean-up flags (`LEAN_CLEANUP`) are off by default and are not part of this release.
5. Record the pre-state: `solana program dump ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT pre-core.so -u devnet`; its sha256 must equal the "now" hash. This file is also the rollback bytes (same bytes as `~/leanmig/work/toly-sync-1222/elf-release/percolator.so`).

## Commands (devnet only; `-u devnet`)

1. Extend by 336 (no authority needed, payer pays): `solana program extend ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT 336 -u devnet -k PAYER`. Check: `solana program show ELSn3t5... -u devnet` shows Data Length 114000. Extending first is harmless: the old ELF still runs in a longer programdata.
2. Write the buffer: `solana program write-buffer ELF_DIR/percolator.so -u devnet -k PAYER --buffer BUFFER_KEYPAIR --buffer-authority AUTH`.
3. Verify the buffer BEFORE upgrading: `solana program dump BUFFER buf.so -u devnet`; the first 114000 bytes must hash to `19499573...` (the dump may carry a zero tail; `deploy/verify-onchain.mjs --allow-zero-tail` does this comparison).
4. Upgrade: `solana program upgrade BUFFER ELSn3t5... --upgrade-authority AUTH -u devnet -k PAYER`.
5. Verify on chain: `node deploy/verify-onchain.mjs --release deploy/release.json --cluster devnet --only percolator` -> PASS with the "after" hash and the same authority. The upgrade closes the buffer and returns its rent to PAYER.

Smoke after the upgrade (devnet, our test accounts only):
- A close against the AMM on a market after an ADL (the #236 witness, `boring_97`) must no longer return 103. The existing soak markets exercise the non-ADL paths: watch the keeper health for new error codes for one hour.
- Run the RiskController v8 e2e (`companions/e2e/v8/e2e-risk-v8.sh`) against the new Core; it was green on the new bytes locally (212/0 exits, 74/0 main).

## Rollback

Programdata cannot shrink, but a smaller ELF can be deployed into a longer programdata, so the old bytes can always be restored: `solana program write-buffer pre-core.so ...` then `solana program upgrade BUFFER ELSn3t5... --upgrade-authority AUTH -u devnet` (steps 2-5 with the "now" hash).
- Rollback leaves the extended length (113664 + 336) and the old ELF; harmless.
- No layout change, so state written by the new Core stays valid for the old one. A rollback re-opens the #236 103 failure and nothing else. Positions the new Core cleared simply stay cleared.
- Failure before step 4 needs no rollback: close the buffer (`solana program close BUFFER -u devnet --bootstrap-authority AUTH`) and the rent returns.
- If the authority key is lost, no upgrade is possible; this plan does not change that.

## What this upgrade does not do

- No vault change: Toly #194 (vault Op 9, permissionless settle of a matured queued withdrawal) is held outside this set (percolator-lean#44, council blocked), so a 1-share request can still pin a vault's AMM exit.
- The Core #336 fix (`aa2a1484`) is NOT in these bytes (Toly #366: do not deploy it); verified in `evidence-45/aa2a1484-check.txt`.
- It does not clear a leg that the ADL itself left with close cap 0; Op 13 does, and a653dcf already accepts Op 13 on such a leg.
- RiskController (`46pAXG...`) keeps its transcription of the a653dcf kernel; it is stricter than the new Core where #236/#237 relaxed a refusal (`deploy/backports/toly-236-237/README.md`). That can only refuse an exit the Core would allow, not lose funds.
- Other holders' sizes: a clear raises the other holders' effective size by under 2 atoms (README Known limits).
- Nothing here touches mainnet.
