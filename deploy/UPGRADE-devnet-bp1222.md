# UPGRADE.md: devnet upgrade of the Core to 19499573 (NOT executed)

Status: prepared, nothing sent. Sending needs a keyed connection and the upgrade authority; this lane does not deploy. Mainnet is out of scope: mainnet still has Toly's a653dcf bytes and needs its own decision.

`CORE_REV` = percolator-lean `release-src/core-236-1222` SHA in `deploy/release.json` `coreRev` (fa4e408f4, set by PR #47). The ELF to upload is the one built from that SHA (rebuilt on Linux CI and on a Mac, hashes agree).

## What changes on devnet

One program changes. The vault is NOT touched (Toly #194 / vault Op 9 is not in this set). Account layouts are unchanged (`Percolator/Layout.lean` has no diff): no account migration, no re-init.

| program | id (devnet) | now (sha256, bytes) | after (sha256, bytes) | change | what it fixes |
|---|---|---|---|---|---|
| percolator (Core) | `ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT` | `a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26`, 113664 | `19499573dcb5d06a0afaf599acbd2cb8b6f9d45f40eefd24b3db7dc9c99d1568`, 114000 | +336 B (the upgrade resizes programdata to the 114000 B ELF, see Devnet facts) | Toly #236/#237: a full close against the AMM no longer fails with 103 after an ADL |

Unchanged (hash and bytes as on devnet today): percolator_vault `9WMBu7CpDBv6bAnDjzJPH6p5kEiQTgqffZfDUcrpkuDC` (593c60c7), oracle_adapter `CdMvnHBwjEsmRNTJoNqq4txLGkLKUfWXuK9qSgCZ5NMa` (2b4c1e5a), reward_module `7tayXVJQLWK4Rx3H6Y5Z6yG8ndKHZ9YnBvsUfK1TLUrg` (90d26feb), insurance_module `2A8UFukf12jpqD3SSrxSLmtVD4tLrKriSirho9XcKGCY` (6602dad3), oracle_amm_matcher `ETWjNLCCfc6XNJYHrdbRwZ1Ds43tMdTseA5GkRfbHJjf` (763e3465), and the companions. The companions' certified hashes are re-checked by the CI of percolator-lean#47; if any moves, this file is wrong and the plan must be redone.

Devnet facts read on 22 Dec (read-only; `solana program show`, `solana program dump`, `solana feature status`): the Core is upgradeable (BPFLoaderUpgradeab1e), upgrade authority `D7nJbvUtW5hpWkUHY2qf4Xb69WLG72bUkoNjparfeYMm`, programdata `7v4SBkhvw7todTKBHkKDTyT6s54B24n5Fjj5Efua76dz`, length = ELF length = 113664. The dumped devnet Core is byte-identical to the release Core (sha256 `a79323f1...`). Feature SIMD-0433 (`EhisBfVtGvEA8bVCVN5VMaYEaX6iTfoUrmcDi8LY7Kxy`, "Loader V3 Set Program Data to ELF Length") is active on devnet since epoch 1223. With it, the Upgrade instruction sets programdata to the new ELF length, up or down (agave v4.4.2 `programs/bpf_loader/src/lib.rs`, Upgrade; the buffer's rent pays for it and the rest is refunded). So no separate `extend` is needed: expected programdata length 113664 -> 114000 on upgrade, and 114000 -> 113664 on rollback. This comes from the loader source plus the devnet feature state, and from a local agave 4.4.2 validator (113664 -> 114000 -> 113664 without extending). It has NOT been run on devnet. `solana program extend` of fewer than 10,240 B is refused by the CLI, and is not needed.

## Prerequisites

1. Tooling: agave `solana` CLI >= 4.x. CLI 3.1.15 (the one on this Mac) rejects the certified SBPFv3 ELFs client-side (`deploy/rehearsal/cli-3.1.15-rejects-sbpfv3.log`).
2. The release ELFs from CORE_REV in one directory `ELF_DIR`, checked: `node deploy/check-release.mjs --pin-dir <pin checkout of CORE_REV>`, then `deploy/build-certified.sh --use-built ELF_DIR` (prints MATCH for all). The ELF to upload is `ELF_DIR/percolator.so`.
3. Keys: the upgrade authority keypair `D7nJbv...` (`AUTH`) and a funded devnet payer (`PAYER`, may be the same). SOL: the buffer holds the full ELF rent (read it with `solana rent 114000 -u devnet`) and the upgrade refunds what programdata does not need to the spill account. Plan on 1 SOL free in PAYER.
4. Nothing to stop: an upgrade is atomic for the program. The keeper clean-up flags (`LEAN_CLEANUP`) are off by default and are not part of this release.
5. Record the pre-state: `solana program dump ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT pre-core.so -u devnet`; its sha256 must equal the "now" hash. This file is also the rollback bytes (same bytes as `~/leanmig/work/toly-sync-1222/elf-release/percolator.so`).

## Commands (devnet only; `-u devnet`)

1. Write the buffer: `solana program write-buffer ELF_DIR/percolator.so -u devnet -k PAYER --buffer BUFFER_KEYPAIR --buffer-authority AUTH`.
2. Verify the buffer BEFORE upgrading: `solana program dump BUFFER buf.so -u devnet`, then both of: `head -c 114000 buf.so | shasum -a 256` must print `19499573dcb5d06a0afaf599acbd2cb8b6f9d45f40eefd24b3db7dc9c99d1568`, and `tail -c +114001 buf.so | tr -d '\0' | wc -c` must print `0` (nothing but zeros after the ELF; verify-onchain.mjs reads programs, not buffers).
3. Upgrade: `solana program upgrade BUFFER ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT --upgrade-authority AUTH -u devnet -k PAYER`. Programdata becomes 114000 B (see Devnet facts); the buffer is closed and the surplus lamports go to the loader's spill account (which account the CLI passes is not checked here; read the balances before and after).
4. Verify on chain: `node deploy/verify-onchain.mjs --rpc https://api.devnet.solana.com --release deploy/release.json --devnet-ids --cluster devnet --expect-authority D7nJbvUtW5hpWkUHY2qf4Xb69WLG72bUkoNjparfeYMm --only percolator --allow-zero-tail` -> PASS with the "after" hash and the same authority. Before the upgrade the same command prints FAIL and exits 1 (run read-only on 22 Dec: `/Users/khubair/leanmig/lanes/backport-land-1222/evidence-47/rollback-check-readonly.txt`, section "forward check"). The check reads finalized state and may print FAIL for some seconds after a good upgrade; retry before concluding anything.

Smoke after the upgrade (devnet, our test accounts only):
- A close against the AMM on a market after an ADL (the #236 witness, `boring_97`) must no longer return 103. The existing soak markets exercise the non-ADL paths: watch the keeper health for new error codes for one hour.
- Run the RiskController v8 e2e against the new Core: it ran green locally on exactly the release set (212/0 exits, 74/0 main, hash-gated); `risk-adl-e2e.ts` is the RC suite closest to the change: it ran on exactly this set with 24 ok / 0 failed (RC v8 e2e, log `/Users/khubair/leanmig/lanes/backport-land-1222/evidence-47/rc-exact/exact-adl.log`; summarised in the PR description).

## Rollback

The old bytes can always be restored: upload `pre-core.so` (Prerequisites item 5) as a buffer and upgrade: `solana program write-buffer pre-core.so -u devnet -k PAYER --buffer BUFFER2_KEYPAIR --buffer-authority AUTH`, check the buffer: `solana program dump BUFFER2 buf2.so -u devnet`, then `head -c 113664 buf2.so | shasum -a 256` must print `a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26` and `tail -c +113665 buf2.so | tr -d '\0' | wc -c` must print `0`, then `solana program upgrade BUFFER2 ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT --upgrade-authority AUTH -u devnet -k PAYER`.
- Verify the rollback with the manifest of the old release, not `deploy/release.json` (that one expects 19499573 and prints FAIL on a correct rollback): `git show 6a79208f4:deploy/release.json > /tmp/release-prev.json`, then the step 4 command with `--release /tmp/release-prev.json`. Run read-only against today's old bytes it prints PASS and exits 0 (`/Users/khubair/leanmig/lanes/backport-land-1222/evidence-47/rollback-check-readonly.txt`, section "rollback check").
- Expected programdata length after the rollback: 113664 (SIMD-0433 sets it to the ELF length).
- No layout change, so state written by the new Core stays valid for the old one. A rollback re-opens the #236 103 failure and nothing else. Positions the new Core cleared simply stay cleared.
- Failure before step 3 needs no rollback: close the buffer (`solana program close BUFFER --authority AUTH --recipient PAYER -u devnet`) and the rent returns.
- If the authority key is lost, no upgrade is possible; this plan does not change that.

## What this upgrade does not do

- No vault change: Toly #194 (vault Op 9, permissionless settle of a matured queued withdrawal) is held outside this set (percolator-lean#44, council blocked), so a 1-share request can still pin a vault's AMM exit.
- The Core #336 fix (`aa2a1484`) is NOT in these bytes (Toly #366: do not deploy it); checked on 22 Dec by ancestry against every origin branch head of percolator-lean (record: the lane's evidence-45/aa2a1484-check.txt, not in this repo).
- It does not clear a leg that the ADL itself left with close cap 0; Op 13 does, and a653dcf already accepts Op 13 on such a leg.
- RiskController (`46pAXG...`) keeps its transcription of the a653dcf kernel; it is stricter than the new Core where #236/#237 relaxed a refusal (`deploy/backports/toly-236-237/README.md`). That can only refuse an exit the Core would allow, not lose funds.
- Other holders' sizes: a clear raises the other holders' floored effective sizes: one holder by exactly 2 atoms in the council's case, three holders by 3 in total (about $0.003 at $1,000 per unit; 3 atoms is the council's example, not a ceiling; README Known limits).
- Toly #265 (liquidation uses per-leg health, so one leg of a healthy cross portfolio can be liquidated) and #266 (InsuranceModule WithdrawInsurance ignores minPayout unless ix.len == 17) are closed as completed upstream (aeyakovenko/percolator-lean, 21 Dec). Their fixes are not in this set: it is a653dcf program code plus #236/#237 only. No test in this lane covers #265/#266.
- Nothing here touches mainnet.
