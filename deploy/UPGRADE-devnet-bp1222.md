# UPGRADE.md: devnet upgrade to the bp1222 Core + Vault (NOT executed)

Status: prepared, nothing sent. A devnet upgrade needs Khubair's yes (deploy guard). Mainnet is out of scope: mainnet still has Toly's a653dcf bytes and needs its own decision.

Fill in once the council lands (see "Pin"): `CORE_REV` = percolator-lean `release-src/core-236-1222` SHA in `deploy/release.json` `coreRev`; ELFs = the six release ELFs built from that SHA (hashes below were rebuilt on Linux CI and on a Mac and agree).

## What changes on devnet

Only two programs change. Account layouts are unchanged (`Percolator/Layout.lean` has no diff), so no account migration and no re-init.

| program | id (devnet) | now (sha256, bytes) | after (sha256, bytes) | change | what it fixes |
|---|---|---|---|---|---|
| percolator (Core) | `ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT` | `a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26`, 113664 | `19499573dcb5d06a0afaf599acbd2cb8b6f9d45f40eefd24b3db7dc9c99d1568`, 114000 | +336 B | Toly #236/#237: close against the AMM no longer fails with 103 after an ADL |
| percolator_vault | `9WMBu7CpDBv6bAnDjzJPH6p5kEiQTgqffZfDUcrpkuDC` | `593c60c71659f3d562efa83f6765a81bb02de784a616705c823cc99bdb4d1066`, 63288 | `abffc0196a2bdc86a626a7eb5907c8e02cafad9fe3747482a328303d870ec4e2`, 69120 | +5832 B | Toly #194: new Op 9 `SettleMaturedWithdrawVault` (permissionless settle of a matured queued withdrawal) |

Unchanged (hash and bytes as on devnet today): oracle_adapter `CdMvnHBwjEsmRNTJoNqq4txLGkLKUfWXuK9qSgCZ5NMa` (2b4c1e5a), reward_module `7tayXVJQLWK4Rx3H6Y5Z6yG8ndKHZ9YnBvsUfK1TLUrg` (90d26feb), insurance_module `2A8UFukf12jpqD3SSrxSLmtVD4tLrKriSirho9XcKGCY` (6602dad3), oracle_amm_matcher `ETWjNLCCfc6XNJYHrdbRwZ1Ds43tMdTseA5GkRfbHJjf` (763e3465), and the eight companions. (The companions' certified hashes are re-checked by the CI of percolator-lean#47; if any moves, this file is wrong and the plan below must be redone.)

Devnet facts read on 22 Dec with `solana program show` (read-only): both programs are upgradeable (BPFLoaderUpgradeab1e), upgrade authority `D7nJbvUtW5hpWkUHY2qf4Xb69WLG72bUkoNjparfeYMm`, programdata length = ELF length (113664 and 63288), so there is NO slack: both must be extended before the upgrade. Core programdata `7v4SBkhvw7todTKBHkKDTyT6s54B24n5Fjj5Efua76dz`, vault programdata `2Jst85WpLDUBNjP2FkwPjQ4ksBNrTqcSrTq8QDPu9ZaY`.

## Prerequisites

1. Tooling: agave `solana` CLI >= 4.x. CLI 3.1.15 (the one on this Mac) rejects the certified SBPFv3 ELFs client-side (`deploy/rehearsal/cli-3.1.15-rejects-sbpfv3.log`).
2. The six release ELFs from CORE_REV in one directory `ELF_DIR`, checked: `node deploy/check-release.mjs --pin-dir <pin checkout of CORE_REV>` then `deploy/build-certified.sh --use-built ELF_DIR` (prints MATCH for all). The two ELFs to upload are `ELF_DIR/percolator.so` and `ELF_DIR/percolator_vault.so`.
3. Keys: the upgrade authority keypair `D7nJbv...` (`AUTH`) and a funded devnet payer (`PAYER`, may be the same). SOL: extend costs about 0.001 SOL (Core) + 0.015 SOL (vault) at the devnet rent read today; each buffer holds the full ELF rent (about 0.29 SOL Core, 0.18 SOL vault) and is refunded by the upgrade. Plan on 1 SOL free.
4. Stop the things that would race the upgrade: the keeper `LEAN_CLEANUP` stays unset (it is off by default); pause nothing else, an upgrade is atomic per program.
5. Record the pre-state: `solana program dump ELSn3t5... pre-core.so -u devnet` and the same for the vault, `sha256` must equal the "now" column. These two files are also the rollback bytes (the release ELFs `~/leanmig/work/toly-sync-1222/elf-release/{percolator,percolator_vault}.so` are the same bytes).

## Order and commands (devnet only; `-u devnet`)

Order: vault first, then Core. Reason: Op 9 on the vault only CPIs Core's existing WithdrawCollateral, so the new vault works on the old Core; the Core fix is independent and the riskier kernel change goes last, after the vault check passed. Either order is safe; neither program calls a new Core opcode.

For each program P in (percolator_vault, percolator), with ID, ELF and EXTRA = 5832 (vault) or 336 (Core):

1. Extend (no authority needed, payer pays): `solana program extend ID EXTRA -u devnet -k PAYER`. Check: `solana program show ID -u devnet` shows Data Length 69120 (vault) or 114000 (Core). Extending first is harmless: the old ELF still runs in a longer programdata.
2. Write the buffer: `solana program write-buffer ELF_DIR/P.so -u devnet -k PAYER --buffer BUFFER_KEYPAIR --buffer-authority AUTH`.
3. Verify the buffer BEFORE upgrading: `solana program dump BUFFER buf.so -u devnet && sha256sum buf.so` must equal the "after" hash (the dump may carry a zero tail; compare the first N bytes, as `deploy/verify-onchain.mjs --allow-zero-tail` does).
4. Upgrade: `solana program upgrade BUFFER ID --upgrade-authority AUTH -u devnet -k PAYER`.
5. Verify on chain: `node deploy/verify-onchain.mjs --release deploy/release.json --cluster devnet --only P` -> PASS with the "after" hash and the same authority. The upgrade also leaves the buffer closed and its rent returned to PAYER.

Smoke after both are up (devnet, our test accounts only):
- Vault: the percolator-lean `boring_96_vault_dust_pending` scenario is the local equivalent; on devnet send an Op 9 to a matured dust receipt (or run the keeper with `LEAN_CLEANUP=vault9` WITHOUT `--live`/`LEAN_LIVE=1`: dry mode simulates and logs `DRY would send cleanup ...` and sends nothing; see `docs/lean-keeper.md` "Clean-up ops").
- Core: a close-against-AMM on a market after an ADL (the #236 witness) must no longer return 103; the existing soak markets exercise the non-ADL paths, watch the keeper health for new error codes for one hour.
- Then switch the keeper on (keeper PR percolator-oracle-keeper#573): `LEAN_CLEANUP=deadleg` needs no program upgrade (a653dcf already accepts Op 13 on a cap-0 leg), `vault9` only after the vault smoke (+ `LEAN_CLEANUP_VAULTS` JSON). The keeper does not serve a vault with `withdrawDelaySlots == 0` (Op 9 pays the request-time cap there, Op 3 pays live); all 10 devnet vaults read on 22 Dec have delay 6 or 30 and lockup 0.
- Update `deploy/config/test/fixtures/stack-manifest.devnet.fixture.json` and `deploy/rehearsal/devnet-readonly.log` with the new on-chain reading in a follow-up PR.

## Rollback

Programdata cannot shrink, but a smaller ELF can be deployed into a longer programdata, so the old bytes can always be restored:
`solana program write-buffer pre-core.so ...` then `solana program upgrade BUFFER ID --upgrade-authority AUTH -u devnet` (same steps 2-5 with the "now" hash). Do this per program independently.
- Rollback leaves the extended length (113664+336 etc.) and the old ELF; harmless.
- State written by new code stays valid for the old code: no layout change. After a vault rollback, a receipt settled by Op 9 is a normal burned/closed receipt. A Core rollback re-opens the #236 103 failure and nothing else.
- Failure before step 4 needs no rollback: close the buffer (`solana program close BUFFER -u devnet --bootstrap-authority AUTH`) and the rent returns.
- If the authority key is lost the upgrade is not possible at all; that is not changed by this plan.

## What this upgrade does not do

- #367 (Toly's Op 9 can still be blocked by a top-up of the receipt (only when the vault has lockupSlots > 0) or a re-queue (only when withdrawDelaySlots > 0)) is NOT fixed by the vault bytes above, which are exactly Toly's pinned `abffc019` build. Keepers cannot work around it. Known limit, filed upstream.
- No automatic Op 8 (`CancelVaultAmmExit`) sender: the keeper sends it only when `matcherCtx` is configured for that vault.
- The Core #336 fix (`aa2a1484`) is NOT in these bytes (Toly #366: do not deploy it).
- RiskController (`46pAXG...`) keeps its transcription of the a653dcf kernel; it is stricter than the new Core where #236/#237 relaxed a refusal (documented in `deploy/backports/toly-236-237/README.md`). That cannot create a loss, it can only refuse an exit the Core would allow.
- Nothing here touches mainnet.
