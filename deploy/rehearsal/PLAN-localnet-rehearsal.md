# Deploy plan (FINAL): localnet

DRY RUN. Nothing in this file was executed. Commands contain placeholders only (`<...>`); no key material is ever read by the planner.

## Parameters
- cluster localnet; loader BPF upgradeable v3 (`BPFLoaderUpgradeab1e11111111111111111111111`)
- rent source rpc: 6960 lamports/byte-year x threshold 1 (account overhead 128 B) -- read from the RPC (Rent sysvar + getMinimumBalanceForRentExemption)
- priority fee 1000000 micro-lamports/CU; write chunk 960 B/tx; CU limits create/write/deploy = 2820/2670/2970 (set-upgrade-authority carries no priority fee)
- SOL/USD not given

## Costs per program (SOL)

| # | program | role | ELF B | maxLen | writes | txs | rent program | rent programdata | buffer rent (refunded) | fees | net |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | betagate (canary) | addon | 15664 | 15664 | 17 | 20 | 0.001141 | 0.110226 | 0.110170 | 0.000161 | 0.111528 |
| 2 | oracle_adapter | core | 25152 | 31440 | 27 | 30 | 0.001141 | 0.220026 | 0.176206 | 0.000238 | 0.221406 |
| 3 | launcher | addon | 75888 | 75888 | 80 | 83 | 0.001141 | 0.529385 | 0.529329 | 0.000644 | 0.531170 |
| | **total** | | | | | | 0.003424 | 0.859637 | 0.815705 | 0.001043 | **0.864104** |

Net = program rent + programdata rent + fees (buffer rent returns to the payer when the deploy lands). Programdata rent is permanently locked while the program exists.
**Deployer balance required: 1.672120 SOL** = peak 1.393433 + 20% margin 0.278687.

## Order and why
1. Offline key generation (below). 2. Pre-flight. 3. The smallest program first as a canary (full write, dump-hash, deploy, verify, authority, verify), then the rest one at a time. 4. Each program is taken to its final authority BEFORE the next one starts, so at most one program is under the hot deployer key at any time. 5. 2-RPC verify of everything.

## Offline steps (signing machine, no network)

**key.1** OFFLINE, on the signing machine. Program-id keypairs: one per program (random, or vanity via grind). Back them up before any deploy; losing one means the program can never be re-deployed at that id.

```sh
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:betagate>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:oracle_adapter>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:launcher>   # or: solana-keygen grind --starts-with <PREFIX>:1
```

**key.2** Buffer keypairs (one per program, so an interrupted write can be resumed or closed).

```sh
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:betagate>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:oracle_adapter>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:launcher>
```

**key.3** Write <IDS_JSON> (name -> program id; public keys only) from the program keypairs; every verify step reads it.

```sh
node deploy/make-ids.mjs --out <IDS_JSON> betagate=<PROGRAM_KEYPAIR:betagate> oracle_adapter=<PROGRAM_KEYPAIR:oracle_adapter> launcher=<PROGRAM_KEYPAIR:launcher>
```

## Pre-flight
```sh
# pre.1: Node >= 20; the solana CLI must be agave >= 4.x (4.4.2 rehearsed). CLI 3.1.15 REJECTS the certified SBPFv3 ELFs client-side (it does not know the v3 feature id); do not work around it with --skip-feature-verify.
node --version && solana --version
# pre.2: release.json agrees with the repo hash files AND with the Core pin (<PIN_DIR> must be the a653dcf checkout, clean: checked); every ELF in <ELF_DIR> is byte-identical to the certified hash. --use-built is a WEAKER guarantee than a rebuild: it hashes files, nothing is rebuilt
node deploy/check-release.mjs --pin-dir <PIN_DIR> && deploy/build-certified.sh --use-built <ELF_DIR>
# pre.3: localnet: loader exists, SBPFv3 feature active
node deploy/check-cluster.mjs --rpc <RPC_URL> --cluster localnet --elf-dir <ELF_DIR>
# pre.4: rent parameters are cluster state: re-run the planner with --rent-source rpc on the day
solana rent 0 -u <RPC_URL>  # and: node deploy/plan.mjs --cluster localnet --rent-source rpc --rpc <RPC_URL>
# pre.5: deployer needs >= 1.672120 SOL (peak 1.393433 + 20% margin)
solana balance <DEPLOYER_PUBKEY> -u <RPC_URL>
```

## Canary: betagate (addon) -- 5ea86b11c0533dda, 15664 B, authority: `burn` [planned]

**betagate.1 write-buffer**: 17 write txs of 960 B; buffer rent 0.110170 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/percolator_betagate.so --buffer <BUFFER_KEYPAIR:betagate> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 1000000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:betagate> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**betagate.2 verify-buffer**: buffer bytes must hash to the certified 5ea86b11c0533dda (15664 B) BEFORE deploy
```sh
solana program dump <BUFFER:betagate> <ELF_DIR>/dump-percolator_betagate.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-percolator_betagate.so | cut -d' ' -f1)" = "5ea86b11c0533ddaefecbbbb07cbca5ac3541a5c2d906a76b47a1ad710fba8a2"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step betagate.1) and investigate the ELF directory and the RPC.

**betagate.3 deploy**: creates program (0.001141 SOL) + programdata (15709 B, 0.110226 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:betagate> --program-id <PROGRAM_KEYPAIR:betagate> --max-len 15664 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 1000000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:betagate> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step betagate.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step betagate.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**betagate.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster localnet --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only betagate --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:betagate> --buffer <new buffer> ...), or stop the whole procedure.

**betagate.5 authority** (IRREVERSIBLE): BURN: the program becomes immutable. IRREVERSIBLE.
```sh
solana program set-upgrade-authority <PROGRAM_ID:betagate> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --final
```
Abort / rollback: Irreversible once confirmed: do NOT run this step unless step betagate.4 passed (it reads BOTH RPCs: rpc1 and rpc2 must be independent providers). If the tx errored, re-run it; if unsure whether it landed, read the authority with verify-onchain (--cluster localnet --expect-authority none) first.

**betagate.6 verify-authority**: authority is now None (burned)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster localnet --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only betagate --expect-authority none --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

## oracle_adapter (core) -- 2b4c1e5a6cffe486, 25152 B, authority: `squads:7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV` timelock 72h [planned]

**oracle_adapter.1 write-buffer**: 27 write txs of 960 B; buffer rent 0.176206 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/oracle_adapter.so --buffer <BUFFER_KEYPAIR:oracle_adapter> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 1000000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:oracle_adapter> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**oracle_adapter.2 verify-buffer**: buffer bytes must hash to the certified 2b4c1e5a6cffe486 (25152 B) BEFORE deploy
```sh
solana program dump <BUFFER:oracle_adapter> <ELF_DIR>/dump-oracle_adapter.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-oracle_adapter.so | cut -d' ' -f1)" = "2b4c1e5a6cffe48634e00213b1ff4a4a5c15350a540b7c4b0dc0b957beba4182"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step oracle_adapter.1) and investigate the ELF directory and the RPC.

**oracle_adapter.3 deploy**: creates program (0.001141 SOL) + programdata (31485 B, 0.220026 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:oracle_adapter> --program-id <PROGRAM_KEYPAIR:oracle_adapter> --max-len 31440 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 1000000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:oracle_adapter> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step oracle_adapter.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step oracle_adapter.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**oracle_adapter.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster localnet --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only oracle_adapter --expect-authority <DEPLOYER_PUBKEY> --allow-zero-tail --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:oracle_adapter> --buffer <new buffer> ...), or stop the whole procedure.

**oracle_adapter.5 authority**: hand the upgrade authority to the Squads vault 7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV
```sh
solana program set-upgrade-authority <PROGRAM_ID:oracle_adapter> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority 7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**oracle_adapter.6 verify-authority**: authority is now 7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster localnet --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only oracle_adapter --expect-authority 7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV --prior-authority <DEPLOYER_PUBKEY> --allow-zero-tail --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after oracle_adapter.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:oracle_adapter>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## launcher (addon) -- f8089e568cbbdde6, 75888 B, authority: `squads:7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV` timelock 72h [planned]

**launcher.1 write-buffer**: 80 write txs of 960 B; buffer rent 0.529329 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/percolator_launcher.so --buffer <BUFFER_KEYPAIR:launcher> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 1000000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:launcher> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**launcher.2 verify-buffer**: buffer bytes must hash to the certified f8089e568cbbdde6 (75888 B) BEFORE deploy
```sh
solana program dump <BUFFER:launcher> <ELF_DIR>/dump-percolator_launcher.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-percolator_launcher.so | cut -d' ' -f1)" = "f8089e568cbbdde677076ac78a47b23c978d8d988d5a90f6a72e8a7dd26424b3"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step launcher.1) and investigate the ELF directory and the RPC.

**launcher.3 deploy**: creates program (0.001141 SOL) + programdata (75933 B, 0.529385 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:launcher> --program-id <PROGRAM_KEYPAIR:launcher> --max-len 75888 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 1000000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:launcher> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step launcher.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step launcher.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**launcher.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster localnet --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only launcher --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:launcher> --buffer <new buffer> ...), or stop the whole procedure.

**launcher.5 authority**: hand the upgrade authority to the Squads vault 7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV
```sh
solana program set-upgrade-authority <PROGRAM_ID:launcher> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority 7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**launcher.6 verify-authority**: authority is now 7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster localnet --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only launcher --expect-authority 7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after launcher.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:launcher>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## Post-flight
```sh
# post.1: 2-RPC verify of everything: bytes, loader, executable, authority. Both RPCs must agree. Keep the output with the release record. --allow-zero-tail is present because some program has maxLen > len: only an all-zero tail is accepted.
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --release <RELEASE_JSON> --program-id-map <IDS_JSON> --expect-authority-from <PLAN_JSON> --cluster localnet --allow-zero-tail
# post.2: human cross-check: owner, programdata address, authority, last deploy slot, data length of every program
solana program show <PROGRAM_ID:betagate> -u <RPC_URL> && solana program show <PROGRAM_ID:oracle_adapter> -u <RPC_URL> && solana program show <PROGRAM_ID:launcher> -u <RPC_URL>
# post.3: program-id keypairs have no further on-chain use unless the program is closed
archive plan.json, verify output, ids.json, program keypair public keys; keep program keypairs offline
```

## Loader choice
BPF upgradeable loader v3 (`BPFLoaderUpgradeab1e...`). Loader v4 exists in the runtime but its CLI/tooling path (`solana program-v4`) is still labelled unstable in the pinned CLI, Squads program-upgrade proposals and explorers target v3, and verifiers (verify-onchain, solana-verify, explorers) read v3 ProgramData. v3 costs one extra account (programdata); v4 would save that rent. Decision: keep v3; revisit after the beta.

## PROPOSAL for the owner (authority per program)

| option | consequence |
|---|---|
| Burn (set-upgrade-authority --final) | Immutable: no one can change the bytes, including us. A bug means a new program id and a migration of every account that pins the old id (companions pin Core and each other by id at init: all dependants must be re-initialised against the new id). Core has no in-place upgrade path to rely on. Strongest trust story; zero patch capability. |
| Squads vault, 2-of-2, no timelock | Fast patch path, but any 2 signers can swap the bytes instantly: users cannot react. Loss of one key (2-of-2) means no more upgrades; a compromise of both means instant theft. Needs the signer set decided. |
| Squads vault with a timelock (24h or >= 72h) | Patchable, and every upgrade is visible on-chain before it can execute: users get an exit window of the timelock length. The timelock is a property of the Squads multisig, not of a program: different timelocks per program need different multisigs/vaults. 24h is shorter than a weekend, 72h or more covers it; but a 72h timelock also delays an emergency fix by 72h (mitigate with in-protocol pause levers, if any). |

Recommendation:
- Beta (Jan 2027): put EVERY program under ONE Squads v4 multisig vault, 2-of-3 (or more) signers on separate hardware wallets, timelock >= 72h; do not burn anything on day one.
- Reason: this is the first mainnet exposure of certified bytes against real oracles and wallets; an irreversible burn removes the only fix for an integration bug that proofs do not cover (the proofs cover the program model, not the account set you pass or the cluster).
- After the beta soak (a fixed period, e.g. 4 to 8 weeks without upgrade, plus the external audit closed): burn Core (six programs) and the funds-holding companions; keep BetaGate upgradable until it is retired (it is a beta-only gate).
- LongTailVault and RiskController membership follows the open RC decision (A/B/C): the plan refuses --final-plan while it is open.

| program | role | recommended | planned | notes / pending |
|---|---|---|---|---|
| betagate | addon | squads:UNSET, timelock 72h | burn |  |
| oracle_adapter | core | squads:UNSET, timelock 72h | squads:7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV |  |
| launcher | addon | squads:UNSET, timelock 72h | squads:7yzBxVPMVvQKdQnYB2tT428zRa8qNnuh6tbH4eytxpeV |  |

Open decisions:
- Timelock: 24h vs >= 72h (one number per multisig).
- Signer set and threshold (who, how many, which hardware).
- Squads vault addresses: UNSET until the multisig exists. The vault PDA is the authority, not the multisig account.
- Burn vs Squads per program, and when (day one vs after soak).
- RC decision (A/B/C): decides whether long_tail_vault and risk_controller are in the release set.
- Mainnet program ids: generated offline (random or vanity); the plan only has placeholders.
