# Deploy plan (DRAFT): mainnet-beta

DRY RUN. Nothing in this file was executed. Commands contain placeholders only (`<...>`); no key material is ever read by the planner.

**DRAFT**: authority policy not final (UNSET programs use the recommendation); not usable for a deploy. Re-run with `--final-plan` once every decision is made.

## Parameters
- cluster mainnet-beta (genesis 5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d); loader BPF upgradeable v3 (`BPFLoaderUpgradeab1e11111111111111111111111`)
- rent source offline: 3480 lamports/byte-year x threshold 2 (account overhead 128 B) -- ASSUMED historic mainnet value; re-run with --rent-source rpc on the day
- priority fee 5000 micro-lamports/CU; write chunk 960 B/tx; CU limits create/write/deploy = 2820/2670/2970 (set-upgrade-authority carries no priority fee)
- SOL/USD 150

## Costs per program (SOL)

| # | program | role | ELF B | maxLen | writes | txs | rent program | rent programdata | buffer rent (refunded) | fees | net |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | betagate (canary) | addon | 15664 | 15664 | 17 | 20 | 0.001141 | 0.110226 | 0.110170 | 0.000110 | 0.111477 |
| 2 | percolator | core | 113664 | 113664 | 119 | 122 | 0.001141 | 0.792306 | 0.792250 | 0.000622 | 0.794069 |
| 3 | oracle_adapter | core | 25152 | 25152 | 27 | 30 | 0.001141 | 0.176262 | 0.176206 | 0.000160 | 0.177564 |
| 4 | reward_module | core | 38280 | 38280 | 40 | 43 | 0.001141 | 0.267633 | 0.267577 | 0.000226 | 0.269000 |
| 5 | insurance_module | core | 28056 | 28056 | 30 | 33 | 0.001141 | 0.196474 | 0.196418 | 0.000175 | 0.197791 |
| 6 | oracle_amm_matcher | core | 35472 | 35472 | 37 | 40 | 0.001141 | 0.248089 | 0.248034 | 0.000211 | 0.249441 |
| 7 | percolator_vault | core | 63288 | 63288 | 66 | 69 | 0.001141 | 0.441689 | 0.441633 | 0.000356 | 0.443186 |
| 8 | launcher | addon | 75888 | 75888 | 80 | 83 | 0.001141 | 0.529385 | 0.529329 | 0.000426 | 0.530952 |
| 9 | feed_relay | addon | 52848 | 52848 | 56 | 59 | 0.001141 | 0.369026 | 0.368970 | 0.000306 | 0.370473 |
| 10 | buffer_tranche | addon | 65816 | 65816 | 69 | 72 | 0.001141 | 0.459283 | 0.459228 | 0.000371 | 0.460796 |
| 11 | position_custody | addon | 56952 | 56952 | 60 | 63 | 0.001141 | 0.397590 | 0.397534 | 0.000326 | 0.399057 |
| 12 | long_tail_vault | addon | 50008 | 50008 | 53 | 56 | 0.001141 | 0.349260 | 0.349204 | 0.000291 | 0.350692 |
| 13 | earn_tranche | addon | 89032 | 89032 | 93 | 96 | 0.001141 | 0.620867 | 0.620811 | 0.000491 | 0.622500 |
| 14 | risk_controller | addon | 97816 | 97816 | 102 | 105 | 0.001141 | 0.682003 | 0.681948 | 0.000536 | 0.683681 |
| | **total** | | | | | | 0.015980 | 5.640092 | 5.639312 | 0.004607 | **5.660679** (~$849.10) |

Net = program rent + programdata rent + fees (buffer rent returns to the payer when the deploy lands). Programdata rent is permanently locked while the program exists.
**Deployer balance required: 7.611152 SOL** (~$1141.67) = peak 6.342627 + 20% margin 1.268525.

## Order and why
1. Offline key generation (below). 2. Pre-flight. 3. The smallest program first as a canary (full write, dump-hash, deploy, verify, authority, verify), then the rest one at a time. 4. Each program is taken to its final authority BEFORE the next one starts, so at most one program is under the hot deployer key at any time. 5. 2-RPC verify of everything.

## Offline steps (signing machine, no network)

**key.1** OFFLINE, on the signing machine. Program-id keypairs: one per program (random, or vanity via grind). Back them up before any deploy; losing one means the program can never be re-deployed at that id.

```sh
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:betagate>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:percolator>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:oracle_adapter>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:reward_module>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:insurance_module>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:oracle_amm_matcher>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:percolator_vault>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:launcher>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:feed_relay>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:buffer_tranche>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:position_custody>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:long_tail_vault>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:earn_tranche>   # or: solana-keygen grind --starts-with <PREFIX>:1
solana-keygen new --no-bip39-passphrase --silent --outfile <PROGRAM_KEYPAIR:risk_controller>   # or: solana-keygen grind --starts-with <PREFIX>:1
```

**key.2** Buffer keypairs (one per program, so an interrupted write can be resumed or closed).

```sh
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:betagate>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:percolator>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:oracle_adapter>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:reward_module>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:insurance_module>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:oracle_amm_matcher>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:percolator_vault>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:launcher>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:feed_relay>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:buffer_tranche>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:position_custody>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:long_tail_vault>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:earn_tranche>
solana-keygen new --no-bip39-passphrase --silent --outfile <BUFFER_KEYPAIR:risk_controller>
```

**key.3** Write <IDS_JSON> (name -> program id; public keys only) from the program keypairs; every verify step reads it.

```sh
node deploy/make-ids.mjs --out <IDS_JSON> betagate=<PROGRAM_KEYPAIR:betagate> percolator=<PROGRAM_KEYPAIR:percolator> oracle_adapter=<PROGRAM_KEYPAIR:oracle_adapter> reward_module=<PROGRAM_KEYPAIR:reward_module> insurance_module=<PROGRAM_KEYPAIR:insurance_module> oracle_amm_matcher=<PROGRAM_KEYPAIR:oracle_amm_matcher> percolator_vault=<PROGRAM_KEYPAIR:percolator_vault> launcher=<PROGRAM_KEYPAIR:launcher> feed_relay=<PROGRAM_KEYPAIR:feed_relay> buffer_tranche=<PROGRAM_KEYPAIR:buffer_tranche> position_custody=<PROGRAM_KEYPAIR:position_custody> long_tail_vault=<PROGRAM_KEYPAIR:long_tail_vault> earn_tranche=<PROGRAM_KEYPAIR:earn_tranche> risk_controller=<PROGRAM_KEYPAIR:risk_controller>
```

## Pre-flight
```sh
# pre.1: Node >= 20; the solana CLI must be agave >= 4.x (4.4.2 rehearsed). CLI 3.1.15 REJECTS the certified SBPFv3 ELFs client-side (it does not know the v3 feature id); do not work around it with --skip-feature-verify.
node --version && solana --version
# pre.2: release.json agrees with the repo hash files AND with the Core pin (<PIN_DIR> must be the a653dcf checkout, clean: checked); every ELF in <ELF_DIR> is byte-identical to the certified hash. --use-built is a WEAKER guarantee than a rebuild: it hashes files, nothing is rebuilt
node deploy/check-release.mjs --pin-dir <PIN_DIR> && deploy/build-certified.sh --use-built <ELF_DIR>
# pre.3: RPC is really mainnet-beta (genesis 5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d), the upgradeable loader exists, and the SBPFv3 feature is ACTIVE (the certified ELFs need it); prints the Rent parameters
node deploy/check-cluster.mjs --rpc <RPC_URL> --cluster mainnet-beta --elf-dir <ELF_DIR>
# pre.4: rent parameters are cluster state: re-run the planner with --rent-source rpc on the day
solana rent 0 -u <RPC_URL>  # and: node deploy/plan.mjs --cluster mainnet-beta --rent-source rpc --rpc <RPC_URL>
# pre.5: deployer needs >= 7.611152 SOL (peak 6.342627 + 20% margin)
solana balance <DEPLOYER_PUBKEY> -u <RPC_URL>
```

## Canary: betagate (addon) -- 5ea86b11c0533dda, 15664 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**betagate.1 write-buffer**: 17 write txs of 960 B; buffer rent 0.110170 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/percolator_betagate.so --buffer <BUFFER_KEYPAIR:betagate> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:betagate> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**betagate.2 verify-buffer**: buffer bytes must hash to the certified 5ea86b11c0533dda (15664 B) BEFORE deploy
```sh
solana program dump <BUFFER:betagate> <ELF_DIR>/dump-percolator_betagate.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-percolator_betagate.so | cut -d' ' -f1)" = "5ea86b11c0533ddaefecbbbb07cbca5ac3541a5c2d906a76b47a1ad710fba8a2"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step betagate.1) and investigate the ELF directory and the RPC.

**betagate.3 deploy**: creates program (0.001141 SOL) + programdata (15709 B, 0.110226 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:betagate> --program-id <PROGRAM_KEYPAIR:betagate> --max-len 15664 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:betagate> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step betagate.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step betagate.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**betagate.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only betagate --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:betagate> --buffer <new buffer> ...), or stop the whole procedure.

**betagate.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:betagate> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**betagate.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only betagate --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after betagate.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:betagate>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## percolator (core) -- a79323f143268571, 113664 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**percolator.1 write-buffer**: 119 write txs of 960 B; buffer rent 0.792250 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/percolator.so --buffer <BUFFER_KEYPAIR:percolator> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:percolator> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**percolator.2 verify-buffer**: buffer bytes must hash to the certified a79323f143268571 (113664 B) BEFORE deploy
```sh
solana program dump <BUFFER:percolator> <ELF_DIR>/dump-percolator.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-percolator.so | cut -d' ' -f1)" = "a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step percolator.1) and investigate the ELF directory and the RPC.

**percolator.3 deploy**: creates program (0.001141 SOL) + programdata (113709 B, 0.792306 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:percolator> --program-id <PROGRAM_KEYPAIR:percolator> --max-len 113664 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:percolator> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step percolator.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step percolator.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**percolator.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only percolator --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:percolator> --buffer <new buffer> ...), or stop the whole procedure.

**percolator.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:percolator> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**percolator.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only percolator --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after percolator.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:percolator>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## oracle_adapter (core) -- 2b4c1e5a6cffe486, 25152 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**oracle_adapter.1 write-buffer**: 27 write txs of 960 B; buffer rent 0.176206 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/oracle_adapter.so --buffer <BUFFER_KEYPAIR:oracle_adapter> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:oracle_adapter> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**oracle_adapter.2 verify-buffer**: buffer bytes must hash to the certified 2b4c1e5a6cffe486 (25152 B) BEFORE deploy
```sh
solana program dump <BUFFER:oracle_adapter> <ELF_DIR>/dump-oracle_adapter.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-oracle_adapter.so | cut -d' ' -f1)" = "2b4c1e5a6cffe48634e00213b1ff4a4a5c15350a540b7c4b0dc0b957beba4182"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step oracle_adapter.1) and investigate the ELF directory and the RPC.

**oracle_adapter.3 deploy**: creates program (0.001141 SOL) + programdata (25197 B, 0.176262 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:oracle_adapter> --program-id <PROGRAM_KEYPAIR:oracle_adapter> --max-len 25152 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:oracle_adapter> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step oracle_adapter.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step oracle_adapter.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**oracle_adapter.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only oracle_adapter --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:oracle_adapter> --buffer <new buffer> ...), or stop the whole procedure.

**oracle_adapter.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:oracle_adapter> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**oracle_adapter.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only oracle_adapter --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after oracle_adapter.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:oracle_adapter>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## reward_module (core) -- 90d26feb8c8fe1aa, 38280 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**reward_module.1 write-buffer**: 40 write txs of 960 B; buffer rent 0.267577 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/reward_module.so --buffer <BUFFER_KEYPAIR:reward_module> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:reward_module> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**reward_module.2 verify-buffer**: buffer bytes must hash to the certified 90d26feb8c8fe1aa (38280 B) BEFORE deploy
```sh
solana program dump <BUFFER:reward_module> <ELF_DIR>/dump-reward_module.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-reward_module.so | cut -d' ' -f1)" = "90d26feb8c8fe1aa06a8996db790700d1595ae8a6e2c246ae9ca5804d4bfc097"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step reward_module.1) and investigate the ELF directory and the RPC.

**reward_module.3 deploy**: creates program (0.001141 SOL) + programdata (38325 B, 0.267633 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:reward_module> --program-id <PROGRAM_KEYPAIR:reward_module> --max-len 38280 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:reward_module> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step reward_module.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step reward_module.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**reward_module.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only reward_module --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:reward_module> --buffer <new buffer> ...), or stop the whole procedure.

**reward_module.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:reward_module> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**reward_module.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only reward_module --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after reward_module.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:reward_module>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## insurance_module (core) -- 6602dad35552568a, 28056 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**insurance_module.1 write-buffer**: 30 write txs of 960 B; buffer rent 0.196418 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/insurance_module.so --buffer <BUFFER_KEYPAIR:insurance_module> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:insurance_module> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**insurance_module.2 verify-buffer**: buffer bytes must hash to the certified 6602dad35552568a (28056 B) BEFORE deploy
```sh
solana program dump <BUFFER:insurance_module> <ELF_DIR>/dump-insurance_module.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-insurance_module.so | cut -d' ' -f1)" = "6602dad35552568a7d97a3d61a654cad4724868d32cfb650bab12ac0fd111164"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step insurance_module.1) and investigate the ELF directory and the RPC.

**insurance_module.3 deploy**: creates program (0.001141 SOL) + programdata (28101 B, 0.196474 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:insurance_module> --program-id <PROGRAM_KEYPAIR:insurance_module> --max-len 28056 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:insurance_module> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step insurance_module.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step insurance_module.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**insurance_module.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only insurance_module --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:insurance_module> --buffer <new buffer> ...), or stop the whole procedure.

**insurance_module.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:insurance_module> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**insurance_module.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only insurance_module --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after insurance_module.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:insurance_module>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## oracle_amm_matcher (core) -- 763e3465f58fa70b, 35472 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**oracle_amm_matcher.1 write-buffer**: 37 write txs of 960 B; buffer rent 0.248034 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/oracle_amm_matcher.so --buffer <BUFFER_KEYPAIR:oracle_amm_matcher> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:oracle_amm_matcher> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**oracle_amm_matcher.2 verify-buffer**: buffer bytes must hash to the certified 763e3465f58fa70b (35472 B) BEFORE deploy
```sh
solana program dump <BUFFER:oracle_amm_matcher> <ELF_DIR>/dump-oracle_amm_matcher.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-oracle_amm_matcher.so | cut -d' ' -f1)" = "763e3465f58fa70bfe94f40ab688420fdfd240a9e89bbb52ea3fa634757990bc"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step oracle_amm_matcher.1) and investigate the ELF directory and the RPC.

**oracle_amm_matcher.3 deploy**: creates program (0.001141 SOL) + programdata (35517 B, 0.248089 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:oracle_amm_matcher> --program-id <PROGRAM_KEYPAIR:oracle_amm_matcher> --max-len 35472 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:oracle_amm_matcher> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step oracle_amm_matcher.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step oracle_amm_matcher.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**oracle_amm_matcher.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only oracle_amm_matcher --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:oracle_amm_matcher> --buffer <new buffer> ...), or stop the whole procedure.

**oracle_amm_matcher.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:oracle_amm_matcher> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**oracle_amm_matcher.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only oracle_amm_matcher --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after oracle_amm_matcher.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:oracle_amm_matcher>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## percolator_vault (core) -- 593c60c71659f3d5, 63288 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**percolator_vault.1 write-buffer**: 66 write txs of 960 B; buffer rent 0.441633 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/percolator_vault.so --buffer <BUFFER_KEYPAIR:percolator_vault> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:percolator_vault> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**percolator_vault.2 verify-buffer**: buffer bytes must hash to the certified 593c60c71659f3d5 (63288 B) BEFORE deploy
```sh
solana program dump <BUFFER:percolator_vault> <ELF_DIR>/dump-percolator_vault.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-percolator_vault.so | cut -d' ' -f1)" = "593c60c71659f3d562efa83f6765a81bb02de784a616705c823cc99bdb4d1066"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step percolator_vault.1) and investigate the ELF directory and the RPC.

**percolator_vault.3 deploy**: creates program (0.001141 SOL) + programdata (63333 B, 0.441689 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:percolator_vault> --program-id <PROGRAM_KEYPAIR:percolator_vault> --max-len 63288 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:percolator_vault> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step percolator_vault.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step percolator_vault.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**percolator_vault.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only percolator_vault --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:percolator_vault> --buffer <new buffer> ...), or stop the whole procedure.

**percolator_vault.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:percolator_vault> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**percolator_vault.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only percolator_vault --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after percolator_vault.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:percolator_vault>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## launcher (addon) -- f8089e568cbbdde6, 75888 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**launcher.1 write-buffer**: 80 write txs of 960 B; buffer rent 0.529329 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/percolator_launcher.so --buffer <BUFFER_KEYPAIR:launcher> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:launcher> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**launcher.2 verify-buffer**: buffer bytes must hash to the certified f8089e568cbbdde6 (75888 B) BEFORE deploy
```sh
solana program dump <BUFFER:launcher> <ELF_DIR>/dump-percolator_launcher.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-percolator_launcher.so | cut -d' ' -f1)" = "f8089e568cbbdde677076ac78a47b23c978d8d988d5a90f6a72e8a7dd26424b3"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step launcher.1) and investigate the ELF directory and the RPC.

**launcher.3 deploy**: creates program (0.001141 SOL) + programdata (75933 B, 0.529385 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:launcher> --program-id <PROGRAM_KEYPAIR:launcher> --max-len 75888 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:launcher> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step launcher.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step launcher.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**launcher.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only launcher --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:launcher> --buffer <new buffer> ...), or stop the whole procedure.

**launcher.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:launcher> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**launcher.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only launcher --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after launcher.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:launcher>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## feed_relay (addon) -- a9397645897d08c0, 52848 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**feed_relay.1 write-buffer**: 56 write txs of 960 B; buffer rent 0.368970 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/percolator_feed_relay.so --buffer <BUFFER_KEYPAIR:feed_relay> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:feed_relay> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**feed_relay.2 verify-buffer**: buffer bytes must hash to the certified a9397645897d08c0 (52848 B) BEFORE deploy
```sh
solana program dump <BUFFER:feed_relay> <ELF_DIR>/dump-percolator_feed_relay.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-percolator_feed_relay.so | cut -d' ' -f1)" = "a9397645897d08c04ce50010b95a1ef478d81f06638950e3503d46239148d462"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step feed_relay.1) and investigate the ELF directory and the RPC.

**feed_relay.3 deploy**: creates program (0.001141 SOL) + programdata (52893 B, 0.369026 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:feed_relay> --program-id <PROGRAM_KEYPAIR:feed_relay> --max-len 52848 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:feed_relay> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step feed_relay.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step feed_relay.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**feed_relay.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only feed_relay --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:feed_relay> --buffer <new buffer> ...), or stop the whole procedure.

**feed_relay.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:feed_relay> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**feed_relay.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only feed_relay --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after feed_relay.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:feed_relay>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## buffer_tranche (addon) -- b12eb1bc82e6719a, 65816 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**buffer_tranche.1 write-buffer**: 69 write txs of 960 B; buffer rent 0.459228 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/percolator_buffer_tranche_v6.so --buffer <BUFFER_KEYPAIR:buffer_tranche> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:buffer_tranche> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**buffer_tranche.2 verify-buffer**: buffer bytes must hash to the certified b12eb1bc82e6719a (65816 B) BEFORE deploy
```sh
solana program dump <BUFFER:buffer_tranche> <ELF_DIR>/dump-percolator_buffer_tranche_v6.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-percolator_buffer_tranche_v6.so | cut -d' ' -f1)" = "b12eb1bc82e6719a399d816377129bfe167161587129aeeb8b99d8747ceb5602"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step buffer_tranche.1) and investigate the ELF directory and the RPC.

**buffer_tranche.3 deploy**: creates program (0.001141 SOL) + programdata (65861 B, 0.459283 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:buffer_tranche> --program-id <PROGRAM_KEYPAIR:buffer_tranche> --max-len 65816 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:buffer_tranche> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step buffer_tranche.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step buffer_tranche.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**buffer_tranche.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only buffer_tranche --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:buffer_tranche> --buffer <new buffer> ...), or stop the whole procedure.

**buffer_tranche.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:buffer_tranche> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**buffer_tranche.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only buffer_tranche --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after buffer_tranche.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:buffer_tranche>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## position_custody (addon) -- df831cf62c188196, 56952 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**position_custody.1 write-buffer**: 60 write txs of 960 B; buffer rent 0.397534 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/position_custody.so --buffer <BUFFER_KEYPAIR:position_custody> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:position_custody> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**position_custody.2 verify-buffer**: buffer bytes must hash to the certified df831cf62c188196 (56952 B) BEFORE deploy
```sh
solana program dump <BUFFER:position_custody> <ELF_DIR>/dump-position_custody.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-position_custody.so | cut -d' ' -f1)" = "df831cf62c188196f151625285c703ae3e6f569bd102ee50ca2ba0e9a222ba01"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step position_custody.1) and investigate the ELF directory and the RPC.

**position_custody.3 deploy**: creates program (0.001141 SOL) + programdata (56997 B, 0.397590 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:position_custody> --program-id <PROGRAM_KEYPAIR:position_custody> --max-len 56952 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:position_custody> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step position_custody.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step position_custody.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**position_custody.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only position_custody --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:position_custody> --buffer <new buffer> ...), or stop the whole procedure.

**position_custody.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:position_custody> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**position_custody.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only position_custody --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after position_custody.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:position_custody>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## long_tail_vault (addon) -- ad3be625f013891b, 50008 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**long_tail_vault.1 write-buffer**: 53 write txs of 960 B; buffer rent 0.349204 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/long_tail_vault.so --buffer <BUFFER_KEYPAIR:long_tail_vault> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:long_tail_vault> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**long_tail_vault.2 verify-buffer**: buffer bytes must hash to the certified ad3be625f013891b (50008 B) BEFORE deploy
```sh
solana program dump <BUFFER:long_tail_vault> <ELF_DIR>/dump-long_tail_vault.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-long_tail_vault.so | cut -d' ' -f1)" = "ad3be625f013891b5a0b7148428f931da845c7143f1ec20082cfd71990eab790"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step long_tail_vault.1) and investigate the ELF directory and the RPC.

**long_tail_vault.3 deploy**: creates program (0.001141 SOL) + programdata (50053 B, 0.349260 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:long_tail_vault> --program-id <PROGRAM_KEYPAIR:long_tail_vault> --max-len 50008 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:long_tail_vault> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step long_tail_vault.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step long_tail_vault.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**long_tail_vault.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only long_tail_vault --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:long_tail_vault> --buffer <new buffer> ...), or stop the whole procedure.

**long_tail_vault.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:long_tail_vault> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**long_tail_vault.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only long_tail_vault --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after long_tail_vault.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:long_tail_vault>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## earn_tranche (addon) -- 1798d50e2f7fdc44, 89032 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**earn_tranche.1 write-buffer**: 93 write txs of 960 B; buffer rent 0.620811 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/earn_tranche.so --buffer <BUFFER_KEYPAIR:earn_tranche> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:earn_tranche> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**earn_tranche.2 verify-buffer**: buffer bytes must hash to the certified 1798d50e2f7fdc44 (89032 B) BEFORE deploy
```sh
solana program dump <BUFFER:earn_tranche> <ELF_DIR>/dump-earn_tranche.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-earn_tranche.so | cut -d' ' -f1)" = "1798d50e2f7fdc44e374a7850db3bb46120ccf05647e77070cd0c93ccd16bf8f"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step earn_tranche.1) and investigate the ELF directory and the RPC.

**earn_tranche.3 deploy**: creates program (0.001141 SOL) + programdata (89077 B, 0.620867 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:earn_tranche> --program-id <PROGRAM_KEYPAIR:earn_tranche> --max-len 89032 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:earn_tranche> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step earn_tranche.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step earn_tranche.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**earn_tranche.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only earn_tranche --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:earn_tranche> --buffer <new buffer> ...), or stop the whole procedure.

**earn_tranche.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:earn_tranche> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**earn_tranche.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only earn_tranche --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after earn_tranche.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:earn_tranche>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## risk_controller (addon) -- 54f02ed6ec83bae1, 97816 B, authority: `squads:UNSET` timelock 72h [recommended (DRAFT)]

**risk_controller.1 write-buffer**: 102 write txs of 960 B; buffer rent 0.681948 SOL is refunded at deploy
```sh
solana program write-buffer <ELF_DIR>/risk_controller.so --buffer <BUFFER_KEYPAIR:risk_controller> --buffer-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000 --use-rpc
```
Abort / rollback: Safe to abort: nothing is deployed. Interrupted writes: re-run the SAME command (same buffer keypair) to resume, or reclaim the buffer rent with: solana program close <BUFFER:risk_controller> --recipient <DEPLOYER_PUBKEY> --authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR>

**risk_controller.2 verify-buffer**: buffer bytes must hash to the certified 54f02ed6ec83bae1 (97816 B) BEFORE deploy
```sh
solana program dump <BUFFER:risk_controller> <ELF_DIR>/dump-risk_controller.so -u <RPC_URL> && test "$(shasum -a 256 <ELF_DIR>/dump-risk_controller.so | cut -d' ' -f1)" = "54f02ed6ec83bae184a510e22efe091d3c16a0c7ef89066a6d2e94958339312f"
```
Abort / rollback: Hash differs: STOP. Do not deploy. Close the buffer (command in step risk_controller.1) and investigate the ELF directory and the RPC.

**risk_controller.3 deploy**: creates program (0.001141 SOL) + programdata (97861 B, 0.682003 SOL); buffer closed and refunded
```sh
solana program deploy --buffer <BUFFER_KEYPAIR:risk_controller> --program-id <PROGRAM_KEYPAIR:risk_controller> --max-len 97816 --upgrade-authority <DEPLOYER_KEYPAIR> -u <RPC_URL> --keypair <DEPLOYER_KEYPAIR> --with-compute-unit-price 5000
```
Abort / rollback: Failed before landing: buffer is intact, retry this step. If the tx may have landed: check with solana program show <PROGRAM_ID:risk_controller> -u <RPC_URL> before retrying. Once it landed, re-running ONLY this step fails with "Buffer account ... not found" (harmless). But do NOT re-run from step risk_controller.1: a fresh write-buffer followed by this deploy command performs an UPGRADE of the live program (same bytes, but it spends fees and needs the authority); the bytes gate in step risk_controller.2 is what makes that harmless. Do not close a landed program: a closed program id can never be reused.

**risk_controller.4 verify-bytes**: on-chain ELF == certified ELF on BOTH RPCs, authority is still the deployer (hot-key window is open until the next step)
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only risk_controller --expect-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Mismatch: do NOT burn or hand over. The deployer still holds the authority: upgrade the program from a fresh buffer of the certified ELF (solana program deploy --program-id <PROGRAM_KEYPAIR:risk_controller> --buffer <new buffer> ...), or stop the whole procedure.

**risk_controller.5 authority**: hand the upgrade authority to the Squads vault (address UNSET: Squads VAULT PDA, not the multisig account)
```sh
solana program set-upgrade-authority <PROGRAM_ID:risk_controller> --upgrade-authority <DEPLOYER_KEYPAIR> --keypair <DEPLOYER_KEYPAIR> -u <RPC_URL> --new-upgrade-authority <SQUADS_VAULT> --skip-new-upgrade-authority-signer-check
```
Abort / rollback: If the tx errored, re-run it (still under the deployer). If it landed with a WRONG address the program is stranded under that address: check the vault address with the Squads UI before this step, and use verify (step 6) right after.

**risk_controller.6 verify-authority**: authority is now <SQUADS_VAULT>
```sh
node deploy/verify-onchain.mjs --rpc <RPC_URL> --cluster mainnet-beta --release <RELEASE_JSON> --program-id-map <IDS_JSON> --only risk_controller --expect-authority <SQUADS_VAULT> --prior-authority <DEPLOYER_PUBKEY> --retry-secs 90
```
Abort / rollback: Authority differs from the plan: STOP the procedure; do not start the next program. Record the on-chain value and escalate to the signers.

Squads side (prose, not a command): after risk_controller.5 the vault is the upgrade authority. A future upgrade is: write the new ELF to a buffer, `solana program set-buffer-authority <BUFFER> --new-buffer-authority <SQUADS_VAULT>`, create a "program upgrade" proposal in Squads naming <PROGRAM_ID:risk_controller>, buffer and spill address, members approve to threshold, wait the timelock (72h), execute.

## Post-flight
```sh
# post.1: 2-RPC verify of everything: bytes, loader, executable, authority. Both RPCs must agree. Keep the output with the release record.
node deploy/verify-onchain.mjs --rpc <RPC_URL> --rpc2 <SECOND_RPC_URL> --release <RELEASE_JSON> --program-id-map <IDS_JSON> --expect-authority-from <PLAN_JSON> --cluster mainnet-beta
# post.2: human cross-check: owner, programdata address, authority, last deploy slot, data length of every program
solana program show <PROGRAM_ID:betagate> -u <RPC_URL> && solana program show <PROGRAM_ID:percolator> -u <RPC_URL> && solana program show <PROGRAM_ID:oracle_adapter> -u <RPC_URL> && solana program show <PROGRAM_ID:reward_module> -u <RPC_URL> && solana program show <PROGRAM_ID:insurance_module> -u <RPC_URL> && solana program show <PROGRAM_ID:oracle_amm_matcher> -u <RPC_URL> && solana program show <PROGRAM_ID:percolator_vault> -u <RPC_URL> && solana program show <PROGRAM_ID:launcher> -u <RPC_URL> && solana program show <PROGRAM_ID:feed_relay> -u <RPC_URL> && solana program show <PROGRAM_ID:buffer_tranche> -u <RPC_URL> && solana program show <PROGRAM_ID:position_custody> -u <RPC_URL> && solana program show <PROGRAM_ID:long_tail_vault> -u <RPC_URL> && solana program show <PROGRAM_ID:earn_tranche> -u <RPC_URL> && solana program show <PROGRAM_ID:risk_controller> -u <RPC_URL>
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
| betagate | addon | squads:UNSET, timelock 72h | UNSET |  |
| percolator | core | squads:UNSET, timelock 72h | UNSET |  |
| oracle_adapter | core | squads:UNSET, timelock 72h | UNSET |  |
| reward_module | core | squads:UNSET, timelock 72h | UNSET |  |
| insurance_module | core | squads:UNSET, timelock 72h | UNSET |  |
| oracle_amm_matcher | core | squads:UNSET, timelock 72h | UNSET |  |
| percolator_vault | core | squads:UNSET, timelock 72h | UNSET |  |
| launcher | addon | squads:UNSET, timelock 72h | UNSET |  |
| feed_relay | addon | squads:UNSET, timelock 72h | UNSET |  |
| buffer_tranche | addon | squads:UNSET, timelock 72h | UNSET |  |
| position_custody | addon | squads:UNSET, timelock 72h | UNSET |  |
| long_tail_vault | addon | squads:UNSET, timelock 72h | UNSET | PENDING: RC decision (LongTailVault / RiskController LP-anchor design A/B/C) is open; membership of the release set is not fixed |
| earn_tranche | addon | squads:UNSET, timelock 72h | UNSET |  |
| risk_controller | addon | squads:UNSET, timelock 72h | UNSET | PENDING: RC decision (LongTailVault / RiskController LP-anchor design A/B/C) is open; membership of the release set is not fixed |

Open decisions:
- Timelock: 24h vs >= 72h (one number per multisig).
- Signer set and threshold (who, how many, which hardware).
- Squads vault addresses: UNSET until the multisig exists. The vault PDA is the authority, not the multisig account.
- Burn vs Squads per program, and when (day one vs after soak).
- RC decision (A/B/C): decides whether long_tail_vault and risk_controller are in the release set.
- Mainnet program ids: generated offline (random or vanity); the plan only has placeholders.
