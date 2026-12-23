# Devnet track

Devnet runs upstream's latest certified Core without the sibling-gain credit (upstream #342; #380 and #381 are open against it).
Mainnet and `int/lean-1217` stay on the release pin until one re-pin before launch.

- `follow/follow-toly.sh`: compares upstream's certified hashes with the ones devnet runs. If one of our six Core programs changed it builds, certifies, tests, rehearses and writes a proposal. It sends nothing to devnet.
- `vault-grow/`: one-off program that grows vault accounts from 304 to 320 bytes, and back while the new fields are zero. Build with `build.sh` (sBPF v3; devnet refuses to deploy v0 to v2).
- `upgrade/`: `RUNBOOK.md`, and the script for the upgrade and the rollback.
- `replay/`: the before/after replay on a devnet snapshot, the migrator's guard mutants, and the rehearsal on a local validator. `devnet_replay.rs` is built inside the scenario harness (`src/bin`).

The scripts use the paths of the lane they came from (`~/leanmig/lanes/repin-latest-1223`).
