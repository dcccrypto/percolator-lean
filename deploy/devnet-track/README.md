# Devnet track

Devnet runs upstream's latest certified Core without the sibling-gain credit (upstream #342; #380 and #381 are open against it) and with our funding fixes (#405, #406, #412).
EarnTranche is not upgraded: it is not safe on the new vault program, so on devnet it is exit-only (`upgrade/RUNBOOK.md`, "Earn").
Mainnet and `int/lean-1217` stay on the release pin until one re-pin before launch.

- `follow/follow-toly.sh`: compares upstream's certified hashes with the ones devnet runs. If one of our six Core programs changed it builds, certifies, tests, rehearses and writes a proposal. It sends nothing to devnet. When our patches do not apply it builds and tests his main as it is and writes `REPORT.md` instead, at most once a day. `follow/record-diff.py` stops a proposal when account layouts changed.
- `vault-grow/`: one-off program that grows vault accounts from 304 to 320 bytes, and back while the new fields are zero. Build with `build.sh` (sBPF v3; devnet refuses to deploy v0 to v2).
- `upgrade/`: `RUNBOOK.md`, the script for the upgrade and the rollback, and `mark-floor.py` (which markets the new price step rule would refuse).
- `replay/`: the before/after replay on a devnet snapshot, the migrator's guard mutants, and the rehearsal on a local validator. `exit_replay.rs` checks that everybody can still get out: at every step of the upgrade, when an exit was begun before it, and after a rollback. `faults.py` runs the upgrade script against a fake chain with failed and stale reads, `matrix.py` from every state a stopped step can leave. `old_earn_probe.rs` shows what a stranger can do to today's Earn on the new vault. The `.rs` files are built inside the scenario harness (`src/bin`). To run the model cases: one folder with `matrix.py`, `matrix-sim.py` as `sim.py`, `matrix-extra.py` as `extra.py`, `matrix-bin/` as `bin/`, the script and `vaults.txt` in `s/`; then `AGAVE=<folder with the solana CLI> python3 extra.py` or `python3 matrix.py 0 1`.

The scripts use the paths of the lane they came from (`~/leanmig/lanes/repin-latest-1223`).
