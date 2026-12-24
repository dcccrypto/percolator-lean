#!/bin/bash
# follow-replay.sh OUT : fresh devnet snapshot, before/after replay, and the upgrade + rollback rehearsal on a local validator
set -o pipefail; D=$(cd "$(dirname "$0")/.." && pwd); W=$1; M=$HOME/leanmig/svc/lean-devnet/stack-manifest.public.json; cd "$D"
# the ELFs devnet runs now: saved after each upgrade (RUNBOOK), before the first one the release set
OLD=$HOME/leanmig/follow-toly/deployed; [ -d "$OLD" ] || OLD=w/seq/harness/elfs; H=$W/harness
python3 bin/devnet-dump.py "$W/snap.json" && python3 bin/snap-tsv.py "$W/snap.json" "$M" "$W/snap.tsv" "$W/programs.tsv" || { echo "snapshot failed"; exit 1; }
echo "- replay: see $W/replay.log" >> "$W/summary.txt"
"$H"/target/release/devnet_replay "$W/snap.tsv" "$W/programs.tsv" "$OLD" "$H"/elfs-new migrate/vault-grow/out/vault_grow.so "$W/rows.tsv" > "$W/replay.log" 2>&1 || { echo "replay failed: $(grep FAIL "$W/replay.log" | head -2)"; exit 1; }
"$H"/target/release/exit_replay "$W/snap.tsv" "$W/programs.tsv" "$OLD" "$H"/elfs-new migrate/vault-grow/out/vault_grow.so > "$W/exit-replay.log" 2>&1 || { echo "exit replay: $(tail -1 "$W/exit-replay.log" | cut -c1-120)"; exit 1; }
echo "- exits at every step of the upgrade, begun before it, and after a rollback: $(tail -1 "$W/exit-replay.log")" >> "$W/summary.txt"
python3 bin/replay-kinds.py "$W/rows.tsv" "$HOME/leanmig/follow-toly/known-differences.txt" >> "$W/summary.txt" # new kinds are named in the proposal; a person reviews them
SNAP=$W/snap.json OLD_ELFS=$OLD NOMIG=$(grep -c "vaults already have the new size" "$W/replay.log") NEW_ELFS="$H"/elfs-new rehearsal/run-local.sh | tee "$W/rehearsal.txt"; r=$?; cp rehearsal/local/plan.tsv "$W/rehearsal-plan.tsv"
MIG=migrate/vault-grow/out/vault_grow.so; grep -q "vaults already have the new size" "$W/replay.log" && MIG=none
python3 upgrade/make-plan.py "$M" "$OLD" "$H"/elfs-new $MIG "$W/plan.tsv" || exit 1
echo "- rehearsal: $(grep -c ^PASS "$W/rehearsal.txt") steps pass, $(grep -c ^FAIL "$W/rehearsal.txt") fail" >> "$W/summary.txt"; exit $r
