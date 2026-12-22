#!/usr/bin/env bash
# Independent Lean 4 kernel replay gate (`lean-svm#130`, `percolator-lean#247`/`#250`).
# Replays the full transitive `.olean` dependency closure of each target module
# through a fresh Lean 4 kernel (`leanchecker --fresh`) so proofs forged with
# `debug.skipKernelTC` (via `set_option` or `run_cmd withOptions ... addDecl`)
# are unconditionally rejected.
set -euo pipefail

if [ "$#" -eq 0 ]; then
  MODS=("Percolator.Core.Check")
else
  MODS=("$@")
fi

for mod in "${MODS[@]}"; do
  echo "=== leanchecker --fresh ${mod} ==="
  lake env leanchecker --fresh "${mod}"
done
echo "[KERNEL REPLAY PASSED] ${MODS[*]}"
