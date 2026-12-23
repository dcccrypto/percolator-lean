#!/bin/bash
# One heavy job: build every mutant, then kill-check them all (add-on checklist item 4). Local simnet only.
# Usage: heavy run --name ckl-bt-sweep --mem 12 -- ci/btranche-mutants-sweep.sh <out-dir>
set -uo pipefail; cd "$(dirname "$0")/.."
OUT=$1; mkdir -p "$OUT"
python3 ci/btranche_mutants_build.py "$OUT" -j "${BUILD_J:-4}" > "$OUT/build.out" 2>&1 || { tail -5 "$OUT/build.out"; exit 1; }
P=${P:-3} ./ci/btranche-mutants-run.sh "$OUT" > "$OUT/run.out" 2>&1
tail -8 "$OUT/run.out"
