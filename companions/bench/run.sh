#!/bin/bash
# bench/run.sh [--check] [--write-baseline]: the cost table of the launch stack in LiteSVM, in well under two minutes.
# Env: CORE_ELFS (percolator.so, propamm.so, insurance_module.so, oracle_adapter.so), ELFS (launcher.so, feed_relay.so, buffer_tranche.so,
#      position_custody.so), BENCH_OUT (default bench/out). Nothing is built, nothing leaves the machine.
set -uo pipefail
C=$(cd "$(dirname "$0")/.." && pwd); cd "$C" || exit 2
: "${CORE_ELFS:?CORE_ELFS: folder with percolator.so, propamm.so, insurance_module.so, oracle_adapter.so}" "${ELFS:?ELFS: folder with launcher.so, feed_relay.so, buffer_tranche.so, position_custody.so}"
for f in "$CORE_ELFS"/{percolator,propamm,insurance_module,oracle_adapter}.so "$ELFS"/{launcher,feed_relay,buffer_tranche,position_custody}.so; do [ -f "$f" ] || { echo "missing $f"; exit 2; }; done
export CORE_SO="$CORE_ELFS/percolator.so"
# the world of e2e/rw reads tools/live-svm relative to its own file, so the bundle sits beside it (e2e/rw/.bench.*.mjs is not tracked)
O=e2e/rw/.bench.$$.mjs; trap 'rm -f "$O"' EXIT
node_modules/.bin/esbuild bench/bench.ts --bundle --platform=node --format=esm --packages=external --log-level=warning --outfile="$O" || exit 2
node "$O" "$@" 2> >(grep -v "Failed to load bindings" >&2)
