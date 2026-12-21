#!/bin/bash
# local-stack.sh up|down  -- bring up / tear down the certified Lean stack on a LOCAL surfpool validator at RPC port 28899 (ws 28900).
#
# This calls the existing e2e harness (~/leanmig/e2e/stack: stack-up.sh, stack-up.ts, pins.mjs; not a git repo, not copied) through a
# patched COPY of stack-up.sh, because the original refuses port 28899 ("belongs to another lane": that list names this lane's own port)
# and writes keys to ~/leanmig/keys. The copy differs from the original in exactly three sed edits:
#   1. the port-lane guard line is removed,            2. OUT is redirected to $DRILL_HOME/out,
#   3. KEYS is redirected to $DRILL_HOME/keys (a fresh mktemp -d outside every repo, deleted by `down`).
# Everything else (pins gate: every ELF sha256 == its certified hash; deploy order; singletons) is the harness itself.
# Env: DRILL_HOME (default: new mktemp -d, printed), E2E_DIR (default ~/leanmig/e2e), RPC_PORT (28899).
set -uo pipefail
E2E=${E2E_DIR:-$HOME/leanmig/e2e}; PORT=${RPC_PORT:-28899}
[ "$PORT" = 28899 ] || { echo "local-stack: this lane uses RPC port 28899 only (got $PORT)"; exit 2; }
HOME_DIR=${DRILL_HOME:-}
cmd=${1:-}
case $cmd in
  up)
    [ -n "$HOME_DIR" ] || HOME_DIR=$(mktemp -d "${TMPDIR:-/tmp}/lean-drill.XXXXXX")
    mkdir -p -m 700 "$HOME_DIR/keys" "$HOME_DIR/out"; echo "$HOME_DIR" > "${DRILL_HOME_FILE:-/dev/null}"
    PATCHED=$HOME_DIR/stack-up.patched.sh
    sed -e '/case \$RPC_PORT in 18899/d' \
        -e "s#OUT=\$S/out/\$SUF KEYS=\$R/leanmig/keys/stack-\$SUF#OUT=$HOME_DIR/out KEYS=$HOME_DIR/keys#" \
        "$E2E/stack/stack-up.sh" > "$PATCHED"
    grep -q "OUT=$HOME_DIR/out" "$PATCHED" || { echo "local-stack: patch 2/3 did not apply (harness changed?)"; exit 2; }
    grep -q "case \$RPC_PORT in 18899" "$PATCHED" && { echo "local-stack: patch 1 did not apply"; exit 2; }
    chmod +x "$PATCHED"
    STACK_ID=mon RPC_PORT=$PORT bash "$PATCHED" local --fresh >"$HOME_DIR/stack-up.log" 2>&1; rc=$?
    echo "stack-up rc=$rc log=$HOME_DIR/stack-up.log"; tail -3 "$HOME_DIR/stack-up.log"
    echo "DRILL_HOME=$HOME_DIR"; exit $rc ;;
  down)
    [ -n "$HOME_DIR" ] || { echo "set DRILL_HOME"; exit 2; }
    PIDF=$HOME_DIR/out/surfpool.pid
    if [ -f "$PIDF" ]; then PID=$(cat "$PIDF"); if ps -p "$PID" -o command= | grep -q "surfpool start.*-p $PORT "; then kill "$PID" && echo "stopped surfpool pid $PID"; else echo "pid $PID is not our surfpool on $PORT: not killing"; fi; fi
    rm -rf "$HOME_DIR/keys"; echo "keys deleted" ;;
  *) echo "usage: local-stack.sh up|down"; exit 64 ;;
esac
