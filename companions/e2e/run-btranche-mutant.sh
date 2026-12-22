#!/bin/bash
# Kill check of ONE BufferTranche mutant ELF against the on-chain suites (add-on checklist item 4). Local simnet only (surfpool 1.10.0).
# Usage: run-btranche-mutant.sh <out-dir> <mutant-id> <mutant.so> <port> <suite>...        suite = main | f3 .. f13
# Runs the suites in the order given and stops at the FIRST suite with a failing row (a kill), and inside a suite at the FIRST `FAIL` row
# (the simnet is stopped as soon as the row is printed). Result line in <out-dir>/<mutant-id>.result:
#   "<id>: KILLED <suite> <first failing row> | elf <sha256>"   or   "<id>: SURVIVED all <n> suites | elf <sha256>"   or   "<id>: ERROR <why>"
# A run that dies before its first row (setup failure, FATAL) is ERROR, never a kill: the head ELF must pass the same chain first
# (run-btranche-mutant.sh <out> head <head.so> <port> main f3 ... must print SURVIVED, i.e. no row fails on the unmutated program).
set -uo pipefail
# stop processes by PID only (no pkill/killall): the simnet of this port, and the children of the suite runner
killsp() { for p in $(pgrep -f "surfpool start.* -p $1( |\$)"); do kill "$p" 2>/dev/null; done; }
killkids() { for p in $(pgrep -P "$1"); do kill "$p" 2>/dev/null; done; }
OUT=$1; ID=$2; SO=$3; PORT=$4; shift 4
C=$(cd "$(dirname "$0")/.." && pwd); mkdir -p "$OUT"
CI=${CI_BUILD:-$HOME/leanmig/companions-int/build}; CORE=${CORE_BUILD:-$HOME/leanmig/src/percolator-lean-d8dee78/build}
LSO=${LAUNCHER_SO:-$CI/percolator_launcher.so}; FR=${RELAY_SO:-$CI/percolator_feed_relay.so}; IMSO=${IM_SO:-$CORE/insurance_module.so}
export LIVE_NET=mainnet
sha=$(shasum -a 256 "$SO" | cut -d' ' -f1)
n=0
for S in "$@"; do
  case $S in main) T=btranche-e2e;; f[3-9]|f10|f11|f12|f13) T=btranche-findings${S#f}-e2e;; *) echo "$ID: ERROR bad suite $S" | tee "$OUT/$ID.result"; exit 2;; esac
  n=$((n+1)); nm=$ID-$S; so_out="$OUT/$nm.stdout"; : > "$so_out"
  ( cd "$C/e2e" && exec env RPC_PORT=$PORT BT_ABI=7 TEST=$T.ts LAUNCHER_SO=$LSO BT_EXTRA="fakelauncher=$LSO fakeim=$IMSO feed_relay=$FR" BTRANCHE_SO=$SO ./e2e-btranche.sh "mut-$nm" > "$so_out" 2>&1 ) &
  pid=$!
  # watcher: first FAIL row => stop the simnet and the run
  ( while kill -0 $pid 2>/dev/null; do
      if grep -aqE '^(FAIL|FATAL) ' "$so_out"; then sleep 1; killsp $PORT; killkids $pid; kill $pid 2>/dev/null; break; fi
      sleep 2
    done ) &
  wpid=$!
  wait $pid; rc=$?
  kill $wpid 2>/dev/null; wait $wpid 2>/dev/null
  killsp $PORT
  row=$(grep -aE '^FAIL ' "$so_out" | head -1 | sed -E 's/^FAIL ([^:]*):.*/\1/')
  if [ -n "$row" ]; then echo "$ID: KILLED $S $row | elf $sha" | tee "$OUT/$ID.result"; exit 0; fi
  if grep -aqE '^FATAL ' "$so_out"; then echo "$ID: KILLED-FATAL $S $(grep -aE '^FATAL ' "$so_out" | head -1 | cut -c1-120) | elf $sha" | tee "$OUT/$ID.result"; exit 0; fi
  ok=$(grep -aE 'E2E[^:]*: [0-9]+ ok / 0 failed' "$so_out" | tail -1)
  if [ -z "$ok" ] || [ $rc -ne 0 ]; then echo "$ID: ERROR $S exit $rc no result line (setup failure?) | elf $sha" | tee "$OUT/$ID.result"; exit 3; fi
done
echo "$ID: SURVIVED all $n suites | elf $sha" | tee "$OUT/$ID.result"
