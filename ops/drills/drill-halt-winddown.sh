#!/bin/bash
# drill-halt-winddown.sh --net local|devnet [--reuse DRILL_HOME] [--finish-market MARKET_PUBKEY]
# --finish-market: instead of the drill, complete the wind-down (Op 14/13/16/17, un-halt) of one drill market left halfway (finish-market.ts)
#
# Halt + wind-down drill, run against a LOCAL validator (surfpool, RPC 28899 / ws 28900) or DEVNET. Never mainnet: drill.ts refuses any other cluster.
# Evidence (monitor JSON/text per phase, halt tool output, tx ledger, result.json; no keys, no keyed URLs) goes to ops/drills/evidence/<net>/.
# Not part of CI. See ops/runbooks/RB-5-wind-down.md and ops/drills/README.md.
#
# local : brings the certified stack up with local-stack.sh (keys in a fresh mktemp dir outside any repo), keeps the Pyth mock feeds fresh with the
#         e2e refresh-pyth.ts loop (the "publisher"), runs drill.ts, then stops ITS surfpool by pid and deletes the keys. --reuse DRILL_HOME skips the
#         stack-up (and the tear-down), for re-runs on the validator that is already up.
# devnet: needs   DEVNET_MANIFEST  (default ~/leanmig/svc/lean-devnet/stack-manifest.public.json)
#                 DEVNET_RPC_FILE  file holding the devnet RPC url (never printed)
#                 DEVNET_FUNDER, DEVNET_PROTOCOL_OWNER   paths of the funder / guardian keypairs (devnet test keys only)
#         The sponsored BTC feed updates every ~80 s and the relay's maxSourceAge is 60 s: the drill waits for a fresh window before each crank-dependent step.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); OPS=$(cd "$HERE/.." && pwd)
NET=local; REUSE=""; FINISH=""
while [ $# -gt 0 ]; do case $1 in --net) NET=$2; shift 2;; --reuse) REUSE=$2; shift 2;; --finish-market) FINISH=$2; shift 2;; *) echo "usage: $0 --net local|devnet [--reuse DRILL_HOME]"; exit 64;; esac; done
case $NET in local|devnet) ;; *) echo "net must be local or devnet"; exit 64;; esac
TSX=${TSX:-$HOME/leanmig/work/percolator-cli-local/node_modules/.bin/tsx}
E2E=${E2E_DIR:-$HOME/leanmig/e2e}
EVID=${EVIDENCE_DIR:-$HERE/evidence/$NET}
WORK=$(mktemp -d "${TMPDIR:-/tmp}/drill-work.XXXXXX"); chmod 700 "$WORK"
PYTH_PID=""; STARTED_STACK=0; DRILL_HOME_V=""
cleanup() {
  [ -n "$PYTH_PID" ] && kill "$PYTH_PID" 2>/dev/null
  if [ "$NET" = local ] && [ "$STARTED_STACK" = 1 ]; then DRILL_HOME=$DRILL_HOME_V bash "$HERE/local-stack.sh" down; fi
  rm -rf "$WORK"
}
trap cleanup EXIT

mkdir -p "$EVID"; [ -n "$FINISH" ] || rm -f "$EVID"/*.json "$EVID"/*.txt "$EVID"/*.jsonl "$EVID"/*.log 2>/dev/null
ln -s "$E2E/journey/node_modules" "$WORK/node_modules"
cp "$HERE/drill.ts" "$HERE/finish-market.ts" "$WORK/"; echo "{\"type\":\"module\"}" > "$WORK/package.json"
if [ "$NET" = local ]; then
  if [ -n "$REUSE" ]; then DRILL_HOME_V=$REUSE; else
    DRILL_HOME_FILE=$WORK/home bash "$HERE/local-stack.sh" up || { echo "stack-up failed"; DRILL_HOME_V=$(cat "$WORK/home" 2>/dev/null); STARTED_STACK=1; exit 2; }
    DRILL_HOME_V=$(cat "$WORK/home"); STARTED_STACK=1
  fi
  MANIFEST=$DRILL_HOME_V/out/stack-manifest.json
  echo "http://127.0.0.1:28899" > "$WORK/rpc.url"; RPC_FILE=$WORK/rpc.url
  "$TSX" "$E2E/stack/refresh-pyth.ts" "$MANIFEST" --loop 20 > "$WORK/pyth.log" 2>&1 & PYTH_PID=$!
  sleep 3
  export STACK_MANIFEST=$MANIFEST
else
  : "${DEVNET_RPC_FILE:?set DEVNET_RPC_FILE}"; : "${DEVNET_FUNDER:?set DEVNET_FUNDER}"; : "${DEVNET_PROTOCOL_OWNER:?set DEVNET_PROTOCOL_OWNER}"
  export STACK_MANIFEST=${DEVNET_MANIFEST:-$HOME/leanmig/svc/lean-devnet/stack-manifest.public.json}
  RPC_FILE=$DEVNET_RPC_FILE; export DEVNET_FUNDER DEVNET_PROTOCOL_OWNER DRILL_WRONG_KEYPAIR=$DEVNET_FUNDER
fi
export NET OPS_DIR=$OPS EVIDENCE_DIR=$EVID RPC_FILE WORK
# the drill driver is the only thing that runs for a long time: run it in the foreground (it logs to $EVID/drill.log)
if [ -n "$FINISH" ]; then ( cd "$WORK" && TARGET_MARKET=$FINISH "$TSX" finish-market.ts ); rc=$?; else ( cd "$WORK" && "$TSX" drill.ts ); rc=$?; fi
# redact: no keyed RPC url may be in the evidence
if [ "$NET" = devnet ]; then URL=$(head -c 400 "$RPC_FILE" | tr -d '\n'); [ -n "$URL" ] && grep -rlF -- "$URL" "$EVID" 2>/dev/null | while read -r f; do echo "REDACT LEAK $f"; done; fi
if [ "$NET" = devnet ]; then H=$(node -e 'try{console.log(new URL(require("fs").readFileSync(process.argv[1],"utf8").trim().split(/[\s,]+/)[0]).host)}catch{}' "$RPC_FILE"); [ -n "$H" ] && find "$EVID" -type f \( -name "*.json" -o -name "*.log" -o -name "*.txt" -o -name "*.out" -o -name "*.jsonl" \) -exec sed -i.bak "s/$H/<keyed-devnet-rpc>/g" {} + && find "$EVID" -name "*.bak" -delete; fi
echo "drill rc=$rc evidence=$EVID"
exit $rc
