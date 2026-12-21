#!/bin/bash
# dev-simnet.sh PORT [LABEL]: a long-lived local simnet for writing Launcher e2e rows (PROD-052 item 4). Same steps 0-3 as e2e-launcher-mutants.sh (surfpool 1.10.0,
# live mainnet feature set, Toly's deploy runbook on the certified a653dcf six). Writes e2e/out/dev-<LABEL>.env and stays up until killed.
# Run a test against it with e2e/dev-run.sh LABEL LAUNCHER_SO TESTFILE (deploys the launcher at a fresh id first). Start it as: ./e2e-on-core.sh dev-simnet.sh LABEL
set -uo pipefail
export REAL_HOME=$HOME
C=${C:-$(cd "$(dirname "$0")/.." && pwd)}; LABEL=${1:-dev}
SURF_FLAGS=${SURF_FLAGS:-$("$(cd "$(dirname "$0")" && pwd)/../tools/live-svm/features/surfpool-flags.sh" ${LIVE_NET:-mainnet})} || exit 2
export RPC_PORT=${RPC_PORT:?RPC_PORT} NETWORK=local
source $REAL_HOME/leanmig/e2e/env.sh
source "$(cd "$(dirname "$0")" && pwd)/core-label.sh"
export KEYS=$REAL_HOME/leanmig/keys/companions-local-$LABEL OUT=$C/e2e/out/$LABEL
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
AGAVE=$REAL_HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$REAL_HOME/leanmig/tools/surfpool-1.10.0/surfpool
cleanup() { pkill -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; sleep 1; pkill -9 -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; true; }
trap cleanup EXIT
$REAL_HOME/leanmig/e2e/e2e-setup.sh || exit 1
cleanup; rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
node $REAL_HOME/leanmig/e2e/make-pins.mjs "$BUILD_DIR" ${PINS_ABI:-$REAL_HOME/leanmig/src/percolator-cli/src/lean/abi.ts} $UB_PINS > $OUT/hash-gate.txt || { echo "hash gate failed"; exit 1; }
( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio -p $RPC_PORT -w $((RPC_PORT+1)) --tpu-quic-port 0 -k $HOME/.config/solana/id.json $SURF_FLAGS > $OUT/surfpool.log 2>&1 ) &
for i in $(seq 1 90); do curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
cd $WT; $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1 && grep -q "0 failed" $OUT/01-deploy.txt || { echo "Toly deploy failed"; exit 1; }
{ for v in HOME RPC_PORT NETWORK SOLANA_RPC_URL SOLANA_CLI TSX WT KEYS OUT UB_PINS V2_KEY_DIR V2_MANIFEST R9_MANIFEST R9_KEY_DIR R9_SCRATCH LIQ_OUT UB_OUT LAUNCHER_V CORE_LABEL; do printf 'export %s=%q\n' $v "${!v:-}"; done; printf 'export AGAVE=%q\n' $AGAVE; } > $C/e2e/out/dev-$LABEL.env
echo "dev simnet $LABEL up on :$RPC_PORT; env $C/e2e/out/dev-$LABEL.env"; while :; do sleep 30; curl -s -m 3 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok || { echo "simnet gone"; exit 1; }; done
