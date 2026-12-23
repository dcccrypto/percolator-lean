#!/bin/bash
# Batch runner for the automatic Launcher mutant set (PROD-052 checklist item 4; driver: e2e/run-launcher-mutants-e2e.py).
# One local simnet (surfpool 1.10.0, live mainnet feature set) and one run of Toly's deploy runbook (the certified a653dcf six, hash-gated as
# in e2e/e2e-launcher.sh) per batch; then, for each "ID=ELF" argument, the launcher ELF is deployed at a fresh program id and TEST (default
# launcher-e2e.ts) runs against it. The run of one mutant stops at its first FAIL row (the env row P0.devnet-ETH-push-feed is ignored).
# Output: one line per mutant on $RESULT:  ID<TAB>KILLED|GREEN|INFRA<TAB>first failing rows<TAB>seconds
# Usage: [TEST=...] RPC_PORT=N RESULT=file MUT_ARGS='ID=ELF ID=ELF ...' ./e2e-on-core.sh e2e-launcher-mutants.sh LABEL   (e2e-on-core.sh passes only the label on)
set -uo pipefail
export REAL_HOME=$HOME
C=${C:-$(cd "$(dirname "$0")/.." && pwd)}; LABEL=$1
SURF_FLAGS=${SURF_FLAGS:-$("$(cd "$(dirname "$0")" && pwd)/../tools/live-svm/features/surfpool-flags.sh" ${LIVE_NET:-mainnet})} || exit 2
export RPC_PORT=${RPC_PORT:?RPC_PORT} NETWORK=local
source $REAL_HOME/leanmig/e2e/env.sh
source "$(cd "$(dirname "$0")" && pwd)/core-label.sh"
export KEYS=$REAL_HOME/leanmig/keys/companions-local-$LABEL OUT=$C/e2e/out/$LABEL
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
AGAVE=$REAL_HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$REAL_HOME/leanmig/tools/surfpool-1.10.0/surfpool
RESULT=${RESULT:?RESULT}; TEST=${TEST:-launcher-e2e.ts}; TN=$(basename $TEST .ts); IGN='P0.devnet-ETH-push-feed'
mkdir -p $C/e2e/out; LOG=$C/e2e/out/run-$LABEL-$(date +%Y%m%d-%H%M%S).log; exec > >(tee -a $LOG) 2>&1
T0=$(date +%s); say() { echo "[$(date -u +%T) +$(( $(date +%s)-T0 ))s] $*"; }
cleanup() { pkill -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; sleep 1; pkill -9 -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; true; }
fail() { say "MUTANT BATCH ($LABEL) FAILED: $*"; cleanup; exit 1; }
trap cleanup EXIT
$REAL_HOME/leanmig/e2e/e2e-setup.sh || fail "setup"
for b in $SURF $AGAVE/solana $TSX; do [ -e "$b" ] || fail "missing $b"; done
say "[0] clean state ($OUT, $KEYS)"
cleanup; rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
mkdir -p $HOME/.config/solana; [ -f $HOME/.config/solana/id.json ] || $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $HOME/.config/solana/id.json >/dev/null
say "[1] Core ELF gate: Toly's 6 ELFs ($CORE_LABEL) sha256 == abi copy"
node $REAL_HOME/leanmig/e2e/make-pins.mjs "$BUILD_DIR" ${PINS_ABI:-$REAL_HOME/leanmig/src/percolator-cli/src/lean/abi.ts} $UB_PINS | tee $OUT/hash-gate.txt; [ ${PIPESTATUS[0]} = 0 ] || fail "Toly ELF hashes != certified"
say "[2] local simnet (surfpool 1.10.0, live ${LIVE_NET:-mainnet} feature set) on :$RPC_PORT"
( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio -p $RPC_PORT -w $((RPC_PORT+1)) --tpu-quic-port ${TPU_PORT:-0} -k $HOME/.config/solana/id.json $SURF_FLAGS > $OUT/surfpool.log 2>&1 ) &
for i in $(seq 1 60); do curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok || fail "simnet did not come up"
say "[3] Toly's deploy runbook (_ub-deploy.ts)"
cd $WT; $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1; rc=$?
[ $rc = 0 ] && grep -q "0 failed" $OUT/01-deploy.txt || fail "Toly deploy"
say "    deploy ok: $(tail -1 $OUT/01-deploy.txt)"
for arg in ${MUT_ARGS:?MUT_ARGS (ID=ELF ...)}; do
  id=${arg%%=*}; so=${arg#*=}; S=$(date +%s)
  [ -s "$so" ] || { printf '%s\tINFRA\tmissing ELF %s\t0\n' $id "$so" >> $RESULT; continue; }
  K=$KEYS/launcher-$id.json; $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $K >/dev/null
  export LAUNCHER_ID=$($AGAVE/solana-keygen pubkey $K)
  $SOLANA_CLI program deploy $so --program-id $K -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-deploy-$id.txt 2>&1 || { printf '%s\tINFRA\tdeploy failed\t%s\n' $id $(( $(date +%s)-S )) >> $RESULT; continue; }
  say "[$id] launcher $LAUNCHER_ID ($(shasum -a 256 $so | cut -c1-16)) -> $TEST"
  O=$OUT/t-$id.txt; : > $O
  ( cd $C/e2e && exec env LAUNCHER_V=10 OUT_JSON=$OUT/$TN-$id.json $TSX $TEST > $O 2>&1 ) & TP=$!
  while kill -0 $TP 2>/dev/null; do
    if grep -E "^FAIL " $O | grep -v -F "$IGN" | grep -q .; then sleep 2; pkill -P $TP 2>/dev/null; kill $TP 2>/dev/null; break; fi
    sleep 2
  done
  wait $TP 2>/dev/null; trc=$?
  rows=$(grep -E "^FAIL " $O | grep -v -F "$IGN" | sed -E 's/^FAIL ([^:]*):.*/\1/' | head -4 | tr '\n' ' ')
  if [ -n "$rows" ]; then st=KILLED
  elif [ $trc = 0 ] && grep -qE "[0-9]+ ok / 0 failed|: [0-9]+ ok" $O; then st=GREEN
  elif grep -qE "^(Error|FATAL|.*fatal|.*AssertionError)" $O; then st=KILLED; rows="<test-fatal: $(grep -m1 -E '^(Error|FATAL|.*fatal|.*AssertionError)' $O | cut -c1-80)>"
  else st=INFRA; rows="rc=$trc $(tail -1 $O | cut -c1-80)"; fi
  printf '%s\t%s\t%s\t%s\n' $id $st "$rows" $(( $(date +%s)-S )) >> $RESULT
  say "[$id] $st ${rows:+($rows)}"
  rm -f $K
done
say "MUTANT BATCH ($LABEL) done"
