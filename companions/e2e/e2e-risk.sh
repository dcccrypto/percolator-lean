#!/bin/bash
# L2 e2e (lane lean-risk): Toly's Lean stack (UNMODIFIED d8dee78 ELFs, hash-gated) on a local surfpool simnet, deployed with
# HIS runbook (scripts/_ub-deploy.ts via the M1 harness env), then OUR RiskController companion deployed next to it and exercised by
# risk-e2e.ts (dynamic leverage/capacity caps applied post-fill and updated by the crank, overlay, dials, OI lock, refusals, conservation).
# Usage: RISK_SO=<path> [TEST=risk-e2e.ts] ./e2e-risk.sh [label]   (default ELF: ../build/risk_controller.so)
# Own port (default 19599), own output dir (out/risk-<label>) and own keys dir; never touches the M1 lane or other lanes' state.
set -uo pipefail
export REAL_HOME=$HOME
C=${C:-$(cd "$(dirname "$0")/.." && pwd)}; LABEL=${1:-final}
SURF_FLAGS=${SURF_FLAGS:-$("$(cd "$(dirname "$0")" && pwd)/../tools/live-svm/features/surfpool-flags.sh" ${LIVE_NET:-mainnet})} || exit 2   # live cluster feature set (SIMD-0460, direct mapping, rent 2575, ...)
export RPC_PORT=${RPC_PORT:-19599} NETWORK=local
[ "$RPC_PORT" = 18899 ] && { echo "port 18899 belongs to the M1 lane"; exit 2; }
source $REAL_HOME/leanmig/e2e/env.sh
# our own output + keys (env.sh derives these from the M1 lane; override every derived path)
export KEYS=$REAL_HOME/leanmig/keys/risk-local-$LABEL OUT=$C/e2e/out/risk-$LABEL
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
export RISK_SO=${RISK_SO:-$C/build/risk_controller.so}
# pinned claimed ELF hash (the e2e checks the deployed program against THIS, not against the file it deployed)
export EXPECT_RISK_SHA=${EXPECT_RISK_SHA:-$(cut -c1-64 $C/e2e/risk-elf.sha256)}
AGAVE=$REAL_HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$REAL_HOME/leanmig/tools/surfpool-1.10.0/surfpool
mkdir -p $C/e2e/out; LOG=$C/e2e/out/run-risk-$LABEL-$(date +%Y%m%d-%H%M%S).log; exec > >(tee -a $LOG) 2>&1
T0=$(date +%s); say() { echo "[$(date -u +%T) +$(( $(date +%s)-T0 ))s] $*"; }
cleanup() { if [ -n "${DRV:-}" ]; then pkill -P $DRV 2>/dev/null; kill $DRV 2>/dev/null; fi; pkill -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; sleep 1; pkill -9 -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; true; }
fail() { say "RISK E2E ($LABEL) FAILED: $*"; cleanup; exit 1; }
trap cleanup EXIT
$REAL_HOME/leanmig/e2e/e2e-setup.sh || fail "setup (Toly CLI worktree + local.patch)"
for b in $SURF $AGAVE/solana $TSX $RISK_SO; do [ -e "$b" ] || fail "missing $b"; done

say "[0] clean state ($OUT, $KEYS)"
cleanup; rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
mkdir -p $HOME/.config/solana; [ -f $HOME/.config/solana/id.json ] || $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $HOME/.config/solana/id.json >/dev/null

say "[1] Core ELF gate: Toly's 6 ELFs ($BUILD_DIR) sha256 == ${PINS_ABI:-abi.ts} LEAN_CODE"
node $REAL_HOME/leanmig/e2e/make-pins.mjs "$BUILD_DIR" ${PINS_ABI:-$REAL_HOME/leanmig/src/percolator-cli/src/lean/abi.ts} $UB_PINS | tee $OUT/hash-gate.txt; [ ${PIPESTATUS[0]} = 0 ] || fail "Toly ELF hashes != certified manifest"
say "    risk ELF: $(shasum -a 256 $RISK_SO | cut -c1-64) $(wc -c < $RISK_SO) B ($RISK_SO)"
# evidence binding (G3): full sha256 of every ELF this run deploys (the 6 in $BUILD_DIR + the RC) and of the test + client files
BINDER=$C/e2e/v8/elf-binding.sh; [ -x $BINDER ] && $BINDER "LOADED($LABEL)" "$RISK_SO" "${TEST:-risk-e2e.ts}" "$BUILD_DIR"

say "[2] local simnet (surfpool 1.10.0, live ${LIVE_NET:-mainnet} feature set, tools/live-svm/features) on :$RPC_PORT"
( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio --tpu-quic-port 0 -p $RPC_PORT -w $((RPC_PORT+1)) -k $HOME/.config/solana/id.json $SURF_FLAGS > $OUT/surfpool.log 2>&1 ) &
for i in $(seq 1 40); do curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok || fail "simnet did not come up"

say "[3] Toly's deploy runbook (_ub-deploy.ts): 6 programs, Dex, test USDC, BTC/ETH markets, pools, reward cfgs, AMM + vault"
cd $WT; S=$(date +%s); $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1; rc=$?
say "    deploy exit $rc in $(( $(date +%s)-S ))s: $(tail -1 $OUT/01-deploy.txt)"
[ $rc = 0 ] && grep -q "0 failed" $OUT/01-deploy.txt || fail "Toly deploy"

say "[3b] (no price driver: the RC e2e creates its own markets; mark stays at initPrice)"

say "[4] deploy OUR RiskController companion next to it"
$AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/risk-program.json >/dev/null
export RISK_ID=$($AGAVE/solana-keygen pubkey $KEYS/risk-program.json)
$SOLANA_CLI program deploy $RISK_SO --program-id $KEYS/risk-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-risk-deploy.txt 2>&1 || { cat $OUT/02-risk-deploy.txt; fail "risk deploy"; }
say "    risk program $RISK_ID: $(tail -1 $OUT/02-risk-deploy.txt)"

for spec in ${EXTRA_PROGRAMS:-}; do
  nm=${spec%%=*}; so=${spec#*=}; [ -f "$so" ] || fail "missing extra program $so"
  $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/$nm-program.json >/dev/null
  id=$($AGAVE/solana-keygen pubkey $KEYS/$nm-program.json); export "$(echo $nm | tr a-z A-Z)_ID=$id"
  $SOLANA_CLI program deploy $so --program-id $KEYS/$nm-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-$nm-deploy.txt 2>&1 || { cat $OUT/02-$nm-deploy.txt; fail "$nm deploy"; }
  say "    extra program $nm = $id ($(shasum -a 256 $so | cut -c1-16)…)"
done
TEST=${TEST:-risk-e2e.ts}; TN=$(basename $TEST .ts)
say "[5] $TEST (risk e2e)"
cd $C/e2e; OUT_JSON=$OUT/$TN.json $TSX $TEST 2>&1 | tee $OUT/03-$TN.txt; rc=${PIPESTATUS[0]}
[ -x $BINDER ] && $BINDER "BOUND($LABEL)" "$RISK_SO" "$TEST" "$BUILD_DIR"
say "RISK E2E ($LABEL): $([ $rc = 0 ] && echo GREEN || echo RED) in $(( $(date +%s)-T0 ))s; evidence $OUT; log $LOG"
exit $rc
