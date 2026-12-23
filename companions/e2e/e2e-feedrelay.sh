#!/bin/bash
# L2 e2e (lane lean-co-feed-relay): Toly's Lean stack (UNMODIFIED d8dee78 ELFs by default, or the certified set of e2e/e2e-on-core.sh; hash-gated) on a local surfpool simnet, deployed with
# HIS runbook (scripts/_ub-deploy.ts via the M1 harness env), then OUR FeedRelay companion deployed next to it and exercised by
# feedrelay-e2e.ts (relay -> Toly's OracleAdapter Custom FEED -> Core: push, crank, trade, halt, reduce-only, wind-down, resume).
# Usage: FEED_RELAY_SO=<path> [LAUNCHER_SO=<launcher v4 ELF> TEST=launcher-relay-e2e.ts] ./e2e-feedrelay.sh [label]   (default ELF: ../build/percolator_feed_relay.so)
# Own port (default 19299), own output dir (out/feedrelay-<label>) and own keys dir; never touches the M1 lane or other lanes' state.
set -uo pipefail
export REAL_HOME=$HOME
C=${C:-$(cd "$(dirname "$0")/.." && pwd)}; LABEL=${1:-final}
SURF_FLAGS=${SURF_FLAGS:-$("$(cd "$(dirname "$0")" && pwd)/../tools/live-svm/features/surfpool-flags.sh" ${LIVE_NET:-mainnet})} || exit 2   # live cluster feature set (SIMD-0460, direct mapping, rent 2575, ...)
export RPC_PORT=${RPC_PORT:-19299} NETWORK=local
[ "$RPC_PORT" = 18899 ] && { echo "port 18899 belongs to the M1 lane"; exit 2; }
source $REAL_HOME/leanmig/e2e/env.sh
source "$(cd "$(dirname "$0")" && pwd)/core-label.sh"   # CORE_LABEL / PINS_REV from the pins file the step [1] gate checks
export KEYS=$REAL_HOME/leanmig/keys/feedrelay-local-$LABEL OUT=$C/e2e/out/feedrelay-$LABEL
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
FEED_RELAY_SO=${FEED_RELAY_SO:-$C/build/percolator_feed_relay.so}
AGAVE=$REAL_HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$REAL_HOME/leanmig/tools/surfpool-1.10.0/surfpool
mkdir -p $C/e2e/out; LOG=$C/e2e/out/run-feedrelay-$LABEL-$(date +%Y%m%d-%H%M%S).log; exec > >(tee -a $LOG) 2>&1
T0=$(date +%s); say() { echo "[$(date -u +%T) +$(( $(date +%s)-T0 ))s] $*"; }
cleanup() { for p in $(pgrep -f "surfpool start.* -p $RPC_PORT( |\$)"); do kill "$p" 2>/dev/null; done; sleep 1; for p in $(pgrep -f "surfpool start.* -p $RPC_PORT( |\$)"); do kill -9 "$p" 2>/dev/null; done; true; }
fail() { say "FEEDRELAY E2E ($LABEL) FAILED: $*"; cleanup; exit 1; }
trap cleanup EXIT
$REAL_HOME/leanmig/e2e/e2e-setup.sh || fail "setup (Toly CLI worktree + local.patch)"
for b in $SURF $AGAVE/solana $TSX $FEED_RELAY_SO; do [ -e "$b" ] || fail "missing $b"; done

say "[0] clean state ($OUT, $KEYS)"
cleanup; rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
mkdir -p $HOME/.config/solana; [ -f $HOME/.config/solana/id.json ] || $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $HOME/.config/solana/id.json >/dev/null

say "[1] Core ELF gate: Toly's 6 ELFs ($CORE_LABEL) sha256 == abi.ts LEAN_CODE"
node $REAL_HOME/leanmig/e2e/make-pins.mjs "$BUILD_DIR" ${PINS_ABI:-$REAL_HOME/leanmig/src/percolator-cli/src/lean/abi.ts} $UB_PINS | tee $OUT/hash-gate.txt; [ ${PIPESTATUS[0]} = 0 ] || fail "Toly ELF hashes != certified manifest"
export FEED_RELAY_SO; RELAY_SHA=$(shasum -a 256 $FEED_RELAY_SO | cut -c1-64)
echo "feed-relay $RELAY_SHA $(wc -c < $FEED_RELAY_SO) $FEED_RELAY_SO" | tee -a $OUT/hash-gate.txt > $OUT/relay-elf.sha256   # council r2 #4: relay ELF hash in the evidence
say "    feed-relay ELF: $RELAY_SHA $(wc -c < $FEED_RELAY_SO) B ($FEED_RELAY_SO)"
# r19 (council r18 #5): bind the evidence to the exact test file and every in-repo module it imports (repo-relative exact paths, sha256), the modules imported from
# outside the repo (listed, not checkable in CI), the relay ELF and the surfpool feature flags actually used (hash recorded in evidence-manifest.json; ci/feedrelay-evidence.py)
TEST=${TEST:-feedrelay-e2e.ts}
FEAT=$(python3 -I -B $C/ci/feedrelay-evidence.py write "$OUT" --root "$C" --test "$TEST" --elf "$FEED_RELAY_SO" --net "${LIVE_NET:-mainnet}" --flags "$SURF_FLAGS") || fail "evidence manifest"
echo "$FEAT" | tee -a $OUT/hash-gate.txt >/dev/null
[ -n "${LAUNCHER_SO:-}" ] && echo "launcher $(shasum -a 256 $LAUNCHER_SO | cut -c1-64) $(wc -c < $LAUNCHER_SO) $LAUNCHER_SO" | tee -a $OUT/hash-gate.txt >/dev/null
say "    $FEAT"

say "[2] local simnet (surfpool 1.10.0, live ${LIVE_NET:-mainnet} feature set, tools/live-svm/features) on :$RPC_PORT"
( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio --tpu-quic-port 0 -p $RPC_PORT -w $((RPC_PORT+1)) -k $HOME/.config/solana/id.json $SURF_FLAGS > $OUT/surfpool.log 2>&1 ) &
for i in $(seq 1 40); do curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok || fail "simnet did not come up"

say "[3] Toly's deploy runbook (_ub-deploy.ts): 6 programs, Dex, test USDC, BTC/ETH markets, pools, reward cfgs, AMM + vault"
cd $WT; S=$(date +%s); $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1; rc=$?
say "    deploy exit $rc in $(( $(date +%s)-S ))s: $(tail -1 $OUT/01-deploy.txt)"
[ $rc = 0 ] && grep -q "0 failed" $OUT/01-deploy.txt || fail "Toly deploy"

say "[4] deploy OUR feed-relay companion next to it"
$AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/feed_relay-program.json >/dev/null
export FEED_RELAY_ID=$($AGAVE/solana-keygen pubkey $KEYS/feed_relay-program.json)
$SOLANA_CLI program deploy $FEED_RELAY_SO --program-id $KEYS/feed_relay-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-feedrelay-deploy.txt 2>&1 || { cat $OUT/02-feedrelay-deploy.txt; fail "feed-relay deploy"; }
say "    feed-relay program $FEED_RELAY_ID: $(tail -1 $OUT/02-feedrelay-deploy.txt)"
if [ -n "${LAUNCHER_SO:-}" ]; then  # launcher v4 scenario: deploy the launcher next to the relay
  $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/launcher-program.json >/dev/null
  export LAUNCHER_ID=$($AGAVE/solana-keygen pubkey $KEYS/launcher-program.json)
  $SOLANA_CLI program deploy $LAUNCHER_SO --program-id $KEYS/launcher-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-launcher-deploy.txt 2>&1 || { cat $OUT/02-launcher-deploy.txt; fail "launcher deploy"; }
  say "    launcher program $LAUNCHER_ID ($(shasum -a 256 $LAUNCHER_SO | cut -c1-16)…): $(tail -1 $OUT/02-launcher-deploy.txt)"
fi
TEST=${TEST:-feedrelay-e2e.ts}; TN=$(basename $TEST .ts)
say "[5] $TEST"
cd $C/e2e; OUT_JSON=$OUT/$TN.json $TSX $TEST 2>&1 | tee $OUT/03-$TN.txt; rc=${PIPESTATUS[0]}
say "FEEDRELAY E2E ($LABEL): $([ $rc = 0 ] && echo GREEN || echo RED) on relay ELF $RELAY_SHA in $(( $(date +%s)-T0 ))s; evidence $OUT; log $LOG"
exit $rc
