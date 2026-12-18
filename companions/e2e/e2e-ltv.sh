#!/bin/bash
# L2 e2e (lane lean-co-longtail-vault): Toly's Lean stack (UNMODIFIED d8dee78 ELFs, hash-gated) on a local surfpool simnet, deployed with
# HIS runbook (scripts/_ub-deploy.ts via the M1 harness env), then OUR LongTailVault companion (and the frozen RiskController v1 it sits on) deployed next to it and exercised by
# ltv-e2e.ts (creator-junior waterfall: junior-first losses, senior shares, cooldown redemptions, junior floor, OI lock, refusals, conservation).
# Usage: LTV_SO=<path> RISK_SO=<path> FEED_RELAY_SO=<path> [TEST=ltv-e2e.ts|ltv-findings-e2e.ts] ./e2e-ltv.sh [label]
#   defaults (LTV v4, lane lean-feedrelay-fix6): ../build/long_tail_vault.so (d59f029b), RC v2 a70153fc and FeedRelay ce0bddf5 (v3; frozen copies in lanes/lean-ltv-fix2/deps).
#   LTV_ROOT_SIZE=144 selects the v2 root layout (only for the RED runs against the reviewed LTV e171a6e3).
#   Also deploys a second copy of the RC ELF ("rc2", a non-canonical RC id) for the program-id pin rows.
# Own port (default 19699), own output dir (out/ltv-<label>) and own keys dir; never touches the M1 lane or other lanes' state.
set -uo pipefail
export REAL_HOME=$HOME
C=${C:-$REAL_HOME/leanmig/companions}; LABEL=${1:-final}
SURF_FLAGS=${SURF_FLAGS:-$("$(cd "$(dirname "$0")" && pwd)/../tools/live-svm/features/surfpool-flags.sh" ${LIVE_NET:-mainnet})} || exit 2   # live cluster feature set (SIMD-0460, direct mapping, rent 2575, ...)
export RPC_PORT=${RPC_PORT:-19699} NETWORK=local
[ "$RPC_PORT" = 18899 ] && { echo "port 18899 belongs to the M1 lane"; exit 2; }
source $REAL_HOME/leanmig/e2e/env.sh
# our own output + keys (env.sh derives these from the M1 lane; override every derived path)
export KEYS=$REAL_HOME/leanmig/keys/ltv-local-$LABEL OUT=$C/e2e/out/ltv-$LABEL
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
DEPS=$REAL_HOME/leanmig/lanes/lean-ltv-fix2/deps
# v3 (council lean-ltv-r2 #3): default RC = the redesigned RC v2 a70153fc (RC v1.1 4ebe6708 and the reviewed ELFs are kept in $DEPS for the RED/attribution runs)
export RISK_SO=${RISK_SO:-$DEPS/risk_controller-a70153fc.so}
# FeedRelay v3 (fix6, cfg version 3 + relay root) ELF ce0bddf5 (frozen copy in $DEPS; = build/feedrelay_fix6b.so); LTV v4 refuses older relay cfgs (1124). The old 8eb83fd0 stays in $DEPS for the RED runs.
export FEED_RELAY_SO=${FEED_RELAY_SO:-$DEPS/feedrelay-ce0bddf5.so}
export LTV_SO=${LTV_SO:-$C/build/long_tail_vault.so}
AGAVE=$REAL_HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$REAL_HOME/leanmig/tools/surfpool-1.10.0/surfpool
mkdir -p $C/e2e/out; LOG=$C/e2e/out/run-ltv-$LABEL-$(date +%Y%m%d-%H%M%S).log; exec > >(tee -a $LOG) 2>&1
T0=$(date +%s); say() { echo "[$(date -u +%T) +$(( $(date +%s)-T0 ))s] $*"; }
cleanup() { if [ -n "${DRV:-}" ]; then pkill -P $DRV 2>/dev/null; kill $DRV 2>/dev/null; fi; pkill -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; sleep 1; pkill -9 -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; true; }
fail() { say "LTV E2E ($LABEL) FAILED: $*"; cleanup; exit 1; }
trap cleanup EXIT
$REAL_HOME/leanmig/e2e/e2e-setup.sh || fail "setup (Toly CLI worktree + local.patch)"
for b in $SURF $AGAVE/solana $TSX $RISK_SO $LTV_SO $FEED_RELAY_SO; do [ -e "$b" ] || fail "missing $b"; done

say "[0] clean state ($OUT, $KEYS)"
cleanup; rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
mkdir -p $HOME/.config/solana; [ -f $HOME/.config/solana/id.json ] || $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $HOME/.config/solana/id.json >/dev/null

say "[1] Core ELF gate: Toly's 6 ELFs (d8dee78 + lean-svm 4adb202) sha256 == abi.ts LEAN_CODE"
node $REAL_HOME/leanmig/e2e/make-pins.mjs "$BUILD_DIR" $REAL_HOME/leanmig/src/percolator-cli/src/lean/abi.ts $UB_PINS | tee $OUT/hash-gate.txt; [ ${PIPESTATUS[0]} = 0 ] || fail "Toly ELF hashes != certified manifest"
say "    risk ELF: $(shasum -a 256 $RISK_SO | cut -c1-64) $(wc -c < $RISK_SO) B ($RISK_SO)"
say "    ltv ELF: $(shasum -a 256 $LTV_SO | cut -c1-64) $(wc -c < $LTV_SO) B ($LTV_SO)"
say "    feed-relay ELF: $(shasum -a 256 $FEED_RELAY_SO | cut -c1-64) $(wc -c < $FEED_RELAY_SO) B ($FEED_RELAY_SO)"
for x in ${EXTRA_PROGRAMS:-}; do say "    extra ELF ${x%%=*}: $(shasum -a 256 ${x#*=} | cut -c1-64) (${x#*=})"; done
for f in $C/e2e/${TEST:-ltv-e2e.ts} $C/client/ltv.ts $C/client/ltv-rc3.ts $C/client/feedrelay.js $C/client/feedrelay.ts; do [ -f $f ] && say "    test file: $(shasum -a 256 $f | cut -c1-64) ($f)"; done

say "[2] local simnet (surfpool 1.10.0, live ${LIVE_NET:-mainnet} feature set, tools/live-svm/features) on :$RPC_PORT"
( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio --tpu-quic-port 0 -p $RPC_PORT -w $((RPC_PORT+1)) -k $HOME/.config/solana/id.json $SURF_FLAGS > $OUT/surfpool.log 2>&1 ) &
for i in $(seq 1 40); do curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok || fail "simnet did not come up"

say "[3] Toly's deploy runbook (_ub-deploy.ts): 6 programs, Dex, test USDC, BTC/ETH markets, pools, reward cfgs, AMM + vault"
cd $WT; S=$(date +%s); $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1; rc=$?
say "    deploy exit $rc in $(( $(date +%s)-S ))s: $(tail -1 $OUT/01-deploy.txt)"
[ $rc = 0 ] && grep -q "0 failed" $OUT/01-deploy.txt || fail "Toly deploy"

say "[3b] (no price driver: the RC e2e creates its own markets; mark stays at initPrice)"

say "[4] deploy OUR LongTailVault companion (and the frozen RiskController v1 it sits on) next to it"
$AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/risk-program.json >/dev/null
export RISK_ID=$($AGAVE/solana-keygen pubkey $KEYS/risk-program.json)
$SOLANA_CLI program deploy $RISK_SO --program-id $KEYS/risk-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-risk-deploy.txt 2>&1 || { cat $OUT/02-risk-deploy.txt; fail "risk deploy"; }
say "    risk program $RISK_ID: $(tail -1 $OUT/02-risk-deploy.txt)"
$AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/ltv-program.json >/dev/null
export LTV_ID=$($AGAVE/solana-keygen pubkey $KEYS/ltv-program.json)
$SOLANA_CLI program deploy $LTV_SO --program-id $KEYS/ltv-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-ltv-deploy.txt 2>&1 || { cat $OUT/02-ltv-deploy.txt; fail "ltv deploy"; }
say "    ltv program $LTV_ID: $(tail -1 $OUT/02-ltv-deploy.txt)"

for spec in feedrelay=$FEED_RELAY_SO rc2=$RISK_SO ${EXTRA_PROGRAMS:-}; do
  nm=${spec%%=*}; so=${spec#*=}; [ -f "$so" ] || fail "missing extra program $so"
  $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/$nm-program.json >/dev/null
  id=$($AGAVE/solana-keygen pubkey $KEYS/$nm-program.json); export "$(echo $nm | tr a-z A-Z)_ID=$id"
  $SOLANA_CLI program deploy $so --program-id $KEYS/$nm-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-$nm-deploy.txt 2>&1 || { cat $OUT/02-$nm-deploy.txt; fail "$nm deploy"; }
  say "    extra program $nm = $id ($(shasum -a 256 $so | cut -c1-16)…)"
done
TEST=${TEST:-ltv-e2e.ts}; TN=$(basename $TEST .ts)
say "[5] $TEST (ltv e2e)"
cd $C/e2e; OUT_JSON=$OUT/$TN.json $TSX $TEST 2>&1 | tee $OUT/03-$TN.txt; rc=${PIPESTATUS[0]}
say "LTV E2E ($LABEL): $([ $rc = 0 ] && echo GREEN || echo RED) in $(( $(date +%s)-T0 ))s; evidence $OUT; log $LOG"
exit $rc
