#!/bin/bash
# M4b: Launcher + RiskController on Toly's Core a653dcf (same Core mix as e2e/v8/e2e-risk-v8.sh); a copy of e2e-launcher.sh whose only
# differences are the Core mix / pins file, the extra RC deploy (RISK_ID) and the default TEST (launcher-rc-init-e2e.ts).
# Usage: RISK_SO=<path> LAUNCHER_SO=<path> RPC_PORT=19xxx [TEST=launcher-rc-init-e2e.ts] bash e2e/e2e-launcher-rc.sh [label]
# (original header of e2e-launcher.sh follows)
# L2 e2e: Toly's Lean stack (UNMODIFIED d8dee78 ELFs, hash-gated) on a local surfpool simnet, deployed with HIS runbook
# (scripts/_ub-deploy.ts via the M1 harness env), then OUR Launcher + FeeSplitter companion deployed next to it and
# exercised by launcher-e2e.ts (create market through launcher, trade, distribute, conservation, refusals).
# Usage: LAUNCHER_SO=<path> ./e2e-launcher.sh [label]   (default ELF: ../build/percolator_launcher.so)
# Generic use by other companion implementers:
#   RPC_PORT=19xxx EXTRA_PROGRAMS="feed_relay=/path/feed_relay.so other=/path/x.so" TEST=my-e2e.ts ./e2e-launcher.sh <label>
#   each extra program is deployed with a fresh id exported as <NAME>_ID (upper-case, e.g. FEED_RELAY_ID); TEST runs from this dir.
# Exit != 0 on any failed step or assertion. Own port (default 18999) and output dir; never touches the M1 lane's state.
set -uo pipefail
export REAL_HOME=$HOME
C=${C:-$(cd "$(dirname "$0")/.." && pwd)}; LABEL=${1:-final}
SURF_FLAGS=${SURF_FLAGS:-$("$(cd "$(dirname "$0")" && pwd)/../tools/live-svm/features/surfpool-flags.sh" ${LIVE_NET:-mainnet})} || exit 2   # live cluster feature set (SIMD-0460, direct mapping, rent 2575, ...)
export RPC_PORT=${RPC_PORT:-19711} NETWORK=local
[ "$RPC_PORT" = 18899 ] && { echo "port 18899 belongs to the M1 lane"; exit 2; }
# Core mix (as e2e/v8/e2e-risk-v8.sh): a653dcf percolator.so + the five d8dee78 ELFs, pins file = abi.ts with the percolator line replaced
if [ -z "${PINS_ABI:-}" ]; then   # e2e-on-core.sh sets BUILD_DIR / PINS_ABI for a whole six-ELF set; else this mix
CORE_DIR=${CORE_DIR:-$REAL_HOME/leanmig/src/percolator-lean-bp1222/build}; OLD_DIR=$REAL_HOME/leanmig/src/percolator-lean-d8dee78/build   # must hold the Core ELF with sha256 $CORE_SHA (fails closed otherwise)
CORE_SHA=19499573dcb5d06a0afaf599acbd2cb8b6f9d45f40eefd24b3db7dc9c99d1568; CORE_LEN=114000; CORE_TAG=bp1222; CORE_LABEL=bp1222
MIX=$C/e2e/out/build-$CORE_TAG-lrc-$LABEL; rm -rf $MIX; mkdir -p $MIX
for p in percolator oracle_adapter reward_module insurance_module oracle_amm_matcher percolator_vault; do cp $OLD_DIR/$p.so $MIX/; done
cp $CORE_DIR/percolator.so $MIX/percolator.so
[ "$(shasum -a 256 $MIX/percolator.so | cut -c1-64)" = "$CORE_SHA" ] || { echo "Core ELF != $CORE_SHA"; exit 1; }
ABI=$C/e2e/out/abi-$CORE_TAG-lrc-$LABEL.ts
sed -E "s/^(  percolator: \{ len: )[0-9_]+(, sha256: \")[0-9a-f]+(\", since: \")[0-9a-z]+\"/\1$CORE_LEN\2$CORE_SHA\3$CORE_TAG\"/" $REAL_HOME/leanmig/src/percolator-cli/src/lean/abi.ts \
  | sed -E "/^  (oracle_adapter|reward_module|insurance_module|oracle_amm_matcher|percolator_vault): \{ len: /s/since: \"[0-9a-z]+\"/since: \"d8dee78\"/" > $ABI   # the five come from the d8dee78 build
grep -q "sha256: \"$CORE_SHA\"" $ABI || { echo "abi copy: percolator line not replaced"; exit 1; }
export BUILD_DIR=$MIX PINS_ABI=$ABI
fi
RISK_SO=${RISK_SO:-$C/build/risk_controller.so}; export RISK_SO EXPECT_RISK_SHA=${EXPECT_RISK_SHA:-$(cut -c1-64 $C/e2e/risk-elf.sha256)}
export EXTRA_PROGRAMS="${EXTRA_PROGRAMS:-risk=$RISK_SO}"
source $REAL_HOME/leanmig/e2e/env.sh
source "$(cd "$(dirname "$0")" && pwd)/core-label.sh"   # CORE_LABEL / PINS_REV from the pins file the step [1] gate checks
# our own output + keys (env.sh derives these from the M1 lane; override every derived path)
export KEYS=$REAL_HOME/leanmig/keys/companions-local-$LABEL OUT=$C/e2e/out/$LABEL   # per-label keys: concurrent runs never share a key dir
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
LAUNCHER_SO=${LAUNCHER_SO:-$C/build/percolator_launcher.so}
AGAVE=$REAL_HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$REAL_HOME/leanmig/tools/surfpool-1.10.0/surfpool
mkdir -p $C/e2e/out; LOG=$C/e2e/out/run-$LABEL-$(date +%Y%m%d-%H%M%S).log; exec > >(tee -a $LOG) 2>&1
T0=$(date +%s); say() { echo "[$(date -u +%T) +$(( $(date +%s)-T0 ))s] $*"; }
cleanup() { pkill -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; sleep 1; pkill -9 -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; true; }
fail() { say "LAUNCHER E2E ($LABEL) FAILED: $*"; cleanup; exit 1; }
trap cleanup EXIT
$REAL_HOME/leanmig/e2e/e2e-setup.sh || fail "setup (Toly CLI worktree + local.patch)"
for b in $SURF $AGAVE/solana $TSX $LAUNCHER_SO; do [ -e "$b" ] || fail "missing $b"; done

say "[0] clean state ($OUT, $KEYS)"
cleanup; rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
mkdir -p $HOME/.config/solana; [ -f $HOME/.config/solana/id.json ] || $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $HOME/.config/solana/id.json >/dev/null

say "[1] Core + companion ELF gate: Toly's 6 ELFs ($CORE_LABEL) sha256 == abi.ts LEAN_CODE"
node $REAL_HOME/leanmig/e2e/make-pins.mjs "$BUILD_DIR" $PINS_ABI $UB_PINS | tee $OUT/hash-gate.txt; [ ${PIPESTATUS[0]} = 0 ] || fail "Toly ELF hashes != certified manifest"
say "    launcher ELF: $(shasum -a 256 $LAUNCHER_SO | cut -c1-64) $(wc -c < $LAUNCHER_SO) B ($LAUNCHER_SO)"

say "[2] local simnet (surfpool 1.10.0, live ${LIVE_NET:-mainnet} feature set, tools/live-svm/features) on :$RPC_PORT"
( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio -p $RPC_PORT -w $((RPC_PORT+1)) --tpu-quic-port ${TPU_PORT:-0} -k $HOME/.config/solana/id.json $SURF_FLAGS > $OUT/surfpool.log 2>&1 ) &
for i in $(seq 1 40); do curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok || fail "simnet did not come up"

say "[3] Toly's deploy runbook (_ub-deploy.ts): 6 programs, Dex, test USDC, BTC/ETH markets, pools, reward cfgs, AMM + vault"
cd $WT; S=$(date +%s); $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1; rc=$?
say "    deploy exit $rc in $(( $(date +%s)-S ))s: $(tail -1 $OUT/01-deploy.txt)"
[ $rc = 0 ] && grep -q "0 failed" $OUT/01-deploy.txt || fail "Toly deploy"

say "[4] deploy OUR launcher companion next to it"
$AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/launcher-program.json >/dev/null
export LAUNCHER_ID=$($AGAVE/solana-keygen pubkey $KEYS/launcher-program.json)
$SOLANA_CLI program deploy $LAUNCHER_SO --program-id $KEYS/launcher-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-launcher-deploy.txt 2>&1 || { cat $OUT/02-launcher-deploy.txt; fail "launcher deploy"; }
say "    launcher program $LAUNCHER_ID: $(tail -1 $OUT/02-launcher-deploy.txt)"

for spec in ${EXTRA_PROGRAMS:-}; do
  nm=${spec%%=*}; so=${spec#*=}; [ -f "$so" ] || fail "missing extra program $so"
  $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/$nm-program.json >/dev/null
  id=$($AGAVE/solana-keygen pubkey $KEYS/$nm-program.json); export "$(echo $nm | tr a-z A-Z)_ID=$id"
  $SOLANA_CLI program deploy $so --program-id $KEYS/$nm-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-$nm-deploy.txt 2>&1 || { cat $OUT/02-$nm-deploy.txt; fail "$nm deploy"; }
  say "    extra program $nm = $id ($(shasum -a 256 $so | cut -c1-16)…)"
done
TEST=${TEST:-launcher-rc-init-e2e.ts}; TN=$(basename $TEST .ts)
say "[5] $TEST (launcher e2e: create market via launcher, trade, distribute, conservation, refusals)"
cd $C/e2e; OUT_JSON=$OUT/$TN.json $TSX $TEST 2>&1 | tee $OUT/03-$TN.txt; rc=${PIPESTATUS[0]}
say "LAUNCHER E2E ($LABEL): $([ $rc = 0 ] && echo GREEN || echo RED) in $(( $(date +%s)-T0 ))s; evidence $OUT; log $LOG"
exit $rc
