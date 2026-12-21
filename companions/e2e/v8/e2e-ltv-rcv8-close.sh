#!/bin/bash
# LTV close-market e2e runner (copy of e2e-ltv-rcv8.sh; cleanup stops only the surfpool PID it started): Toly's Core at a653dcf (percolator.so sha256 a79323f1..., 113,664 B) + his other five
# d8dee78 ELFs (same mix as e2e-risk-v8.sh), deployed with HIS runbook, then OUR RiskController (v8/v8c), LongTailVault and FeedRelay.
# Usage: RISK_SO=<rc.so> LTV_SO=<ltv.so> FEED_RELAY_SO=<fr.so> [TEST=v8/ltv-rcv8-e2e.ts] [RPC_PORT=n] [MIX_TAG=-x] ./e2e-ltv-rcv8.sh [label]
# Own port, own output dir (e2e/out/ltvrc-<label>) and keys dir; never touches other lanes' state.
set -uo pipefail
export REAL_HOME=$HOME
C=${C:-$(cd "$(dirname "$0")/../.." && pwd)}; LABEL=${1:-ltvrcv8}
R=$HOME
CORE_DIR=${CORE_DIR:-$R/leanmig/src/percolator-lean-a653dcf/build}; OLD_DIR=$R/leanmig/src/percolator-lean-d8dee78/build
export CORE_SHA=${CORE_SHA:-a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26} CORE_LEN=${CORE_LEN:-113664} CORE_LABEL=${CORE_LABEL:-a653dcf}
MIX=$C/e2e/out/build-$CORE_LABEL${MIX_TAG:-}; rm -rf $MIX; mkdir -p $MIX
for p in percolator oracle_adapter reward_module insurance_module oracle_amm_matcher percolator_vault; do cp $OLD_DIR/$p.so $MIX/; done
cp $CORE_DIR/percolator.so $MIX/percolator.so
[ "$(shasum -a 256 $MIX/percolator.so | cut -c1-64)" = "$CORE_SHA" ] || { echo "Core ELF $CORE_DIR/percolator.so != $CORE_SHA"; exit 1; }
ABI=$C/e2e/out/abi-$CORE_LABEL${MIX_TAG:-}.ts
sed -E "s/^(  percolator: \{ len: )[0-9_]+(, sha256: \")[0-9a-f]+(\", since: \")[0-9a-z]+\"/\1$CORE_LEN\2$CORE_SHA\3$CORE_LABEL\"/" $R/leanmig/src/percolator-cli/src/lean/abi.ts > $ABI
grep -q "sha256: \"$CORE_SHA\"" $ABI || { echo "abi copy: percolator line not replaced"; exit 1; }
export BUILD_DIR=$MIX PINS_ABI=$ABI
export RPC_PORT=${RPC_PORT:-19799} NETWORK=local
source $R/leanmig/e2e/env.sh
export KEYS=$R/leanmig/keys/ltvrc-local-$LABEL OUT=$C/e2e/out/ltvrc-$LABEL
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
export V2_BUILD_DIR=$BUILD_DIR
: ${RISK_SO:?} ${LTV_SO:?} ${FEED_RELAY_SO:?}
export RISK_SO LTV_SO FEED_RELAY_SO EXPECT_RISK_SHA=$(shasum -a 256 $RISK_SO | cut -c1-64)
AGAVE=$R/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$R/leanmig/tools/surfpool-1.10.0/surfpool
SURF_FLAGS=${SURF_FLAGS:-$("$C/tools/live-svm/features/surfpool-flags.sh" ${LIVE_NET:-mainnet})} || exit 2   # live cluster feature set (SIMD-0460, direct mapping, rent 2575, ...)
mkdir -p $C/e2e/out; LOG=$C/e2e/out/run-ltvrc-$LABEL-$(date +%Y%m%d-%H%M%S).log; exec > >(tee -a $LOG) 2>&1
T0=$(date +%s); say() { echo "[$(date -u +%T) +$(( $(date +%s)-T0 ))s] $*"; }
SURF_PID=""
cleanup() { if [ -n "$SURF_PID" ]; then kill "$SURF_PID" 2>/dev/null; sleep 1; kill -9 "$SURF_PID" 2>/dev/null; fi; true; }   # PID of the surfpool THIS script started (never a pattern kill)
fail() { say "LTV-RCV8 E2E ($LABEL) FAILED: $*"; cleanup; exit 1; }
trap cleanup EXIT
$R/leanmig/e2e/e2e-setup.sh || fail "setup"
for b in $SURF $AGAVE/solana $TSX $RISK_SO $LTV_SO $FEED_RELAY_SO; do [ -e "$b" ] || fail "missing $b"; done
say "[0] clean state"; cleanup; rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
mkdir -p $HOME/.config/solana; [ -f $HOME/.config/solana/id.json ] || $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $HOME/.config/solana/id.json >/dev/null
say "[1] Core ELF gate"
node $R/leanmig/e2e/make-pins.mjs "$BUILD_DIR" $PINS_ABI $UB_PINS | tee $OUT/hash-gate.txt; [ ${PIPESTATUS[0]} = 0 ] || fail "Core ELF hashes != pins"
for x in RISK_SO LTV_SO FEED_RELAY_SO; do f=${!x}; say "    $x: $(shasum -a 256 $f | cut -c1-64) $(wc -c < $f | tr -d ' ') B ($f)"; done
TEST=${TEST:-v8/ltv-rcv8-close-e2e.ts}
for f in $C/e2e/$TEST $C/client/ltv.ts $C/client/risk.ts $C/client/risk-exit.ts $C/client/risk-plan.ts $C/client/feedrelay.ts; do [ -f $f ] && say "    file: $(shasum -a 256 $f | cut -c1-64) ($f)"; done
say "[2] local simnet on :$RPC_PORT (live ${LIVE_NET:-mainnet} feature set: $(echo $SURF_FLAGS | wc -w | tr -d " ") flag words)"
( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio --tpu-quic-port 0 -p $RPC_PORT -w $((RPC_PORT+1)) -k $HOME/.config/solana/id.json $SURF_FLAGS > $OUT/surfpool.log 2>&1 ) &
SURF_PID=$!
for i in $(seq 1 40); do curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok || fail "simnet did not come up"
say "[3] Toly deploy runbook"
cd $WT; S=$(date +%s); $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1; rc=$?
say "    deploy exit $rc in $(( $(date +%s)-S ))s: $(tail -1 $OUT/01-deploy.txt)"
[ $rc = 0 ] && grep -q "0 failed" $OUT/01-deploy.txt || fail "Toly deploy"
say "[4] deploy RC, LTV, FeedRelay"
for spec in risk=$RISK_SO ltv=$LTV_SO feedrelay=$FEED_RELAY_SO ${EXTRA_PROGRAMS:-}; do
  nm=${spec%%=*}; so=${spec#*=}; [ -f "$so" ] || fail "missing $so"
  $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/$nm-program.json >/dev/null
  id=$($AGAVE/solana-keygen pubkey $KEYS/$nm-program.json); export "$(echo $nm | tr a-z A-Z)_ID=$id"
  $SOLANA_CLI program deploy $so --program-id $KEYS/$nm-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-$nm-deploy.txt 2>&1 || { cat $OUT/02-$nm-deploy.txt; fail "$nm deploy"; }
  say "    $nm program $id ($(shasum -a 256 $so | cut -c1-16)...)"
done
TN=$(basename $TEST .ts); say "[5] $TEST"
cd $C/e2e; OUT_JSON=$OUT/$TN.json $TSX $TEST 2>&1 | tee $OUT/03-$TN.txt; rc=${PIPESTATUS[0]}
say "LTV-RCV8 E2E ($LABEL): $([ $rc = 0 ] && echo GREEN || echo RED) in $(( $(date +%s)-T0 ))s; evidence $OUT; log $LOG"
exit $rc
