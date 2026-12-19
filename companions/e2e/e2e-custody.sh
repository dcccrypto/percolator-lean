#!/bin/bash
# L2 e2e (lane lean-co-nft-custody): Toly's Lean stack (UNMODIFIED d8dee78 ELFs, hash-gated) on a local surfpool simnet, deployed with
# HIS runbook (scripts/_ub-deploy.ts via the M1 harness env), then OUR PositionCustody companion deployed next to it and exercised by
# custody-e2e.ts (open position NFT, deposit, trade, transfer NFT, holder-gated withdraw/trade, close + burn, conservation, refusals).
# Usage: [CUSTODY_SO=<path>] [TEST=custody-e2e.ts|custody-findings-e2e.ts] [EXTRA_PROGRAMS="evil=<so> fakecore=<so>"] [CUSTODY_ABI=1|2] ./e2e-custody.sh [label]
# Own port (default 19399), own output dir (out/custody-<label>) and own keys dir; does not use the M1 lane's or other lanes' ports, dirs or keys.
set -uo pipefail
export REAL_HOME=$HOME
C=${C:-$(cd "$(dirname "$0")/.." && pwd)}; LABEL=${1:-final}   # M6int: tree-relative (was a fixed $HOME/leanmig/companions)
SURF_FLAGS=${SURF_FLAGS:-$("$(cd "$(dirname "$0")" && pwd)/../tools/live-svm/features/surfpool-flags.sh" ${LIVE_NET:-mainnet})} || exit 2   # live cluster feature set (SIMD-0460, direct mapping, rent 2575, ...)
export RPC_PORT=${RPC_PORT:-19399} NETWORK=local
[ "$RPC_PORT" = 18899 ] && { echo "port 18899 belongs to the M1 lane"; exit 2; }
source $REAL_HOME/leanmig/e2e/env.sh
# our own output + keys (env.sh derives these from the M1 lane; override every derived path)
export KEYS=$REAL_HOME/leanmig/keys/custody-local-$LABEL OUT=$C/e2e/out/custody-$LABEL
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
export CUSTODY_SO=${CUSTODY_SO:-$C/build/position_custody.so}
AGAVE=$REAL_HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$REAL_HOME/leanmig/tools/surfpool-1.10.0/surfpool
mkdir -p $C/e2e/out; LOG=$C/e2e/out/run-custody-$LABEL-$(date +%Y%m%d-%H%M%S).log; exec > >(tee -a $LOG) 2>&1
T0=$(date +%s); say() { echo "[$(date -u +%T) +$(( $(date +%s)-T0 ))s] $*"; }
cleanup() { if [ -n "${DRV:-}" ]; then pkill -P $DRV 2>/dev/null; kill $DRV 2>/dev/null; fi; pkill -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; sleep 1; pkill -9 -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; true; }
fail() { say "CUSTODY E2E ($LABEL) FAILED: $*"; cleanup; exit 1; }
trap cleanup EXIT
$REAL_HOME/leanmig/e2e/e2e-setup.sh || fail "setup (Toly CLI worktree + local.patch)"
for b in $SURF $AGAVE/solana $TSX $CUSTODY_SO; do [ -e "$b" ] || fail "missing $b"; done

say "[0] clean state ($OUT, $KEYS)"
cleanup; rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
mkdir -p $HOME/.config/solana; [ -f $HOME/.config/solana/id.json ] || $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $HOME/.config/solana/id.json >/dev/null

say "[1] Core ELF gate: Toly's 6 ELFs (d8dee78 + lean-svm 4adb202) sha256 == abi.ts LEAN_CODE"
node $REAL_HOME/leanmig/e2e/make-pins.mjs "$BUILD_DIR" $REAL_HOME/leanmig/src/percolator-cli/src/lean/abi.ts $UB_PINS | tee $OUT/hash-gate.txt; [ ${PIPESTATUS[0]} = 0 ] || fail "Toly ELF hashes != certified manifest"
say "    custody ELF: $(shasum -a 256 $CUSTODY_SO | cut -c1-64) $(wc -c < $CUSTODY_SO) B ($CUSTODY_SO)"
# council lean-custody-r7 #4: bind the client source the suite actually imports (CUSTODY_CLIENT, relative to e2e/, .js -> .ts)
CLIENT_TS=$(cd $C/e2e && f=${CUSTODY_CLIENT:-../client/custody.js}; echo "$(cd "$(dirname "$f")" && pwd)/$(basename "${f%.js}").ts")
shasum -a 256 $CUSTODY_SO | sed "s| .*| $(basename $CUSTODY_SO)|" > $OUT/custody-elf.sha256; shasum -a 256 $C/e2e/${TEST:-custody-e2e.ts} 2>/dev/null >> $OUT/custody-elf.sha256 || true
shasum -a 256 "$CLIENT_TS" 2>/dev/null | sed "s|  $C/|  client-used: |" >> $OUT/custody-elf.sha256 || true
say "    test file: $(shasum -a 256 $C/e2e/${TEST:-custody-e2e.ts} | cut -c1-64) ${TEST:-custody-e2e.ts}; client: $(shasum -a 256 $C/client/custody.ts | cut -c1-64) client/custody.ts ${CUSTODY_CLIENT:+(suite client override: $CUSTODY_CLIENT)}"
say "    client used: $(shasum -a 256 "$CLIENT_TS" 2>/dev/null | cut -c1-64) ${CLIENT_TS#$C/}"

say "[2] local simnet (surfpool 1.10.0, live ${LIVE_NET:-mainnet} feature set, tools/live-svm/features) on :$RPC_PORT"
( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio --tpu-quic-port 0 -p $RPC_PORT -w $((RPC_PORT+1)) -k $HOME/.config/solana/id.json $SURF_FLAGS > $OUT/surfpool.log 2>&1 ) &
for i in $(seq 1 40); do curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok || fail "simnet did not come up"

say "[3] Toly's deploy runbook (_ub-deploy.ts): 6 programs, Dex, test USDC, BTC/ETH markets, pools, reward cfgs, AMM + vault"
cd $WT; S=$(date +%s); $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1; rc=$?
say "    deploy exit $rc in $(( $(date +%s)-S ))s: $(tail -1 $OUT/01-deploy.txt)"
[ $rc = 0 ] && grep -q "0 failed" $OUT/01-deploy.txt || fail "Toly deploy"

say "[3b] Toly's price driver (_r9-liq9-drive.ts, unmodified): keeps the mock Pyth feeds fresh so the OracleAmm quotes (own R9_SCRATCH, killed by pid only)"
( cd $WT && exec $TSX scripts/_r9-liq9-drive.ts > $OUT/bed/driver-log.txt 2>&1 ) & DRV=$!
sleep 6

say "[4] deploy OUR PositionCustody companion next to it"
$AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/custody-program.json >/dev/null
export CUSTODY_ID=$($AGAVE/solana-keygen pubkey $KEYS/custody-program.json)
$SOLANA_CLI program deploy $CUSTODY_SO --program-id $KEYS/custody-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-custody-deploy.txt 2>&1 || { cat $OUT/02-custody-deploy.txt; fail "custody deploy"; }
say "    custody program $CUSTODY_ID: $(tail -1 $OUT/02-custody-deploy.txt)"

for spec in ${EXTRA_PROGRAMS:-}; do
  nm=${spec%%=*}; so=${spec#*=}; [ -f "$so" ] || fail "missing extra program $so"
  $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/$nm-program.json >/dev/null
  id=$($AGAVE/solana-keygen pubkey $KEYS/$nm-program.json); export "$(echo $nm | tr a-z A-Z)_ID=$id"
  $SOLANA_CLI program deploy $so --program-id $KEYS/$nm-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-$nm-deploy.txt 2>&1 || { cat $OUT/02-$nm-deploy.txt; fail "$nm deploy"; }
  say "    extra program $nm = $id ($(shasum -a 256 $so | cut -c1-16)…)"
done
TEST=${TEST:-custody-e2e.ts}; TN=$(basename $TEST .ts)
say "[5] $TEST (custody e2e)"
cd $C/e2e; OUT_JSON=$OUT/$TN.json $TSX $TEST 2>&1 | tee $OUT/03-$TN.txt; rc=${PIPESTATUS[0]}
say "CUSTODY E2E ($LABEL): $([ $rc = 0 ] && echo GREEN || echo RED) in $(( $(date +%s)-T0 ))s; evidence $OUT; log $LOG"
exit $rc
