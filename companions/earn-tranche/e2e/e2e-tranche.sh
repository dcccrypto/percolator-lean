#!/bin/bash
# earn-tranche e2e: Toly's Lean stack (UNMODIFIED d8dee78 ELFs, hash-gated) on a local surfpool simnet, deployed with HIS
# runbook (scripts/_ub-deploy.ts via the M1 harness env), then OUR earn_tranche companion deployed next to it and
# exercised by tranche-e2e.ts against Toly's deployed PercolatorVault (the tranche PDA owns one PV receipt).
# Same recipe as ../../e2e/e2e-launcher.sh (reference, lane lean-companions); own copy so the two lanes never edit one file.
# Usage: [ABI=1|2] [TEST=tranche-findings-e2e.ts] TRANCHE_SO=<path> ./e2e-tranche.sh [label]    (default ELF: ../build/earn_tranche.so, ABI 2)
# Own port 19599 (19499 is used by the buffer-tranche lane) and own output / key dirs; never touches the M1 lane (18899) or the launcher lane (18999). Only OUR pids are killed.
set -uo pipefail
export REAL_HOME=$HOME
C=$REAL_HOME/leanmig/companions/earn-tranche; LABEL=${1:-final}
SURF_FLAGS=${SURF_FLAGS:-$("$(cd "$(dirname "$0")" && pwd)/../../tools/live-svm/features/surfpool-flags.sh" ${LIVE_NET:-mainnet})} || exit 2   # live cluster feature set (SIMD-0460, direct mapping, rent 2575, ...)
export RPC_PORT=${RPC_PORT:-19599} NETWORK=local
[ "$RPC_PORT" = 18899 ] && { echo "port 18899 belongs to the M1 lane"; exit 2; }
source $REAL_HOME/leanmig/e2e/env.sh
export KEYS=$REAL_HOME/leanmig/keys/tranche-local-$LABEL OUT=$C/e2e/out/$LABEL
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
TRANCHE_SO=${TRANCHE_SO:-$C/build/earn_tranche.so}
AGAVE=$REAL_HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$REAL_HOME/leanmig/tools/surfpool-1.10.0/surfpool
mkdir -p $C/e2e/out; LOG=$C/e2e/out/run-$LABEL-$(date +%Y%m%d-%H%M%S).log; exec > >(tee -a $LOG) 2>&1
T0=$(date +%s); say() { echo "[$(date -u +%T) +$(( $(date +%s)-T0 ))s] $*"; }
SURF_PID=; DRV=
cleanup() { [ -n "$DRV" ] && kill $DRV 2>/dev/null; pkill -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; sleep 1; pkill -9 -f "surfpool start.*-p $RPC_PORT" 2>/dev/null; true; }
fail() { say "TRANCHE E2E ($LABEL) FAILED: $*"; cleanup; exit 1; }
trap cleanup EXIT
$REAL_HOME/leanmig/e2e/e2e-setup.sh || fail "setup (Toly CLI worktree + local.patch)"
for b in $SURF $AGAVE/solana $TSX $TRANCHE_SO; do [ -e "$b" ] || fail "missing $b"; done

say "[0] clean state ($OUT, $KEYS)"
cleanup; rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
mkdir -p $HOME/.config/solana; [ -f $HOME/.config/solana/id.json ] || $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $HOME/.config/solana/id.json >/dev/null

say "[1] Core + companion ELF gate: Toly's 6 ELFs (d8dee78 + lean-svm 4adb202) sha256 == abi.ts LEAN_CODE"
node $REAL_HOME/leanmig/e2e/make-pins.mjs "$BUILD_DIR" $REAL_HOME/leanmig/src/percolator-cli/src/lean/abi.ts $UB_PINS | tee $OUT/hash-gate.txt; [ ${PIPESTATUS[0]} = 0 ] || fail "Toly ELF hashes != certified manifest"
say "    tranche ELF: $(shasum -a 256 $TRANCHE_SO | cut -c1-64) $(wc -c < $TRANCHE_SO) B ($TRANCHE_SO)"

say "[2] local simnet (surfpool 1.10.0, live ${LIVE_NET:-mainnet} feature set, tools/live-svm/features) on :$RPC_PORT"
( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio --tpu-quic-port 0 -p $RPC_PORT -w $((RPC_PORT+1)) -k $HOME/.config/solana/id.json $SURF_FLAGS > $OUT/surfpool.log 2>&1 ) &
for i in $(seq 1 40); do curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok || fail "simnet did not come up"

say "[3] Toly's deploy runbook (_ub-deploy.ts): 6 programs, Dex, test USDC, BTC/ETH markets, pools, reward cfgs, AMM + vault"
cd $WT; S=$(date +%s); $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1; rc=$?
say "    deploy exit $rc in $(( $(date +%s)-S ))s: $(tail -1 $OUT/01-deploy.txt)"
[ $rc = 0 ] && grep -q "0 failed" $OUT/01-deploy.txt || fail "Toly deploy"

say "[4] deploy OUR earn_tranche companion next to it"
$AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/tranche-program.json >/dev/null
export TRANCHE_ID=$($AGAVE/solana-keygen pubkey $KEYS/tranche-program.json)
$SOLANA_CLI program deploy $TRANCHE_SO --program-id $KEYS/tranche-program.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-tranche-deploy.txt 2>&1 || { cat $OUT/02-tranche-deploy.txt; fail "tranche deploy"; }
say "    tranche program $TRANCHE_ID: $(tail -1 $OUT/02-tranche-deploy.txt)"

say "[4b] a second deployment of Toly's PercolatorVault ELF (unpinned id, for the findings row F6)"
$AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/fake-pv.json >/dev/null
export FAKE_PV=$($AGAVE/solana-keygen pubkey $KEYS/fake-pv.json)
$SOLANA_CLI program deploy $BUILD_DIR/percolator_vault.so --program-id $KEYS/fake-pv.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02b-fake-pv-deploy.txt 2>&1 || { cat $OUT/02b-fake-pv-deploy.txt; fail "fake PV deploy"; }
say "    fake PV $FAKE_PV (same ELF as Toly's PV, another program id)"

say "[5] price driver (mock-oracle feeds -> adapter crank), own pid"
cd $WT; $TSX scripts/_r9-liq9-drive.ts > $OUT/bed/driver-log.txt 2>&1 & DRV=$!
sleep 6

if [ -n "${MUT_LIST:-}" ]; then
  # mutant mode (lane lean-earn-fix5): one bed, every mutant ELF of MUT_LIST (tsv: name, test file, ONLY block regex, row
  # regex, expectation) deployed as its own program; each runs its named block(s); KILLED = its named row FAILs
  R=$OUT/mutants.txt; : > $R
  grep -v '^#' "$MUT_LIST" | while IFS=$'\t' read -r m f only row exp; do
    [ -z "$m" ] && continue
    so=$C/build/t6_$m.so; [ -f "$so" ] || { echo "MISSING  $m ($so)" | tee -a $R; continue; }
    $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $KEYS/mut-$m.json >/dev/null
    id=$($AGAVE/solana-keygen pubkey $KEYS/mut-$m.json)
    $SOLANA_CLI program deploy $so --program-id $KEYS/mut-$m.json -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/mut-$m-deploy.txt 2>&1 || { echo "DEPLOYFAIL $m" | tee -a $R; continue; }
    sha=$(shasum -a 256 $so | cut -c1-64)
    o=$OUT/mut-$m.txt
    ( cd $C/e2e; TRANCHE_ID=$id ONLY="$only" ELF_V=6 OUT_JSON=$OUT/mut-$m.json BED="$TSX $WT/scripts/_r9-liq9-bed.ts" WTDIR=$WT $TSX $f > $o 2>&1 )
    hit=$(grep '^FAIL' $o | sed 's/^FAIL *//' | grep -E "$row" | head -1 | cut -c1-160)
    if [ -n "$hit" ]; then echo "KILLED   $m sha256 $sha by $hit" | tee -a $R
    else echo "SURVIVED $m sha256 $sha row /$row/ ($(grep -c '^ok' $o) ok, $(grep -c '^FAIL' $o) FAIL, fatal $(grep -c FATAL $o)): $exp" | tee -a $R; fi
  done
  say "MUTANTS ($LABEL): $(grep -c '^KILLED' $R) killed, $(grep -c '^SURVIVED' $R) survived, $(grep -cE '^(MISSING|DEPLOYFAIL)' $R) not run; $R"
  exit 0
fi
TEST=${TEST:-tranche-e2e.ts}; TN=$(basename $TEST .ts)
say "    test files: $(cd $C && shasum -a 256 e2e/$TEST e2e/lib.ts e2e/flat.ts e2e/flat6.ts e2e/ops.ts client/tranche.ts client/tranche-v5.ts 2>/dev/null | awk '{printf "%s %s; ", $1, $2}')"
say "[6] $TEST (tranche e2e: init, deposits, waterfall under a vault loss, exits, conservation, refusals)"
cd $C/e2e; ABI=${ABI:-2} OUT_JSON=$OUT/$TN.json BED="$TSX $WT/scripts/_r9-liq9-bed.ts" WTDIR=$WT $TSX $TEST 2>&1 | tee $OUT/03-$TN.txt; rc=${PIPESTATUS[0]}
say "TRANCHE E2E ($LABEL): $([ $rc = 0 ] && echo GREEN || echo RED) in $(( $(date +%s)-T0 ))s; evidence $OUT; log $LOG"
exit $rc
