#!/bin/bash
# Fast kill-table driver for the FeedRelay `cm` crank-math suite (feedrelay-crankmath-e2e.ts; copy of feedrelay-identity-batch.sh): ONE local surfpool simnet with Toly's stack deployed once
# (same steps [1]-[3] as e2e-feedrelay.sh), then every relay ELF (the head build and each mutant fm_<id>.so) deployed under its OWN fresh
# program id and the cm suite run against it. Each ELF gets its own relay root, sources, cfgs and markets, so runs do not share relay state.
# The per-mutant runner (ci/run-feedrelay-mutants.py, SUITES=cm) stays the reference; this driver only makes the table fast.
#
#   feedrelay-crankmath-batch.sh up                 start the simnet + Toly deploy (state in $OUT/state)
#   feedrelay-crankmath-batch.sh run ELF LABEL      deploy ELF, run the suite, print "LABEL<TAB>KILLED|SURVIVED|INFRA<TAB>row"
#   feedrelay-crankmath-batch.sh table IDS_FILE     run every id in IDS_FILE (fm_<id>.so in $MUT) and append to $TABLE
#   feedrelay-crankmath-batch.sh down               stop the simnet (by PID)
# Env: RPC_PORT (default 36700), MUT (mutant ELF dir), TABLE (default e2e/out/cm-kill-table.tsv), SURF_FLAGS (default: live mainnet set, -t 100).
set -uo pipefail
export REAL_HOME=${REAL_HOME:-$HOME}
C=$(cd "$(dirname "$0")/.." && pwd)
export RPC_PORT=${RPC_PORT:-36700} NETWORK=local
source $REAL_HOME/leanmig/e2e/env.sh
LABEL=cmb-$RPC_PORT
export KEYS=$REAL_HOME/leanmig/keys/feedrelay-local-$LABEL OUT=$C/e2e/out/feedrelay-$LABEL
export UB_PINS=$OUT/pins-built.json V2_KEY_DIR=$KEYS V2_MANIFEST=$OUT/manifest.json R9_MANIFEST=$OUT/manifest.json R9_KEY_DIR=$KEYS R9_SCRATCH=$OUT/scratch LIQ_OUT=$OUT/bed UB_OUT=$OUT/journey
AGAVE=$REAL_HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin; SURF=$REAL_HOME/leanmig/tools/surfpool-1.10.0/surfpool
RUNS=${RUNS:-$C/e2e/out/cmb-runs}; mkdir -p $RUNS
MUT=${MUT:-$REAL_HOME/leanmig/lanes/checklist-feedrelay/mut}; TABLE=${TABLE:-$C/e2e/out/cm-kill-table.tsv}
health() { curl -s -m 2 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok; }

up() {
  SURF_FLAGS=${SURF_FLAGS:-"$($C/tools/live-svm/features/surfpool-flags.sh mainnet) -t 100"}
  $REAL_HOME/leanmig/e2e/e2e-setup.sh >/dev/null || { echo "setup failed"; exit 2; }
  rm -rf "$OUT" "$KEYS"; mkdir -p "$OUT/scratch" "$OUT/bed" "$OUT/journey" "$KEYS"; chmod 700 "$KEYS"
  node $REAL_HOME/leanmig/e2e/make-pins.mjs "$BUILD_DIR" $REAL_HOME/leanmig/src/percolator-cli/src/lean/abi.ts $UB_PINS > $OUT/hash-gate.txt || { echo "Toly ELF hash gate failed"; exit 2; }
  ( cd $OUT/scratch && exec $SURF start --no-tui --no-deploy --offline --no-studio --tpu-quic-port 0 -p $RPC_PORT -w $((RPC_PORT+1)) -k $HOME/.config/solana/id.json $SURF_FLAGS > $OUT/surfpool.log 2>&1 ) &
  for i in $(seq 1 40); do health && break; sleep 1; done
  health || { echo "simnet did not come up"; exit 2; }
  echo "$(pgrep -f "surfpool start.* -p $RPC_PORT( |\$)" | head -1)" > $OUT/state
  echo "$SURF_FLAGS" > $OUT/surf-flags.txt
  ( cd $WT && $TSX scripts/_ub-deploy.ts --devnet > $OUT/01-deploy.txt 2>&1 ) && grep -q "0 failed" $OUT/01-deploy.txt || { echo "Toly deploy failed"; tail -3 $OUT/01-deploy.txt; exit 2; }
  echo "up: simnet :$RPC_PORT pid $(cat $OUT/state), Toly stack deployed ($OUT)"
}

run() {  # ELF LABEL
  local elf=$1 lab=$2 kp=$KEYS/relay-$2.json log=$RUNS/$2.log
  health || { printf '%s\tINFRA\tsimnet down\n' "$lab"; return; }
  # program id whose first byte is not an opcode (0..6) whose handler answers an empty instruction with InvalidInstructionData:
  # with no data, dispatch-length mutant L2752REQ1 reads that byte as the opcode (the devnet id 4DYXn... starts with byte 47)
  while :; do $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $kp --force >/dev/null
    b0=$(python3 -I -c 'import sys;A="123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";n=0
for c in sys.argv[1]: n=n*58+A.index(c)
print(n.to_bytes(32,"big")[0])' "$($AGAVE/solana-keygen pubkey $kp)"); case $b0 in 0|2|4|5|6) ;; *) break ;; esac; done
  export FEED_RELAY_ID=$($AGAVE/solana-keygen pubkey $kp) FEED_RELAY_SO=$elf
  $SOLANA_CLI program deploy $elf --program-id $kp -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $log 2>&1 || { printf '%s\tINFRA\tdeploy\n' "$lab"; return; }
  ( cd $C/e2e && OUT_JSON=$RUNS/$lab.json perl -e 'alarm shift; exec @ARGV' 600 $TSX feedrelay-crankmath-e2e.ts >> $log 2>&1 )
  local f; f=$(grep -m1 -E '^FAIL ' $log | sed -E 's/^FAIL ([^:]+):.*/\1/')
  if [ -n "$f" ]; then printf '%s\tKILLED\t%s\n' "$lab" "$f"
  elif grep -qE 'FEEDRELAY E2E: [0-9]+ ok / 0 failed$' $log; then printf '%s\tSURVIVED\t%s\n' "$lab" "$(grep -oE '[0-9]+ ok / 0 failed' $log | tail -1)"
  elif grep -qE 'FEEDRELAY E2E: .*\(fatal\)' $log; then printf '%s\tKILLED\tFATAL after %s\n' "$lab" "$(grep -E '^ok ' $log | tail -1 | sed -E 's/^ok +([^:]+):.*/\1/')"
  else printf '%s\tINFRA\tno verdict\n' "$lab"; fi
}

case ${1:-} in
  up) up ;;
  run) run "$2" "$3" ;;
  table) mkdir -p "$(dirname $TABLE)"; while read -r id _; do [ -z "$id" ] && continue; [ -f $MUT/fm_$id.so ] || { printf '%s\tNOELF\t-\n' "$id" | tee -a $TABLE; continue; }
           run $MUT/fm_$id.so $id | tee -a $TABLE; done < "$2" ;;
  campaign) # IDS_FILE [CHUNK]: fresh simnet per CHUNK ids (default 150); each chunk first runs the head ELF (must be SURVIVED = all rows green)
    HEAD=${HEAD_SO:-$C/build/percolator_feed_relay.so}; CH=${3:-150}; mkdir -p "$(dirname $TABLE)"; split -l $CH "$2" $OUT.chunk. 2>/dev/null || { mkdir -p $OUT; split -l $CH "$2" $OUT.chunk.; }
    for f in $OUT.chunk.*; do "$0" down >/dev/null; "$0" up || exit 2; h=$(run $HEAD head-$(basename $f)); echo "$h" | tee -a $TABLE.head
      echo "$h" | grep -q SURVIVED || { echo "head not green: $h"; exit 2; }; "$0" table $f; done; rm -f $OUT.chunk.*; "$0" down ;;
  down) [ -f $OUT/state ] && for p in $(cat $OUT/state) $(pgrep -f "surfpool start.* -p $RPC_PORT( |\$)"); do kill "$p" 2>/dev/null; done; sleep 1
        for p in $(pgrep -f "surfpool start.* -p $RPC_PORT( |\$)"); do kill -9 "$p" 2>/dev/null; done; echo down ;;
  *) sed -n 2,12p "$0"; exit 2 ;;
esac
