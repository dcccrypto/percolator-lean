#!/bin/bash
# BufferTranche r13 runner (lane beta/bt-text, council lean-buffertranche-r12 veto A5, decision PROD-028): runs the BufferTranche e2e suites on the local
# simnet (surfpool 1.10.0, live mainnet feature set) through `heavy`, one run per suite, PAR at a time.
# Usage: run-btranche-r13.sh <out-dir> <label-prefix> <bt.so> <abi> <suite...>      suite = main | f3 .. f9 (btranche-e2e.ts, btranche-findingsN-e2e.ts)
#   env: BASE_PORT (default 24600), PAR (default 3), LAUNCHER_SO/RELAY_SO/IM_SO (default: the CI-certified launcher, relay and Toly's d8dee78 InsuranceModule)
# Result per suite: <out-dir>/<label>-<suite>.result  ("<name>: exit N | <summary line> | test <file> <sha256> | client <sha256> | elf <sha256> | rows failed: ...")
#   (r16b: full sha256, council r14 #2; r16c, council r15 #3: + the test file and client sha256, read at the end of the run)
set -uo pipefail
OUT=$1; PFX=$2; BTSO=$3; ABI=$4; shift 4
C=$(cd "$(dirname "$0")/.." && pwd); mkdir -p "$OUT"
CI=${CI_BUILD:-$HOME/leanmig/companions-int/build}; CORE=${CORE_BUILD:-$HOME/leanmig/src/percolator-lean-d8dee78/build}
LSO=${LAUNCHER_SO:-$CI/percolator_launcher.so}; FR=${RELAY_SO:-$CI/percolator_feed_relay.so}; IMSO=${IM_SO:-$CORE/insurance_module.so}
PAR=${PAR:-3}; port=${BASE_PORT:-24600}
export LIVE_NET=mainnet
cd "$C/e2e"
for S in "$@"; do
  case $S in main) T=btranche-e2e;; f[3-9]) T=btranche-findings${S#f}-e2e;; *) echo "bad suite $S"; exit 2;; esac
  while [ "$(jobs -rp | wc -l)" -ge "$PAR" ]; do sleep 5; done
  port=$((port+10)); nm=$PFX-$S
  ( ~/orch-lab/bin/heavy run --name beta-$nm --mem 6 -- env RPC_PORT=$port BT_ABI=$ABI TEST=$T.ts LAUNCHER_SO=$LSO BT_EXTRA="fakelauncher=$LSO fakeim=$IMSO feed_relay=$FR" BTRANCHE_SO=$BTSO ./e2e-btranche.sh $nm > "$OUT/$nm.stdout" 2>&1; rc=$?
    r=$(grep -ahE 'E2E[^:]*: [0-9]+ ok|: [0-9]+ ok / [0-9]+ failed|fatal' "$OUT/$nm.stdout" | tail -1 | cut -c1-200)
    f=$(grep -aE '^FAIL' "$OUT/$nm.stdout" | sed -E 's/^FAIL ([^:]*):.*/\1/' | tr '\n' ' ')
    echo "$nm: exit $rc | $r | test $T.ts $(shasum -a 256 "$T.ts" | cut -d" " -f1) | client $(shasum -a 256 ../client/btranche.ts | cut -d" " -f1) | elf $(shasum -a 256 "$BTSO" | cut -d" " -f1) | rows failed: $f" | tee "$OUT/$nm.result" ) &
  sleep 3
done
wait
