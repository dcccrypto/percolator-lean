#!/bin/bash
# lane lean-ltv-fix4 (council lean-ltv-r4, PROD-017 creator-only) runs. Usage: ./run-ltv-r4.sh <label> <ltv.so> <rc.so> <lane 0|1> <test.ts> [rootSize]
# Same harness as run-ltv-r3.sh with the fix4 frozen deps: stock RC v3 (8feb7658) is always deployed as RCSTOCK_ID; RISK_SO is the RC the
# suites' roots pin (the RC-LTV-1 fixture 8f5ef255 or stock). FeedRelay = the head pin 9411878f (ci/feedrelay-elf-hashes.txt).
set -uo pipefail
L=$1 LTV=$2 RC=$3 LANE=$4 T=$5 RS=${6:-}
DEPS=${DEPS:-$HOME/leanmig/lanes/lean-ltv-fix4/deps}
export C=${C:-$(cd "$(dirname "$0")/.." && pwd)} LTV_SO=$LTV RISK_SO=$RC LTV_EXIT_LANE=$LANE TEST=$T FEED_RELAY_SO=${FEED_RELAY_SO:-$DEPS/feedrelay-head-9411878f.so}
export LTV_V5_SO=${LTV_V5_SO:-$DEPS/long_tail_vault-v5-b1d0b280.so}
export EXTRA_PROGRAMS="rcstock=$DEPS/rc-v3-stock-8feb7658.so" RPC_PORT=${RPC_PORT:-19743}
[ -n "$RS" ] && export LTV_ROOT_SIZE=$RS
exec $C/e2e/e2e-ltv.sh $L
