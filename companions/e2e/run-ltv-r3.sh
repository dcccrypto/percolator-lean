#!/bin/bash
# lane lean-ltv-fix3 (council lean-ltv-r3) runs. Usage: ./run-ltv-r3.sh <label> <ltv.so> <rc.so> <lane 0|1> <test.ts> [rootSize]
# RC stock v3 (8feb7658) is always deployed as RCSTOCK_ID (EXTRA_PROGRAMS); RISK_SO is the RC the lane root pins (fixture or stock).
set -uo pipefail
L=$1 LTV=$2 RC=$3 LANE=$4 T=$5 RS=${6:-}
DEPS=$HOME/leanmig/lanes/lean-ltv-fix3/deps
export C=${C:-$HOME/leanmig/companions-ltv5} LTV_SO=$LTV RISK_SO=$RC LTV_EXIT_LANE=$LANE TEST=$T FEED_RELAY_SO=${FEED_RELAY_SO:-$DEPS/feedrelay-head-9411878f.so}
export EXTRA_PROGRAMS="rcstock=$DEPS/rc-v3-stock-8feb7658.so" RPC_PORT=${RPC_PORT:-19733}
[ -n "$RS" ] && export LTV_ROOT_SIZE=$RS
exec $C/e2e/e2e-ltv.sh $L
