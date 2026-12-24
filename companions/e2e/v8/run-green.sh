#!/bin/bash
# GREEN run of the v8 suites on the pinned RC ELF: e2e/v8/risk-v8-e2e.ts (exit cases, receivers, Drain, locks, r9 scenario) and
# e2e/v8/risk-main-v8.ts (the v2.2 gates / overlay / dials / OI lock / X attacker rows, ported). Usage: ./run-green.sh LABEL [port]
set -uo pipefail
C=$(cd "$(dirname "$0")/../.." && pwd); L=${1:-green}; PORT=${2:-19981}
export C   # e2e-risk-v8.sh defaults C to ~/leanmig/companions-v8: without this the suites ran that tree, not this one
export RISK_SO=${RISK_SO:-$C/build/risk_controller.so} EXPECT_RISK_SHA=${EXPECT_RISK_SHA:-$(cut -c1-64 $C/e2e/risk-elf.sha256)}
[ "$(shasum -a 256 $RISK_SO | cut -c1-64)" = "$EXPECT_RISK_SHA" ] || { echo "RISK_SO != pinned $EXPECT_RISK_SHA"; exit 1; }
rc=0
$C/e2e/v8/elf-binding.sh "GREEN-$L(pre)" "$RISK_SO" v8/risk-v8-e2e.ts; $C/e2e/v8/elf-binding.sh "GREEN-$L(pre)" "$RISK_SO" v8/risk-main-v8.ts | grep " test "
RPC_PORT=$PORT TEST=v8/risk-v8-e2e.ts $C/e2e/v8/e2e-risk-v8.sh $L-exits || rc=1
RPC_PORT=$PORT TEST=v8/risk-main-v8.ts $C/e2e/v8/e2e-risk-v8.sh $L-main || rc=1
M=$C/e2e/out/build-${CORE_LABEL:-bp1223}${MIX_TAG:-}  # the ELF dir the last suite deployed
$C/e2e/v8/elf-binding.sh "GREEN-$L(loaded)" "$RISK_SO" v8/risk-v8-e2e.ts "$M"; $C/e2e/v8/elf-binding.sh "GREEN-$L(loaded)" "$RISK_SO" v8/risk-main-v8.ts "$M" | grep " test "
echo "GREEN RUN $L: $([ $rc = 0 ] && echo GREEN || echo RED)"; exit $rc
