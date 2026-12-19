#!/bin/bash
# M4b: run the existing RC v8 suites (and the new init-auth suites) one after another on a given RC ELF, each through `heavy`.
# Usage: bash e2e/v8/run-suites-m4b.sh TAG RISK_SO [suites...]   Summary lines: e2e/out/m4b/suites-TAG.txt (suite, ok, FAIL, verdict, log)
set -uo pipefail
C=$(cd "$(dirname "$0")/../.." && pwd); TAG=$1; SO=$2; shift 2
SUITES=${*:-"risk-adl-e2e risk-fund-e2e risk-main-v8 risk-v8-e2e sa-attack-e2e sa2-attack-e2e sa3-attack-e2e sa4-attack-e2e sa5-attack-e2e risk-init-auth-e2e"}
SHA=$(shasum -a 256 $SO | cut -c1-64); mkdir -p $C/e2e/out/m4b; OUT=$C/e2e/out/m4b/suites-$TAG.txt; : > $OUT; i=0
for s in $SUITES; do i=$((i+1)); port=$((19750 + 2*i))
  ~/orch-lab/bin/heavy run --name m4b --mem 6 -- env C=$C RISK_SO=$SO EXPECT_RISK_SHA=$SHA RPC_PORT=$port MIX_TAG=-m4b-$TAG TEST=v8/$s.ts bash $C/e2e/v8/e2e-risk-v8.sh m4b-$TAG-$s > $C/e2e/out/m4b/$TAG-$s.out 2>&1
  L=$(ls -t $C/e2e/out/run-risk-m4b-$TAG-$s-*.log | head -1)
  echo "$s ok=$(grep -c '^ok  ' $L) FAIL=$(grep -c '^FAIL' $L) $(grep -o 'RISK E2E ([^)]*): [A-Z]* in [0-9]*s' $L | tail -1) log=$L" | tee -a $OUT
done
echo DONE >> $OUT
