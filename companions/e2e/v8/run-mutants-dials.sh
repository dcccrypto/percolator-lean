#!/bin/bash
# v8h: kill-check of the SetDials guard mutants (Rc8DialsNoLock / Rc8DialsOldPad / Rc8DialsLe) on the head fund suite (section SD). KILLED if the target row FAILs.
# Needs the ELFs: ./make-variants-risk-v8.sh Rc8DialsNoLock Rc8DialsOldPad Rc8DialsLe. Usage: e2e/v8/run-mutants-dials.sh [port]; summary e2e/out/mutants-dials.txt
set -uo pipefail
C=${C:-$(cd "$(dirname "$0")/../.." && pwd)}; PORT=${1:-19993}
ROWS="Rc8DialsNoLock|risk_8dialsnolock|SD|SD.5.raise-uncovered-refused
Rc8DialsOldPad|risk_8dialsoldpad|SD|SD.5.raise-uncovered-refused
Rc8DialsLe|risk_8dialsle|SD|SD.4.same-sigma-no-accounts"
SUM=$C/e2e/out/mutants-dials.txt; mkdir -p $C/e2e/out; : > $SUM; fails=0
while IFS='|' read -r name elf secs row; do
  so=$C/build/$elf.so; [ -f "$so" ] || { echo "MISSING  $name ($so)" | tee -a $SUM; fails=$((fails+1)); continue; }
  lab=mutd-$(echo ${name#Rc} | tr A-Z a-z)
  MIX_TAG=-mutd RISK_SO=$so EXPECT_RISK_SHA=$(shasum -a 256 $so | cut -c1-64) RC_SECTIONS=$secs RPC_PORT=$PORT TEST=v8/risk-fund-e2e.ts \
    $C/e2e/v8/e2e-risk-v8.sh $lab > $C/e2e/out/$lab.log 2>&1
  if grep -q "^FAIL $row" $C/e2e/out/$lab.log; then echo "KILLED   $name by $row (elf $(shasum -a 256 $so | cut -c1-16))" | tee -a $SUM; else echo "SURVIVED $name $row ($(grep -c '^FAIL' $C/e2e/out/$lab.log) FAIL lines)" | tee -a $SUM; fails=$((fails+1)); fi
  PORT=$((PORT+10))
done <<< "$ROWS"
[ $fails = 0 ] && echo "OK all dials mutants killed" | tee -a $SUM || { echo "FAIL: $fails dials mutants not killed" | tee -a $SUM; exit 1; }
