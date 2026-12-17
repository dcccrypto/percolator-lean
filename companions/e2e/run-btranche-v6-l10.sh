#!/bin/bash
# lane lean-launcher-fix6 copy (P8: BufferTranche v6 suites on launcher v10, ports 212x0). Original: v6 (lane lean-buffertranche-fix6, council lean-buffertranche-r5): main e2e + findings3 + findings4 + findings5 on v6 (want GREEN), and
# findings5 on the r5-reviewed v5 ELF f1238019 (want RED on r5-1/r5-2/r5-3), each on its own simnet port, plus the offline client
# unit test. Market setup = launcher v7 (head pin 25030cc4, build/percolator_launcher_v7.so) via btranche-world.ts.
# Usage: [SET=all|v6|red] ./run-btranche-v6.sh <suffix> [v6.so]   Summary: out/btranche-v6-summary-<suffix>.txt
cd "$(dirname "$0")"; C=$(cd .. && pwd); B=$HOME/leanmig/src/percolator-lean-a653dcf/build; SUF=${1:-a}; V6=${2:-$C/build/percolator_buffer_tranche_v6.so}
LSO=${LSO:-$C/build/percolator_launcher_v10.so}
EXTRA="fakelauncher=$LSO fakeim=$B/insurance_module.so"
V5=$C/build/percolator_buffer_tranche_v5.so
run() { ( LAUNCHER_SO=$LSO RPC_PORT=$1 BT_ABI=$2 TEST=$3 BT_EXTRA="$EXTRA" BTRANCHE_SO=$4 ./e2e-btranche.sh $5-$SUF > out/btranche-$5-$SUF.stdout 2>&1 ) & }
SET=${SET:-all}
if [ $SET != red ]; then run 21210 6 btranche-e2e.ts $V6 v6main; run 21220 6 btranche-findings3-e2e.ts $V6 f3-v6; run 21230 6 btranche-findings4-e2e.ts $V6 f4-v6; run 21240 6 btranche-findings5-e2e.ts $V6 f5-v6; fi
if [ $SET = all ] || [ $SET = red ]; then run 21250 5 btranche-findings5-e2e.ts $V5 f5-v5; fi
source $HOME/leanmig/e2e/env.sh >/dev/null 2>&1; $TSX btranche-client-unit.ts > out/btranche-client-unit-$SUF.txt 2>&1
wait
S=out/btranche-v6-summary-$SUF.txt; : > $S
echo "== client-unit | $(tail -1 out/btranche-client-unit-$SUF.txt)" >> $S; grep -h "^FAIL" out/btranche-client-unit-$SUF.txt | sed 's/^/    /' >> $S
for t in v6main:btranche-e2e f3-v6:btranche-findings3-e2e f4-v6:btranche-findings4-e2e f5-v6:btranche-findings5-e2e f5-v5:btranche-findings5-e2e; do
  l=${t%%:*}; tn=${t#*:}; f=out/btranche-$l-$SUF/03-$tn.txt; [ -f $f ] || continue
  echo "== $l ($tn) | $(grep -hE 'E2E.*(ok|fatal)' $f 2>/dev/null | tail -1)" >> $S
  grep -h "^families:" $f 2>/dev/null | sed 's/^/    /' >> $S
  grep -h "^FAIL\|FATAL" $f 2>/dev/null | cut -c1-300 | sed 's/^/    /' >> $S
done
echo "ELFs: v6 $(shasum -a 256 $V6 | cut -c1-16) v5 $(shasum -a 256 $V5 | cut -c1-16) launcher $(shasum -a 256 $LSO | cut -c1-16)" >> $S
cat $S
