#!/bin/bash
# v5 (lane lean-buffertranche-fix5): main e2e + findings3 + findings4 on v5 (want GREEN), and findings4 + findings3 on the r4-reviewed
# v4 ELF b7757af4 (findings4 want RED on r4-1/r4-2/r4-5/r4-7; findings3 = the r1-r3 rows, GREEN on v4 as r4 accepted), each on its own
# simnet port. Market setup = launcher v7 (head pin, build/percolator_launcher.so) via btranche-world.ts.
# Usage: [SET=all|v5|red|f4] ./run-btranche-v5.sh <suffix> [v5.so]   Summary: out/btranche-v5-summary-<suffix>.txt
cd "$(dirname "$0")"; C=$(cd .. && pwd); B=$HOME/leanmig/src/percolator-lean-d8dee78/build; SUF=${1:-a}; V5=${2:-$C/build/percolator_buffer_tranche_v5.so}
LSO=$C/build/percolator_launcher_v7.so   # launcher v7 head pin 25030cc4 (build/percolator_launcher.so is rebuilt by other lanes)
EXTRA="fakelauncher=$LSO fakeim=$B/insurance_module.so"
V4=$C/build/percolator_buffer_tranche_v4.so
run() { ( LAUNCHER_SO=$LSO RPC_PORT=$1 BT_ABI=$2 TEST=$3 BT_EXTRA="$EXTRA" BTRANCHE_SO=$4 ./e2e-btranche.sh $5-$SUF > out/btranche-$5-$SUF.stdout 2>&1 ) & }
SET=${SET:-all}
if [ $SET = f4 ]; then run 19740 5 btranche-findings4-e2e.ts $V5 f4-v5; run 19750 4 btranche-findings4-e2e.ts $V4 f4-v4; wait; fi
if [ $SET != red ] && [ $SET != f4 ]; then run 19720 5 btranche-e2e.ts $V5 v5main; run 19730 5 btranche-findings3-e2e.ts $V5 f3-v5; run 19740 5 btranche-findings4-e2e.ts $V5 f4-v5; fi
if [ $SET = all ] || [ $SET = red ]; then run 19750 4 btranche-findings4-e2e.ts $V4 f4-v4; fi
wait
S=out/btranche-v5-summary-$SUF.txt; : > $S
for t in v5main:btranche-e2e f3-v5:btranche-findings3-e2e f4-v5:btranche-findings4-e2e f4-v4:btranche-findings4-e2e; do
  l=${t%%:*}; tn=${t#*:}; f=out/btranche-$l-$SUF/03-$tn.txt; [ -f $f ] || continue
  echo "== $l ($tn) | $(grep -hE 'E2E.*(ok|fatal)' $f 2>/dev/null | tail -1)" >> $S
  grep -h "^families:" $f 2>/dev/null | sed 's/^/    /' >> $S
  grep -h "^FAIL\|FATAL" $f 2>/dev/null | cut -c1-300 | sed 's/^/    /' >> $S
done
echo "ELFs: v5 $(shasum -a 256 $V5 | cut -c1-16) v4 $(shasum -a 256 $V4 | cut -c1-16) launcher $(shasum -a 256 $LSO | cut -c1-16)" >> $S
cat $S
