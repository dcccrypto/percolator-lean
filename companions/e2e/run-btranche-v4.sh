#!/bin/bash
# v4 (lane lean-buffertranche-design): main e2e on v4, and findings3 (every r1-r3 veto/HIGH) on the three reviewed ELFs
# (75ac5ed0 r1, e11fdc9b r2, e7d25e30 r3: want RED on that round's rows) and on v4 (want GREEN), each on its own simnet port.
# Usage: [SET=all|v4|red] ./run-btranche-v4.sh <suffix> [v4.so]   Summary: out/btranche-v4-summary-<suffix>.txt
cd "$(dirname "$0")"; C=$(cd .. && pwd); B=$HOME/leanmig/src/percolator-lean-d8dee78/build; SUF=${1:-a}; V4=${2:-$C/build/percolator_buffer_tranche_v4.so}
EXTRA="fakelauncher=$C/build/percolator_launcher_v7.so fakeim=$B/insurance_module.so"
R1=$C/build/btranche_r1_reviewed.so R2=$C/build/btranche_r2_reviewed.so R3=$C/build/percolator_buffer_tranche_v3.so
run() { ( RPC_PORT=$1 BT_ABI=$2 TEST=$3 BT_EXTRA="$EXTRA" BTRANCHE_SO=$4 ./e2e-btranche.sh $5-$SUF > out/btranche-$5-$SUF.stdout 2>&1 ) & }
SET=${SET:-all}
if [ $SET != red ]; then run 19670 4 btranche-e2e.ts $V4 v4main; run 19680 4 btranche-findings3-e2e.ts $V4 f3-v4; fi
if [ $SET != v4 ]; then run 19690 3 btranche-findings3-e2e.ts $R3 f3-e7d; run 19700 2 btranche-findings3-e2e.ts $R2 f3-e11; run 19710 1 btranche-findings3-e2e.ts $R1 f3-75a; fi
wait
S=out/btranche-v4-summary-$SUF.txt; : > $S
for t in v4main:btranche-e2e f3-v4:btranche-findings3-e2e f3-e7d:btranche-findings3-e2e f3-e11:btranche-findings3-e2e f3-75a:btranche-findings3-e2e; do
  l=${t%%:*}; tn=${t#*:}; f=out/btranche-$l-$SUF/03-$tn.txt
  echo "== $l ($tn) | $(grep -hE 'E2E.*(ok|fatal)' $f 2>/dev/null | tail -1)" >> $S
  grep -h "^families:" $f 2>/dev/null | sed 's/^/    /' >> $S
  grep -h "^FAIL\|FATAL" $f 2>/dev/null | cut -c1-300 | sed 's/^/    /' >> $S
done
echo "ELFs: v4 $(shasum -a 256 $V4 | cut -c1-16) r3 $(shasum -a 256 $R3 | cut -c1-16) r2 $(shasum -a 256 $R2 | cut -c1-16) r1 $(shasum -a 256 $R1 | cut -c1-16) launcher $(shasum -a 256 $C/build/percolator_launcher_v7.so | cut -c1-16)" >> $S
cat $S
