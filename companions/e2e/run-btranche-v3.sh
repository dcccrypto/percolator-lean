#!/bin/bash
# v3 (lane lean-buffertranche-fix2): main e2e on v3, the r2 findings e2e on the reviewed ELF e11fdc9b (want RED) and on v3 (want GREEN),
# and the r1 findings e2e on v3 (regressions GREEN), each on its own simnet port. Usage: ./run-btranche-v3.sh <suffix> [v3.so]
cd "$(dirname "$0")"; C=$(cd .. && pwd); B=$HOME/leanmig/src/percolator-lean-a653dcf/build; SUF=${1:-a}; V3=${2:-$C/build/percolator_buffer_tranche_v3.so}
EXTRA="fakelauncher=$C/build/percolator_launcher.so fakeim=$B/insurance_module.so"
( RPC_PORT=19610 BTRANCHE_SO=$V3 ./e2e-btranche.sh v3main-$SUF > out/btranche-v3main-$SUF.stdout 2>&1 ) &
( RPC_PORT=19620 BT_ABI=3 TEST=btranche-findings2-e2e.ts BT_EXTRA="$EXTRA" BTRANCHE_SO=$V3 ./e2e-btranche.sh f2-v3-$SUF > out/btranche-f2-v3-$SUF.stdout 2>&1 ) &
( RPC_PORT=19630 BT_ABI=2 TEST=btranche-findings2-e2e.ts BT_EXTRA="$EXTRA" BTRANCHE_SO=$C/build/btranche_r2_reviewed.so ./e2e-btranche.sh f2-e11-$SUF > out/btranche-f2-e11-$SUF.stdout 2>&1 ) &
( RPC_PORT=19640 BT_ABI=2 TEST=btranche-findings-e2e.ts BT_EXTRA="$EXTRA" BTRANCHE_SO=$V3 ./e2e-btranche.sh f1-v3-$SUF > out/btranche-f1-v3-$SUF.stdout 2>&1 ) &
wait
S=out/btranche-v3-summary-$SUF.txt; : > $S
for t in v3main:btranche-e2e f2-v3:btranche-findings2-e2e f2-e11:btranche-findings2-e2e f1-v3:btranche-findings-e2e; do
  l=${t%%:*}; tn=${t#*:}; f=out/btranche-$l-$SUF/03-$tn.txt
  echo "== $l ($tn) | $(grep -hE 'E2E.*(ok|fatal)' $f 2>/dev/null | tail -1)" >> $S
  grep -h "^FAIL\|FATAL" $f 2>/dev/null | cut -c1-300 | sed 's/^/    /' >> $S
done
echo "ELFs: v3 $(shasum -a 256 $V3 | cut -c1-16) reviewed $(shasum -a 256 $C/build/btranche_r2_reviewed.so | cut -c1-16)" >> $S
cat $S
