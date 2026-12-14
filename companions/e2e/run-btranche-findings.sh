#!/bin/bash
# Fail-first runs of the council lean-buffertranche-r1 findings e2e (btranche-findings-e2e.ts): the reviewed ELF 75ac5ed0 (ABI 1, want RED)
# and the fix (ABI 2, want GREEN), each on its own simnet port. The fake launcher / fake IM are 2nd deployments of the same bytes.
# Usage: ./run-btranche-findings.sh [label-suffix]   Summary: out/btranche-findings-summary-<suffix>.txt
cd "$(dirname "$0")"; C=$HOME/leanmig/companions; B=$HOME/leanmig/src/percolator-lean-d8dee78/build; SUF=${1:-r1}
EXTRA="fakelauncher=$C/build/percolator_launcher.so fakeim=$B/insurance_module.so"
( RPC_PORT=19479 BT_ABI=1 TEST=btranche-findings-e2e.ts BT_EXTRA="$EXTRA" BTRANCHE_SO=$C/build/btranche_r1_reviewed.so ./e2e-btranche.sh find-v1-$SUF > out/btranche-find-v1-$SUF.stdout 2>&1 ) &
( RPC_PORT=19489 BT_ABI=2 TEST=btranche-findings-e2e.ts BT_EXTRA="$EXTRA" BTRANCHE_SO=$C/build/percolator_buffer_tranche.so ./e2e-btranche.sh find-v2-$SUF > out/btranche-find-v2-$SUF.stdout 2>&1 ) &
wait
S=out/btranche-findings-summary-$SUF.txt; : > $S
for v in v1 v2; do
  f=out/btranche-find-$v-$SUF/03-btranche-findings-e2e.txt
  so=$([ $v = v1 ] && echo $C/build/btranche_r1_reviewed.so || echo $C/build/percolator_buffer_tranche.so)
  echo "$v ELF $(shasum -a 256 $so | cut -c1-16) | $(grep -h 'FINDINGS E2E' $f 2>/dev/null | tail -1)" >> $S
  grep -h "^FAIL\|^ok\|FATAL" $f 2>/dev/null | cut -c1-260 | sed 's/^/    /' >> $S
done
cat $S
