#!/bin/bash
# RED runs of the v3 one-check mutants (make-variants-btranche-v3.sh) on btranche-findings2-e2e.ts, 4 at a time on ports 19700+.
# Usage: ./run-btranche-red-v3.sh <suffix> <variant...>   (variant = name after btranche3_, e.g. nonet)  Summary: out/btranche-red-v3-<suffix>.txt
cd "$(dirname "$0")"; C=$(cd .. && pwd); B=$HOME/leanmig/src/percolator-lean-d8dee78/build; SUF=$1; shift
EXTRA="fakelauncher=$C/build/percolator_launcher.so fakeim=$B/insurance_module.so"; i=0
for v in "$@"; do
  ( RPC_PORT=$((19700 + 10 * i)) BT_ABI=3 TEST=btranche-findings2-e2e.ts BT_EXTRA="$EXTRA" BTRANCHE_SO=$C/build/btranche3_$v.so ./e2e-btranche.sh red3-$v-$SUF > out/btranche-red3-$v-$SUF.stdout 2>&1 ) &
  i=$((i + 1)); if [ $((i % 4)) = 0 ]; then wait; fi
done; wait
S=out/btranche-red-v3-$SUF.txt; : > $S
for v in "$@"; do f=out/btranche-red3-$v-$SUF/03-btranche-findings2-e2e.txt
  echo "== $v $(shasum -a 256 $C/build/btranche3_$v.so | cut -c1-16) | $(grep -h 'FINDINGS-2 E2E' $f 2>/dev/null | tail -1)" >> $S
  grep -h "^FAIL" $f 2>/dev/null | cut -c1-260 | sed 's/^/    /' >> $S; done
cat $S
