#!/bin/bash
# RED (fail-first) runs for the v2 mutants: each mutant ELF through the main e2e (port 19399) and the findings e2e (port 19389).
# Summary: e2e/out/custody-v2-red-summary.txt
cd "$(dirname "$0")"; C=$HOME/leanmig/companions; B=$HOME/leanmig/src/percolator-lean-d8dee78/build
S=out/custody-v2-red-summary.txt; : > $S
for v in noholder nolock nopda nopflbind noxferclear nofreeze nopin noupgauth; do
  so=$C/build/custody_$v.so
  ( CUSTODY_SO=$so ./e2e-custody.sh v2-red-$v > /dev/null 2>&1 ) &
  ( RPC_PORT=19389 CUSTODY_ABI=2 TEST=custody-findings-e2e.ts EXTRA_PROGRAMS="evil=$B/evil_matcher.so fakecore=$B/percolator.so" CUSTODY_SO=$so ./e2e-custody.sh v2-red-find-$v > /dev/null 2>&1 ) &
  wait
  m=$(grep -h "CUSTODY E2E:" out/custody-v2-red-$v/03-custody-e2e.txt 2>/dev/null | tail -1); f=$(grep -h "FINDINGS E2E" out/custody-v2-red-find-$v/03-custody-findings-e2e.txt 2>/dev/null | tail -1)
  echo "$v $(shasum -a 256 $so | cut -c1-16) | main: $m | findings: $f" >> $S
  grep -h "^FAIL" out/custody-v2-red-$v/03-custody-e2e.txt out/custody-v2-red-find-$v/03-custody-findings-e2e.txt 2>/dev/null | cut -c1-150 | sed 's/^/    /' >> $S
done
cat $S
