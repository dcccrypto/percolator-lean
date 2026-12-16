#!/bin/bash
# v5 mutants (make-variants.sh) on the r4 rows (tranche-r4-e2e.ts), PAR at a time on ports 19897+4k. Each must go RED on its named row.
# Usage: e2e/run-r4-mutants.sh [mutant ...]   (default: the r4-row mutants)
cd "$(dirname "$0")/.."; PAR=${PAR:-3}; P=19897; i=0
MUTS=${@:-noimpaired inclass nowindow cancelqueued strangerpays strangerlow fullqueue claimprice nosynccancel badwaterfall stub}
for m in $MUTS; do
  RPC_PORT=$((P + 4 * (i % 8))) TRANCHE_SO=$PWD/build/tranche_$m.so TEST=tranche-r4-e2e.ts ABI=2 ELF_V=5 ./e2e/e2e-tranche.sh r4mut-$m > e2e/out/batch-r4mut-$m.out 2>&1 &
  i=$((i + 1)); sleep 3
  while [ $(jobs -rp | wc -l) -ge $PAR ]; do sleep 5; done
done
wait
for m in $MUTS; do f=e2e/out/r4mut-$m/03-tranche-r4-e2e.txt; echo "$m: $(grep -c '^ok' $f 2>/dev/null) ok, $(grep -c '^FAIL' $f 2>/dev/null) FAIL: $(grep '^FAIL' $f 2>/dev/null | grep -v PROP | cut -d: -f1 | sed 's/FAIL //' | tr '\n' ' ')"; done
