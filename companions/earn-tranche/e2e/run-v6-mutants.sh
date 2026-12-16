#!/bin/bash
# v6 mutants (make-variants.sh -> build/t6_<m>.so) on their named rows (mutants-v6.tsv): each must turn its row FAIL.
# PAR at a time on ports 19851+4k (k < 8). Usage: e2e/run-v6-mutants.sh [tag] [mutant ...]   Result: e2e/out/mut6-<tag>.txt
cd "$(dirname "$0")/.."; PAR=${PAR:-3}; P=19851; i=0; TAG=${1:-a}; shift || true
T=e2e/mutants-v6.tsv; MUTS=${@:-$(grep -v '^#' $T | cut -f1)}
for m in $MUTS; do
  f=$(awk -F'\t' -v m=$m '$1==m{print $2}' $T)
  RPC_PORT=$((P + 4 * (i % 8))) TRANCHE_SO=$PWD/build/t6_$m.so TEST=$f ELF_V=6 ./e2e/e2e-tranche.sh m6$TAG-$m > e2e/out/batch-m6$TAG-$m.out 2>&1 &
  i=$((i + 1)); sleep 3
  while [ $(jobs -rp | wc -l) -ge $PAR ]; do sleep 5; done
done
wait
R=e2e/out/mut6-$TAG.txt; : > $R
for m in $MUTS; do
  f=$(awk -F'\t' -v m=$m '$1==m{print $2}' $T); row=$(awk -F'\t' -v m=$m '$1==m{print $3}' $T); o=e2e/out/m6$TAG-$m/03-$(basename $f .ts).txt
  sha=$(shasum -a 256 build/t6_$m.so | cut -c1-16)
  hit=$(grep '^FAIL' $o 2>/dev/null | sed 's/^FAIL *//' | grep -E "$row" | head -1 | cut -c1-150)
  fatal=$(grep -c '^FATAL' $o 2>/dev/null)
  if [ -n "$hit" ]; then echo "KILLED  $m ($sha) by $hit" >> $R
  else echo "SURVIVED $m ($sha) row $row: $(grep -cE '^ok' $o 2>/dev/null) ok $(grep -c '^FAIL' $o 2>/dev/null) FAIL fatal $fatal" >> $R; fi
done
cat $R
