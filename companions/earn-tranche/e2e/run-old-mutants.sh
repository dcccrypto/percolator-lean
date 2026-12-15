#!/bin/bash
# The kept v4-era one-check mutants (make-variants.sh) on the rows they must turn RED in the adapted main / findings files (v5).
cd "$(dirname "$0")/.."; PAR=${PAR:-4}; P=19897; i=0
SPECS=${@:-"nocover:tranche-e2e.ts fullbump:tranche-e2e.ts nodelay:tranche-findings-e2e.ts nogate:tranche-findings-e2e.ts exactsupply:tranche-findings-e2e.ts nopins:tranche-findings-e2e.ts noeligible:tranche-findings-e2e.ts"}
for sp in $SPECS; do m=${sp%%:*}; f=${sp#*:}
  RPC_PORT=$((P + 4 * (i % 8))) TRANCHE_SO=$PWD/build/tranche_$m.so TEST=$f ABI=2 ELF_V=5 ./e2e/e2e-tranche.sh oldmut-$m > e2e/out/batch-oldmut-$m.out 2>&1 &
  i=$((i + 1)); sleep 3
  while [ $(jobs -rp | wc -l) -ge $PAR ]; do sleep 5; done
done
wait
for sp in $SPECS; do m=${sp%%:*}; f=e2e/out/oldmut-$m/03-*.txt; echo "$m: $(grep -hc '^ok' $f 2>/dev/null) ok, $(grep -hc '^FAIL' $f 2>/dev/null) FAIL: $(grep -h '^FAIL' $f 2>/dev/null | cut -d: -f1 | sed 's/FAIL //' | tr '\n' ' ')"; done
