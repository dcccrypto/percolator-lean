#!/bin/bash
# lane lean-custody-fix6: per on-chain mutant, the failed rows (= killing rows) per suite, from out/custody-v7-*red-<mutant>/
cd "$(dirname "$0")"
M=$(grep '^MUTANTS=' run-custody-v7.sh | cut -d'"' -f2)
for v in $M; do
  rows=$(grep -h "^FAIL\|^FATAL" out/custody-v7-red-$v/03-*.txt out/custody-v7-find-red-$v/03-*.txt out/custody-v7-find2-red-$v/03-*.txt out/custody-v7-find3-red-$v/03-*.txt \
    out/custody-v7-find4-red-$v/03-*.txt out/custody-v7-find5-red-$v/03-*.txt out/custody-v7-find6-red-$v/03-*.txt 2>/dev/null | sed -E 's/^(FAIL|FATAL) ?//; s/:.*//' | sort -u | tr '\n' ' ')
  n=$(echo $rows | wc -w | tr -d ' ')
  echo "$v | $([ "$n" -gt 0 ] && echo KILLED || echo SURVIVED) | $n rows | $rows"
done
