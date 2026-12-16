#!/bin/bash
# lane lean-earn-fix6: after the v6e variants are built (make-variants.sh + the reverse certify loop), run the 58 mutants
# in 3 parallel MUT_LIST beds (e2e/mutants-v6e-{1,2,3}.tsv). Results: e2e/out/mut6e-<k>/mutants.txt
cd "$(dirname "$0")/.."
while pgrep -f "make-variants.sh|certify-rev.sh" > /dev/null; do sleep 20; done
n=0; for f in Companions/Variants/*.lean; do so=build/t6_$(basename $f .lean | tr A-Z a-z).so; [ $so -nt /tmp/et6/v6e-start ] && n=$((n+1)) || echo "STALE $so"; done
echo "fresh variant ELFs: $n"
echo "test files (sha256, the texts every mutant runs): $(cd e2e && shasum -a 256 $(cut -f2 mutants-v6e.tsv | grep -v '^test' | sort -u) lib.ts flat.ts flat6.ts ../client/tranche.ts | awk '{printf "%s %s; ", $1, $2}')"
for k in 1 2 3; do echo "mutant ELFs part $k: $(for m in $(grep -v '^#' e2e/mutants-v6e-$k.tsv | cut -f1); do printf '%s=%s ' $m $(shasum -a 256 build/t6_$m.so | cut -c1-16); done)"; done
for k in 1 2 3; do
  ( ~/orch-lab/bin/heavy run --prio 11 --mem 8 --name earn6-mut6e-$k -- env RPC_PORT=$((19701 + 10 * k)) MUT_LIST=$PWD/e2e/mutants-v6e-$k.tsv ./e2e/e2e-tranche.sh mut6e-$k > e2e/out/batch-mut6e-$k.out 2>&1 ) &
  sleep 3
done
wait
cat e2e/out/mut6e-*/mutants.txt > e2e/out/mut6e-all.txt; grep -c "^KILLED" e2e/out/mut6e-all.txt; grep -v "^KILLED" e2e/out/mut6e-all.txt
