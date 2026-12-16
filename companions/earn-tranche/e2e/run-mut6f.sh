#!/bin/bash
# lane lean-earn-fix7: after the v6f variants are built (make-variants.sh + the reverse certify loop), run the v6f mutants
# in 3 parallel MUT_LIST beds (e2e/mutants-v6f-{1,2,3}.tsv). Results: e2e/out/mut6f-<k>/mutants.txt
cd "$(dirname "$0")/.."
while pgrep -f "make-variants.sh|certify-rev.sh" > /dev/null; do sleep 20; done
n=0; for f in Companions/Variants/*.lean; do so=build/t6_$(basename $f .lean | tr A-Z a-z).so; [ $so -nt /tmp/et7/v6f-start ] && n=$((n+1)) || echo "STALE $so"; done
echo "fresh variant ELFs: $n"
echo "test files (sha256, the texts every mutant runs): $(cd e2e && shasum -a 256 $(cut -f2 mutants-v6f.tsv | grep -v '^test' | sort -u) lib.ts flat.ts flat6.ts ../client/tranche.ts | awk '{printf "%s %s; ", $1, $2}')"
for k in 1 2 3; do echo "mutant ELFs part $k: $(for m in $(grep -v '^#' e2e/mutants-v6f-$k.tsv | cut -f1); do printf '%s=%s ' $m $(shasum -a 256 build/t6_$m.so | cut -c1-16); done)"; done
for k in 1 2 3; do
  ( ~/orch-lab/bin/heavy run --prio 11 --mem 8 --name earn7-mut6f-$k -- env RPC_PORT=$((19821 + 10 * k)) MUT_LIST=$PWD/e2e/mutants-v6f-$k.tsv ./e2e/e2e-tranche.sh mut6f-$k > e2e/out/batch-mut6f-$k.out 2>&1 ) &
  sleep 3
done
wait
cat e2e/out/mut6f-*/mutants.txt > e2e/out/mut6f-all.txt; grep -c "^KILLED" e2e/out/mut6f-all.txt; grep -v "^KILLED" e2e/out/mut6f-all.txt
