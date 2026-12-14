#!/bin/bash
# RED batch for the LongTailVault mutants (make-variants-ltv.sh): runs ltv-e2e.ts against each mutant ELF, N at a time (default 2: four
# concurrent simnets did not come up), own ports 19710+, and writes e2e/out/ltv-red-summary.txt (rows that went RED per mutant).
# Usage: [PAR=2] [VARIANTS="nocover ..."] ./run-ltv-red-batch.sh
cd "$(dirname "$0")"; C=$(cd .. && pwd); PAR=${PAR:-2}
V=${VARIANTS:-"seniorfirst nocover nojrfloor nocooldown nofresh nooutside noowner noimpaired nominjunior noworseof nolpauthpin"}
i=0; pids=""
for v in $V; do
  port=$((19710+10*i)); i=$((i+1))
  ( LTV_SO=$C/build/ltv_$v.so RPC_PORT=$port ./e2e-ltv.sh red-$v > /tmp/ltv-red-$v.out 2>&1 ) &
  pids="$pids $!"
  if [ $((i%PAR)) = 0 ]; then wait $pids; pids=""; fi
done
wait
{ echo "LongTailVault RED mutants (rows that FAIL against the mutant ELF; GREEN baseline = 66/0)"; date -u
  for v in $V; do echo; echo "== $v: $(grep -c '^ok' /tmp/ltv-red-$v.out) ok / $(grep -c '^FAIL' /tmp/ltv-red-$v.out) FAIL"; grep -E '^FAIL|FATAL|FAILED:' /tmp/ltv-red-$v.out | cut -c1-230; done; } > out/ltv-red-summary.txt
cat out/ltv-red-summary.txt
