#!/bin/bash
# RED mutants first, then GREEN twice. Logs -> ../logs/. Usage: ./run-all.sh
cd "$(dirname "$0")"; L=../logs; mkdir -p $L
for spec in "red-wallet-auth:STAKE_MUTANT=wallet-auth" "red-no-delay:STAKE_MUTANT=no-delay" "green-1:" "green-2:"; do
  n=${spec%%:*}; e=${spec#*:}
  env $e ./e2e-stake.sh $n > $L/e2e-$n.log 2>&1; echo "$n exit $?" | tee -a $L/run-all.summary
done
