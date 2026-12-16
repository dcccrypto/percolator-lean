#!/bin/bash
# lane lean-earn-fix6: every suite x2 on the v6e ELF + the r6 rows RED on the r6-reviewed v6d ELF, via the heavy queue (8 GB each).
# Usage: e2e/run-v6e.sh [elf]   Summary: e2e/out/v6e-summary.txt
cd "$(dirname "$0")/.."; C=$PWD; E=${1:-$C/build/earn_tranche_v6e.so}; P=19601
job() { # label test [env...]
  local l=$1 t=$2; shift 2; local p=$P; P=$((P + 4))
  ( ~/orch-lab/bin/heavy run --mem 8 --name earn6-$l -- env "$@" RPC_PORT=$p TRANCHE_SO=${SO:-$E} TEST=$t ELF_V=6 ./e2e/e2e-tranche.sh $l > e2e/out/batch-$l.out 2>&1; echo "EXIT $?" >> e2e/out/batch-$l.out ) &
  sleep 2
}
[ -z "${SKIP_R6:-}" ] && SO=$C/build/earn_tranche_v6d.so job r6-red-v6d tranche-r6-e2e.ts X=1
for k in 1 2; do
  [ -z "${SKIP_R6:-}" ] && job r6-v6e-$k tranche-r6-e2e.ts X=1
  job r6x-v6e-$k tranche-r6x-e2e.ts X=1
  job r5-v6e-$k tranche-r5-e2e.ts X=1
  job r4-v6e-$k tranche-r4-e2e.ts X=1
  job main-v6e-$k tranche-e2e.ts X=1
  job fx-v6e-$k tranche-findings-e2e.ts X=1
  job r2-v6e-$k tranche-r2-e2e.ts X=1
  job r3-v6e-$k tranche-r3-e2e.ts X=1
  job gate-v6e-$k tranche-gate-e2e.ts X=1
  job sa1-v6e-$k tranche-selfattack-e2e.ts X=1
  job sa2-v6e-$k tranche-selfattack2-e2e.ts X=1
  job prop-v6e-$k tranche-prop-e2e.ts PROP_SEED=$((97 + 4 * k)) PROP_SEQS=4 PROP_N=80
done
wait
S=e2e/out/v6e-summary.txt; : > $S
for f in e2e/out/batch-r6-red-v6d.out e2e/out/batch-*-v6e-[12].out; do echo "$(basename $f .out): $(grep -h 'TRANCHE E2E' $f | sed 's/.*TRANCHE E2E/E2E/' | cut -c1-60) | $(grep -hE '^(ELF_V|r6:|r5 |.*ok, .*failed)' $f | tail -1)" >> $S; done
cat $S
