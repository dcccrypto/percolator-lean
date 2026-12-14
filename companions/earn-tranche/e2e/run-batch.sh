#!/bin/bash
# v2 batches (parallel, each on its own port / out / key dir). Modes:
#   green : main e2e x2 + findings e2e x1 on build/earn_tranche.so
#   red1  : main e2e on mutants stub nocover nodelay badwaterfall noimpaired fullbump
#   red2  : findings e2e on mutants nogate exactsupply noeligible fullbump nopins, main e2e on nopins
#   fxred : findings e2e on the reviewed r1 ELF with the v1 client (ABI=1)
cd "$(dirname "$0")/.."; C=$PWD; mkdir -p e2e/out
run() { # label port so [test] [abi]
  ( RPC_PORT=$2 TRANCHE_SO=$3 TEST=${4:-tranche-e2e.ts} ABI=${5:-2} ./e2e/e2e-tranche.sh $1 > e2e/out/batch-$1.out 2>&1; echo "EXIT $?" >> e2e/out/batch-$1.out ) &
}
F=tranche-findings-e2e.ts
case "${1:-green}" in
  green) run green-1 19599 $C/build/earn_tranche.so; run green-2 19609 $C/build/earn_tranche.so; run fx-green-2 19619 $C/build/earn_tranche.so $F ;;
  red1)  i=0; for m in stub nocover nodelay badwaterfall noimpaired fullbump; do run red-$m $((19599+10*i)) $C/build/tranche_$m.so; i=$((i+1)); done ;;
  red2)  i=0; for m in nogate exactsupply noeligible fullbump nopins; do run fxred-$m $((19699+10*i)) $C/build/tranche_$m.so $F; i=$((i+1)); done
         run red-nopins 19759 $C/build/tranche_nopins.so ;;
  fxgreen) run fx-green-1 19659 $C/build/earn_tranche.so $F ;;
  fxred) run fx-red-v1 19629 $C/build/earn_tranche_r1_reviewed.so $F 1 ;;
esac
wait
