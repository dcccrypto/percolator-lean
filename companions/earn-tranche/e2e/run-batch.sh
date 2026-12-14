#!/bin/bash
# v2 batches (parallel, each on its own port / out / key dir). Modes:
#   green : main e2e x2 + findings e2e x1 on build/earn_tranche.so
#   red1  : main e2e on mutants stub nocover nodelay badwaterfall noimpaired fullbump
#   red2  : findings e2e on mutants nogate exactsupply noeligible fullbump nopins, main e2e on nopins
#   fxred : findings e2e on the reviewed r1 ELF with the v1 client (ABI=1)
# v3 (council lean-earn-r2):
#   v3a   : main + r1 findings + r2 findings on v3 (run 1), and the r2 findings on the reviewed v2 ELF d01e5d3a (ELF_V=2, RED)
#   v3b   : main + r1 findings + r2 findings on v3 (run 2)
#   r2mut : r2 findings on each v3 r2 mutant (tranche_<m>.so), ELF_V=3
#   v3red1/v3red2 : the r1 mutants (rebuilt on v3) on main / r1 findings
cd "$(dirname "$0")/.."; C=$PWD; mkdir -p e2e/out
run() { # label port so [test] [abi] [elf_v]
  ( RPC_PORT=$2 TRANCHE_SO=$3 TEST=${4:-tranche-e2e.ts} ABI=${5:-2} ELF_V=${6:-3} ./e2e/e2e-tranche.sh $1 > e2e/out/batch-$1.out 2>&1; echo "EXIT $?" >> e2e/out/batch-$1.out ) &
}
F=tranche-findings-e2e.ts; R2=tranche-r2-e2e.ts
case "${1:-green}" in
  green) run green-1 19599 $C/build/earn_tranche.so; run green-2 19609 $C/build/earn_tranche.so; run fx-green-2 19619 $C/build/earn_tranche.so $F ;;
  red1)  i=0; for m in stub nocover nodelay badwaterfall noimpaired fullbump; do run red-$m $((19599+10*i)) $C/build/tranche_$m.so; i=$((i+1)); done ;;
  red2)  i=0; for m in nogate exactsupply noeligible fullbump nopins; do run fxred-$m $((19699+10*i)) $C/build/tranche_$m.so $F; i=$((i+1)); done
         run red-nopins 19759 $C/build/tranche_nopins.so ;;
  fxgreen) run fx-green-1 19659 $C/build/earn_tranche.so $F ;;
  fxred) run fx-red-v1 19629 $C/build/earn_tranche_r1_reviewed.so $F 1 ;;
  v3a) run v3-main-1 19711 $C/build/earn_tranche.so; run v3-fx-1 19721 $C/build/earn_tranche.so $F
       run v3-r2-1 19731 $C/build/earn_tranche.so $R2; run r2-red-d01e5d3a 19741 $C/build/earn_tranche_r2_reviewed.so $R2 2 2 ;;
  v3b) run v3-main-2 19711 $C/build/earn_tranche.so; run v3-fx-2 19721 $C/build/earn_tranche.so $F; run v3-r2-2 19731 $C/build/earn_tranche.so $R2
       run r2-red-d01e5d3a-2 19741 $C/build/earn_tranche_r2_reviewed.so $R2 2 2 ;;
  v3red1) i=0; for m in stub nocover nodelay badwaterfall noimpaired fullbump; do run v3red-$m $((19811+10*i)) $C/build/tranche_$m.so; i=$((i+1)); done ;;
  v3red2) i=0; for m in nogate exactsupply noeligible fullbump nopins; do run v3fxred-$m $((19811+10*i)) $C/build/tranche_$m.so $F; i=$((i+1)); done
          run v3red-nopins 19871 $C/build/tranche_nopins.so ;;
  r2mut) i=0; for m in ${MUTS:-liveburn pendbump nosnapcap fullqueue nopartialsig deltacharge}; do run r2mut-$m $((19751+10*i)) $C/build/tranche_$m.so $R2; i=$((i+1)); done ;;
esac
wait
