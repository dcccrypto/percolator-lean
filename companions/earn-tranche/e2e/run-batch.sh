#!/bin/bash
# Run the GREEN x2 + RED variant e2e runs (parallel, each on its own port / out / key dir) and summarise.
cd "$(dirname "$0")/.."; C=$PWD; mkdir -p e2e/out
run() { # label port so
  ( RPC_PORT=$2 TRANCHE_SO=$3 ./e2e/e2e-tranche.sh $1 > e2e/out/batch-$1.out 2>&1; echo "EXIT $?" >> e2e/out/batch-$1.out ) &
}
if [ "${1:-all}" = green ]; then
  run green-1 19599 $C/build/earn_tranche.so; run green-2 19609 $C/build/earn_tranche.so
else
  run red-stub 19599 $C/build/tranche_stub.so; run red-nocover 19609 $C/build/tranche_nocover.so; run red-nodelay 19619 $C/build/tranche_nodelay.so
  run red-badwaterfall 19629 $C/build/tranche_badwaterfall.so; run red-noimpaired 19639 $C/build/tranche_noimpaired.so
fi
wait
