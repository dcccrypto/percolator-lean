#!/bin/bash
# Parity check: start an offline surfpool with surfpool-flags.sh <net>, read every Agave 4.3.2 feature account over RPC and
# compare the active set with the pinned list. Exit 0 = identical. Usage: check-surfpool.sh [mainnet|devnet] [port]
set -uo pipefail
D=$(cd "$(dirname "$0")" && pwd); NET=${1:-mainnet}; PORT=${2:-19470}
SURF=${SURF:-$HOME/leanmig/tools/surfpool-1.10.0/surfpool}; KG=${KG:-$HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin/solana-keygen}
W=$(mktemp -d); trap 'pkill -f "surfpool start.*-p $PORT " 2>/dev/null; sleep 1; pkill -9 -f "surfpool start.*-p $PORT " 2>/dev/null; rm -rf $W' EXIT
$KG new --no-bip39-passphrase -s -o $W/k.json >/dev/null
( cd $W && exec $SURF start --no-tui --no-deploy --offline --no-studio --tpu-quic-port 0 -p $PORT -w $((PORT+1)) -k $W/k.json $($D/surfpool-flags.sh $NET) > $W/s.log 2>&1 ) &
for i in $(seq 1 40); do curl -s -m 2 -X POST -H 'content-type: application/json' http://127.0.0.1:$PORT -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 1; done
node $D/fetch.mjs http://127.0.0.1:$PORT $D/agave-4.3.2-feature-ids.txt $W/got.txt || { tail -5 $W/s.log; exit 1; }
RENT=$(curl -s -X POST -H 'content-type: application/json' http://127.0.0.1:$PORT -d '{"jsonrpc":"2.0","id":1,"method":"getMinimumBalanceForRentExemption","params":[0]}' | grep -o '"result":[0-9]*' | cut -d: -f2)
echo "rent: getMinimumBalanceForRentExemption(0) = $RENT (mainnet/devnet: 329600 = 128 * 2575)"
if diff <(grep -v '^#' $D/$NET.txt | awk '{print $1}' | sort) <(grep -v '^#' $W/got.txt | awk '{print $1}' | sort); then
  echo "OK surfpool feature set == pinned $NET ($(grep -vc '^#' $D/$NET.txt) gates; $(head -1 $D/$NET.txt | cut -c1-90))"
else echo "FAIL surfpool feature set != pinned $NET (< pinned only, > surfpool only)"; exit 1; fi
