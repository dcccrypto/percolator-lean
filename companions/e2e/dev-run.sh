#!/bin/bash
# dev-run.sh LABEL LAUNCHER_SO TESTFILE: deploy LAUNCHER_SO at a fresh program id on the dev simnet LABEL (e2e/dev-simnet.sh) and run TESTFILE (from e2e/) against it.
set -uo pipefail
C=$(cd "$(dirname "$0")/.." && pwd); L=$1; SO=$2; T=$3
source $C/e2e/out/dev-$L.env
K=$KEYS/launcher-$$.json; $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $K > /dev/null; export LAUNCHER_ID=$($AGAVE/solana-keygen pubkey $K)
$SOLANA_CLI program deploy $SO --program-id $K -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $OUT/02-dev-$$.txt 2>&1 || { cat $OUT/02-dev-$$.txt; exit 1; }
cd $C/e2e && exec env LAUNCHER_V=10 OUT_JSON=$OUT/dev-$$.json $TSX $T
