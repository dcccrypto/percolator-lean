#!/bin/bash
# run.sh COPY.json.gz OUT [update|way-out] : the rehearsal on a validator of this machine. Needs solana-test-validator and solana 4.4.2 in PATH, node, npm ci done in companions, RECORDS_LEAN (Core's record table). Not for a machine that serves others.
D=$(cd "$(dirname "$0")" && pwd); C=$(cd "$D/../../.." && pwd); mkdir -p "$2"; OUT=$(cd "$2" && pwd); export OUT PL=$C KIT=$OUT/kit COPY=$OUT/copy RPC_URL=http://127.0.0.1:8899; export MAN=$D/addresses.json SOLANA=$(command -v solana) CI_FILES=$OUT/ci; F=$(cd "$D/.." && pwd)
JOB=${3:-update}; export JOB
mkdir -p "$KIT/new" "$KIT/old" "$CI_FILES"; cp "$F"/update2.sh "$F"/chain.mjs "$F"/u1.mts "$F"/read.mts "$F"/snap.py "$F"/plan.tsv "$F"/way-out.mts "$KIT/"
for x in new old; do gzip -dc "$F/files/$x-risk_controller.so.gz" > "$KIT/$x/risk_controller.so" || exit 1; done; cp "$KIT/new/risk_controller.so" "$CI_FILES/"
T=$C/node_modules/.bin/tsx; "$T" "$D/prep.mts" "$1" "$COPY" || exit 1; . "$COPY/env"
solana-test-validator --ledger "$OUT/ledger" --reset --quiet --mint "$PAYER" --account-dir "$COPY/accounts" --warp-slot $((SLOT + 200)) --ticks-per-slot "${TICKS:-40}" --url "${FEATURES_FROM:-https://api.devnet.solana.com}" --clone-feature-set --limit-blockstore-size 50000000 > "$OUT/validator.out" 2>&1 & V=$!; trap 'kill $V 2>/dev/null' EXIT
for i in $(seq 90); do solana -u $RPC_URL slot > "$OUT/slot" 2>/dev/null && [ "$(cat "$OUT/slot")" -gt "$SLOT" ] && break; kill -0 $V 2>/dev/null || { echo "the validator ended"; tail -20 "$OUT/validator.out"; exit 1; }; sleep 1; done; echo "slot $(cat "$OUT/slot"), $(solana --version)"; solana -u $RPC_URL block-time 2>/dev/null | head -3
for f in EhisBfVtGvEA8bVCVN5VMaYEaX6iTfoUrmcDi8LY7Kxy; do echo "feature $f: $(solana -u $RPC_URL feature status $f 2>&1 | grep -iE "active|inactive" | tail -1 | cut -c1-140)"; done
cd "$C" && "$C/node_modules/.bin/esbuild" "$D/rehearse.ts" --bundle --platform=node --format=esm --packages=external --alias:@litesvm="$D/world" --log-level=warning --outfile="$C/e2e/rw/.rehearse2.mjs" && node "$C/e2e/rw/.rehearse2.mjs"; R=$?; rm -f "$C/e2e/rw/.rehearse2.mjs"; exit $R
