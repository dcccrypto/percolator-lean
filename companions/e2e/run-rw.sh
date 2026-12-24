#!/bin/bash
# run-rw.sh SUITE.ts [PORT]: start a local simnet (surfpool 1.10.0, offline, live mainnet feature set), run e2e/SUITE.ts against it, stop it.
# Env: CORE_ELFS = directory with percolator.so, insurance_module.so, propamm.so; ELFS = directory with this repo's certified add-ons;
#      LAUNCH_CLIENT = directory with the launcher v11 clients launcher.ts and feedrelay.ts (default: client/);
#      CORE2 = the SDK's lean/src/core2 (copied beside client/, not committed here).
set -uo pipefail
E=$(cd "$(dirname "$0")" && pwd); C=$(dirname "$E"); T=$1; PORT=${2:-19731}; N=$(basename "$T" .ts)
: "${CORE_ELFS:?}" "${ELFS:?}" "${CORE2:?}"
SURF=${SURFPOOL:-$HOME/leanmig/tools/surfpool-1.10.0/surfpool}; OUT=${OUT:-${TMPDIR:-/tmp}/rw-$N}; mkdir -p "$OUT"
rm -rf "$C/core2.new"; cp -R "$CORE2" "$C/core2.new" && rm -rf "$C/core2" && mv "$C/core2.new" "$C/core2"
# launcher.ts and feedrelay.ts for the launcher v11 records: this tree's client/, or the tree in LAUNCH_CLIENT (copied, not committed here)
rm -rf "$C/client-launch"; mkdir "$C/client-launch"; cp "${LAUNCH_CLIENT:-$C/client}"/{launcher,feedrelay}.ts "$C/client-launch/"
export PAYER=$OUT/payer.json SOLANA_RPC_URL=http://127.0.0.1:$PORT OUT_JSON=$OUT/rows.json CORE_ELFS ELFS
node -e 'const c=require("crypto"),fs=require("fs");const k=c.generateKeyPairSync("ed25519");const s=k.privateKey.export({format:"der",type:"pkcs8"}).subarray(-32),p=k.publicKey.export({format:"der",type:"spki"}).subarray(-32);fs.writeFileSync(process.env.PAYER,JSON.stringify([...s,...p]),{mode:0o600})'
( cd "$OUT" && exec "$SURF" start --no-tui --no-deploy --offline --no-studio --disable-instruction-profiling -p "$PORT" -w $((PORT+1)) --tpu-quic-port 0 -k "$PAYER" -t "${SLOT_MS:-100}" \
    $("$C/tools/live-svm/features/surfpool-flags.sh" mainnet) > surfpool.log 2>&1 ) & SP=$!
trap 'kill $SP 2>/dev/null; wait $SP 2>/dev/null' EXIT
for _ in $(seq 1 120); do curl -s -m 2 -X POST -H 'content-type: application/json' "$SOLANA_RPC_URL" -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q ok && break; sleep 0.5; done
( cd "$CORE_ELFS" && shasum -a 256 *.so ) > "$OUT/elfs.txt"; ( cd "$ELFS" && shasum -a 256 *.so ) >> "$OUT/elfs.txt" 2>/dev/null
cd "$E" && "$C/node_modules/.bin/tsx" "$T" 2>&1 | tee "$OUT/log.txt"; exit "${PIPESTATUS[0]}"
