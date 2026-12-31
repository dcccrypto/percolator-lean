#!/bin/bash
# run.sh SUITE... : runs suites of this folder in LiteSVM on real ELFs. CORE_SO, RISK_SO (LTV_SO, RELAY_SO) name them; NET = devnet | mainnet.
D=$(cd "$(dirname "$0")" && pwd); C=$(cd "$D/../.." && pwd); cd "$C" || exit 2
export RISK_SO=${RISK_SO:-$C/build/risk_controller.so}
[ -f "$CORE_SO" ] || { echo "CORE_SO: no Core ELF at '$CORE_SO'"; exit 2; }
# The client files are CommonJS by the shared package.json and the suites are ES modules, so each suite is bundled into one module first.
R=0; for s in "$@"; do
  o=e2e/rw/.$s.$$.mjs; node_modules/.bin/esbuild e2e/rw/$s.ts --bundle --platform=node --format=esm --packages=external --alias:@litesvm=${LITESVM:-$C/e2e/litesvm} --log-level=warning --outfile=$o || { R=1; continue; }
  t=$SECONDS; node $o || R=1; rm -f $o; echo "SUITE $s $((SECONDS - t)) s" >&2
done; exit $R
