#!/bin/bash
# run.sh SUITE... : runs suites of this folder in LiteSVM on real ELFs. CORE_SO, RISK_SO (LTV_SO, RELAY_SO) name them; NET = devnet | mainnet.
D=$(cd "$(dirname "$0")" && pwd); C=$(cd "$D/../.." && pwd); cd "$C" || exit 2
export RISK_SO=${RISK_SO:-$C/build/risk_controller.so}
[ -f "$CORE_SO" ] || { echo "CORE_SO: no Core ELF at '$CORE_SO'"; exit 2; }
R=0; for s in "$@"; do node_modules/.bin/tsx e2e/rw/$s.ts || R=1; done; exit $R
