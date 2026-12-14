#!/bin/bash
# Fail-first (RED) evidence for the Launcher v4 relay class: same scenario (launcher-relay-e2e.ts) against 2 mutants + the v3 launcher ELF.
set -uo pipefail; cd "$(dirname "$0")"
S=out/launcher-relay-red-summary.txt; : > $S
B=$PWD/../build
run() { name=$1; so=$2
  RPC_PORT=${RPC_PORT:-19289} LAUNCHER_SO=$so FEED_RELAY_SO=$B/percolator_feed_relay.so TEST=launcher-relay-e2e.ts ./e2e-feedrelay.sh lr-red-$name > /tmp/fr-lr-red-$name.out 2>&1
  echo "== $name ($(shasum -a 256 $so | cut -c1-16)…): $(grep -aE 'LAUNCHER-RELAY E2E: ' /tmp/fr-lr-red-$name.out | tail -1)" | tee -a $S
  grep -aE '^FAIL' /tmp/fr-lr-red-$name.out | cut -c1-210 | sed 's/^/   /' | tee -a $S
}
run noguardian $B/launcher_lr_noguardian.so
run noallow $B/launcher_lr_noallow.so
run v3-no-relay-class $B/percolator_launcher.so
