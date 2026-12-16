#!/bin/bash
# BetaGate: GREEN twice + RED against every mutant (fail-first evidence). Usage: ./run-betagate-batch.sh   (~8 min; port 19099)
cd "$(dirname "$0")"; B=$(cd ..; pwd)/build; S=out/betagate-summary.txt; : > $S
run() { label=$1; shift; env "$@" ./e2e-betagate.sh $label > out/betagate-$label.stdout 2>&1; rc=$?
  echo "$label: exit $rc | $(grep -E 'BETAGATE E2E: ' out/betagate-$label.stdout | tail -1) | rows failed: $(grep -E '^FAIL' out/betagate-$label.stdout | sed -E 's/^FAIL ([^:]*):.*/\1/' | tr '\n' ' ')" | tee -a $S; }
run green-1
run green-2
run red-stub        BETAGATE_SO=$B/betagate_bgstub.so
run red-nocaps      BETAGATE_SO=$B/betagate_bgnocaps.so
run red-nopermit    BETAGATE_SO=$B/betagate_bgnopermit.so
run red-noauth      BETAGATE_SO=$B/betagate_bgnoauth.so
run red-norenounce  BETAGATE_SO=$B/betagate_bgnorenounce.so
run red-nosig       BETAGATE_SO=$B/betagate_bgnosig.so
run red-launcher-nopin GATE_LAUNCHER_SO=$B/betagate_gatelauncherv3nopin.so
