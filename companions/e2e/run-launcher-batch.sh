#!/bin/bash
# Launcher v6 evidence batch (council lean-launcher-r2 + FeedRelay r1 #3): fail-first on the v5 ELF 39ac0ca2, GREEN x2 on v6,
# one RED per mutant, BetaGate hook GREEN x2 + no-pin RED, FeedRelay class GREEN x2 + RED on v5 and the relay-term mutants.
# Sequential, own ports. Usage: ./run-launcher-batch.sh [summary-file]   (LSO = the v6 ELF under test)
cd "$(dirname "$0")"; B=$(cd ..; pwd)/build; S=${1:-out/launcher-v6-summary.txt}; : > $S
V5=${V5_SO:-$HOME/leanmig/lanes/lean-launcher-fix2/elf/launcher_v5_39ac0ca2.so}; LSO=${LSO:-$B/percolator_launcher_v6.so}
BG=${BG_SO:-$HOME/leanmig/lanes/lean-launcher-fix/elf/percolator_betagate.so}; FR=${FR_SO:-$HOME/leanmig/lanes/lean-launcher-fix2/elf/feed_relay_r1_8eb83fd0.so}
row() { label=$1; out=$2; rc=$3; echo "$label: exit $rc | $(grep -E 'E2E: [0-9]+ ok' $out | tail -1) | elf $4 | rows failed: $(grep -E '^FAIL' $out | sed -E 's/^FAIL ([^:]*):.*/\1/' | tr '\n' ' ')" | tee -a $S; }
L() { label=$1 so=$2; RPC_PORT=18979 LAUNCHER_SO=$so ./e2e-launcher.sh $label > out/$label.stdout 2>&1; row $label out/$label.stdout $? "$(shasum -a 256 $so | cut -c1-16)"; }
G() { label=$1 so=$2; RPC_PORT=19089 LAUNCHER_V=6 BETAGATE_SO=$BG GATE_LAUNCHER_SO=$so ./e2e-betagate.sh $label > out/betagate-$label.stdout 2>&1; row betagate-$label out/betagate-$label.stdout $? "$(shasum -a 256 $so | cut -c1-16)"; }
R() { label=$1 so=$2; RPC_PORT=19279 LAUNCHER_SO=$so FEED_RELAY_SO=$FR TEST=launcher-relay-e2e.ts ./e2e-feedrelay.sh $label > out/$label.stdout 2>&1; row $label out/$label.stdout $? "$(shasum -a 256 $so | cut -c1-16)"; }
[ -n "${SKIP_BASE:-}" ] || {
L lf6-red-v5 $V5
L lf6-green-1 $LSO
L lf6-green-2 $LSO
}
for m in ${LMUT:-stub noskip nobufpin nolppin noinitauth nobindauth noescrow nooraclepin nolockupfloor noexeccheck novaultcap novaultlockup noquotepin nofidpin nolegtype nooracleterms nolivebind nolivedist novaultpin nodrip noversion noterminallp nodripfloor}; do m=$(echo $m | tr A-Z a-z); L lf6-red-$m $B/launcher_$m.so; done
[ -n "${SKIP_GR:-}" ] || {
G lf6-gate-green-1 $LSO
G lf6-gate-green-2 $LSO
G lf6-gate-red-nogatepin $B/launcher_nogatepin.so
R lf6-lr-green-1 $LSO
R lf6-lr-green-2 $LSO
R lf6-lr-red-v5 $V5
for m in norelayterms nostalebound; do R lf6-lr-red-$m $B/launcher_$m.so; done
}
echo "batch done $(date -u +%FT%TZ)" | tee -a $S
