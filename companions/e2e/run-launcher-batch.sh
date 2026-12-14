#!/bin/bash
# Launcher v5 evidence batch (council lean-launcher-r1 fixes): fail-first on the v3 ELF 72a4a31a, GREEN x2, one RED per fix mutant,
# BetaGate hook GREEN x2 + no-pin RED, FeedRelay class GREEN x2. Sequential, own ports. Usage: ./run-launcher-batch.sh [summary-file]
cd "$(dirname "$0")"; B=$(cd ..; pwd)/build; S=${1:-out/launcher-v5-summary.txt}; : > $S
V3=${V3_SO:-$HOME/leanmig/lanes/lean-launcher-fix/elf/launcher_v3_72a4a31a.so}
BG=${BG_SO:-$HOME/leanmig/lanes/lean-launcher-fix/elf/percolator_betagate.so}; FR=${FR_SO:-$HOME/leanmig/lanes/lean-launcher-fix/elf/percolator_feed_relay.so}
row() { label=$1; out=$2; rc=$3; echo "$label: exit $rc | $(grep -E 'E2E: [0-9]+ ok' $out | tail -1) | elf $4 | rows failed: $(grep -E '^FAIL' $out | sed -E 's/^FAIL ([^:]*):.*/\1/' | tr '\n' ' ')" | tee -a $S; }
L() { label=$1 so=$2; RPC_PORT=18979 LAUNCHER_SO=$so ./e2e-launcher.sh $label > out/$label.stdout 2>&1; row $label out/$label.stdout $? "$(shasum -a 256 $so | cut -c1-16)"; }
G() { label=$1 so=$2; RPC_PORT=19089 LAUNCHER_V=5 BETAGATE_SO=$BG GATE_LAUNCHER_SO=$so ./e2e-betagate.sh $label > out/betagate-$label.stdout 2>&1; row betagate-$label out/betagate-$label.stdout $? "$(shasum -a 256 $so | cut -c1-16)"; }
R() { label=$1 so=$2; RPC_PORT=19279 LAUNCHER_SO=$so FEED_RELAY_SO=$FR TEST=launcher-relay-e2e.ts ./e2e-feedrelay.sh $label > out/$label.stdout 2>&1; row $label out/$label.stdout $? "$(shasum -a 256 $so | cut -c1-16)"; }
L lf-red-v3 $V3
L lf-green-1 $B/percolator_launcher.so
L lf-green-2 $B/percolator_launcher.so
for m in noinitauth nobindauth novaultterms noescrow nooraclepin stub noskip nobufpin nolppin; do L lf-red-$m $B/launcher_$m.so; done
[ -n "${SKIP_GR:-}" ] || {
G lf-v5-green-1 $B/percolator_launcher.so
G lf-v5-green-2 $B/percolator_launcher.so
G lf-v5-red-nogatepin $B/launcher_nogatepin.so
R lf-lr-green-1 $B/percolator_launcher.so
R lf-lr-green-2 $B/percolator_launcher.so
}
echo "batch done $(date -u +%FT%TZ)" | tee -a $S
