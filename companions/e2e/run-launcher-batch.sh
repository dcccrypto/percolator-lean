#!/bin/bash
# Launcher v7 evidence batch (council lean-launcher-r3): r3 findings e2e RED on the r3-reviewed v6 ELF 803e4ea9 and GREEN x2 on v7,
# main e2e GREEN x2 on v7, one RED run per mutant on the suite that covers its fix site, BetaGate hook GREEN x2 + no-pin RED,
# FeedRelay class GREEN x2 + RED on v6 and the relay mutants. Main/findings runs go 3 at a time (own ports, TPU port 0);
# betagate/relay runs are sequential (their scripts bind the default TPU port). Usage: ./run-launcher-batch.sh [summary-file]
cd "$(dirname "$0")"; B=$(cd ..; pwd)/build; S=${1:-out/launcher-v7-summary.txt}; : > $S
V6=${V6_SO:-$HOME/leanmig/lanes/lean-launcher-fix3/launcher_v6_803e4ea9.so}; LSO=${LSO:-$B/percolator_launcher_v7.so}
BG=${BG_SO:-$HOME/leanmig/lanes/lean-launcher-fix/elf/percolator_betagate.so}; FR=${FR_SO:-$HOME/leanmig/lanes/lean-launcher-fix3/elf/feed_relay_fix2_e7b17f4c.so}  # FeedRelay fix round 2 (current build)
P=${PAR:-4}   # counts the betagate/relay chain as one job
row() { label=$1; out=$2; rc=$3; echo "$label: exit $rc | $(grep -E 'E2E: [0-9]+ ok' $out | tail -1) | elf $4 | rows failed: $(grep -E '^FAIL' $out | sed -E 's/^FAIL ([^:]*):.*/\1/' | tr '\n' ' ')" | tee -a $S; }
rm -rf out/.lk-*; pool() { while [ $(jobs -rp | wc -l) -ge $P ]; do sleep 5; done; }
# a free simnet port: a lock dir per port, released when the run ends
grab() { while :; do for pt in 18969 18979 18989 18999; do mkdir out/.lk-$pt 2>/dev/null && { echo $pt; return; }; done; sleep 5; done; }
# L = main suite, F = r3 findings suite (LAUNCHER_V=6 for the v6 ABI); both background, P at a time
L() { label=$1 so=$2; pool; pt=$(grab); ( RPC_PORT=$pt LAUNCHER_SO=$so ./e2e-launcher.sh $label > out/$label.stdout 2>&1; rc=$?; rmdir out/.lk-$pt; row $label out/$label.stdout $rc "$(shasum -a 256 $so | cut -c1-16)" ) & sleep 3; }
F() { label=$1 so=$2 v=${3:-7}; pool; pt=$(grab); ( RPC_PORT=$pt LAUNCHER_V=$v TEST=launcher-findings3-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label > out/$label.stdout 2>&1; rc=$?; rmdir out/.lk-$pt; row $label out/$label.stdout $rc "$(shasum -a 256 $so | cut -c1-16)" ) & sleep 3; }
G() { label=$1 so=$2; RPC_PORT=19089 LAUNCHER_V=7 BETAGATE_SO=$BG GATE_LAUNCHER_SO=$so ./e2e-betagate.sh $label > out/betagate-$label.stdout 2>&1; row betagate-$label out/betagate-$label.stdout $? "$(shasum -a 256 $so | cut -c1-16)"; }
R() { label=$1 so=$2 v=${3:-7}; RPC_PORT=19279 LAUNCHER_V=$v LAUNCHER_SO=$so FEED_RELAY_SO=$FR TEST=launcher-relay-e2e.ts ./e2e-feedrelay.sh $label > out/$label.stdout 2>&1; row $label out/$label.stdout $? "$(shasum -a 256 $so | cut -c1-16)"; }
m7() { echo $B/launcher7_$1.so; }
[ -n "${SKIP_GR:-}" ] || ( # sequential chain next to the pool
G lf7-gate-green-1 $LSO
G lf7-gate-green-2 $LSO
G lf7-gate-red-nogatepin $(m7 nogatepin)
R lf7-lr-green-1 $LSO
R lf7-lr-green-2 $LSO
R lf7-lr-red-v6 $V6 6
for m in norelayterms nostalebound norelayregistry nostalehalf; do R lf7-lr-red-$m $(m7 $m); done
) &
GR=$!
[ -n "${SKIP_BASE:-}" ] || {
F lf7-f3-red-v6 $V6 6
F lf7-f3-green-1 $LSO
F lf7-f3-green-2 $LSO
L lf7-green-1 $LSO
L lf7-green-2 $LSO
}
for m in ${FMUT:-noregistry nopushpda nomarkterms nofundstep nodeadshares nodripcap noterminallive}; do F lf7-f3-red-$m $(m7 $m); done
for m in ${LMUT:-stub noskip nobufpin nolppin noinitauth nobindauth noescrow nooraclepin nolockupfloor noexeccheck novaultcap novaultlockup noquotepin nofidpin nolegtype nooracleterms nolivebind nolivedist novaultpin nodrip noversion noterminallp nodripfloor noregistry nopushpda noctldrift noretire nostillvalid nodripcap nodripsteps}; do L lf7-red-$m $(m7 $m); done
wait
echo "batch done $(date -u +%FT%TZ)" | tee -a $S
