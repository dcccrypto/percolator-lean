#!/bin/bash
# Launcher v8 evidence batch (council lean-launcher-r4): r4 findings e2e (real Pyth devnet push-feed bytes) RED on the r4-reviewed v7 ELF
# 25030cc4 and GREEN x2 on v8; main e2e GREEN x2 on v8; r3 findings e2e GREEN x2 on v8; one RED run per mutant on the suite that covers
# its fix site; BetaGate hook GREEN x2 + no-pin RED; FeedRelay class (fr3 suite, relay ELF 567306a9) GREEN x2 + RED on v7 and the relay
# mutants. All runs use their own simnet port with TPU port 0, P at a time. Usage: ./run-launcher-batch.sh [summary-file]
cd "$(dirname "$0")"; B=$(cd ..; pwd)/build; S=${1:-out/launcher-v8-summary.txt}; : > $S
LANE=$HOME/leanmig/lanes/lean-launcher-fix4
V7=${V7_SO:-$LANE/launcher_v7_25030cc4.so}; LSO=${LSO:-$B/percolator_launcher_v8.so}
BG=${BG_SO:-$HOME/leanmig/lanes/lean-launcher-fix/elf/percolator_betagate.so}; FR=${FR_SO:-$LANE/feed_relay_567306a9.so}  # FeedRelay fix3 (d4f6b29)
P=${PAR:-4}
row() { label=$1; out=$2; rc=$3; echo "$label: exit $rc | $(grep -E 'E2E: [0-9]+ ok|RELAY.*: [0-9]+ ok|: [0-9]+ ok / [0-9]+ failed' $out | tail -1) | elf $4 | rows failed: $(grep -E '^FAIL' $out | sed -E 's/^FAIL ([^:]*):.*/\1/' | tr '\n' ' ')" | tee -a $S; }
rm -rf out/.lk-*; pool() { while [ $(jobs -rp | wc -l) -ge $P ]; do sleep 5; done; }
# a free simnet port: a lock dir per port, released when the run ends
grab() { while :; do for pt in 18969 18979 18989 18999 19009 19019; do mkdir out/.lk-$pt 2>/dev/null && { echo $pt; return; }; done; sleep 5; done; }
sha() { shasum -a 256 $1 | cut -c1-16; }
# run LABEL SO V KIND: KIND L = main suite, F3 = r3 findings, F4 = r4 findings, R = relay (fr3), G = BetaGate hook
run() { label=$1 so=$2 v=$3 kind=$4; pool; pt=$(grab); (
  case $kind in
    L)  RPC_PORT=$pt LAUNCHER_V=$v LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    F3) RPC_PORT=$pt LAUNCHER_V=$v TEST=launcher-findings3-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    F4) RPC_PORT=$pt LAUNCHER_V=$v TEST=launcher-findings4-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    R)  RPC_PORT=$pt LAUNCHER_V=$v LAUNCHER_SO=$so FEED_RELAY_SO=$FR TEST=launcher-relay-e2e.fr3.ts ./e2e-feedrelay.sh $label ;;
    G)  RPC_PORT=$pt LAUNCHER_V=$v BETAGATE_SO=$BG GATE_LAUNCHER_SO=$so ./e2e-betagate.sh $label ;;
  esac > out/$label.stdout 2>&1; rc=$?; rmdir out/.lk-$pt; row $label out/$label.stdout $rc "$(sha $so)" ) & sleep 3; }
m8() { echo $B/launcher8_$1.so; }
[ -n "${SKIP_BASE:-}" ] || {
run lf8-f4-red-v7 $V7 7 F4
run lf8-lr-red-v7 $V7 7 R
for i in 1 2; do run lf8-f4-green-$i $LSO 8 F4; run lf8-green-$i $LSO 8 L; run lf8-f3-green-$i $LSO 8 F3; run lf8-lr-green-$i $LSO 8 R; run lf8-gate-green-$i $LSO 8 G; done
}
[ -n "${SKIP_MUT:-}" ] || {
run lf8-gate-red-nogatepin $(m8 nogatepin) 8 G
for m in ${RMUT:-norelayterms nostalebound norelayregistry nostalehalf norelaysync}; do run lf8-lr-red-$m $(m8 $m) 8 R; done
for m in ${F4MUT:-nomarksync noewmasync nopinnablereg norefreshauth nolivebind nolivedist nolegconf noctldrift}; do run lf8-f4-red-$m $(m8 $m) 8 F4; done
for m in ${F3MUT:-noregistry nopushpda nomarkterms nofundstep nodeadshares nodripcap noterminallive}; do run lf8-f3-red-$m $(m8 $m) 8 F3; done
for m in ${LMUT:-stub noskip nobufpin nolppin noinitauth nobindauth noescrow nooraclepin nolockupfloor noexeccheck novaultcap novaultlockup noquotepin nofidpin nolegtype nooracleterms nolivebind nolivedist novaultpin nodrip noversion noterminallp nodripfloor noregistry nopushpda noretire nostillvalid nodripcap nodripsteps nopinnableleg}; do run lf8-red-$m $(m8 $m) 8 L; done
}
wait
echo "batch done $(date -u +%FT%TZ)" | tee -a $S
