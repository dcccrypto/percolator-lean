#!/bin/bash
# Launcher v10 evidence batch (council lean-launcher-r6): r6 findings e2e (F6) RED on the r6-reviewed v9 ELF 462da63d (v9 client) and GREEN x2
# on v10; relay class (R, fr3 suite + the SHIPPED relay ELF 847c3a8d, r6 LOW #6) RED on v9 (RB9 / RB10 / RH1) and GREEN x2; r5 findings (F5),
# r4 findings (F4, real Pyth devnet push-feed bytes), main (L), r3 findings (F3), BetaGate hook (G) and the long-run funding / liveness run
# (FL, SLOTS every-slot cranks x 5 markets) GREEN x2 on v10; one RED run per mutant on the suite(s) that cover its fix site.
# All runs use their own simnet port with TPU port 0, P at a time. Usage: ./run-launcher-batch.sh [summary-file]
cd "$(dirname "$0")"; B=$(cd ..; pwd)/build; S=${1:-out/launcher-v10-summary.txt}; : > $S
L6=$HOME/leanmig/lanes/lean-launcher-fix6
V9=${V9_SO:-$L6/launcher_v9_462da63d.so}; LSO=${LSO:-$B/percolator_launcher_v10.so}
BG=${BG_SO:-$HOME/leanmig/lanes/lean-launcher-fix/elf/percolator_betagate.so}; FR=${FR_SO:-$L6/feed_relay_847c3a8d.so}  # FeedRelay fix4 (shipped, 0f99d47)
P=${PAR:-4}; PFX=${PFX:-lf10}; FSLOTS=${FSLOTS:-2000}
row() { label=$1; out=$2; rc=$3; echo "$label: exit $rc | $(grep -E 'E2E: [0-9]+ ok|RELAY.*: [0-9]+ ok|: [0-9]+ ok / [0-9]+ failed' $out | tail -1) | elf $4 | rows failed: $(grep -E '^FAIL' $out | sed -E 's/^FAIL ([^:]*):.*/\1/' | tr '\n' ' ')" | tee -a $S; }
[ -n "${KEEP_LK:-}" ] || rm -rf out/.lk-*; pool() { while [ $(jobs -rp | wc -l) -ge $P ]; do sleep 5; done; }
PORTS=${PORTS:-19811 19821 19831 19841 19851 19861 19871 19881}
grab() { while :; do for pt in $PORTS; do mkdir out/.lk-$pt 2>/dev/null && { echo $pt; return; }; done; sleep 5; done; }
sha() { shasum -a 256 $1 | cut -c1-16; }
# run LABEL SO V KIND: KIND L = main suite, F3 / F4 / F5 / F6 = r3 / r4 / r5 / r6 findings, R = relay (fr3), G = BetaGate hook, FL = funding long-run
run() { label=$1 so=$2 v=$3 kind=$4; pool; pt=$(grab); (
  # FRESH_AFTER=file: wait until the ELF is newer than it (a mutant build still running writes the ELFs one by one)
  if [ -n "${FRESH_AFTER:-}" ]; then while ! [ $so -nt $FRESH_AFTER ] && kill -0 ${FRESH_PID:-0} 2>/dev/null; do sleep 20; done; fi
  case $kind in
    L)  RPC_PORT=$pt LAUNCHER_V=$v LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    F3) RPC_PORT=$pt LAUNCHER_V=$v TEST=launcher-findings3-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    F4) RPC_PORT=$pt LAUNCHER_V=$v TEST=launcher-findings4-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    F5) RPC_PORT=$pt LAUNCHER_V=$v TEST=launcher-findings5-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    F6) RPC_PORT=$pt LAUNCHER_V=$v TEST=launcher-findings6-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    FL) RPC_PORT=$pt LAUNCHER_V=$v SLOTS=$FSLOTS TEST=launcher-funding-longrun-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    R)  RPC_PORT=$pt LAUNCHER_V=$v LAUNCHER_SO=$so FEED_RELAY_SO=$FR TEST=launcher-relay-e2e.fr3.ts ./e2e-feedrelay.sh $label ;;
    G)  RPC_PORT=$pt LAUNCHER_V=$v BETAGATE_SO=$BG GATE_LAUNCHER_SO=$so ./e2e-betagate.sh $label ;;
  esac > out/$label.stdout 2>&1; rc=$?; rmdir out/.lk-$pt; row $label out/$label.stdout $rc "$(sha $so)" ) & sleep 3; }
m10() { echo $B/launcher10_$1.so; }
[ -n "${SKIP_BASE:-}" ] || {
run $PFX-f6-red-v9 $V9 9 F6
run $PFX-lr-red-v9 $V9 9 R
for i in 1 2; do run $PFX-fund-green-$i $LSO 10 FL; done
for i in 1 2; do run $PFX-f6-green-$i $LSO 10 F6; run $PFX-f5-green-$i $LSO 10 F5; run $PFX-f4-green-$i $LSO 10 F4; run $PFX-green-$i $LSO 10 L; run $PFX-f3-green-$i $LSO 10 F3; run $PFX-lr-green-$i $LSO 10 R; run $PFX-gate-green-$i $LSO 10 G; done
}
[ -n "${SKIP_MUT:-}" ] || {
for m in ${F6MUT:-noumage noumceiling noumheadroom umagetight noactceiling noactage noresheadroom nospotheadroom noewmaconf noconffloor noageexact noumstatus}; do run $PFX-f6-red-$m $(m10 $m) 10 F6; done
for m in ${R10MUT:-norelayconffloor norelayageexact noumage relayage150 relayagenocap}; do run $PFX-lr-red-$m $(m10 $m) 10 R; done
for m in ${F5MUT:-noresolution nohalfresolution noewmaeq noewmaband noewmareach nostatus nounverifymark noumlive noummkt noumstatus}; do run $PFX-f5-red-$m $(m10 $m) 10 F5; done
for m in ${R9MUT:-norelaypyth noresolution noewmareach}; do run $PFX-lr-red-$m $(m10 $m) 10 R; done
run $PFX-gate-red-nogatepin $(m10 nogatepin) 10 G
for m in ${RMUT:-norelayterms nostalebound norelayregistry nostalehalf norelaysync}; do run $PFX-lr-red-$m $(m10 $m) 10 R; done
for m in ${F4MUT:-nomarksync noewmasync nopinnablereg norefreshauth nolivebind nolivedist nolegconf noctldrift}; do run $PFX-f4-red-$m $(m10 $m) 10 F4; done
for m in ${F3MUT:-noregistry nopushpda nomarkterms nofundstep nodeadshares nodripcap noterminallive}; do run $PFX-f3-red-$m $(m10 $m) 10 F3; done
for m in ${LMUT:-stub noskip nobufpin nolppin noinitauth nobindauth noescrow nooraclepin nolockupfloor noexeccheck novaultcap novaultlockup noquotepin nofidpin nolegtype nooracleterms nolivebind nolivedist novaultpin nodrip noversion noterminallp nodripfloor noregistry nopushpda noretire nostillvalid nodripcap nodripsteps nopinnableleg}; do run $PFX-red-$m $(m10 $m) 10 L; done
}
wait
echo "batch done $(date -u +%FT%TZ)" | tee -a $S
