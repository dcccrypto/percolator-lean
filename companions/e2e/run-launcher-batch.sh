#!/bin/bash
# Launcher v9 evidence batch (council lean-launcher-r5): r5 findings e2e (F5) RED on the r5-reviewed v8 ELF c2946546 and GREEN x2 on v9;
# r4 findings (F4, real Pyth devnet push-feed bytes), main (L), r3 findings (F3), FeedRelay class (R, fr3 suite + relay ELF 567306a9) and
# BetaGate hook (G) GREEN x2 on v9; relay suite on v8 (RB8 / MR2 RED); findings5 on the exact-EWMA dev build 52600128 (X5 RED); one RED run per mutant on the suite(s) that cover its fix site.
# All runs use their own simnet port with TPU port 0, P at a time. Usage: ./run-launcher-batch.sh [summary-file]
cd "$(dirname "$0")"; B=$(cd ..; pwd)/build; S=${1:-out/launcher-v9-summary.txt}; : > $S
L4=$HOME/leanmig/lanes/lean-launcher-fix4
V8=${V8_SO:-$B/percolator_launcher_v8.so}; LSO=${LSO:-$B/percolator_launcher_v9.so}
BG=${BG_SO:-$HOME/leanmig/lanes/lean-launcher-fix/elf/percolator_betagate.so}; FR=${FR_SO:-$L4/feed_relay_567306a9.so}  # FeedRelay fix3 (d4f6b29)
DEV52=${DEV52_SO:-$HOME/leanmig/lanes/lean-launcher-fix5/launcher_v9dev_52600128.so}
P=${PAR:-4}; PFX=${PFX:-lf9}
row() { label=$1; out=$2; rc=$3; echo "$label: exit $rc | $(grep -E 'E2E: [0-9]+ ok|RELAY.*: [0-9]+ ok|: [0-9]+ ok / [0-9]+ failed' $out | tail -1) | elf $4 | rows failed: $(grep -E '^FAIL' $out | sed -E 's/^FAIL ([^:]*):.*/\1/' | tr '\n' ' ')" | tee -a $S; }
rm -rf out/.lk-*; pool() { while [ $(jobs -rp | wc -l) -ge $P ]; do sleep 5; done; }
grab() { while :; do for pt in 18969 18979 18989 18999 19009 19019 19029 19039; do mkdir out/.lk-$pt 2>/dev/null && { echo $pt; return; }; done; sleep 5; done; }
sha() { shasum -a 256 $1 | cut -c1-16; }
# run LABEL SO V KIND: KIND L = main suite, F3 / F4 / F5 = r3 / r4 / r5 findings, R = relay (fr3), G = BetaGate hook
run() { label=$1 so=$2 v=$3 kind=$4; pool; pt=$(grab); (
  case $kind in
    L)  RPC_PORT=$pt LAUNCHER_V=$v LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    F3) RPC_PORT=$pt LAUNCHER_V=$v TEST=launcher-findings3-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    F4) RPC_PORT=$pt LAUNCHER_V=$v TEST=launcher-findings4-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    F5) RPC_PORT=$pt LAUNCHER_V=$v TEST=launcher-findings5-e2e.ts LAUNCHER_SO=$so ./e2e-launcher.sh $label ;;
    R)  RPC_PORT=$pt LAUNCHER_V=$v LAUNCHER_SO=$so FEED_RELAY_SO=$FR TEST=launcher-relay-e2e.fr3.ts ./e2e-feedrelay.sh $label ;;
    G)  RPC_PORT=$pt LAUNCHER_V=$v BETAGATE_SO=$BG GATE_LAUNCHER_SO=$so ./e2e-betagate.sh $label ;;
  esac > out/$label.stdout 2>&1; rc=$?; rmdir out/.lk-$pt; row $label out/$label.stdout $rc "$(sha $so)" ) & sleep 3; }
m9() { echo $B/launcher9_$1.so; }
[ -n "${SKIP_BASE:-}" ] || {
run $PFX-f5-red-v8 $V8 8 F5
run $PFX-lr-red-v8 $V8 8 R
run $PFX-f5-red-dev52 $DEV52 9 F5   # attacker re-read: exact-EWMA dev build 52600128 (X5 RED)
for i in 1 2; do run $PFX-f5-green-$i $LSO 9 F5; run $PFX-f4-green-$i $LSO 9 F4; run $PFX-green-$i $LSO 9 L; run $PFX-f3-green-$i $LSO 9 F3; run $PFX-lr-green-$i $LSO 9 R; run $PFX-gate-green-$i $LSO 9 G; done
}
[ -n "${SKIP_MUT:-}" ] || {
for m in ${F5MUT:-noresolution nohalfresolution noewmaeq noewmaband noewmareach nostatus nounverifymark noumlive noummkt noumstatus}; do run $PFX-f5-red-$m $(m9 $m) 9 F5; done
for m in ${R9MUT:-norelaypyth noresolution noewmareach}; do run $PFX-lr-red-$m $(m9 $m) 9 R; done
run $PFX-gate-red-nogatepin $(m9 nogatepin) 9 G
for m in ${RMUT:-norelayterms nostalebound norelayregistry nostalehalf norelaysync}; do run $PFX-lr-red-$m $(m9 $m) 9 R; done
for m in ${F4MUT:-nomarksync noewmasync nopinnablereg norefreshauth nolivebind nolivedist nolegconf noctldrift}; do run $PFX-f4-red-$m $(m9 $m) 9 F4; done
for m in ${F3MUT:-noregistry nopushpda nomarkterms nofundstep nodeadshares nodripcap noterminallive}; do run $PFX-f3-red-$m $(m9 $m) 9 F3; done
for m in ${LMUT:-stub noskip nobufpin nolppin noinitauth nobindauth noescrow nooraclepin nolockupfloor noexeccheck novaultcap novaultlockup noquotepin nofidpin nolegtype nooracleterms nolivebind nolivedist novaultpin nodrip noversion noterminallp nodripfloor noregistry nopushpda noretire nostillvalid nodripcap nodripsteps nopinnableleg}; do run $PFX-red-$m $(m9 $m) 9 L; done
}
wait
echo "batch done $(date -u +%FT%TZ)" | tee -a $S
