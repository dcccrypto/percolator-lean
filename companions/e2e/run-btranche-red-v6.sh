#!/bin/bash
# RED runs of the v6 one-check mutants (make-variants-btranche-v6.sh), each on the test + row family that names it, 4 at a time on
# ports 20030+ (launcher v7 head pin). A mutant counts as RED only if the named row FAILs.
# Usage: ./run-btranche-red-v5.sh <suffix> [mutant...]   Summary: out/btranche-red-v6-<suffix>.txt
cd "$(dirname "$0")"; C=$(cd .. && pwd); B=$HOME/leanmig/src/percolator-lean-a653dcf/build; SUF=$1; shift
LSO=$C/build/percolator_launcher_v7.so
EXTRA="fakelauncher=$LSO fakeim=$B/insurance_module.so"
# mutant:test:families:row-that-must-fail (m = btranche-e2e.ts, f3/f4/f5 = findings3/4/5)
ALL="nolock:f4:r4-2:r4-2.locked-with-staker nolegs:m:-:K2.junior-withdraw-open-refused wdfinal:f3:v4W:v4W.junior-locked-in-winddown
nocushion:f4:r4-5:r4-5.cut-keeps-cushion initstrict:f4:r4-1:r4-1.strict-init-refused strictgate:f4:r4-1:r4-1.exit-with-griefer-leg
nonotice:f4:r4-5:r4-5.instant-cut-refused freenonotice:f5:r5-1:r5-1.no-release-ahead-of-first-deposit
notice1x:f5:r5-2:r5-2.late-request-out-first nonoticeexp:f5:r5-2:r5-2.notice-expires len17:f5:r5-1:r5-1.legacy-17b-refused depwindow:f5:r5-1:r5-1.no-deposit-in-release-window
nofree:f4:r4-2:r4-2.free-without-staker nokept:f4:r4-5:r4-5.deposit-vs-kept nominjunior:f5:r5-1:r5-1.notice-race-refused
jcfloor:f4:r4-7:r4-7.jclaim-ceil nodeadsweep:f4:r4-7:r4-7.dead-shares-to-junior
noexpiry:f3:r1-2:r1-2.held-senior-ticket-cannot-fire nodeficit:f3:r1-3:r1-3.newcomer-cannot-capture-restoration
noprogpin:f3:r1-4:r1-4.cfg-over-fake-im-and-launcher-refused nocanon:f3:r1-4:r1-4.pins-singleton
noclaimcap:f3:r1-3:r1-3.restoration-while-pending-reaches-leaver"
SPECS=""; for s in $ALL; do v=${s%%:*}; if [ $# = 0 ] || [[ " $* " == *" $v "* ]]; then SPECS="$SPECS $s"; fi; done
tn() { case $1 in m) echo btranche-e2e;; f3) echo btranche-findings3-e2e;; f4) echo btranche-findings4-e2e;; f5) echo btranche-findings5-e2e;; esac; }
i=0
for s in $SPECS; do IFS=: read v t fam row <<< "$s"; T=$(tn $t).ts; F=$([ $fam = - ] || echo $fam)
  ( LAUNCHER_SO=$LSO RPC_PORT=$((20030 + 10 * (i % 4))) BT_ABI=6 TEST=$T F3_ONLY=$F F4_ONLY=$F F5_ONLY=$F BT_EXTRA="$EXTRA" \
    BTRANCHE_SO=$C/build/btranche6_$v.so ./e2e-btranche.sh red6-$v-$SUF > out/btranche-red6-$v-$SUF.stdout 2>&1 ) &
  i=$((i + 1)); if [ $((i % 4)) = 0 ]; then wait; fi
done; wait
S=out/btranche-red-v6-$SUF.txt; : > $S
for s in $SPECS; do IFS=: read v t fam row <<< "$s"; f=out/btranche-red6-$v-$SUF/03-$(tn $t).txt
  hit=$(grep -c "^FAIL $row:" $f 2>/dev/null); verdict=$([ "${hit:-0}" -gt 0 ] && echo RED || echo NOT-RED)
  echo "== $verdict $v $(shasum -a 256 $C/build/btranche6_$v.so | cut -c1-16) $(tn $t) target $row | $(grep -hE 'E2E.*(ok|fatal)' $f 2>/dev/null | tail -1)" >> $S
  grep -h "^FAIL\|^FATAL" $f 2>/dev/null | cut -c1-260 | sed 's/^/    /' >> $S; done
cat $S
