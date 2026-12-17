#!/bin/bash
# RED runs of the v4 one-check mutants (make-variants-btranche-v4.sh), each on the test + row family that names it, 4 at a time on
# ports 19750+. Usage: ./run-btranche-red-v4.sh <suffix>   Summary: out/btranche-red-v4-<suffix>.txt
cd "$(dirname "$0")"; C=$(cd .. && pwd); B=$HOME/leanmig/src/percolator-lean-a653dcf/build; SUF=$1
EXTRA="fakelauncher=$C/build/percolator_launcher.so fakeim=$B/insurance_module.so"
# mutant:test:families
SPECS="nolock:f3:r1-1,r2-1R2 nolegs:m:- wdfinal:f3:v4W nocushion:m:- nostrict:f3:r2-1A noexpiry:f3:r1-2 nodeficit:f3:r1-3 noprogpin:f3:r1-4 nocanon:f3:r1-4 noclaimcap:f3:r1-3"
i=0
for s in $SPECS; do v=${s%%:*}; r=${s#*:}; t=${r%%:*}; fam=${r#*:}
  T=$([ $t = m ] && echo btranche-e2e.ts || echo btranche-findings3-e2e.ts)
  ( RPC_PORT=$((19750 + 10 * i)) BT_ABI=4 TEST=$T F3_ONLY=$([ $fam = - ] || echo $fam) BT_EXTRA="$EXTRA" BTRANCHE_SO=$C/build/btranche4_$v.so ./e2e-btranche.sh red4-$v-$SUF > out/btranche-red4-$v-$SUF.stdout 2>&1 ) &
  i=$((i + 1)); if [ $((i % 4)) = 0 ]; then wait; fi
done; wait
S=out/btranche-red-v4-$SUF.txt; : > $S
for s in $SPECS; do v=${s%%:*}; r=${s#*:}; t=${r%%:*}; T=$([ $t = m ] && echo btranche-e2e || echo btranche-findings3-e2e)
  f=out/btranche-red4-$v-$SUF/03-$T.txt
  echo "== $v $(shasum -a 256 $C/build/btranche4_$v.so | cut -c1-16) $T | $(grep -hE 'E2E.*(ok|fatal)' $f 2>/dev/null | tail -1)" >> $S
  grep -h "^FAIL" $f 2>/dev/null | cut -c1-260 | sed 's/^/    /' >> $S; done
cat $S
