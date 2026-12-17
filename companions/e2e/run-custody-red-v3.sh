#!/bin/bash
# ABI v3 evidence runs (lane lean-custody-fix2): for ONE custody ELF, the main e2e, the r1 findings e2e and the r2 findings2 e2e in parallel
# (ports 19539 / 19549 / 19559), then a MUTANT sweep over every mutant ELF. Summary: e2e/out/custody-v3-red-summary.txt
# Usage: ./run-custody-red-v3.sh green LABEL            # new ELF, 3 suites
#        ./run-custody-red-v3.sh mutants                # all mutants
#        ./run-custody-red-v3.sh reviewed               # findings2 on the reviewed ELF bacb2828 (ABI 2): RED
cd "$(dirname "$0")"; C=$HOME/leanmig/companions; B=$HOME/leanmig/src/percolator-lean-a653dcf/build
EXTRA="evil=$B/evil_matcher.so fakecore=$B/percolator.so"
suites() { # SO LABEL
  local so=$1 l=$2
  ( RPC_PORT=19539 CUSTODY_SO=$so ./e2e-custody.sh v3-$l > /dev/null 2>&1 ) &
  ( RPC_PORT=19549 CUSTODY_ABI=2 TEST=custody-findings-e2e.ts EXTRA_PROGRAMS="$EXTRA" CUSTODY_SO=$so ./e2e-custody.sh v3-find-$l > /dev/null 2>&1 ) &
  ( RPC_PORT=19559 CUSTODY_ABI=3 TEST=custody-findings2-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v3-find2-$l > /dev/null 2>&1 ) &
  wait
  echo "main: $(grep -h 'CUSTODY E2E:' out/custody-v3-$l/03-custody-e2e.txt 2>/dev/null | tail -1 | cut -c1-80) | findings: $(grep -h 'FINDINGS E2E' out/custody-v3-find-$l/03-custody-findings-e2e.txt 2>/dev/null | tail -1) | findings2: $(grep -h 'FINDINGS2 E2E' out/custody-v3-find2-$l/03-custody-findings2-e2e.txt 2>/dev/null | tail -1)"
}
case "$1" in
  green) suites $C/build/position_custody.so $2 ;;
  reviewed) ( RPC_PORT=19559 CUSTODY_ABI=2 TEST=custody-findings2-e2e.ts CUSTODY_SO=$C/build/position_custody_bacb2828.so ./e2e-custody.sh v3-find2-red-bacb2828 > /dev/null 2>&1 )
    grep -h "FINDINGS2 E2E" out/custody-v3-find2-red-bacb2828/03-custody-findings2-e2e.txt | tail -1; grep -h "^FAIL" out/custody-v3-find2-red-bacb2828/03-custody-findings2-e2e.txt | cut -c1-170 ;;
  one) v=$2; so=$C/build/custody_$v.so; r=$(suites $so red-$v); echo "$v $(shasum -a 256 $so | cut -c1-16) | $r" | tee -a out/custody-v3-red-summary-rerun.txt
    grep -h "^FAIL" out/custody-v3-red-$v/03-custody-e2e.txt out/custody-v3-find-red-$v/03-custody-findings-e2e.txt out/custody-v3-find2-red-$v/03-custody-findings2-e2e.txt 2>/dev/null | cut -c1-110 | sed 's/^/    /' | tee -a out/custody-v3-red-summary-rerun.txt ;;
  mutants) S=out/custody-v3-red-summary.txt; : > $S
    for v in noholder nolock nopda nopflbind noxferclear nofreeze nopin noupgauth noguard nodestsigner nodestownerkey noinitcanon noopencanon nocfgchecks nofreshdeleg noclosetok noclosethaw; do
      so=$C/build/custody_$v.so
      r=$(suites $so red-$v)
      echo "$v $(shasum -a 256 $so | cut -c1-16) | $r" >> $S
      grep -h "^FAIL" out/custody-v3-red-$v/03-custody-e2e.txt out/custody-v3-find-red-$v/03-custody-findings-e2e.txt out/custody-v3-find2-red-$v/03-custody-findings2-e2e.txt 2>/dev/null | cut -c1-110 | sed 's/^/    /' >> $S
    done; cat $S ;;
esac
