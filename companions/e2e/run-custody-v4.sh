#!/bin/bash
# ABI v4 evidence runs (lane lean-custody-fix3, council lean-custody-r3): for ONE custody ELF, the main e2e, r1 findings, r2 findings2 and
# r3 findings3 suites in parallel (ports 19579 / 19589 / 19599 / 19609), and a MUTANT sweep. Summary lines are appended to OUT summary files.
# Usage: ./run-custody-v4.sh green LABEL        # new ELF build/position_custody.so, 4 suites
#        ./run-custody-v4.sh reviewed LABEL     # findings3 on the reviewed ELF 6ed5f4dc with the reviewed v3 client (CUSTODY_ABI=3): RED
#        ./run-custody-v4.sh one MUTANT         # one mutant ELF build/custody_MUTANT.so, 4 suites -> out/custody-v4-red-summary.txt
#        ./run-custody-v4.sh mutants            # every mutant in MUTANTS below
cd "$(dirname "$0")"; C=$HOME/leanmig/companions; B=$HOME/leanmig/src/percolator-lean-d8dee78/build
EXTRA="evil=$B/evil_matcher.so fakecore=$B/percolator.so"
MUTANTS="noholder nolock nopda nopflbind noxferclear nofreeze nopin noupgauth nodestsigner nodestownerkey noinitcanon noopencanon nocfgchecks nofreshdelegate nofreshcloseauth noclosetok noclosethaw nosnapshot nosnaplen nodeadline nolastix"
line() { # LABEL
  local l=$1
  echo "main: $(grep -h 'CUSTODY E2E:' out/custody-v4-$l/03-custody-e2e.txt 2>/dev/null | tail -1 | cut -c1-80) | findings: $(grep -h 'FINDINGS E2E' out/custody-v4-find-$l/03-custody-findings-e2e.txt 2>/dev/null | tail -1) | findings2: $(grep -h 'FINDINGS2 E2E' out/custody-v4-find2-$l/03-custody-findings2-e2e.txt 2>/dev/null | tail -1) | findings3: $(grep -h 'FINDINGS3 E2E' out/custody-v4-find3-$l/03-custody-findings3-e2e.txt 2>/dev/null | tail -1)"
}
suites() { # SO LABEL
  local so=$1 l=$2
  ( RPC_PORT=19579 CUSTODY_SO=$so ./e2e-custody.sh v4-$l > /dev/null 2>&1 ) &
  ( RPC_PORT=19589 CUSTODY_ABI=2 TEST=custody-findings-e2e.ts EXTRA_PROGRAMS="$EXTRA" CUSTODY_SO=$so ./e2e-custody.sh v4-find-$l > /dev/null 2>&1 ) &
  ( RPC_PORT=19599 CUSTODY_ABI=4 TEST=custody-findings2-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v4-find2-$l > /dev/null 2>&1 ) &
  ( RPC_PORT=19609 CUSTODY_ABI=4 TEST=custody-findings3-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v4-find3-$l > /dev/null 2>&1 ) &
  wait
  line $l
}
fails() { grep -h "^FAIL\|^FATAL" out/custody-v4-$1/03-custody-e2e.txt out/custody-v4-find-$1/03-custody-findings-e2e.txt out/custody-v4-find2-$1/03-custody-findings2-e2e.txt out/custody-v4-find3-$1/03-custody-findings3-e2e.txt 2>/dev/null | cut -c1-120 | sed 's/^/    /'; }
case "$1" in
  green) so=$C/build/position_custody.so; echo "$2 $(shasum -a 256 $so | cut -c1-16) | $(suites $so $2)" | tee -a out/custody-v4-green-summary.txt; fails $2 ;;
  reviewed) so=$C/build/position_custody_6ed5f4dc.so
    ( RPC_PORT=19609 CUSTODY_ABI=3 TEST=custody-findings3-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v4-find3-$2 > /dev/null 2>&1 )
    echo "$2 $(shasum -a 256 $so | cut -c1-16) | findings3 (ABI 3): $(grep -h 'FINDINGS3 E2E' out/custody-v4-find3-$2/03-custody-findings3-e2e.txt | tail -1)" | tee -a out/custody-v4-reviewed-summary.txt
    grep -h "^FAIL\|^ok" out/custody-v4-find3-$2/03-custody-findings3-e2e.txt | cut -c1-170 ;;
  one) v=$2; so=$C/build/custody_$v.so; r=$(suites $so red-$v); echo "$v $(shasum -a 256 $so | cut -c1-16) | $r" | tee -a out/custody-v4-red-summary.txt; fails red-$v | tee -a out/custody-v4-red-summary.txt ;;
  mutants) for v in ${2:-$MUTANTS}; do "$0" one $v; done ;;
esac
