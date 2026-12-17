#!/bin/bash
# ABI v5 evidence runs (lane lean-custody-fix4, council lean-custody-r4): for ONE custody ELF, the main e2e, r1 findings, r2 findings2,
# r3 findings3 and r4 findings4 suites in parallel (ports 19579 / 19589 / 19599 / 19609 / 19619), and a MUTANT sweep.
# findings4 deploys the test-only CPI relay (e2e/relay, build/cpi_relay.so) as RELAY_ID (the "seller wrapper").
# Usage: ./run-custody-v5.sh green LABEL        # new ELF build/position_custody.so, 5 suites
#        ./run-custody-v5.sh reviewed LABEL     # findings4 on the reviewed ELF 9c4fe940 with the reviewed v4 client (CUSTODY_ABI=4): RED
#        ./run-custody-v5.sh one MUTANT         # one mutant ELF build/custody_MUTANT.so, 5 suites -> out/custody-v5-red-summary.txt
#        ./run-custody-v5.sh mutants [LIST]     # every mutant in MUTANTS below (or LIST)
PB=${PORTBASE:-19579}  # suites use PB, PB+10 .. PB+40
cd "$(dirname "$0")"; C=$HOME/leanmig/companions; B=$HOME/leanmig/src/percolator-lean-a653dcf/build
EXTRA="evil=$B/evil_matcher.so fakecore=$B/percolator.so"; RELAY="relay=$C/build/cpi_relay.so"
MUTANTS="noholder nolock nopda nopflbind noxferclear nofreeze nopin noupgauth nodestsigner nodestownerkey noinitcanon noopencanon nocfgchecks nofreshdelegate nofreshcloseauth noclosetok noclosethaw nosnapshot nosnaplen nodeadline nolastix notoplevel nolegmkt nostatus novaluebound"
line() { # LABEL
  local l=$1
  echo "main: $(grep -h 'CUSTODY E2E:' out/custody-v5-$l/03-custody-e2e.txt 2>/dev/null | tail -1 | cut -c1-80) | findings: $(grep -h 'FINDINGS E2E' out/custody-v5-find-$l/03-custody-findings-e2e.txt 2>/dev/null | tail -1) | findings2: $(grep -h 'FINDINGS2 E2E' out/custody-v5-find2-$l/03-custody-findings2-e2e.txt 2>/dev/null | tail -1) | findings3: $(grep -h 'FINDINGS3 E2E' out/custody-v5-find3-$l/03-custody-findings3-e2e.txt 2>/dev/null | tail -1) | findings4: $(grep -h 'FINDINGS4 E2E' out/custody-v5-find4-$l/03-custody-findings4-e2e.txt 2>/dev/null | tail -1)"
}
suites() { # SO LABEL
  local so=$1 l=$2
  ( RPC_PORT=$((PB+0)) CUSTODY_SO=$so ./e2e-custody.sh v5-$l > /dev/null 2>&1 ) &
  ( RPC_PORT=$((PB+10)) CUSTODY_ABI=2 TEST=custody-findings-e2e.ts EXTRA_PROGRAMS="$EXTRA" CUSTODY_SO=$so ./e2e-custody.sh v5-find-$l > /dev/null 2>&1 ) &
  ( RPC_PORT=$((PB+20)) CUSTODY_ABI=5 TEST=custody-findings2-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v5-find2-$l > /dev/null 2>&1 ) &
  ( RPC_PORT=$((PB+30)) CUSTODY_ABI=5 TEST=custody-findings3-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v5-find3-$l > /dev/null 2>&1 ) &
  ( RPC_PORT=$((PB+40)) CUSTODY_ABI=5 TEST=custody-findings4-e2e.ts EXTRA_PROGRAMS="$RELAY" CUSTODY_SO=$so ./e2e-custody.sh v5-find4-$l > /dev/null 2>&1 ) &
  wait
  line $l
}
fails() { grep -h "^FAIL\|^FATAL" out/custody-v5-$1/03-custody-e2e.txt out/custody-v5-find-$1/03-custody-findings-e2e.txt out/custody-v5-find2-$1/03-custody-findings2-e2e.txt out/custody-v5-find3-$1/03-custody-findings3-e2e.txt out/custody-v5-find4-$1/03-custody-findings4-e2e.txt 2>/dev/null | cut -c1-140 | sed 's/^/    /'; }
case "$1" in
  green) so=$C/build/position_custody.so; echo "$2 $(shasum -a 256 $so | cut -c1-16) | $(suites $so $2)" | tee -a out/custody-v5-green-summary.txt; fails $2 ;;
  reviewed) so=$C/build/position_custody_9c4fe940.so
    ( RPC_PORT=$((PB+40)) CUSTODY_ABI=4 TEST=custody-findings4-e2e.ts EXTRA_PROGRAMS="$RELAY" CUSTODY_SO=$so ./e2e-custody.sh v5-find4-$2 > /dev/null 2>&1 )
    echo "$2 $(shasum -a 256 $so | cut -c1-16) | findings4 (ABI 4): $(grep -h 'FINDINGS4 E2E' out/custody-v5-find4-$2/03-custody-findings4-e2e.txt | tail -1)" | tee -a out/custody-v5-reviewed-summary.txt
    grep -h "^FAIL\|^ok" out/custody-v5-find4-$2/03-custody-findings4-e2e.txt | cut -c1-260 ;;
  f4) so=${3:-$C/build/position_custody.so}  # findings4 only (dev loop)
    ( RPC_PORT=${F4PORT:-19619} CUSTODY_ABI=${4:-5} TEST=custody-findings4-e2e.ts EXTRA_PROGRAMS="$RELAY" CUSTODY_SO=$so ./e2e-custody.sh v5-find4-$2 > /dev/null 2>&1 )
    grep -h "^FAIL\|^ok\|FINDINGS4\|FATAL" out/custody-v5-find4-$2/03-custody-findings4-e2e.txt | cut -c1-300 ;;
  one) v=$2; so=$C/build/custody_$v.so; r=$(suites $so red-$v); echo "$v $(shasum -a 256 $so | cut -c1-16) | $r" | tee -a out/custody-v5-red-summary.txt; fails red-$v | tee -a out/custody-v5-red-summary.txt ;;
  mutants) for v in ${2:-$MUTANTS}; do "$0" one $v; done ;;
esac
