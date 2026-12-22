#!/bin/bash
# v7 evidence runs (lane lean-custody-fix6, council lean-custody-r6). Op 7 wire format = v6. For ONE custody ELF: the main e2e and the
# findings (r1) .. findings6 (r6) suites in parallel (ports PB .. PB+60, PB default 19800), plus the offline client unit suites.
# findings4 deploys the test-only CPI relay (build/cpi_relay.so) as RELAY_ID (the "seller wrapper").
# Usage: ./run-custody-v7.sh green LABEL        # head ELF build/position_custody.so: 7 suites + unit5 + unit6 -> out/custody-v7-green-summary.txt
#        ./run-custody-v7.sh reviewed LABEL     # findings6 + unit6 on the reviewed ELF dcf1f408 with the reviewed client (legacy/custody-v6.ts): RED
#        ./run-custody-v7.sh one MUTANT         # one mutant ELF build/custody_MUTANT.so, 7 suites -> out/custody-v7-red-summary.txt
#        ./run-custody-v7.sh mutants [LIST]     # every mutant in MUTANTS (or LIST)
#        ./run-custody-v7.sh cmutants [LIST]    # CLIENT mutants (make-client-mutants-custody.sh) on the head ELF -> out/custody-v7-cm-summary.txt
#        ./run-custody-v7.sh f4 LABEL [SO]            # findings4 only (the suite that deploys the sBPF v3 relay)
#        ./run-custody-v7.sh f6 LABEL [SO] [CLIENT]   # findings6 only (dev loop)
#        ./run-custody-v7.sh f7 LABEL                 # findings7 only (lane lean-custody-fix7: Close grief AT1a-AT1d)
#        ./run-custody-v7.sh f8 LABEL                 # findings8 only (lane lean-custody-fix8: RS/ATK8/PT/TR rows the v7.2 claims cite)
#        ./run-custody-v7.sh f9 LABEL [SO]            # findings9 only (lane lean-custody-fix9: LG/GP/W/TR2c/TR4/TR5 rows the v7.3 claims cite)
#        ./run-custody-v7.sh f10 LABEL [SO]           # findings10 only (lane lean-custody-fix11: RZ1, resolution payout)
# Env overrides (r14 #4; defaults = the original values): C = the companions tree whose build/ holds the custody ELF and cpi_relay.so;
# B = the Core build dir that supplies the test-only evil_matcher.so and the decoy percolator.so (the a653dcf build has no evil_matcher.so; the
# d8dee78 build has it, and is also the Core the harness deploys: e2e/env.sh BUILD_DIR); PORTBASE = first port (suites use PORTBASE+0..+110);
# MAXJ = at most that many suites at once (0 = all 11 in parallel, the default).
PB=${PORTBASE:-19800}
cd "$(dirname "$0")"; C=${C:-$HOME/leanmig/companions}; B=${B:-$HOME/leanmig/src/percolator-lean-a653dcf/build}
# findings4 deploys build/cpi_relay.so, a test-only program built as sBPF v3 (relay/build.sh); every suite runs on the full live feature set.
RELAY_SURF_FLAGS="$(../tools/live-svm/features/surfpool-flags.sh ${LIVE_NET:-mainnet})"
thr() { [ "${MAXJ:-0}" -gt 0 ] && while [ "$(jobs -rp | wc -l)" -ge "$MAXJ" ]; do sleep 2; done; true; }
TSX=$(bash -c 'source $HOME/leanmig/e2e/env.sh > /dev/null 2>&1; echo $TSX')
EXTRA="evil=$B/evil_matcher.so fakecore=$B/percolator.so"; RELAY="relay=$C/build/cpi_relay.so"
# client mutants: the r5 seven run on findings5 (e2e); the r6 ones on the offline unit suite (U) or findings6 (E)
CM_F5="nofeecap nopayerdecl cbany anyata nodelegate nomark nobacking"
CM_U6="cbaccts cbtwice ata2 nodesttok nobackflag nounbacked noclamp nosignerflag nsigcap noavailcap nogiftpay nolazyclaim nogiftother noracyflag mP2 mP5 kK1 kLD kPSAT nobufauth noprecflag mR1b mR3 mP6 M12r xSIGNLIM xSIGNPRICE xCAPSLACK xFIRSTBYTE xLIM0 xPRE7BIT"   # r18: the council r17 mutants (mutants.tsv + attacker x*); the rest of the generator runs offline in ci/check-custody-mutants.sh (unit5 + unit6 + fuzz)
CM_F6="nogift"
MUTANTS="nomarkbound markuponly markdownonly giftnovd giftnomm giftnozero giftnolen nogift nosatmul nosatadd noholder nolock nopda nopflbind noxferclear nofreeze nopin noupgauth nodestsigner nodestownerkey noinitcanon noopencanon nocfgchecks nofreshdelegate nofreshcloseauth noclosetok noclosethaw nosnapshot nosnaplen nodeadline nolastix notoplevel nolegmkt nostatus novaluebound firstlegonly perlegmax wrapadd loop7 cursorall"
last() { grep -h "$2" "$1" 2>/dev/null | tail -1; }
line() { # LABEL
  local l=$1 o=out/custody-v7
  echo "main: $(last $o-$l/03-custody-e2e.txt 'CUSTODY E2E:' | cut -c1-80) | findings: $(last $o-find-$l/03-custody-findings-e2e.txt 'FINDINGS E2E') | findings2: $(last $o-find2-$l/03-custody-findings2-e2e.txt 'FINDINGS2 E2E') | findings3: $(last $o-find3-$l/03-custody-findings3-e2e.txt 'FINDINGS3 E2E') | findings4: $(last $o-find4-$l/03-custody-findings4-e2e.txt 'FINDINGS4 E2E') | findings5: $(last $o-find5-$l/03-custody-findings5-e2e.txt 'FINDINGS5 E2E') | findings6: $(last $o-find6-$l/03-custody-findings6-e2e.txt 'FINDINGS6 E2E') | findings7: $(last $o-find7-$l/03-custody-findings7-e2e.txt 'FINDINGS7 E2E') | findings8: $(last $o-find8-$l/03-custody-findings8-e2e.txt 'FINDINGS8 E2E') | findings9: $(last $o-find9-$l/03-custody-findings9-e2e.txt 'FINDINGS9 E2E') | findings10: $(last $o-find10-$l/03-custody-findings10-e2e.txt 'FINDINGS10 E2E')"
}
suites() { # SO LABEL
  local so=$1 l=$2
  thr; ( RPC_PORT=$((PB+0)) CUSTODY_SO=$so ./e2e-custody.sh v7-$l > /dev/null 2>&1 ) &
  thr; ( RPC_PORT=$((PB+10)) CUSTODY_ABI=2 TEST=custody-findings-e2e.ts EXTRA_PROGRAMS="$EXTRA" CUSTODY_SO=$so ./e2e-custody.sh v7-find-$l > /dev/null 2>&1 ) &
  thr; ( RPC_PORT=$((PB+20)) CUSTODY_ABI=5 TEST=custody-findings2-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v7-find2-$l > /dev/null 2>&1 ) &
  thr; ( RPC_PORT=$((PB+30)) CUSTODY_ABI=5 TEST=custody-findings3-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v7-find3-$l > /dev/null 2>&1 ) &
  thr; ( RPC_PORT=$((PB+40)) CUSTODY_ABI=5 TEST=custody-findings4-e2e.ts EXTRA_PROGRAMS="$RELAY" SURF_FLAGS="$RELAY_SURF_FLAGS" CUSTODY_SO=$so ./e2e-custody.sh v7-find4-$l > /dev/null 2>&1 ) &
  thr; ( RPC_PORT=$((PB+50)) CUSTODY_ABI=6 TEST=custody-findings5-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v7-find5-$l > /dev/null 2>&1 ) &
  thr; ( RPC_PORT=$((PB+60)) TEST=custody-findings6-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v7-find6-$l > /dev/null 2>&1 ) &
  thr; ( RPC_PORT=$((PB+80)) TEST=custody-findings7-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v7-find7-$l > /dev/null 2>&1 ) &   # r7 #1: Close grief rows
  thr; ( RPC_PORT=$((PB+90)) TEST=custody-findings8-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v7-find8-$l > /dev/null 2>&1 ) &   # r8: rows the v7.2 claims cite
  thr; ( RPC_PORT=$((PB+100)) TEST=custody-findings9-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v7-find9-$l > /dev/null 2>&1 ) &   # r9: leg loop / wrap / trailing rows
  thr; ( RPC_PORT=$((PB+110)) TEST=custody-findings10-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v7-find10-$l > /dev/null 2>&1 ) &   # r11: resolution payout row
  wait
  line $l
}
fails() { local o=out/custody-v7; grep -h "^FAIL\|^FATAL" $o-$1/03-custody-e2e.txt $o-find-$1/03-custody-findings-e2e.txt $o-find2-$1/03-custody-findings2-e2e.txt $o-find3-$1/03-custody-findings3-e2e.txt $o-find4-$1/03-custody-findings4-e2e.txt $o-find5-$1/03-custody-findings5-e2e.txt $o-find6-$1/03-custody-findings6-e2e.txt $o-find7-$1/03-custody-findings7-e2e.txt $o-find8-$1/03-custody-findings8-e2e.txt $o-find9-$1/03-custody-findings9-e2e.txt $o-find10-$1/03-custody-findings10-e2e.txt 2>/dev/null | cut -c1-140 | sed 's/^/    /'; }
unit() { # LABEL CLIENT [ELF]
  # council lean-custody-r10 note 6: both unit logs name the ELF of the GREEN run they belong to (the unit suites are offline:
  # they test the client and do not load the ELF)
  mkdir -p out/custody-v7-unit-$1
  local hdr="client: ${2:-../client/custody.js} sha256 $(shasum -a 256 $(echo ${2:-../client/custody.js} | sed 's/\.js$/.ts/') | cut -c1-64); unit5 $(shasum -a 256 custody-client5-unit.ts | cut -c1-64); unit6 $(shasum -a 256 custody-client6-unit.ts | cut -c1-64)${3:+; elf $(shasum -a 256 $3 | cut -c1-64)}"
  { echo "$hdr"; CUSTODY_CLIENT=$2 $TSX custody-client6-unit.ts; } > out/custody-v7-unit-$1/unit6.txt 2>&1
  [ -z "$2" ] && { echo "$hdr"; $TSX custody-client5-unit.ts; } > out/custody-v7-unit-$1/unit5.txt 2>&1
  echo "unit6: $(tail -1 out/custody-v7-unit-$1/unit6.txt)$( [ -z "$2" ] && echo " | unit5: $(tail -1 out/custody-v7-unit-$1/unit5.txt)")"
}
case "$1" in
  green) so=$C/build/position_custody.so; echo "$2 $(shasum -a 256 $so | cut -c1-16) | $(suites $so $2) | $(unit $2 "" $so)" | tee -a out/custody-v7-green-summary.txt; fails $2 ;;
  reviewed) so=$C/build/position_custody_dcf1f408.so
    ( RPC_PORT=$((PB+60)) TEST=custody-findings6-e2e.ts CUSTODY_CLIENT=./legacy/custody-v6.js CUSTODY_SO=$so ./e2e-custody.sh v7-find6-$2 > /dev/null 2>&1 )
    echo "$2 $(shasum -a 256 $so | cut -c1-16) | findings6 (reviewed client): $(last out/custody-v7-find6-$2/03-custody-findings6-e2e.txt 'FINDINGS6 E2E') | $(unit $2 ./legacy/custody-v6.js)" | tee -a out/custody-v7-reviewed-summary.txt
    grep -h "^FAIL\|^ok" out/custody-v7-find6-$2/03-custody-findings6-e2e.txt out/custody-v7-unit-$2/unit6.txt | cut -c1-300 ;;
  f4) ( RPC_PORT=${F4PORT:-$((PB+40))} CUSTODY_ABI=5 TEST=custody-findings4-e2e.ts EXTRA_PROGRAMS="$RELAY" SURF_FLAGS="$RELAY_SURF_FLAGS" CUSTODY_SO=${3:-$C/build/position_custody.so} ./e2e-custody.sh v7-find4-$2 > /dev/null 2>&1 )
    grep -h "^FAIL\|FINDINGS4\|FATAL" out/custody-v7-find4-$2/03-custody-findings4-e2e.txt | cut -c1-400 ;;
  f6) so=${3:-$C/build/position_custody.so}
    ( RPC_PORT=${F6PORT:-$((PB+70))} TEST=custody-findings6-e2e.ts CUSTODY_CLIENT=${4:-../client/custody.js} CUSTODY_SO=$so ./e2e-custody.sh v7-find6-$2 > /dev/null 2>&1 )
    grep -h "^FAIL\|^ok\|FINDINGS6\|FATAL" out/custody-v7-find6-$2/03-custody-findings6-e2e.txt | cut -c1-400 ;;
  f7) ( RPC_PORT=${F7PORT:-$((PB+80))} TEST=custody-findings7-e2e.ts CUSTODY_SO=${3:-$C/build/position_custody.so} ./e2e-custody.sh v7-find7-$2 > /dev/null 2>&1 )
    grep -h "^FAIL\|^ok\|FINDINGS7\|FATAL" out/custody-v7-find7-$2/03-custody-findings7-e2e.txt | cut -c1-400 ;;
  f8) ( RPC_PORT=${F8PORT:-$((PB+90))} TEST=custody-findings8-e2e.ts CUSTODY_SO=${3:-$C/build/position_custody.so} ./e2e-custody.sh v7-find8-$2 > /dev/null 2>&1 )
    grep -h "^FAIL\|^ok\|FINDINGS8\|FATAL" out/custody-v7-find8-$2/03-custody-findings8-e2e.txt | cut -c1-600 ;;
  f9) ( RPC_PORT=${F9PORT:-$((PB+100))} TEST=custody-findings9-e2e.ts CUSTODY_SO=${3:-$C/build/position_custody.so} ./e2e-custody.sh v7-find9-$2 > /dev/null 2>&1 )
    grep -h "^FAIL\|^ok\|FINDINGS9\|FATAL" out/custody-v7-find9-$2/03-custody-findings9-e2e.txt | cut -c1-600 ;;
  f10) ( RPC_PORT=${F10PORT:-$((PB+110))} TEST=custody-findings10-e2e.ts CUSTODY_SO=${3:-$C/build/position_custody.so} ./e2e-custody.sh v7-find10-$2 > /dev/null 2>&1 )
    grep -h "^FAIL\|^ok\|FINDINGS10\|FATAL" out/custody-v7-find10-$2/03-custody-findings10-e2e.txt | cut -c1-1500 ;;
  one) v=$2; so=$C/build/custody_$v.so; r=$(suites $so red-$v); echo "$v $(shasum -a 256 $so | cut -c1-16) | $r" | tee -a out/custody-v7-red-summary.txt; fails red-$v | tee -a out/custody-v7-red-summary.txt ;;
  mutants) for v in ${2:-$MUTANTS}; do "$0" one $v; done ;;
  cmutants) so=$C/build/position_custody.so; ( cd $C && ./make-client-mutants-custody.sh > /dev/null )
    # council lean-custody-r18 #5: a full run starts the summary afresh (earlier runs: git history); a named list appends
    [ -z "${2:-}" ] && echo "# cmutants $(date -u +%Y-%m-%dT%H:%M:%SZ) client $(shasum -a 256 $C/client/custody.ts | cut -c1-16) ELF $(shasum -a 256 $so | cut -c1-16)" > out/custody-v7-cm-summary.txt
    for v in ${2:-$CM_F5 $CM_U6 $CM_F6}; do
      if [[ " $CM_U6 " == *" $v "* ]]; then
        r=$(unit cm-$v ../client/custody_mut_$v.js); echo "cm_$v (unit6) | $r" | tee -a out/custody-v7-cm-summary.txt
        grep -h "^FAIL" out/custody-v7-unit-cm-$v/unit6.txt | cut -c1-110 | sed 's/^/    /' | tee -a out/custody-v7-cm-summary.txt
      elif [[ " $CM_F6 " == *" $v "* ]]; then
        ( RPC_PORT=$((PB+70)) TEST=custody-findings6-e2e.ts CUSTODY_CLIENT=../client/custody_mut_$v.js CUSTODY_SO=$so ./e2e-custody.sh v7-cm-$v > /dev/null 2>&1 )
        echo "cm_$v (findings6) | $(last out/custody-v7-cm-$v/03-custody-findings6-e2e.txt 'FINDINGS6 E2E')" | tee -a out/custody-v7-cm-summary.txt
        grep -h "^FAIL" out/custody-v7-cm-$v/03-custody-findings6-e2e.txt | cut -c1-110 | sed 's/^/    /' | tee -a out/custody-v7-cm-summary.txt
      else
        ( RPC_PORT=$((PB+70)) CUSTODY_ABI=6 TEST=custody-findings5-cm-$v-e2e.ts CUSTODY_SO=$so ./e2e-custody.sh v7-cm-$v > /dev/null 2>&1 )
        echo "cm_$v (findings5) | $(last out/custody-v7-cm-$v/03-custody-findings5-cm-$v-e2e.txt 'FINDINGS5 E2E')" | tee -a out/custody-v7-cm-summary.txt
        grep -h "^FAIL" out/custody-v7-cm-$v/03-custody-findings5-cm-$v-e2e.txt | cut -c1-110 | sed 's/^/    /' | tee -a out/custody-v7-cm-summary.txt
      fi
    done ;;
esac
