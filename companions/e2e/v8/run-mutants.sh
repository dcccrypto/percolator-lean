#!/bin/bash
# Fail-first (RED) evidence for the v8 ELF mutants (make-variants-risk-v8.sh; test-only, local simnet only). Each mutant ELF runs
# the e2e section that holds its target row; the mutant is KILLED only if that row fails (and the same row passes on the pinned
# ELF in the GREEN runs). Usage: ./run-mutants.sh [port] [names...]   Summary: e2e/out/mutants-v8.txt
set -uo pipefail
C=$(cd "$(dirname "$0")/../.." && pwd); PORT=${1:-19983}; shift || true
# mutant | ELF | sections | target row id
ROWS="Rc8NoRxGate|risk_8norxgate|BASE|BASE3.unfunded-receiver-refuses-open
Rc8NoLpLock|risk_8nolplock|LOCK|LOCK1.open-past-lock-below-N
Rc8NoLpwLock|risk_8nolpwlock|LOCK|LOCK3.lpw-past-lock-inside-N
Rc8NoRxWdGate|risk_8norxwdgate|LPW|LPW.3.rx-all-refused
Rc8SplitAnyCase|risk_8splitanycase|SPLIT|SPLIT.3.split-outside-case5
Rc8SplitUnc|risk_8splitunc|SPLITUNC|SPLITUNC.1.split-past-record
Rc8DrainCase5|risk_8draincase5|SPLIT|DRAIN.1.noop-case5
Rc8Flags4E|risk_8flags4e|BASE|BASE2.flag-own-only-retired"
SUM=$C/e2e/out/mutants-v8.txt; mkdir -p $C/e2e/out; : > $SUM; fails=0
while IFS='|' read -r name elf secs row; do
  [ $# -gt 0 ] && ! printf '%s\n' "$@" | grep -qx "$name" && continue
  so=$C/build/$elf.so; [ -f "$so" ] || { echo "MISSING  $name ($so)" | tee -a $SUM; fails=$((fails+1)); continue; }
  lab=mut-$(echo ${name#Rc} | tr A-Z a-z)
  MIX_TAG=-mut RISK_SO=$so EXPECT_RISK_SHA=$(shasum -a 256 $so | cut -c1-64) RC_SECTIONS=$secs RPC_PORT=$PORT TEST=v8/risk-v8-e2e.ts \
    $C/e2e/v8/e2e-risk-v8.sh $lab > $C/e2e/out/$lab.log 2>&1
  j=$C/e2e/out/risk-$lab/risk-v8-e2e.json
  v=$(python3 -c "import json,sys;d=json.load(open('$j'));r=[x for x in d['rows'] if x['id']=='$row'];print('absent' if not r else ('pass' if r[0]['ok'] else 'fail')+' | '+r[0]['detail'][:160])" 2>/dev/null || echo "no-json")
  case "$v" in fail*) echo "KILLED   $name  $row: $v" | tee -a $SUM;; *) echo "SURVIVED $name  $row: $v" | tee -a $SUM; fails=$((fails+1));; esac
done <<< "$ROWS"
[ $fails = 0 ] && echo "OK all v8 ELF mutants killed" | tee -a $SUM || { echo "FAIL: $fails mutants not killed" | tee -a $SUM; exit 1; }
