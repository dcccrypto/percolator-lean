#!/bin/bash
# Fail-first (RED) evidence for the v8 ELF mutants (make-variants-risk-v8.sh; test-only, local simnet only). Each mutant ELF runs
# the e2e section that holds its target row; the mutant is KILLED only if that row fails (and the same row passes on the pinned
# ELF in the GREEN runs). Usage: ./run-mutants.sh [port] [names...]   Summary: e2e/out/mutants-v8.txt
set -uo pipefail
C=$(cd "$(dirname "$0")/../.." && pwd); export C; PORT=${1:-19983}; shift || true   # export C: e2e-risk-v8.sh must run from THIS checkout
# mutant | ELF | sections | target row id
# v8h: Rc8NoLpwLock (LpWithdraw without lpCovers) is no longer killed by LOCK3 (the records-open guard answers 1036 first). It is killed by OBW3 (the WINDDOWN edge, where the guard is released) in e2e/v8/rc-optb-e2e.ts: see lanes/rc-option-b/run-mutants-optb.sh, ci/ltv-evidence.txt.
ROWS="Rc8NoRxGate|risk_8norxgate|BASE|BASE3.unfunded-receiver-refuses-open
Rc8NoLpLock|risk_8nolplock|LOCK|LOCK1.open-past-lock-below-N
Rc8NoRxWdGate|risk_8norxwdgate|LPW|LPW.3.rx-all-refused
Rc8SplitAnyCase|risk_8splitanycase|SPLIT|SPLIT.3.split-outside-case5
Rc8SplitUnc|risk_8splitunc|SPLITUNC|SPLITUNC.1.split-past-record
Rc8DrainCase5|risk_8draincase5|SPLIT|DRAIN.1.noop-case5
Rc8Flags4E|risk_8flags4e|BASE|BASE2.flag-own-only-retired
Rc8NoRxSWdGate|risk_8norxswdgate|LPW|LPW.5.rxs-all-refused
Rc8SplitNoRxGate|risk_8splitnorxgate|RXG|RXG.2.outsider-split-refused
Rc8DrainNoLock|risk_8drainnolock|DRLOCK|DRLOCK.5.drain-past-lock-refused
Rc8NoStress|risk_8nostress|LOCK|LOCK2c.open-past-stress-lock
Rc8NoStressLoss|risk_8nostressloss|LOCK|LOCK2c.open-past-stress-lock
Rc8LossW|risk_8lossw|OSC|OSC8.3b.chain-lock-refuses-an-open
Rc8NoHeld|risk_8noheld|TOPD|TOPD.5.lpauth-cannot-take-topup
Rc8NoTopUp|risk_8notopup|TOPD|TOPD.3.case5-exit-debt
Rc8NoDebt|risk_8nodebt|TOPD|TOPD.3.case5-exit-debt"
SUM=$C/e2e/out/mutants-v8.txt; mkdir -p $C/e2e/out; : > $SUM; fails=0
# evidence binding (G3): Core + deps + test/client files every mutant run deploys/uses; each mutant line adds its ELF sha256
$C/e2e/v8/elf-binding.sh "MUT-BIND" "$C/build/risk_controller.so" v8/risk-v8-e2e.ts | grep -v " rc " | tee -a $SUM
while IFS='|' read -r name elf secs row; do
  [ $# -gt 0 ] && ! printf '%s\n' "$@" | grep -qx "$name" && continue
  so=$C/build/$elf.so; [ -f "$so" ] || { echo "MISSING  $name ($so)" | tee -a $SUM; fails=$((fails+1)); continue; }
  lab=mut-$(echo ${name#Rc} | tr A-Z a-z)
  rm -rf $C/e2e/out/risk-$lab $C/e2e/out/build-${CORE_LABEL:-bp1223}-mut   # no leftover result may count as KILLED
  MIX_TAG=-mut RISK_SO=$so EXPECT_RISK_SHA=$(shasum -a 256 $so | cut -c1-64) RC_SECTIONS=$secs RPC_PORT=$PORT TEST=v8/risk-v8-e2e.ts \
    $C/e2e/v8/e2e-risk-v8.sh $lab > $C/e2e/out/$lab.log 2>&1
  j=$C/e2e/out/risk-$lab/risk-v8-e2e.json
  v=$(python3 -c "import json,sys;d=json.load(open('$j'));r=[x for x in d['rows'] if x['id']=='$row'];print('absent' if not r else ('pass' if r[0]['ok'] else 'fail')+' | '+r[0]['detail'][:160])" 2>/dev/null || echo "no-json")
  h="elf $(shasum -a 256 $so | cut -c1-64) core-loaded $(shasum -a 256 $C/e2e/out/build-${CORE_LABEL:-bp1223}-mut/percolator.so 2>/dev/null | cut -c1-64) test $(shasum -a 256 $C/e2e/v8/risk-v8-e2e.ts | cut -c1-64)"
  case "$h" in *"core-loaded  test"*) v="no core ELF loaded: $v"; echo "NOCORE   $name  core-loaded is blank, run does not count" | tee -a $SUM;; esac
  case "$v" in fail*) echo "KILLED   $name  $row: $v  [$h]" | tee -a $SUM;; *) echo "SURVIVED $name  $row: $v  [$h]" | tee -a $SUM; fails=$((fails+1));; esac
done <<< "$ROWS"
[ $fails = 0 ] && echo "OK all v8 ELF mutants killed" | tee -a $SUM || { echo "FAIL: $fails mutants not killed" | tee -a $SUM; exit 1; }
