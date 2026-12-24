#!/bin/bash
# bench/selftest.sh: the 5 % check fails when it should and passes when it should. Takes the baseline, makes two actions look cheaper than they are
# (one 6 % under, one 4 % under) and a third look like it had no signature, and runs the check on a copy.
set -uo pipefail
C=$(cd "$(dirname "$0")/.." && pwd); cd "$C" || exit 2
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
python3 - "$T/baseline.json" <<'PY'
import json, sys
d = json.load(open("bench/baseline.json"))
d["actions"]["open position"]["cuWorst"] = int(d["actions"]["open position"]["cuWorst"] / 1.06)   # grew 6 %: must fail
d["actions"]["deposit"]["cuMedian"] = int(d["actions"]["deposit"]["cuMedian"] / 1.04)             # grew 4 %: must pass
d["actions"]["take over"]["sigs"] = 0                                                              # must fail
json.dump(d, open(sys.argv[1], "w"))
PY
out=$(BENCH_BASELINE="$T/baseline.json" BENCH_OUT="$T/out" bench/run.sh --check 2>&1); r=$?
echo "$out" | grep -E "^FAIL|^  (open position|deposit|take over)" 
[ $r -ne 0 ] || { echo "SELFTEST FAILED: the check passed on a baseline that it must refuse"; exit 1; }
echo "$out" | grep -q "open position: cuWorst" || { echo "SELFTEST FAILED: +6 % on open position not reported"; exit 1; }
echo "$out" | grep -q "take over: sigs" || { echo "SELFTEST FAILED: more signatures not reported"; exit 1; }
echo "$out" | grep -q "deposit: cuMedian" && { echo "SELFTEST FAILED: +4 % on deposit reported"; exit 1; }
echo "SELFTEST OK: +6 % and a new signature are refused, +4 % passes"
