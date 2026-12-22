#!/bin/bash
# Evaluate generated client mutants (op*) against the offline kill tests: unit5, unit6, e2e/custody-client7-*-unit.ts (one per function group) and the
# coverage mirror. Usage: ci/opmut-eval.sh LIST [JOBS]      LIST = a file whose first column is a mutant name (op0043 ...), e.g. a survivors table.
# First the unmutated client must pass every file (a mutant is killed only by a file that passes on the original). Prints the mutants that SURVIVE
# and a count. The fuzz is not run here (the mutants of the list already survived it); the real gate (ci/check-custody-mutants.sh) runs everything.
set -uo pipefail; cd "$(dirname "$0")/.."
LIST=$1; J=${2:-6}; TSX=$PWD/node_modules/.bin/tsx
[ -d client ] && ls client/custody_mut_op0000.ts >/dev/null 2>&1 || { echo "run: node ci/gen-custody-opmutants.mjs client /tmp/custody-opmutants.tsv   first"; exit 2; }
cd e2e
U7=$(ls custody-client7-*-unit.ts 2>/dev/null | sed 's/\.ts$//' | tr '\n' ' ')
for t in custody-client5-unit custody-client6-unit $U7; do $TSX $t.ts > /tmp/opmut-green-$t.log 2>&1 || { echo "BASELINE FAIL: $t does not pass on the original client"; tail -3 /tmp/opmut-green-$t.log; exit 1; }; done
$TSX custody-coverage-diff.ts > /tmp/opmut-green-cov.log 2>&1 || { echo "BASELINE FAIL: coverage mirror"; exit 1; }
run1() { m=$1; c=../client/custody_mut_$m.js; d=$(mktemp -d)
  for t in custody-client5-unit custody-client6-unit $U7 custody-coverage-diff; do CUSTODY_CLIENT=$c $TSX $t.ts > $d/o 2>&1 || { echo "$m KILLED $t"; rm -rf $d; return; }; done
  echo "$m SURVIVED"; rm -rf $d; }
export -f run1; export TSX U7
cut -f1 "$LIST" | grep '^op' | xargs -P "$J" -I{} bash -c 'run1 {}' | sort > /tmp/opmut-eval-$$.txt
echo "survivors: $(grep -c SURVIVED /tmp/opmut-eval-$$.txt) of $(wc -l < /tmp/opmut-eval-$$.txt)"
grep SURVIVED /tmp/opmut-eval-$$.txt | cut -d' ' -f1
