#!/bin/bash
# CI: every public theorem in Companions/*.lean (not Variants) compiles with no `sorry` and only the standard axioms
# (propext, Quot.sound, Classical.choice). Run from the companions dir after `lake build Companions`.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
# a `sorry` anywhere in a theorem shows up as `sorryAx` below; a `sorry` in a def is refused by the build warning check in CI
F=$(mktemp -t axioms.XXXX).lean
for f in Companions/*.lean; do
  m=$(basename $f .lean)
  echo "import Companions.$m" >> $F
done
for f in Companions/*.lean; do
  ns=$(grep -m1 -E '^namespace ' $f | awk '{print $2}')
  grep -E '^theorem [A-Za-z0-9_]+' $f | awk '{print $2}' | while read t; do echo "#print axioms $ns.$t" >> $F; done
done
n=$(grep -c '^#print' $F)
out=$(lake env lean $F 2>&1) || { echo "$out"; echo "FAIL: lean"; exit 1; }
# lean wraps long axiom lists over several lines: join each record (starts with a quote) into one line
out=$(echo "$out" | awk '/^\047/{if(r!="")print r; r=$0; next} {sub(/^ +/," "); r=r $0} END{if(r!="")print r}' | sed -E 's/\[ +/[/; s/, +/, /g')
echo "$out"
bad=$(echo "$out" | grep -E "depends on axioms" | grep -vE "depends on axioms: \[((propext|Quot\.sound|Classical\.choice)(, )?)+\]$" || true)
none=$(echo "$out" | grep -cE "does not depend on any axioms|depends on axioms" || true)
[ -z "$bad" ] || { echo "FAIL: non-standard axioms:"; echo "$bad"; exit 1; }
[ "$none" = "$n" ] || { echo "FAIL: $none axiom lines for $n theorems"; exit 1; }
echo "axioms OK: $n theorems, standard axioms only"
