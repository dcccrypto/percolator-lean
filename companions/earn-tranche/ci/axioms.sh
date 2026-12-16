#!/bin/bash
# CI (finding #8): every theorem in Companions/EarnTranche.lean compiles with no `sorry` and only the standard axioms
# (propext, Quot.sound, Classical.choice). Run from earn-tranche/ after `lake build Companions.EarnTranche`.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
f=Companions/EarnTranche.lean; F=logs/axioms-check.lean; mkdir -p logs
ns=$(grep -m1 -E '^namespace ' $f | awk '{print $2}')
{ echo "import Companions.EarnTranche"; grep -E '^theorem [A-Za-z0-9_]+' $f | awk -v ns=$ns '{print "#print axioms " ns "." $2}'; } > $F
n=$(grep -c '^#print' $F)
out=$(lake env lean $F 2>&1) || { echo "$out"; echo "FAIL: lean"; exit 1; }
out=$(echo "$out" | awk '/^\047/{if(r!="")print r; r=$0; next} {sub(/^ +/," "); r=r $0} END{if(r!="")print r}' | sed -E 's/\[ +/[/; s/, +/, /g')
echo "$out"
bad=$(echo "$out" | grep -E "depends on axioms" | grep -vE "depends on axioms: \[((propext|Quot\.sound|Classical\.choice)(, )?)+\]$" || true)
none=$(echo "$out" | grep -cE "does not depend on any axioms|depends on axioms" || true)
[ -z "$bad" ] || { echo "FAIL: non-standard axioms:"; echo "$bad"; exit 1; }
[ "$none" = "$n" ] || { echo "FAIL: $none axiom lines for $n theorems"; exit 1; }
grep -nE '^(private )?axiom ' $f && { echo "FAIL: custom axiom in source"; exit 1; }
echo "axioms OK: $n theorems, standard axioms only (no sorryAx), no custom axiom"
