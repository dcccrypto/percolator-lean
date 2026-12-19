#!/bin/bash
# CI: every public theorem in Companions/*.lean (not Variants) compiles with no `sorry` and only the standard axioms
# (propext, Quot.sound, Classical.choice). Run from the companions dir after `lake build Companions`.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
# a `sorry` anywhere in a theorem shows up as `sorryAx` below; a `sorry` in a def is refused by the build warning check in CI
# AXIOMS_FILES (optional, space-separated Companions/*.lean paths): check only those files (default: all of Companions/*.lean, as CI does)
FILES=${AXIOMS_FILES:-Companions/*.lean}
F=$(mktemp -t axioms.XXXX).lean
SEL=""; for f in $FILES; do   # AXIOMS_ONLY="A B": a local subset of modules (CI runs all)
  m=$(basename $f .lean)
  if [ -n "${AXIOMS_ONLY:-}" ] && [[ " $AXIOMS_ONLY " != *" $m "* ]]; then continue; fi
  SEL="$SEL $f"
done
FILES=$SEL
for f in $FILES; do
  m=$(basename $f .lean)
  echo "import Companions.$m" >> $F
done
# full name = enclosing namespaces (tracked through nested namespace/end lines) + theorem name
for f in $FILES; do
  awk '/^namespace /{st[++d]=$2; next}
       /^end /{ if (d>0 && $2==st[d]) d--; next }
       /^(@\[[^]]*\] )?theorem [A-Za-z0-9_]+/{ t=($1=="theorem")?$2:$3; ns=""; for(i=1;i<=d;i++) ns=ns st[i] "."; print "#print axioms " ns t }' $f >> $F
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
