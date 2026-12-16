#!/bin/bash
# v8 proof-killed RC mutants: each variant (make-variants-risk-v8.sh GEN_ONLY=1) must be refused by the kernel, either by a theorem
# inside the variant module itself (e.g. ExitV7.flags_admitted) or by the link theorems (Companions/RiskControllerV8Link.lean:
# exitCase / splitJ == the Nat route of ExitV8.solo_exit_v8) re-checked against the variant.
set -uo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
GEN_ONLY=1 ./make-variants-risk-v8.sh
fails=0; T=$(mktemp -d)
for v in ${@:-Rc8CaseNo5 Rc8SplitJ Rc8Flags4}; do
  if ! lake build Companions.Variants.$v > $T/b 2>&1; then
    e=$(grep -m1 -E "error: .*Variants/$v.lean" $T/b); ln=$(echo "$e" | sed -E 's/.*\.lean:([0-9]+):.*/\1/')
    th=$(awk -v n="$ln" 'NR<=n && /^theorem /{t=$2} END{print t}' Companions/Variants/$v.lean)
    if [ -n "$th" ]; then echo "killed      $v  [variant module: theorem $th fails]"; else echo "ERROR: variant $v does not build ($e)"; fails=$((fails+1)); fi
    continue
  fi
  sed -e "s/^import Companions.RiskController$/import Companions.Variants.$v/" -e "s/Companions\.RiskController\./Companions.Variants.$v./g" -e "s/open Companions.RiskController/open Companions.Variants.$v/g" \
    Companions/RiskControllerV8Link.lean > $T/L.lean
  grep -q "Companions.Variants.$v" $T/L.lean || { echo "ERROR: link file not retargeted for $v"; fails=$((fails+1)); continue; }
  if lake env lean $T/L.lean > $T/out 2>&1; then echo "NOT KILLED  $v"; fails=$((fails+1))
  else echo "killed      $v  [$(grep -m1 -E "error" $T/out | sed 's/.*error: //' | cut -c1-100)]"; fi
done
# control: the unmutated link file compiles
lake env lean Companions/RiskControllerV8Link.lean > /dev/null 2>&1 || { echo "ERROR: control link file fails"; fails=$((fails+1)); }
[ $fails = 0 ] && echo "OK RC v8 proof-killed mutants" || { echo "FAIL: $fails"; exit 1; }
