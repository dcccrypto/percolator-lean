#!/bin/bash
# Mutant-killing evidence for the InitRisk authority (M4b): ci/check-rc-initauth-native.lean must PASS on Companions.RiskController and
# FAIL on every Companions.Variants.RcAuth* module (make-variants-rc-initauth.sh GEN_ONLY=1 writes them). Usage: ci/check-rc-initauth-mutants.sh [VARIANT...]
set -uo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
V=${*:-RcAuthNoAuth RcAuthNoMarketBind RcAuthNoCreator RcAuthNoPdaBind RcAuthModeBSwapped RcAuthNoPayerSigner}
GEN_ONLY=1 ./make-variants-rc-initauth.sh > /dev/null
MODS=""; for v in $V; do MODS="$MODS Companions.Variants.$v"; done
lake build $MODS > /dev/null 2>&1 || { echo "ERROR: mutant modules do not build"; lake build $MODS 2>&1 | grep -E "error" | head -5; exit 1; }
T=$(mktemp -d); fails=0
for v in $V; do
  sed -e "s/^import Companions.RiskController/import Companions.Variants.$v/" -e "s/^open LeanSVM LeanSVM.Input Companions.RiskController/open LeanSVM LeanSVM.Input Companions.Variants.$v/" ci/check-rc-initauth-native.lean > $T/m.lean
  out=$(lake env lean --run $T/m.lean 2>&1); first=$(echo "$out" | grep -E "^FAIL" | head -1 | cut -c1-140)
  if [ -n "$first" ]; then echo "killed      $v  | $first"; else echo "NOT KILLED  $v"; fails=$((fails+1)); fi
done
[ $fails = 0 ] && echo "OK all RC InitRisk-authority native mutants killed" || { echo "FAIL: $fails mutants not killed"; exit 1; }
