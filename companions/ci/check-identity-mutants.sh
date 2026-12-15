#!/bin/bash
# Mutant-killing evidence for the identity rule (council lean-feedrelay-r5 #5): the term check (ci/check-identity-rule.lean) and the native check
# (ci/check-identity-native.lean) must FAIL on every mutant of the relay / launcher guards. Usage: ci/check-identity-mutants.sh [RELAYVARIANT...]
# Relay variants are Companions.Variants.FR<Name> (make-variants-feedrelay.sh GEN_ONLY=1), launcher variants Companions.Variants.<Name> (make-variants.sh).
set -uo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
RV=${RELAY_VARIANTS:-IdCommentReg IdDeadReg IdNoGuards IdNoCrankId IdNoPushId IdNoDrift NoTypeGuards NoPythOnlyReg NoPythOnlyInit AcceptAll NoVersion3}
LV=${LAUNCHER_VARIANTS:-NoPinnableReg NoPinnableLeg NoRelayPyth NoCtlDrift NoRelayRegistry}
fails=0; total=0; T=$(mktemp -d)
term() { # $1 = relay ns, $2 = launcher ns, $3 = extra import: 0 when the TERM check fails (kills), 1 when it passes, 2 on no verdict
  f=$T/m.lean; sed "s/^import Companions.Launcher/import Companions.Launcher\n$3/" ci/check-identity-rule.lean > $f
  out=$(IDENTITY_NS=$1 IDENTITY_LNS=$2 lake env lean $f 2>&1 | grep -v "axioms")
  if echo "$out" | grep -qE "not a live call|is a live constant here"; then TERM_MSG=$(echo "$out" | grep -m1 -E "not a live call|is a live constant here" | sed 's/.*error: //' | cut -c1-150); return 0
  elif echo "$out" | grep -q "identity rule term checks OK"; then return 1; else TERM_MSG="no verdict: $(echo "$out" | head -2 | cut -c1-120)"; return 2; fi; }
native() { # $1 = relay variant: 0 when the native-execution check FAILS on the mutant (kills), 1 when it passes
  f=$T/n.lean; sed -e "s/^import Companions.FeedRelay/import Companions.Variants.FR$1/" -e "s/^open LeanSVM Companions.FeedRelay/open LeanSVM Companions.Variants.FR$1/" ci/check-identity-native.lean > $f
  NAT_MSG=$(lake env lean --run $f 2>&1 | grep -E "^FAIL" | head -1 | cut -c1-110); [ -n "$NAT_MSG" ]; }
for v in $RV; do
  total=$((total+1)); term Companions.Variants.FR$v Companions.Launcher "import Companions.Variants.FR$v"; t=$?
  native $v; n=$?
  if [ $t = 2 ]; then echo "ERROR       relay $v ($TERM_MSG)"; fails=$((fails+1))
  elif [ $t = 0 ] || [ $n = 0 ]; then echo "killed      relay $v  [term: $([ $t = 0 ] && echo FAILS || echo passes); native: $([ $n = 0 ] && echo FAILS || echo passes)] ${TERM_MSG:+$( [ $t = 0 ] && echo "$TERM_MSG")}${NAT_MSG:+ | $NAT_MSG}"
  else echo "NOT KILLED  relay $v"; fails=$((fails+1)); fi
done
for v in $LV; do
  total=$((total+1)); term Companions.FeedRelay Companions.Variants.$v "import Companions.Variants.$v"; t=$?
  if [ $t = 0 ]; then echo "killed      launcher $v  [term: FAILS] $TERM_MSG"; else echo "NOT KILLED  launcher $v ($t)"; fails=$((fails+1)); fi
done
echo "identity-rule mutants: $((total-fails)) of $total killed (term check on the elaborated definitions, native execution on the relay handlers)"
[ $fails = 0 ]
