#!/bin/bash
# Mutant-killing evidence for the identity rule (council lean-feedrelay-r5 #5): the term check (ci/check-identity-rule.lean) and the native check
# (ci/check-identity-native.lean) must FAIL on every mutant of the relay / launcher guards. Usage: ci/check-identity-mutants.sh [RELAYVARIANT...]
# Relay variants are Companions.Variants.FR<Name> (make-variants-feedrelay.sh GEN_ONLY=1), launcher variants Companions.Variants.<Name> (make-variants.sh).
set -uo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
RV=${RELAY_VARIANTS:-IdCommentReg IdDeadReg IdNoGuards IdNoCrankId IdNoPushId IdNoDrift NoTypeGuards NoPythOnlyReg NoPythOnlyInit AcceptAll NoVersion3 AcceptCustom}
LV=${LAUNCHER_VARIANTS:-NoPinnableReg NoPinnableLeg NoRelayPyth NoCtlDrift NoRelayRegistry}
TV=${LTV_VARIANTS:-LtvNoRelayVer LtvRelaySwitchboard}   # fix round 6 (council lean-feedrelay-r6 #5): make-variants-ltv.sh GEN_ONLY=1
# fix round 6: build every mutant module first (CI step; the variant files come from make-variants-feedrelay.sh / make-variants-ltv.sh GEN_ONLY=1)
MV=${MARKET_ID_VARIANTS:-IdNoOwner IdGoneReverts IdNoDex IdNoMarketId IdNoAuth VnNoIdentity}   # launcher market-identity mutants (committed sources, make-variants.sh)
MODS=""; for v in $MV; do MODS="$MODS Companions.Variants.$v"; done; for v in $RV; do MODS="$MODS Companions.Variants.FR$v"; done; for v in $LV $TV; do MODS="$MODS Companions.Variants.$v"; done
lake build $MODS > /dev/null 2>&1 || { echo "ERROR: mutant modules do not build"; lake build $MODS 2>&1 | grep -E "error" | head -5; exit 1; }
fails=0; total=0; T=$(mktemp -d)
term() { # $1 = relay ns, $2 = launcher ns, $3 = extra import, $4 = LTV ns: 0 when the TERM check fails (kills), 1 when it passes, 2 on no verdict
  f=$T/m.lean; sed "s/^import Companions.Launcher/import Companions.Launcher\n$3/" ci/check-identity-rule.lean > $f
  out=$(IDENTITY_NS=$1 IDENTITY_LNS=$2 IDENTITY_TNS=${4:-Companions.LongTailVault} lake env lean $f 2>&1 | grep -v "axioms")
  if echo "$out" | grep -qE "not a live call|is a live constant here|accepts type"; then TERM_MSG=$(echo "$out" | grep -m1 -E "not a live call|is a live constant here|accepts type" | sed 's/.*error: //' | cut -c1-150); return 0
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
nativeT() { # $1 = LTV variant: 0 when the LTV native check FAILS on the mutant (kills)
  f=$T/t.lean; sed -e "s/^import Companions.LongTailVault/import Companions.Variants.$1/" -e "s/^open LeanSVM LeanSVM.Input Companions.LongTailVault/open LeanSVM LeanSVM.Input Companions.Variants.$1/" ci/check-ltv-relay-native.lean > $f
  NAT_MSG=$(lake env lean --run $f 2>&1 | grep -E "^FAIL" | head -1 | cut -c1-110); [ -n "$NAT_MSG" ]; }
for v in $TV; do
  total=$((total+1)); lake build Companions.Variants.$v > /dev/null 2>&1 || { echo "ERROR       ltv $v (build)"; fails=$((fails+1)); continue; }
  term Companions.FeedRelay Companions.Launcher "import Companions.Variants.$v" Companions.Variants.$v; t=$?
  nativeT $v; n=$?
  if [ $t = 2 ]; then echo "ERROR       ltv $v ($TERM_MSG)"; fails=$((fails+1))
  elif [ $t = 0 ] || [ $n = 0 ]; then echo "killed      ltv $v  [term: $([ $t = 0 ] && echo FAILS || echo passes); native: $([ $n = 0 ] && echo FAILS || echo passes)] ${TERM_MSG:+$( [ $t = 0 ] && echo "$TERM_MSG")}${NAT_MSG:+ | $NAT_MSG}"
  else echo "NOT KILLED  ltv $v"; fails=$((fails+1)); fi
done
for v in $LV; do
  total=$((total+1)); term Companions.FeedRelay Companions.Variants.$v "import Companions.Variants.$v"; t=$?
  if [ $t = 0 ]; then echo "killed      launcher $v  [term: FAILS] $TERM_MSG"; else echo "NOT KILLED  launcher $v ($t)"; fails=$((fails+1)); fi
done
# launcher market-identity section: native execution of ci/check-launcher-identity-native.lean on head (must pass) and on each mutant (must fail)
T0=$SECONDS
mid_native() { # $1 = launcher namespace: runs the native check; sets MID_OUT
  f=$T/l.lean; sed "s/Companions\.Launcher/$1/g" ci/check-launcher-identity-native.lean > $f
  MID_OUT=$(lake env lean --run $f 2>&1); }
mid_native Companions.Launcher   # the head check is not a mutant: it is not counted in "killed" (r13 self-attack); it adds to fails if it errs
if echo "$MID_OUT" | grep -q "launcher identity native check OK"; then echo "passes      launcher-identity head [$(echo "$MID_OUT" | tail -1)]"
else echo "ERROR       launcher-identity head ($(echo "$MID_OUT" | grep -m1 -E "^FAIL|error" | cut -c1-110))"; fails=$((fails+1)); fi
for v in $MV; do
  total=$((total+1)); mid_native Companions.Variants.$v; m=$(echo "$MID_OUT" | grep -E "^FAIL" | head -1 | cut -c1-110)
  if [ -n "$m" ]; then echo "killed      launcher-identity $v [$m]"
  else echo "NOT KILLED  launcher-identity $v [$(echo "$MID_OUT" | tail -1 | cut -c1-110)]"; fails=$((fails+1)); fi
done
echo "launcher-identity section: $((SECONDS-T0)) s"
# launcher CLIENT identity mutants (lane lean-launcher-fix14, council lean-launcher-r14 note 4): 9 unit mutants, pure TypeScript
if ./ci/check-launcher-client-mutants.sh > $T/cm.log 2>&1; then grep -E "^(files|head|killed)" $T/cm.log | sed 's/^/  client  /'; echo "passes      launcher-client [$(tail -1 $T/cm.log)]"
else echo "ERROR       launcher-client mutants ($(grep -m1 -E 'FAIL|NOT KILLED|ERROR' $T/cm.log | cut -c1-110))"; tail -5 $T/cm.log; fails=$((fails+1)); fi
echo "identity-rule mutants: $((total-fails)) of $total killed, $fails failures incl. head checks (term check on the elaborated definitions, native execution on the relay handlers and LTV checkRelayOracle)"
[ $fails = 0 ]
