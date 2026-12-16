#!/bin/bash
# CI (FeedRelay fix rounds 4 and 5; councils lean-feedrelay-r4 #3, r5 #5): the relay root and launcher v9 apply ONE source-identity rule.
#  1. kernel + ELABORATED TERMS (ci/check-identity-rule.lean): the entry layout, `ctlState` and the accepted types are kernel theorems; every
#     guard is a LIVE call in the compiled definition that must make it (a comment, a deleted line, a guard behind `if false` fail it);
#  2. EXECUTION (ci/check-identity-native.lean): the relay's handlers run on crafted inputs and refuse Chainlink / Switchboard with 981 at every
#     site, and a v2 cfg with 968;
#  3. TEXT, only for the registration code and the push-PDA derivation, which the launcher and the relay copy on purpose: equal once the error
#     constants and the push-program pointer are normalised. (A text diff is the weakest part; it is not used for any guard.)
# ci/check-identity-mutants.sh shows each check failing on mutants of the guards (comment, dead branch, removed call, stale version, accept-all).
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
OUT=$(mktemp); trap 'rm -f "$OUT"' EXIT
lake env lean ci/check-identity-rule.lean > "$OUT" 2>&1 || { cat "$OUT"; echo "FAIL identity rule: term check"; exit 1; }
grep -v "axioms" "$OUT"
grep -q "identity rule term checks OK" "$OUT" || { echo "FAIL identity rule: term check printed no verdict"; exit 1; }
lake env lean --run ci/check-identity-native.lean
lake env lean --run ci/check-ltv-relay-native.lean   # fix round 6 (council lean-feedrelay-r6 #5): the LTV consumer refuses non-Pyth / non-v3 relays
python3 -I - <<'PYEOF'
import re, sys
L = open('Companions/Launcher.lean').read(); F = open('Companions/FeedRelay.lean').read()
def norm(t):
    t = re.sub(r'\b[LR]Err\.\w+', 'ERR', t)
    t = t.replace('cData + CfgOff.pythPushProg', 'PUSHPROG').replace('g + RootOff.pythPushProg', 'PUSHPROG')
    return re.sub(r'[ \t]+\n', '\n', t).strip()
def between(txt, a, b, what):
    i = txt.find(a); j = txt.find(b, i)
    if i < 0 or j < 0: sys.exit('FAIL identity rule: cannot find ' + what)
    return norm(txt[i:j + len(b)])
a = between(L, 'SolanaM.require (dLen >= OracleAdapter.PythOff.minSize)', 'storeU16 e EntOff.shard shard', 'launcher Pyth registration')
b = between(F, 'SolanaM.require (dLen >= OracleAdapter.PythOff.minSize)', 'storeU16 e EntOff.shard shard', 'relay Pyth registration')
if a != b: sys.exit('FAIL identity rule: Pyth registration checks differ\n--- launcher\n' + a + '\n--- relay\n' + b)
a = between(L, 'def verifyPushPda', 'LErr.notPushFeed', 'launcher verifyPushPda')
b = between(F, 'def verifyPushPda', 'RErr.notPushFeed', 'relay verifyPushPda')
if a != b: sys.exit('FAIL identity rule: verifyPushPda differs\n--- launcher\n' + a + '\n--- relay\n' + b)
print('identity rule text checks OK: Pyth registration checks, push-PDA derivation')
PYEOF
