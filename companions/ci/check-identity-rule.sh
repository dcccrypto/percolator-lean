#!/bin/bash
# CI (FeedRelay fix round 4, council lean-feedrelay-r4 #3): the relay root and launcher v8 must apply one source-identity rule.
#  1. kernel: entry layout, controller offsets, ctlState and the accepted source types (ci/check-identity-rule.lean);
#  2. text, because the handlers are monadic code (no equality to state in Lean): the launcher's Pyth-only guards exist at both sites,
#     the relay has the same guards, and the Pyth registration checks and the push-PDA derivation are the same code once the error
#     constants and the push-program pointer are normalised. Any difference fails the build.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
lake env lean ci/check-identity-rule.lean
python3 -I - <<'PY'
import re, sys
L = open('Companions/Launcher.lean').read(); F = open('Companions/FeedRelay.lean').read()
def need(txt, frag, what):
    if frag not in txt: sys.exit('FAIL identity rule: missing ' + what + ': ' + frag)
# 1. accepted types: the launcher refuses everything but Pyth at registration and at Activate; the relay does the same
need(L, 'SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable', 'launcher RegisterFeed guard')
need(L, 'SolanaM.require (sType == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable', 'launcher checkRelayOracle guard')
need(F, 'def relayAcceptsType (t : UInt8) : Bool := t == OracleAdapter.FEED_PYTH_V2', 'relay accepted-type definition')
need(F, 'SolanaM.require (relayAcceptsType ftype) RErr.notPinnable', 'relay RegisterSource guard')
need(F, 'SolanaM.require (relayAcceptsType sourceType) RErr.notPinnable', 'relay InitRelay guard')
# 2. the Pyth registration checks and the push PDA derivation are the same code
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
a = between(L, 'def verifyPushPda', 'RErr.notPushFeed' if False else 'LErr.notPushFeed', 'launcher verifyPushPda')
b = between(F, 'def verifyPushPda', 'RErr.notPushFeed', 'relay verifyPushPda')
if a != b: sys.exit('FAIL identity rule: verifyPushPda differs\n--- launcher\n' + a + '\n--- relay\n' + b)
print('identity rule text checks OK: accepted types (Pyth only), Pyth registration checks, push-PDA derivation')
PY
