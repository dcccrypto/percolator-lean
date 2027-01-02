#!/usr/bin/env python3
# earn-mut.py: in companions/earn-tranche with earn.patch applied; builds the program and each mutant, runs the row on it.
import hashlib, os, re, subprocess, sys
F = 'Companions/EarnTranche.lean'; H = '../tools/scenario-harness'; T = H + '/tests/addon_earn_pins.rs'
MUT = [('E00', '', ''),
 ('E01', '  SolanaM.require (bump.toUInt64 == (← requireCanonicalPins pins progId)) TErr.badPins\n', ''),
 ('E02', '  let _ ← requireCanonicalPins pins progId\n', ''),
 ('E03', 'SolanaM.require (← pubkeyEq addrOut (AccountView.keyPtr pins)) TErr.badPins', 'let _ ← pubkeyEq addrOut (AccountView.keyPtr pins)'),
 ('E04', 'SolanaM.require (bump.toUInt64 == (← requireCanonicalPins pins progId)) TErr.badPins', 'let _ ← requireCanonicalPins pins progId')]
def sh(c, **k): return subprocess.run(c, shell=True, capture_output=True, text=True, **k)
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
src = open(F).read(); bad = 0; print('test file', sha(T))
for m, a, b in MUT:
    if a: assert src.count(a) == 1, m
    print(m, '%s:%d' % (F, src[:src.index(a)].count('\n') + 1 if a else 0)); open(F, 'w').write(src.replace(a, b) if a else src)
    r = sh('./build.sh mut')
    if r.returncode or 'refinement   : CERTIFIED' not in r.stdout: print(m, 'DOES NOT BUILD', (r.stdout + r.stderr)[-2500:]); bad = 1; continue
    h = sha('build/mut.so')
    t = sh('cd %s && cargo +1.98.1 test --test addon_earn_pins -- --ignored --nocapture 2>&1' % H, env=dict(os.environ, SCENARIO_ELF_OVERRIDE='earn_tranche=%s/build/mut.so' % os.getcwd())).stdout
    v = re.search(r'^VERDICT addon-earn-pins-one-address (.*)$', t, re.M)
    if not v: print(m, 'NO ROW RAN', t[-1500:]); bad = 1
    elif 'test result: ok. 1 passed' in t: print('%s %s the row passes  [earn_tranche %s]' % (m, 'ALIVE' if a else 'CONTROL', h))
    else: print('%s killed by addon_earn_pins_one_address: %s  [earn_tranche %s]' % (m, v.group(1)[:200], h))
    sys.stdout.flush()
open(F, 'w').write(src); sys.exit(bad)
