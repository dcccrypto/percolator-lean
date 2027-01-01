#!/usr/bin/env python3
# mut.py SHARD OF: each mutant changes one guard, constant or write of this change; the program is built and the rows run on it.
import hashlib, os, re, subprocess, sys
V, M = 'Percolator/Vault/Impl/VaultDsl.lean', 'Percolator/Matchers/Impl/OracleAmmDsl.lean'
T = 'svm-runner/src/matcher_vault_tests.rs'
SPEC = '''  specialize (do
    check (← same (.owner vault) .program) Err.illegalOwner
    check ((← size vault) == PvOff.size) Err.invalidAccountData
    check ((← tag vault PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic)
    (fun p => checkPvVault (p.slot vault) p.pid) rfl
'''
def spec(drop):
    l = ['  check (← same (.owner vault) .program) Err.illegalOwner', '  check ((← size vault) == PvOff.size) Err.invalidAccountData',
         '  check ((← tag vault PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic']
    return '\n'.join(x for i, x in enumerate(l) if i != drop) + '\n'
STAMP, DUE = 'a.stamp < a.epoch && 0 < a.pending', 'slot < lockEnd || slot < a.unlock'
Q = 'outside <= rest / 4'
OUT, REST = ['(LeanSVM.Verify.Query.Scalar.sub a.%s (releaseOthers a.armed a.pending)).bind' % x for x in ('queued', 'total')]
PURE = '(Pure.pure a.%s : LeanSVM.Verify.Query.Scalar UInt64).bind'
MUT = [
 ('V00', V, '', ''), # control: nothing changed
 ('V02', V, '  check (← writable vault) Err.invalidAccountData\n', ''),
 ('V03', V, '  check (← writable receipt) Err.invalidAccountData\n', ''),
 ('V04', V, SPEC, spec(0)), ('V05', V, SPEC, spec(1)), ('V06', V, SPEC, spec(2)),
 ('V07', V, '  check (← same (.owner receipt) .program) Err.illegalOwner\n', ''),
 ('V08', V, '  check ((← size receipt) == PvRecOff.size) Err.invalidAccountData\n', ''),
 ('V09', V, '  check ((← tag receipt PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic\n', ''),
 ('V10', V, '  check (← same (.field receipt PvRecOff.vault) (.account vault)) VErr.vaultMismatch\n', ''),
 ('V11', V, STAMP, '0 < a.pending'), ('V12', V, STAMP, 'a.stamp < a.epoch'), ('V13', V, STAMP, 'a.stamp <= a.epoch && 0 < a.pending'),
 ('V14', V, Q, 'rest <= rest'), ('V15', V, Q, Q[:-1] + '3'), ('V16', V, Q, Q.replace('<=', '<')),
 ('V01', V, OUT, PURE % 'pending'), # the limit for each request alone
 ('V26', V, 'require (old <= slot)', 'require (old <= old)'), ('V27', V, 'require (old <= slot)', 'require (old < slot)'),
 ('V28', V, 'RELEASE_MIN_AGE : UInt64 := 150', 'RELEASE_MIN_AGE : UInt64 := 149'),
 ('V17', V, REST, PURE % 'total'),
 ('V18', V, '  if armed >= pending then armed - pending else 0\n', '  if armed >= pending then armed else 0\n'),
 ('V19', V, DUE, 'slot < a.unlock'), ('V20', V, DUE, 'slot < lockEnd'), ('V21', V, DUE, 'slot <= lockEnd || slot < a.unlock'),
 ('V22', V, DUE, 'slot < lockEnd || slot <= a.unlock'), ('V23', V, DUE, 'slot <= slot'),
 ('V24', V, '    Pure.pure ⟨pvArmedAfter a.epoch a.stamp a.armed a.pending⟩\n', '    Pure.pure ⟨a.armed⟩\n'),
 ('V25', V, 'fields₂ := fun a _ _ => .put PvRecOff.magic (pvStampWord a.epoch) .nil', 'fields₂ := fun a _ _ => .put PvRecOff.magic (pvStampWord a.stamp) .nil'),
 ('M01', M, 'SolanaM.require (mode == 1 || (isRamping &&& 3) == 0)', 'SolanaM.require (mode == 1 || (isRamping &&& 2) == 0)'),
 ('M02', M, 'let skewBps := if (isRamping &&& 3) != 0', 'let skewBps := if (isRamping &&& 2) != 0'),
 ('M03', M, '(if (isRamping &&& 2) != 0 then 0 else authMag)', 'authMag'),
]
def section(src, f):  # Op 10's own text only: the same lines stand in Op 5 and Op 6
    if f == M: return 0, len(src)
    return src.index('/-! ### Op 10 `ReleaseEarlyRequest` -/'), src.index('/-! ### Op 7 / Op 8 vault AMM exit guards -/')
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def sh(c, **k): return subprocess.run(c, shell=True, capture_output=True, text=True, **k)
if sys.argv[1] == 'check':
    for m, f, a, b in MUT:
        src = open(f).read(); i, j = section(src, f); n = src[i:j].count(a) if a else 1
        line = src[:i + src[i:j].index(a)].count('\n') + 1 if a else 0
        print(m, '%s:%d' % (f, line), n); assert n == 1, m
    sys.exit()
k, n = int(sys.argv[1]), int(sys.argv[2]); bad = 0
print('test file', sha(T))
todo = [MUT[0]] + [x for i, x in enumerate(MUT[1:]) if i % n == k]
L = '.lake/packages/lean-svm/.lake/build'; env = dict(os.environ, LEAN_PATH=L + '/lib/lean:.lake/build/lib/lean')
for m, f, a, b in todo:
    src = open(f).read(); i, j = section(src, f)
    if a: assert src[i:j].count(a) == 1, m
    open(f, 'w').write(src[:i] + (src[i:j].replace(a, b) if a else src[i:j]) + src[j:])
    mod, out = ('PercolatorVault', 'percolator_vault') if f == V else ('OracleAmmMatcher', 'oracle_amm_matcher')
    base = {p: open('build/%s.so' % p, 'rb').read() for p in ('percolator_vault', 'oracle_amm_matcher')}
    r = sh('lake build Percolator.%s && %s/bin/lean-svm build Percolator.%s Percolator.%s.entrypoint -o build/%s.so --certify' % (mod, L, mod, mod, out), env=env)
    if r.returncode or 'refinement   : CERTIFIED' not in r.stdout:
        print('%s DOES NOT BUILD\n%s' % (m, (r.stdout + r.stderr)[-2500:])); bad = 1
    else:
        h = sha('build/%s.so' % out)
        t = sh('cd svm-runner && cargo +1.98.1 test --release matcher_vault 2>&1').stdout
        rows = re.findall(r'^test \S*::(\w+) \.\.\. FAILED', t, re.M); ok = re.search(r'test result: .*?(\d+) passed; (\d+) failed', t)
        if not ok: print(m, 'NO ROW RAN', t[-1500:]); bad = 1
        elif not rows: print('%s %s all %s rows pass  [%s %s]' % (m, 'CONTROL' if not a else 'ALIVE', ok.group(1), out, h))
        for row in rows:
            msg = re.search(r"thread '\S*::%s' .*?panicked at (\S+)\n(.*(?:\n.*){0,2})" % row, t)
            print('%s killed by %s at %s: %s  [%s %s]' % (m, row, msg.group(1), re.sub(r'\s+', ' ', msg.group(2))[:170], out, h))
    for p, d in base.items(): open('build/%s.so' % p, 'wb').write(d)
    open(f, 'w').write(src); sys.stdout.flush()
sys.exit(bad)
