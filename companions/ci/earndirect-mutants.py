#!/usr/bin/env python3 -I -B
"""Mutants of Companions/EarnDirect.lean and which test kills each one.
  list            the mutants (id, line, before, after): every guard statement deleted, and the rule changes in SEM
  build [IDS]     compile them without certification into $WORK/<id>.so
  run   [IDS]     run the EarnDirect tests on each one (SCENARIO_ELF_OVERRIDE); the first failing test kills it
  table           print ci/earndirect-mutants.tsv from $WORK/kills.tsv and the reasons in WHY
  check           ci/earndirect-mutants.tsv has a row for every mutant of the current source, killed or with a reason (CI)
Env: WORK, JOBS (4), PIN_DIR, TEST_BINS (comma list of the built test binaries earn_direct_guards, earn_direct_attacks, earn_direct_core),
SCENARIO_ELF_DIRS, BASE_ELF (the unmodified program, default elfs/earn_direct.so), FASTC (a compiler `fastc MODULE ENTRY OUT` without the slow spill check; default lean-svm). Results: $WORK/build.tsv, $WORK/kills.tsv."""
import concurrent.futures as cf, os, re, subprocess, sys, threading

C = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HOME = os.path.expanduser('~')
SRC = C + '/Companions/EarnDirect.lean'
PIN = os.environ.get('PIN_DIR', os.path.realpath(C + '/../src/percolator-lean-a653dcf'))
WORK = os.environ.get('WORK', '/tmp/earndirect-mutants')
JOBS = int(os.environ.get('JOBS', '4'))
LSB = PIN + '/.lake/packages/lean-svm/.lake/build/bin/lean-svm'
LIBS = f'{PIN}/.lake/packages/lean-svm/.lake/build/lib/lean:{PIN}/.lake/build/lib/lean'
ENV = dict(os.environ, PATH=HOME + '/.elan/bin:' + os.environ['PATH'])
ENTRY = ['Companions.EarnDirect', 'Companions.EarnDirect.entrypoint']
GUARD = re.compile(r'(SolanaM\.require|requireKeyEq|requireNonDup|requireCover|requireClassMint|requireFunded|classOk|check[A-Z]\w*|verifyPda3|PercolatorVault\.(pvC|c)heck\w+)\b')

# rule changes: (id, text, replacement)
SEM = [
    ('S-notice-never-ends', 'if slot < (← checkedAdd64 (← loadU64 t TktOff.requestSlot) (← loadU64 cData CfgOff.juniorNotice)) then', 'if slot > 0 then'),
    ('S-firm-counts-leavers', '    requireCover firm claim', '    requireCover (← checkedSub64 navPost claim\') claim'),
    ('S-exit-rounds-up', '  let q ← mulDiv64 v T cap\n', '  let q ← mulDiv64Ceil v T cap\n'),
    ('S-mark-not-raised', '  raiseMark cData R cap T nav\n  return claim', '  return claim'),
    ('S-mark-not-raised-after-exit', '  raiseMark cData R\' cap\' T\' navPost\n  storeU64 t', '  storeU64 t'),
    ('S-mark-follows-down', '    if nav > (← satMulDiv R', '    if nav != (← satMulDiv R'),
    ('S-junior-exit-lifts-mark', '    storeU64 cData CfgOff.pendJ (← checkedSub64 (← loadU64 cData CfgOff.pendJ) x)\n    if slot <', '    storeU64 cData CfgOff.pendJ (← checkedSub64 (← loadU64 cData CfgOff.pendJ) x)\n    storeU64 cData CfgOff.markCap ((← loadU64 cData CfgOff.markCap) + (← loadU64 cData CfgOff.markCap) / 1000)\n    if slot <'),
    ('S-mint-senior-up', 'mulDiv64 aEff ss claim', 'mulDiv64Ceil aEff ss claim'),
    ('S-mint-junior-up', 'mulDiv64 aEff sj vj', 'mulDiv64Ceil aEff sj vj'),
    ('S-mark-of-nobody', '  if (← loadU64 cData CfgOff.seniorShares) > (← loadU64 cData CfgOff.seniorDead) then\n    if nav >', '  if true then\n    if nav >'),
    ('S-first-starts-afresh', "  raiseMark cData R' cap' T' navPost\n  tokenMintToSigned", "  if cls == 0 && (← loadU64 cData CfgOff.seniorShares) == (← checkedAdd64 (← loadU64 cData CfgOff.seniorDead) m) then\n    storeU64 cData CfgOff.markCap cap'\n    storeU64 cData CfgOff.markShares T'\n  tokenMintToSigned"),
    ('S-every-senior-resets-mark', "  raiseMark cData R' cap' T' navPost\n  tokenMintToSigned", "  if cls == 0 then\n    storeU64 cData CfgOff.markCap cap'\n    storeU64 cData CfgOff.markShares T'\n  tokenMintToSigned"),
    ('S-gain-not-pro-rata', 'let p ← satMulDiv (nav - hw) claim hw', 'let p := nav - hw'),
    ('S-gain-rounded-to-hundreds', '(if p < nav - hw then p else nav - hw) bps BPS_DEN', '((if p < nav - hw then p else nav - hw) / 300 * 300) bps BPS_DEN'),
    ('S-gain-under-the-floor', '(if p < nav - hw then p else nav - hw) bps BPS_DEN', '(if p < nav - hw then p else nav - hw) (bps - bps / 50) BPS_DEN'),
    ('S-below-mark-ignored', '(← checkedAdd64 BPS_DEN (← loadU64 ix.ptr 24))', '(← checkedAdd64 BPS_DEN 1000000000000)'),
    ('S-rounding-to-the-depositor', "navOld ← navU R cap' T'", 'navOld ← navU R cap T'),
    ('S-rounding-not-shared-out', "  let _ ← syncCfg cData R cap' T' navOld\n", "  let _ ← syncCfg cData R cap T (← navU R cap T)\n"),
    ('S-ticket-keeps-shares', 'storeU64 t TktOff.shares (b - x)', 'storeU64 t TktOff.shares (b - x + x / 2)'),
    ('S-exit-pays-all-shares', 'cpiPvAny pvProg vault (n - 4) 3 q 0', 'cpiPvAny pvProg vault (n - 4) 3 (q + q / 100) 0'),
]


def mutants():
    text = open(SRC).read(); L = text.split('\n'); out = []; depth = 0
    for i, l in enumerate(L):
        doc = depth > 0 or l.lstrip().startswith(('/-', '--'))
        depth += l.count('/-') - l.count('-/')
        if doc: continue
        pos = 0; n = 0
        for part in l.split(';'):
            body = part.lstrip(); lead = len(part) - len(body)
            if body.startswith(('def ', '@[')) and ':= ' in body:
                k = body.rindex(':= ') + 3 if 'SolanaM Unit := ' in body else 0
                body = body[k:]; lead += k
            if GUARD.match(body):
                n += 1; a = pos + lead; j = i + 1
                if ';' not in l:
                    ind = len(l) - len(l.lstrip())
                    while j < len(L) and L[j].strip() and len(L[j]) - len(L[j].lstrip()) > ind: j += 1
                    new = [l[:a] + 'pure ()'] + [''] * (j - i - 1)
                else:
                    new = [l[:a] + 'pure ()' + l[a + len(body.rstrip()):]]
                out.append((f'L{i+1}.{n}', i + 1, ' '.join(x.strip() for x in ([l[a:a + len(body)]] + L[i + 1:j])), 'pure ()', '\n'.join(L[:i] + new + L[j:])))
            pos += len(part) + 1
    for mid, a, b in SEM:
        if text.count(a) != 1: sys.exit(f'{mid}: {text.count(a)} matches')
        out.append((mid, text[:text.index(a)].count('\n') + 1, ' '.join(a.split()), ' '.join(b.split()), text.replace(a, b)))
    return out


# survivors: why no test can tell (regular expression on the text of the guard, reason)
WHY = [
    (r'^SolanaM.require \(rc == 0\)', 'the runtime ends the transaction itself when this call fails'),
    (r'^SolanaM.require \(!\(← AccountView.isSigner (pda|pins)\)\)', 'nobody can sign for this address outside the program'),
    (r'^requireNonDup (cfg|pins)$', 'the first account of the list cannot repeat an earlier one'),
    (r'^requireNonDup (dexVault|vaultAuth)$', 'fwdLoop makes the same check with the same error before the CPI'),
    (r'^PercolatorVault.checkSplTokenProg tokProg$', 'the vault makes the same check with the same error in the CPI'),
    (r'\((claim|vj) > 0\) DErr.sharesZero', 'the division by this number right after it refuses 0 as well'),
    (r'navPost > navOld', 'second line: the vault takes the whole amount or fails; at worst the deposit mints 0 and stops at the next check'),
    (r'checkedAdd64 navPost v', 'second line: cannot fail with the vault\'s rounding (theorem exit_nav)'),
    (r'(ownerPtr selfProg|dataLen selfProg|loadU32 spData 0)', 'the key check before it says it is this program, and the checks of the program data behind it refuse any other loader'),
    (r'keyPtr (percProg|pvProg)\) progId', 'it would repeat the account selfProg, which requireNonDup refuses'),
    (r'(dataLen pins\) == 0|ownerPtr pins\) \(AccountView.keyPtr sysProg)', 'the system program refuses to allocate or assign an account in use'),
]
TSV = C + '/ci/earndirect-mutants.tsv'


def table():
    k = {r[0]: r[1:] for r in (l.rstrip('\n').split('\t') for l in open(f'{WORK}/kills.tsv'))}
    b = {r[0]: r[1] for r in (l.split('\t') for l in open(f'{WORK}/build.tsv'))}
    for m in M:
        if m[0] in k and k[m[0]][0] == 'KILLED': v = ('KILLED', k[m[0]][1])
        elif b.get(m[0]) == 'INVALID': v = ('NOT-BUILT', 'the compiler refuses the program without this guard (stack bounds)')
        else: v = ('EQUIVALENT', next((w for r, w in WHY if re.search(r, m[2])), 'NO REASON'))
        print(m[0], m[2], m[3], *v, sep='\t')


def check():
    rows = [l.rstrip('\n').split('\t') for l in open(TSV)]; bad = []
    if [r[:3] for r in rows] != [[m[0], m[2], m[3]] for m in M]: bad.append('the rows are not the mutants of the current source: run build, run, table')
    for r in rows:
        if r[3] not in ('KILLED', 'EQUIVALENT', 'NOT-BUILT') or r[4] in ('', 'NO REASON', 'no test name'): bad.append('\t'.join(r))
        if r[0].startswith('S-') and r[3] != 'KILLED': bad.append('rule change not killed: ' + r[0])
    have = set(re.findall(r'^\s*fn (\w+)\(', ''.join(open(f'{C}/tools/scenario-harness/tests/earn_direct_{b}.rs').read() for b in ('attacks', 'core', 'guards')), re.M))
    bad += [f'{r[0]}: no such test: {t}' for r in rows if r[3] == 'KILLED' for t in r[4].split(',') if t not in have]
    n = sum(r[3] == 'KILLED' for r in rows)
    print('\n'.join(bad) or f'mutants OK: {n} of {len(rows)} killed, {len(rows) - n} with a reason'); sys.exit(bool(bad))


lock = threading.Lock()
def rec(f, *c):
    with lock, open(f'{WORK}/{f}', 'a') as h: h.write('\t'.join(map(str, c)) + '\n')
    print(*c, flush=True)


def build(m):
    mid, src = m[0], m[4]; d = f'{WORK}/b/{mid}'; os.makedirs(d + '/Companions', exist_ok=True)
    open(d + '/Companions/EarnDirect.lean', 'w').write(src)
    p = subprocess.run(['lake', 'env', 'lean', f'--root={d}', '-o', d + '/Companions/EarnDirect.olean', '-i', d + '/Companions/EarnDirect.ilean', d + '/Companions/EarnDirect.lean'], cwd=C, env=ENV, capture_output=True, text=True)
    if p.returncode: return rec('build.tsv', mid, 'INVALID', (p.stdout + p.stderr)[:200].replace('\n', ' '))
    cc = [os.environ['FASTC'], *ENTRY, f'{WORK}/{mid}.so'] if 'FASTC' in os.environ else [LSB, 'build', *ENTRY, '-o', f'{WORK}/{mid}.so']
    q = subprocess.run(cc, cwd=C, env=dict(ENV, LEAN_PATH=f'{d}:{LIBS}'), capture_output=True, text=True)
    subprocess.run(['rm', '-rf', d])
    rec('build.tsv', mid, 'BUILT' if q.returncode == 0 else 'INVALID', '' if q.returncode == 0 else (q.stdout + q.stderr)[-200:].replace('\n', ' '))


def tests(so):
    """the first test binary that fails on this ELF: its failed tests; None if all pass"""
    for b in os.environ['TEST_BINS'].split(','):
        sel = ['new', 'r6_4', 'lows', 'no_tranche', 's1_', 's2_', 'm1_', 'm2_', 'm3_', 'm4_', 'm5_', 'm6_', 'm7_', 'm8_', 'm9_', 'n1_', 'n2_', 'n3_', '--skip', '_b1', '--skip', '_b2', '--skip', '_b3'] if 'attacks' in b else []
        p = subprocess.run([b, *sel, '--test-threads=2'], cwd=C + '/tools/scenario-harness', capture_output=True, text=True, timeout=900,
                           env=dict(os.environ, SCENARIO_ELF_OVERRIDE=f'earn_direct={so}', SCENARIO_REQUIRE_ELFS='1', EARN_DIRECT_SEEDS=os.environ.get('EARN_DIRECT_SEEDS', '2')))
        if p.returncode: return ','.join(re.findall(r'^test (\S+) \.\.\. FAILED', p.stdout, re.M)) or 'no test name'


def run(m):
    mid = m[0]; so = f'{WORK}/{mid}.so'
    if not os.path.exists(so): return
    bad = tests(so)
    rec('kills.tsv', mid, *(('KILLED', bad) if bad else ('SURVIVED', m[2][:140])))


if __name__ == '__main__':
    M = mutants(); cmd = sys.argv[1]
    if len(sys.argv) > 2: want = set(sys.argv[2].split(',')); M = [m for m in M if m[0] in want]
    if cmd == 'list':
        for m in M: print(*m[:3], m[3], sep='\t')
    elif cmd in ('table', 'check'): globals()[cmd]()
    else:
        os.makedirs(WORK, exist_ok=True)
        if cmd == 'run':  # a test that fails on the program itself proves nothing about a mutant
            bad = tests(os.environ.get('BASE_ELF', C + '/tools/scenario-harness/elfs/earn_direct.so'))
            if bad: sys.exit(f'the unmodified program fails: {bad}')
        with cf.ThreadPoolExecutor(JOBS) as ex: list(ex.map(build if cmd == 'build' else run, M))
