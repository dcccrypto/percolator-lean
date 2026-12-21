#!/usr/bin/env python3
# Negative tests of ci/check-btranche-evidence.sh (r16b, council lean-buffertranche-r14 #2): the committed summary passes, and each
# broken copy is refused (16-hex prefixes, a changed count, a missing `runs:` dir, a raw result that failed or names another ELF, a
# dropped suite line, the old r16 summary). No build and no chain: the binding to the rebuilt ELF itself is ci/check-btranche-elf.sh.
import os, re, shutil, subprocess, sys, tempfile
sys.dont_write_bytecode = True
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CHECK = './ci/check-btranche-evidence.sh'
LIST = [l.strip() for l in open('ci/btranche-evidence.txt') if l.strip()]
assert len(LIST) == 1, 'expected one committed summary'
SUM = LIST[0]
TXT = open(SUM).read()
RUNS = re.search(r'^runs: (\S+)$', TXT, re.M).group(1)
H = open('ci/btranche-elf-hashes.txt').read().split()[0]
tmp = tempfile.mkdtemp(prefix='bt-evid-')
fails = []

def run(text, name, runs=None):
    p = os.path.join(tmp, name + '.txt')
    if runs is not None:
        text = re.sub(r'^runs: \S+$', 'runs: ' + runs, text, flags=re.M)
    open(p, 'w').write(text)
    lp = os.path.join(tmp, name + '.list')
    open(lp, 'w').write(p + '\n')
    r = subprocess.run([CHECK, lp], capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip().splitlines()[-1:] or ['']

def must(ok_expected, text, name, runs=None):
    rc, last = run(text, name, runs)
    good = (rc == 0) == ok_expected
    print(('ok   ' if good else 'BAD  ') + name + ': exit %d %s' % (rc, last[0]))
    if not good: fails.append(name)

def raw_copy(edit):
    d = os.path.join(tmp, 'runs-' + str(len(os.listdir(tmp))))
    shutil.copytree(RUNS, d)
    r = sorted(f for f in os.listdir(d) if f.endswith('-main.result'))[0]
    p = os.path.join(d, r)
    if edit is None: os.remove(p)
    else: open(p, 'w').write(edit(open(p).read()))
    return d

def one(pat, rep, text=TXT):
    n = len(re.findall(pat, text, re.M)); assert n >= 1, pat
    return re.sub(pat, rep, text, count=1, flags=re.M)

must(True, TXT, 'committed')
must(False, TXT.replace('ELFs: v7 ' + H, 'ELFs: v7 ' + H[:16]), 'elf-16hex')
must(False, one(r'^(client: client/btranche\.ts [0-9a-f]{16})[0-9a-f]{48}$', r'\1'), 'client-16hex')
must(False, one(r'(\(test btranche-e2e\.ts [0-9a-f]{16})[0-9a-f]{48}\)', r'\1)'), 'test-16hex')
must(False, one(r'(\(test btranche-findings9-e2e\.ts )[0-9a-f]{64}\)', r'\g<1>' + '0' * 64 + ')'), 'test-file-other-sha')
must(False, one(r'^(== v7main .*: )(\d+)( ok / 0 failed)', lambda m: m.group(1) + str(int(m.group(2)) + 1) + m.group(3)), 'count-changed')
must(False, re.sub(r'^runs: \S+\n', '', TXT, flags=re.M), 'no-runs-line')
must(False, TXT, 'raw-exit-1', raw_copy(lambda s: s.replace(': exit 0 | ', ': exit 1 | ')))
must(False, TXT, 'raw-other-elf', raw_copy(lambda s: s.replace(' | elf ' + H, ' | elf ' + '0' * 64)))
must(False, TXT, 'raw-missing', raw_copy(None))
must(False, one(r'^== f9-v7 .*\n', ''), 'suite-line-dropped')
old = 'e2e/out/btranche-r16-summary.txt'
if os.path.exists(old):
    must(False, open(old).read(), 'old-r16-summary')
shutil.rmtree(tmp)
if fails:
    print('FAIL: evidence check accepted', fails); sys.exit(1)
print('OK: evidence binding refuses every broken copy')
