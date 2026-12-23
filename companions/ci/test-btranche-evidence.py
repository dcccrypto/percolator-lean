#!/usr/bin/env python3
# Negative tests of ci/check-btranche-evidence.sh (r16b, council lean-buffertranche-r14 #2; r16c, council r15 #3): the committed summary passes, and each
# broken copy is refused: 16-hex prefixes, another test sha, a changed count, no `runs:` line, a raw result that failed, names another ELF / client /
# test sha, lists a failed row or embeds a passing line in a failing one, a missing raw result or stdout, a FAIL row in the stdout, a dropped or
# duplicated suite line, a suite line pointed at another suite's run or at a run of another prefix, a client-unit count the log does not show, and the
# older r16 / r16b summaries. No build and no chain: the binding to the rebuilt ELF itself is ci/check-btranche-elf.sh.
import os, re, shutil, subprocess, sys, tempfile
sys.dont_write_bytecode = True
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CHECK = './ci/check-btranche-evidence.sh'
LIST = [l.strip() for l in open('ci/btranche-evidence.txt') if l.strip()]
assert len(LIST) == 1, 'expected one committed summary'
TXT = open(LIST[0]).read()
RUNS = re.search(r'^runs: (\S+)$', TXT, re.M).group(1)
H = open('ci/btranche-elf-hashes.txt').read().split()[0]
PFX = re.search(r'\| run ([A-Za-z0-9]+)-main \(test ', TXT).group(1)
tmp = tempfile.mkdtemp(prefix='bt-evid-')
fails = []
n = [0]

def must(ok_expected, text, name, runs=None):
    n[0] += 1
    p = os.path.join(tmp, name + '.txt')
    if runs is not None: text = re.sub(r'^runs: \S+$', 'runs: ' + runs, text, flags=re.M)
    open(p, 'w').write(text)
    lp = os.path.join(tmp, name + '.list'); open(lp, 'w').write(p + '\n')
    r = subprocess.run([CHECK, lp], capture_output=True, text=True)
    last = ((r.stdout + r.stderr).strip().splitlines() or [''])[-1].replace(tmp + '/', '')
    good = (r.returncode == 0) == ok_expected
    print(('ok   ' if good else 'BAD  ') + name + ': exit %d %s' % (r.returncode, last[:170]))
    if not good: fails.append(name)

def raw(fname, edit):
    """a copy of the raw run dir with `fname` edited (None: deleted); returns its path"""
    d = os.path.join(tmp, 'runs-%d' % n[0]); shutil.copytree(RUNS, d)
    p = os.path.join(d, fname)
    if edit is None: os.remove(p)
    else:
        old = open(p).read(); new = edit(old)   # read before the write opens (and truncates) the file
        assert old and new != old, 'raw edit of %s changed nothing' % fname
        open(p, 'w').write(new)
    return d

def one(pat, rep, text=TXT):
    assert re.search(pat, text, re.M), pat
    return re.sub(pat, rep, text, count=1, flags=re.M)

main = PFX + '-main.result'
line = lambda lab: re.search(r'^== %s .*$' % re.escape(lab), TXT, re.M).group(0)
must(True, TXT, 'committed')
must(False, TXT.replace('ELFs: v7 ' + H, 'ELFs: v7 ' + H[:16]), 'elf-16hex')
must(False, one(r'^(client: client/btranche\.ts [0-9a-f]{16})[0-9a-f]{48}$', r'\1'), 'client-16hex')
must(False, one(r'(\(test btranche-e2e\.ts [0-9a-f]{16})[0-9a-f]{48}\)', r'\1)'), 'test-16hex')
must(False, one(r'(\(test btranche-findings9-e2e\.ts )[0-9a-f]{64}\)', r'\g<1>' + '0' * 64 + ')'), 'test-file-other-sha')
must(False, one(r'^(== v7main .*: )(\d+)( ok / 0 failed)', lambda m: m.group(1) + str(int(m.group(2)) + 1) + m.group(3)), 'count-changed')
must(False, re.sub(r'^runs: \S+\n', '', TXT, flags=re.M), 'no-runs-line')
must(False, TXT, 'raw-exit-1', raw(main, lambda s: s.replace(': exit 0 | ', ': exit 1 | ')))
must(False, TXT, 'raw-exit-1-embeds-pass-text', raw(main, lambda s: s.replace(': exit 0 | ', ': exit 1 | %s: exit 0 | ' % main[:-7], 1)))
must(False, TXT, 'raw-other-elf', raw(main, lambda s: s.replace(' | elf ' + H, ' | elf ' + '0' * 64)))
must(False, TXT, 'raw-other-client', raw(main, lambda s: re.sub(r' \| client [0-9a-f]{64} ', ' | client ' + '1' * 64 + ' ', s)))
must(False, TXT, 'raw-other-test-sha', raw(main, lambda s: re.sub(r' \| test (\S+) [0-9a-f]{64} ', r' | test \1 ' + '2' * 64 + ' ', s)))
must(False, TXT, 'raw-rows-failed-listed', raw(main, lambda s: s.rstrip('\n') + 'L5.deposit-refused-while-deficit\n'))
must(False, TXT, 'raw-missing', raw(main, None))
must(False, TXT, 'stdout-missing', raw(PFX + '-f3.stdout', None))
must(False, TXT, 'stdout-has-FAIL-row', raw(PFX + '-f4.stdout', lambda s: s.rstrip('\n') + '\nFAIL X.y: injected\n'))
must(False, one(r'^== f9-v7 .*\n', ''), 'suite-line-dropped')
must(False, TXT.replace(line('f3-v7') + '\n', line('f9-v7') + '\n'), 'f9-duplicated-in-place-of-f3')
must(False, re.sub(r'\| run %s-(main|f[3-9]) \(' % PFX, '| run %s-f9 (' % PFX, TXT), 'all-suites-on-the-f9-run')
must(False, TXT.replace('run %s-f6 (' % PFX, 'run %s-f7 (' % PFX), 'f6-pointed-at-f7-run')
must(False, TXT.replace('run %s-f5 (' % PFX, 'run zz9-f5 ('), 'f5-run-of-another-prefix', raw(PFX + '-f5.result', lambda s: s.replace(PFX + '-f5:', 'zz9-f5:')))
must(False, one(r'(BTRANCHE CLIENT UNIT: )(\d+)', lambda m: m.group(1) + str(int(m.group(2)) + 5)), 'client-unit-count-not-in-log')
must(False, TXT, 'client-unit-log-missing', raw('client-unit.log', None))
must(False, TXT, 'client-unit-log-other-client', raw('client-unit.log', lambda s: re.sub(r'^client: client/btranche\.ts [0-9a-f]{64}', 'client: client/btranche.ts ' + '3' * 64, s)))
for old in ('e2e/out/btranche-r16-summary.txt', 'e2e/out/btranche-r16b-summary.txt'):
    if os.path.exists(old) and old != LIST[0]: must(False, open(old).read(), 'old-' + os.path.basename(old))
shutil.rmtree(tmp)
if fails:
    print('FAIL: evidence check accepted', fails); sys.exit(1)
print('OK: evidence binding refuses every broken copy (%d negatives)' % (n[0] - 1))
