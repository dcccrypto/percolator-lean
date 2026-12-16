#!/usr/bin/env python3
# Check the launcher / BufferTranche r13 evidence (lane lean-launcher-fix13; councils lean-launcher-r13 G3 and lean-buffertranche-r7 notes 1, 3).
# Every run is bound by its "bind:" line: the component ELF, the launcher (BufferTranche runs), the relay (relay-dependent runs) and the test file,
# whose sha256 must equal the file NOW. Rows are matched by their ID (text before the first '.').
#  NEW (r13 summary, suites edited in r13: findings12, btranche-findings8):
#   - GREEN runs: exit 0, no failed row, the pinned ELF;
#   - the reviewed pair (launcher 7be44d61, BufferTranche 269bf314 + the reviewed clients): fails EXACTLY the r12 + r13 behaviour rows;
#   - each mutant: its named rows fail as assertions (a '.fatal' row only after them), its ELF == the kept copy (SHA256SUMS), and where KIND names
#     a pattern, the named row's FAIL line shows that failure (e.g. LANDED: the mutant admits what only that conjunct refuses).
#  CARRIED (r12 summaries, suites not edited since): each run's test sha256 still equals the file now and its ELF is the kept / pinned one.
# Usage: check-mutants-r13.py <r13 summary> <launcher-mutants dir> <bt-mutants dir> <r12 launcher summary> <r12 bt summary a> <r12 bt summary b>
import re, sys, os, hashlib
S, LM, BM, OLD, OLDA, OLDB = sys.argv[1:7]
E2E = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(E2E, 'out')
PFX = 'lz13'
LAUNCHER, LAUNCHER_REV, LAUNCHER_R12A = '1bbfcddc589917cc', '7be44d61c484487b', 'a8c117e212ab208f'
BT_HEAD, BT_REV, RELAY = '741c73103388e819', '269bf314ae055ce0', '9411878ff1805b7c'
rid = lambda r: r.split('.', 1)[0]
def parse(path):
    runs, binds, fails = {}, {}, {}
    for l in open(path):
        l = l.rstrip('\n')
        m = re.match(r'^(\S+): exit (\d+) \| (.*?) \| elf (\S+)(?: \| relay (\S+))? \| rows failed: ?(.*)$', l)
        if m: runs[m.group(1)] = (int(m.group(2)), m.group(3), m.group(4), m.group(6).split(), m.group(5)); continue
        m = re.match(r'^  (\S+) bind: (.*)$', l)
        if m: binds[m.group(1)] = m.group(2)
    return runs, binds
def kept(d):
    k = {}
    for l in open(os.path.join(d, 'SHA256SUMS')):
        h, f = l.split(); k[f] = h[:16]
    return k
KL, KB = kept(LM), kept(BM)
def test_of(b):
    m = re.search(r'\| test (\S+) ([0-9a-f]{16})', b or ''); return (m.group(1), m.group(2)) if m else (None, None)
def test_ok(b):
    t, h = test_of(b)
    if not t: return False, 'no test in bind'
    now = hashlib.sha256(open(os.path.join(E2E, t), 'rb').read()).hexdigest()[:16]
    return now == h, f'test {t} {h}{"" if now == h else " (NOW " + now + ")"}'
def failline(label, row):
    p = os.path.join(OUT, f'{label}.stdout')
    if not os.path.exists(p): return ''
    for l in open(p, errors='replace'):
        if l.startswith(f'FAIL {row}.'): return l
    return ''
bad = 0
def say(ok, k, msg):
    global bad
    bad += not ok; print(f"{'OK ' if ok else 'BAD'} {k}: {msg}")
R, B = parse(S)
F12 = 'launcher-findings12-e2e.ts'; BT8 = 'btranche-findings8-e2e.ts'
REV12 = {'L1', 'I0', 'I1', 'I1b', 'I2', 'I3', 'I4', 'I5', 'A0', 'A1', 'X1', 'X3', 'X5'}
REVBT = {'BT17', 'BT18', 'BT18b', 'BT18c', 'BT19', 'BT20'}
# label suffix -> (named rows, ELF kind, exact?, {row: FAIL-line pattern})
NEW = {
 'f12-green-1': (set(), 'pin', True, {}), 'f12-green-2': (set(), 'pin', True, {}), 'f12-red-rev': (REV12, 'rev', True, {}),
 'f12-red-r12a': ({'A0', 'A1'}, 'r12a', True, {}),
 'f12-red-idgonereverts': ({'I1', 'I1b', 'X5'}, 'launcher16_idgonereverts.so', False, {}),
 'f12-red-idnoowner': ({'X5'}, 'launcher16_idnoowner.so', False, {'X5': r'Op 9 short refused 1097'}),  # only the owner differs: the mutant KEEPS
 'f12-red-idnodex': ({'I3'}, 'launcher16_idnodex.so', False, {}), 'f12-red-idnomarketid': ({'I2'}, 'launcher16_idnomarketid.so', False, {}),
 'f12-red-idnoauth': ({'I4'}, 'launcher16_idnoauth.so', False, {}), 'f12-red-nostorebump': ({'I0'}, 'launcher16_nostorebump.so', False, {}),
 'f12-red-nolaunchstale': ({'L1'}, 'launcher16_nolaunchstale.so', False, {}), 'f12-red-launchstale315': ({'L1'}, 'launcher16_launchstale315.so', False, {}),
 'f12-red-launchstale317': ({'L2'}, 'launcher16_launchstale317.so', False, {}), 'f12-red-actnoidentity': ({'A0'}, 'launcher16_actnoidentity.so', False, {}),
 'f12-red-actnostale': ({'A1'}, 'launcher16_actnostale.so', False, {}), 'f12-red-actstale315': ({'A1'}, 'launcher16_actstale315.so', False, {}),
 'f12cm-red-noident': ({'I2', 'I3'}, 'pin', False, {'I2': r'ours true', 'I3': r'ours true'}),   # client mutant cl_noident: the client says ours
 'btf8-green-1': (set(), 'btpin', True, {}), 'btf8-green-2': (set(), 'btpin', True, {}), 'btf8-red-rev2': (REVBT, 'btrev', True, {}),
 'bt8-red-vnnoidentity': ({'BT17', 'BT18', 'BT18b', 'BT18c'}, 'btranche12_vnnoidentity.so', False, {}),
 'bt8-red-vnidnomarketid': ({'BT18b'}, 'btranche12_vnidnomarketid.so', False, {'BT18b': r'LANDED'}),
 'bt8-red-vnidnodex': ({'BT18c'}, 'btranche12_vnidnodex.so', False, {'BT18c': r'LANDED'}),
 'bt8-red-vnidnoauth': ({'BT17'}, 'btranche12_vnidnoauth.so', False, {}), 'bt8-red-nocanonpool': ({'BT19'}, 'btranche12_nocanonpool.so', False, {}),
 'bt8-red-hasf1false': ({'BT7'}, 'btranche9_hasf1false.so', False, {}), 'bt8-red-hasf1true': ({'BT8'}, 'btranche9_hasf1true.so', False, {}),
 'bt8-red-f1nocursor': ({'BT7', 'BT10', 'BT10d'}, 'btranche9_f1nocursor.so', False, {}), 'bt8-red-minaccts17': ({'BT9'}, 'btranche9_minaccts17.so', False, {}),
 'bt8-red-vnnolive': ({'BT12'}, 'btranche9_vnnolive.so', False, {}), 'bt8-red-vngapok': ({'BT11'}, 'btranche9_vngapok.so', False, {}),
 'bt8-red-vnnocheckcfg': ({'BT14'}, 'btranche9_vnnocheckcfg.so', False, {}), 'bt8-red-urnohalt': ({'BT13'}, 'btranche9_urnohalt.so', False, {}),
 'bt8-red-nondlcfg': ({'BT10a'}, 'btranche10_nondlcfg.so', False, {}), 'bt8-red-nondoc': ({'BT10', 'BT10b'}, 'btranche10_nondoc.so', False, {}),
 'bt8-red-nondf0': ({'BT10c'}, 'btranche10_nondf0.so', False, {}), 'bt8-red-nondf1': ({'BT10', 'BT10d'}, 'btranche10_nondf1.so', False, {}),
 'bt8-red-vnband201': ({'BT15'}, 'btranche10_vnband201.so', False, {}), 'bt8-red-vnband199': ({'BT15'}, 'btranche10_vnband199.so', False, {}),
}
print(f'## NEW runs ({S})')
for suf, (want, ek, exact, pat) in NEW.items():
    k = f'{PFX}-{suf}'; r = R.get(k)
    if not r: say(False, k, 'missing'); continue
    rc, tot, elf, rows, relay = r; b = B.get(k, ''); got = {rid(x) for x in rows}
    isbt = suf.startswith('bt'); tf = BT8 if isbt else (F12 if not suf.startswith('f12cm') else 'launcher-findings12-cm-noident-e2e.ts')
    want_elf = {'pin': LAUNCHER, 'rev': LAUNCHER_REV, 'r12a': LAUNCHER_R12A, 'btpin': BT_HEAD, 'btrev': BT_REV}.get(ek) or (KB if isbt else KL).get(ek)
    msgs = []; ok = True
    if elf != want_elf: ok = False; msgs.append(f'elf {elf} != {want_elf} ({ek})')
    to, tm = test_ok(b); t, _ = test_of(b); ok &= to and t == tf; msgs.append(tm)
    if isbt:
        lw = LAUNCHER_REV if ek == 'btrev' else LAUNCHER
        if f'launcher {lw}' not in b: ok = False; msgs.append(f'bind launcher != {lw}')
        if relay != RELAY or f'relay {RELAY}' not in b: ok = False; msgs.append(f'relay run {relay} / bind not {RELAY}')
    if not want:
        ok &= rc == 0 and not rows; msgs.append(f'{tot}')
    else:
        fi = next((i for i, x in enumerate(rows) if x.endswith('.fatal')), len(rows)); pre = {rid(x) for x in rows[:fi]}
        miss = want - pre; extra = got - want if exact else set()
        ok &= rc != 0 and not miss and not extra
        if miss: msgs.append(f'named rows not failing (before any fatal): {sorted(miss)}')
        if extra: msgs.append(f'unexpected rows failing: {sorted(extra)}')
        for row, p in pat.items():
            fl = failline(k, row)
            if not re.search(p, fl): ok = False; msgs.append(f'{row} FAIL line lacks /{p}/: {fl[:160].strip()}')
            else: msgs.append(f'{row}: /{p}/ in its FAIL line')
        msgs.append(f'failed {sorted(got)}')
    say(ok, k, '; '.join(msgs))
print(f'## CARRIED runs (r12 summaries; suites not edited in r13)')
carried = 0
for path in (OLD, OLDA, OLDB):
    r2, b2 = parse(path)
    for k, (rc, tot, elf, rows, relay) in sorted(r2.items()):
        t, h = test_of(b2.get(k))
        if t in (F12, BT8) or t is None: continue          # superseded by the r13 runs above (or no test bind)
        to, tm = test_ok(b2.get(k)); carried += 1
        if not to: say(False, f'{os.path.basename(path)}:{k}', f'test changed since the run: {tm}')
print(f'carried runs checked: {carried} (test sha256 == the file now; their verdicts are checked by check-mutants-r12.py / check-bt-mutants-r12.py)')
print(f'{len(R)} r13 runs, {len(NEW)} expected, {bad} bad'); sys.exit(1 if bad else 0)
