#!/usr/bin/env python3
# Check the BufferTranche r12c batch (lane lean-launcher-fix12, council lean-buffertranche-r6 owner patch; pre-council items 2, 8, 10):
#  - lz12-btf8-red-rev (BT 269bf314 + launcher 7be44d61 + reviewed client) fails EXACTLY the r12 rows BT17 BT18 BT18b BT19 BT20;
#  - every GREEN run (7 suites x 2) on BT 741c7310 (head) is clean (0 failed);
#  - every mutant (rebuilt at head, kept in the lane's evidence/bt-mutants) fails its NAMED row(s) as assertions; a ".fatal" row is
#    accepted only AFTER all named rows have failed (a cascade in a later row), never before or instead of them;
#    the ELF hash on its line equals the kept ELF (SHA256SUMS);
#  - every run has a "bind:" line: Core / IM / adapter pins, the component, the launcher (r12c; 7be44d61 on the reviewed pair), the relay
#    (9411878f, the head pin after the FeedRelay fix9 sync) and the test file, whose sha256 equals the file now.
# Usage: check-bt-mutants-r12.py <summary> <bt-mutants dir>
import re, sys, os, hashlib
S, MD = sys.argv[1], sys.argv[2]
E2E = os.path.dirname(os.path.abspath(__file__))
PFX = 'lz12'
BT_HEAD, LAUNCHER, LAUNCHER_REV, RELAY, BT_REV = '741c73103388e819', '1bbfcddc589917cc', '7be44d61c484487b', '9411878ff1805b7c', '269bf314ae055ce0'
rid = lambda r: r.split('.', 1)[0]
runs, binds = {}, {}
for l in open(S):
    l = l.rstrip('\n')
    m = re.match(r'^(\S+): exit (\d+) \| (.*?) \| elf (\S+)(?: \| relay (\S+))? \| rows failed: ?(.*)$', l)
    if m: runs[m.group(1)] = (int(m.group(2)), m.group(3), m.group(4), m.group(6).split(), m.group(5)); continue
    m = re.match(r'^  (\S+) bind: (.*)$', l)
    if m: binds[m.group(1)] = m.group(2)
kept = {}
for l in open(os.path.join(MD, 'SHA256SUMS')):
    h, f = l.split(); kept[f] = h[:16]
v6 = {}
src = open(os.path.join(E2E, 'run-btranche-red-v6.sh')).read()
for s in re.search(r'ALL="(.*?)"', src, re.S).group(1).split():
    v, t, fam, row = s.split(':'); v6[v] = row
EXP = {f'btv6-red-{v}': ({row}, f'btranche6_{v}.so', True) for v, row in v6.items()}   # full row names
BT = lambda *ids: set(ids)
EXP.update({
  'bt7-red-noverifiednow': (BT('BT3', 'BT5', 'BT6'), 'btranche8_noverifiednow.so', False), 'bt7-red-liveonly': (BT('BT3', 'BT5', 'BT6'), 'btranche8_liveonly.so', False),
  'bt7-red-vnnoband': (BT('BT3'), 'btranche8_vnnoband.so', False), 'bt7-red-vnnocfgkey': (BT('BT6'), 'btranche8_vnnocfgkey.so', False),
  'bt6-red-noverifiednow': (BT('BT1'), 'btranche8_noverifiednow.so', False), 'bt6-red-vnnolive': (BT('BT1'), 'btranche9_vnnolive.so', False),
  'bt8-red-hasf1false': (BT('BT7'), 'btranche9_hasf1false.so', False), 'bt8-red-hasf1true': (BT('BT8'), 'btranche9_hasf1true.so', False),
  'bt8-red-f1nocursor': (BT('BT7', 'BT10', 'BT10d'), 'btranche9_f1nocursor.so', False), 'bt8-red-minaccts17': (BT('BT9'), 'btranche9_minaccts17.so', False),
  'bt8-red-vnnolive': (BT('BT12'), 'btranche9_vnnolive.so', False), 'bt8-red-vngapok': (BT('BT11'), 'btranche9_vngapok.so', False),
  'bt8-red-vnnocheckcfg': (BT('BT14'), 'btranche9_vnnocheckcfg.so', False), 'bt8-red-urnohalt': (BT('BT13'), 'btranche9_urnohalt.so', False),
  'bt8-red-nondlcfg': (BT('BT10a'), 'btranche10_nondlcfg.so', False), 'bt8-red-nondoc': (BT('BT10', 'BT10b'), 'btranche10_nondoc.so', False),
  'bt8-red-nondf0': (BT('BT10c'), 'btranche10_nondf0.so', False), 'bt8-red-nondf1': (BT('BT10', 'BT10d'), 'btranche10_nondf1.so', False),
  'bt8-red-vnband201': (BT('BT15'), 'btranche10_vnband201.so', False), 'bt8-red-vnband199': (BT('BT15'), 'btranche10_vnband199.so', False),
  'bt8-red-vnnoidentity': (BT('BT17', 'BT18', 'BT18b'), 'btranche12_vnnoidentity.so', False),
  'bt8-red-vnidnomarketid': (BT('BT18b'), 'btranche12_vnidnomarketid.so', False), 'bt8-red-vnidnoauth': (BT('BT17'), 'btranche12_vnidnoauth.so', False),
  'bt8-red-nocanonpool': (BT('BT19'), 'btranche12_nocanonpool.so', False),
})
SURVIVE_OK = {'bt6-red-liveonly': 'bt7-red-liveonly'}   # as fix8-fix11: LiveOnly keeps liveness, BT1's whole check
GREEN = [f'bt{s}-green-{i}' for i in (1, 2) for s in ('main', 'f3', 'f4', 'f5', 'f6', 'f7', 'f8')]
REV = {'BT17', 'BT18', 'BT18b', 'BT19', 'BT20'}
bad = 0
def say(ok, k, msg):
    global bad
    if not ok: bad += 1
    print(f"{'OK ' if ok else 'BAD'} {PFX}-{k}: {msg}")
def tests_ok(k):
    b = binds.get(f'{PFX}-{k}')
    if not b: return False, 'no bind line'
    m = re.search(r'\| test (\S+) ([0-9a-f]{16})', b)
    if not m: return False, f'bind without a test hash: {b}'
    h = hashlib.sha256(open(os.path.join(E2E, m.group(1)), 'rb').read()).hexdigest()[:16]
    return h == m.group(2), f'test {m.group(1)} {m.group(2)} (now {h})'
def bind_has(k, launcher):
    # the relay ELF: the run line's '| relay' field (run-one.sh computes it from the same FR_SO). The bind line's relay field is also
    # accepted; in the post-fix9-sync reruns it is garbled by a quoting bug in run-one.sh (fixed after), so the run line is the binding.
    b = binds.get(f'{PFX}-{k}', ''); r = runs.get(f'{PFX}-{k}')
    return f'launcher {launcher}' in b and (f'relay {RELAY}' in b or bool(r) and r[4] == RELAY)
k = 'btf8-red-rev'; r = runs.get(f'{PFX}-{k}')
if not r: say(False, k, 'missing')
else:
    rows = {rid(x) for x in r[3]}; to, tm = tests_ok(k)
    say(r[0] != 0 and rows == REV and r[2] == BT_REV and bind_has(k, LAUNCHER_REV) and to, k, f'reviewed pair: rows {sorted(rows)} (want exactly {sorted(REV)}); elf {r[2]}; {tm}')
for k in GREEN:
    r = runs.get(f'{PFX}-{k}')
    if not r: say(False, k, 'missing'); continue
    to, tm = tests_ok(k)
    say(r[0] == 0 and not r[3] and r[2] == BT_HEAD and r[4] == RELAY and bind_has(k, LAUNCHER) and to, k, f'{r[1]}; elf {r[2]}; {tm}')
for k, (want, elf, full) in sorted(EXP.items()):
    r = runs.get(f'{PFX}-{k}')
    if not r: say(False, k, 'missing'); continue
    got = set(r[3]) if full else {rid(x) for x in r[3]}
    # a ".fatal" row counts only as a cascade AFTER every named row already failed as an assertion (rows print in run order)
    fi = next((i for i, x in enumerate(r[3]) if x.endswith('.fatal')), len(r[3]))
    pre = set(r[3][:fi]) if full else {rid(x) for x in r[3][:fi]}
    fatal = [x for x in r[3] if x.endswith('.fatal')] if not want <= pre else []
    to, tm = tests_ok(k); hk = kept.get(elf)
    say(r[0] != 0 and want <= pre and not fatal and hk == r[2] and bind_has(k, LAUNCHER) and to, k,
        f'named {sorted(want)} failed {sorted(got)[:8]}{" FATAL " + str(fatal) if fatal else ""}; elf {r[2]} kept {elf} {hk}; {tm}')
for k, alt in SURVIVE_OK.items():
    r, a = runs.get(f'{PFX}-{k}'), runs.get(f'{PFX}-{alt}')
    say(bool(r) and bool(a) and a[0] != 0, k, f'survives this suite by design (exit {r[0] if r else "-"}); killed by {PFX}-{alt}: {bool(a) and a[0] != 0}')
built = set(kept); used = {e for (_, e, _) in EXP.values()} | {'btranche8_liveonly.so'}
say(built <= used, 'coverage', f'{len(built)} kept ELFs, {len(built - used)} without a run: {sorted(built - used)}')
print(f'{len(runs)} runs, {len(EXP) + len(GREEN) + 1} expected, {bad} bad')
sys.exit(1 if bad else 0)
