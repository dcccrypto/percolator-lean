#!/usr/bin/env python3
# Check the launcher v10-r12 (lane lean-launcher-fix12) batch summary: every GREEN run clean (f4 P0 ENV excepted, as r11: it reads the LIVE devnet
# feed and fails the same way on the reviewed ELF); the RED runs on the r12-reviewed pair (launcher 7be44d61, BufferTranche 269bf314) fail EXACTLY
# on the r12 behaviour rows; the '-ctl-' runs (suites edited in r12, on the reviewed pair) pass; every r12 mutant RED with its named killing rows
# failing (subset); every carried mutant (rebuilt on the r12 code) fails at least one row that killed it in the fix11 batch
# (e2e/out/launcher-r11-summary.txt); every expected run present. Rows are matched by their ID (the text before the first '.').
import re, sys, os
S = sys.argv[1]; OLDF = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out/launcher-r11-summary.txt')
PFX = 'lz12'; OLDPFX = 'lf15'
NEW = {
 'f12-red-rev': {'L1', 'I0', 'I1', 'I1b', 'I2', 'I3', 'I4', 'I5', 'A0', 'A1'}, 'lr-red-rev': {'RI0'}, 'btf8-red-rev': {'BT17', 'BT18', 'BT18b', 'BT19', 'BT20'},
 'f12-red-idgonereverts': {'I1', 'I1b'}, 'f12-red-idnodex': {'I3'}, 'f12-red-idnomarketid': {'I2'},  # I5 (wallet oracle on a re-created market) differs in marketId AND oracleAuth: the oa conjunct still strips it
  'f12-red-idnoauth': {'I4'},
 'f12-red-nostorebump': {'I0'}, 'f12-red-nolaunchstale': {'L1'}, 'f12-red-launchstale315': {'L1'}, 'f12-red-launchstale317': {'L2'},
 'lr-red-idauthoneclass': {'A4c'}, 'lr-red-nostorebump': {'A4c'}, 'lr-red-launchstaleboth': {'RL0'},  # r12c: Activate checks the identity, so these die at the honest relay Activate (A4c, 903) before RI0
 'f12-red-r12a': {'A0', 'A1'}, 'f12-red-actnoidentity': {'A0'}, 'f12-red-actnostale': {'A1'}, 'f12-red-actstale315': {'A1'}, 'lr-red-actstaleboth': {'RT0', 'RT1'},  # the relay ms-300 rows: Activate refused 1095 (RI0 uses ms 600)
 'bt8-red-vnnoidentity': {'BT17', 'BT18', 'BT18b'}, 'bt8-red-vnidnomarketid': {'BT18b'}, 'bt8-red-vnidnoauth': {'BT17'}, 'bt8-red-nocanonpool': {'BT19'},
}
EXACT = {'f12-red-rev', 'lr-red-rev', 'btf8-red-rev', 'f12-red-r12a'}
SURVIVE_OK = {'f5-red-noumstatus': 'f6-red-noumstatus', 'bt6-red-liveonly': 'bt7-red-liveonly'}   # as fix8-fix11
ENV_ROWS = {'P0'}
RELAY_HEAD = '9411878ff1805b7c'   # ci/feedrelay-elf-hashes.txt at the synced head (FeedRelay fix9)
rid = lambda r: r.split('.', 1)[0]
def parse(path):
    d = {}
    for l in open(path):
        mm = re.match(r'^(\S+): exit (\d+) \| (.*?) \| elf (\S+)(?: \| relay (\S+))? \| rows failed: ?(.*)$', l.rstrip('\n'))
        if mm: d[mm.group(1)] = (int(mm.group(2)), mm.group(3), mm.group(4), {rid(r) for r in mm.group(6).split()}, mm.group(5))
    return d
old = {}
for k, v in parse(OLDF).items():
    mm = re.match(OLDPFX + r'-(?:(f11|f8|f7|f6|f5|f4|f3|lr|gate|bt6|bt7|bt8)-)?red-([a-z0-9]+)$', k)
    if mm and v[3] and mm.group(2) != 'rev': old[(mm.group(1) or 'red', mm.group(2))] = v[3]
cur = parse(S); bad = 0
BT_ONLY = lambda k: k.startswith(f'{PFX}-btv6-red-') or k == f'{PFX}-btf8-red-rev2'   # BufferTranche v6 mutants / 2nd reviewed pair: check-bt-mutants-r12.py
for k, (rc, tot, elf, rows, relay) in sorted(cur.items()):
    suf = k.split('-', 1)[1]; ok = True
    if BT_ONLY(k): print(f'  {k}: BufferTranche-only row, checked by check-bt-mutants-r12.py'); continue
    if '-green-' in k:
        ok = rc == 0 and not rows
        ev = cur.get(f'{PFX}-f4-envcheck-rev')
        if not ok and rows and rows <= ENV_ROWS and ev and rows <= ev[3]:
            ok = True; print(f'  {k}: ENV only {sorted(rows)}: live devnet feed stale; the reviewed ELF fails the same rows ({PFX}-f4-envcheck-rev)')
    elif '-ctl-' in k: ok = rc == 0 and not rows; print(f'  {k}: control on the reviewed pair (a suite edited in r12 must still pass there)')
    elif k == f'{PFX}-f4-envcheck-rev': ok = rc != 0 and rows <= ENV_ROWS; print(f'  {k}: env probe on the reviewed ELF, rows {sorted(rows)}')
    elif suf in SURVIVE_OK and rc == 0:
        kk = k.split('-', 1)[0] + '-' + SURVIVE_OK[suf]; ok = kk in cur and cur[kk][0] != 0
        print(f'  {k}: survives this suite (by design, see SURVIVE_OK); killed by {kk}: {ok}')
    elif suf in NEW:
        miss = NEW[suf] - rows; extra = rows - NEW[suf] if suf in EXACT else set()
        ok = rc != 0 and not miss and not extra
        if miss: print(f'  {k}: expected rows not failing: {sorted(miss)}')
        if extra: print(f'  {k}: unexpected rows failing: {sorted(extra)}')
        if not miss and not extra and rows - NEW[suf]: print(f'  {k}: also failing {sorted(rows - NEW[suf])}')
    else:
        kind, mut = suf.split('-red-') if '-red-' in suf else ('red', suf[4:])
        exp = old.get((kind, mut)); ok = rc != 0 and bool(rows)
        if exp is None: ok = False; print(f'  {k}: no fix11 record for this mutant/suite')
        elif not (exp & rows): ok = False; print(f'  {k}: none of its fix11 rows fail now (fix11 {sorted(exp)}; now {sorted(rows)})')
    if (k.split('-')[1] in ('lr',) or '-bt' in k) and not relay: ok = False; print(f'  {k}: relay-dependent row without the relay ELF hash (Z9)')
    elif relay and relay != RELAY_HEAD: ok = False; print(f'  {k}: relay {relay} is not the head pin {RELAY_HEAD}')
    print(('OK  ' if ok else 'BAD ') + f'{k}: exit {rc} | {tot} | elf {elf}{" relay " + relay if relay else ""} | failed {len(rows)}')
    bad += not ok
want = {f'{PFX}-' + s for s in NEW} | {(f'{PFX}-red-' + m) if kd == 'red' else f'{PFX}-{kd}-red-{m}' for (kd, m) in old}
for k in sorted(want - set(cur)): print(f'BAD {k}: expected run missing from summary'); bad += 1
print(f'{len(cur)} runs, {len(want - set(cur))} expected runs missing, {bad} bad'); sys.exit(1 if bad else 0)
