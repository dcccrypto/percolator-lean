#!/usr/bin/env python3
# Check the launcher v10-r10 (fix10) batch summary: every GREEN run clean; the RED runs on the r10-reviewed ELFs (launcher 1aebb524, BufferTranche
# 67504d9e) fail EXACTLY on the r10 behaviour rows; every mutant run RED with its named killing rows failing (subset); carried-over mutants
# (rebuilt on the r10 code) fail at least one row that killed them in the fix9 batch (e2e/out/launcher-r9-summary.txt, committed by fix9); every expected run
# present. Rows are matched by their ID (the text before the first '.'), so renamed rows (RT0 / RT1) keep their identity.
import re, sys, os
S = sys.argv[1]; OLDF = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out/launcher-r9-summary.txt')
F10_REV = {'A1', 'A2', 'A2b', 'A3', 'A4', 'A5', 'A6', 'W0', 'W1', 'W2', 'W3', 'W4', 'W5', 'C1', 'S0', 'S1', 'S2'}
LR_REV = {'RD0b', 'RD0c', 'RU4', 'RU8', 'RV1', 'RV1c'}
NEW = {
 'f10-red-rev': F10_REV, 'lr-red-rev': LR_REV, 'bt8-red-rev': {'BT16'},
 'f10-red-band201': {'E2', 'E3'}, 'f10-red-band199': {'E1'}, 'f10-red-bandonesidedhi': {'E2'}, 'f10-red-bandonesidedlo': {'E3'},
 'f10-red-bandloose': {'E2', 'E3'}, 'f10-red-bandtight': {'E1'},
 'f10-red-umnounreadable': {'U1', 'U6', 'G2', 'W2', 'A5'}, 'f10-red-umgapstrips': {'U2', 'U2c', 'W0', 'C1'},
 'f10-red-urnostale': {'U1', 'U6', 'G2', 'W2', 'A5'}, 'f10-red-urnograce': {'U2', 'U2c', 'G0G1', 'W1'}, 'f10-red-urgrace3x': {'U1', 'U6', 'G2', 'W2', 'A5'},
 'f10-red-urnoconf': {'C1'}, 'f10-red-urnoratio': {'W3'}, 'f10-red-urnopin': {'U5', 'U5b'}, 'f10-red-urnoagetest': {'U2c'}, 'f10-red-urworstbase': {'U6'},
 'f10-red-urgrace5s': {'G2', 'W2', 'A5'}, 'f10-red-urgracege': {'G0G1', 'W1'}, 'f10-red-urgracefuture': {'W5'},
 'f10-red-urconflt': {'C0'}, 'f10-red-urconfplus1': {'C1'},
 'f10-red-urscalerevert': {'A1', 'A2', 'A2b', 'A3', 'A4', 'A5', 'A6'}, 'f10-red-urnorange': {'A3', 'A4'}, 'f10-red-urnosign': {'A2b'},
 'f10-red-urratiostrips': {'W3'}, 'f10-red-urbadstrips': {'W0', 'W4', 'A1', 'A2', 'A2b', 'A3', 'A4', 'A6', 'C1'},
 'f10-red-umagenograce': {'S0', 'S1'}, 'f10-red-umageplus5': {'S2'}, 'f10-red-umagelt': {'S1'},
 'lr-red-umnounreadable': {'RD0', 'RD0b', 'RU1', 'RU2', 'RU7'}, 'lr-red-umgapstrips': {'RU3', 'RU4', 'RU8'},
 'lr-red-urnostale': {'RU2', 'RU7'}, 'lr-red-urnograce': {'RU3'}, 'lr-red-urgrace3x': {'RU2', 'RU7'}, 'lr-red-urnohalt': {'RD0', 'RD0b', 'RU1'},
 'lr-red-urnopin': {'RU5'}, 'lr-red-urbadstrips': {'RU4', 'RU8'}, 'lr-red-urhaltlast': {'RD0c'}, 'lr-red-norelayversion': {'RV1'}, 'lr-red-urscalerevert': {'RU8'},
 'bt8-red-hasf1false': {'BT7'}, 'bt8-red-hasf1true': {'BT8'}, 'bt8-red-f1nocursor': {'BT7'}, 'bt8-red-minaccts17': {'BT9'},
 'bt8-red-vnnolive': {'BT12'}, 'bt8-red-vngapok': {'BT11'}, 'bt8-red-vnnocheckcfg': {'BT14'}, 'bt8-red-urnohalt': {'BT13'},
 'bt8-red-nondlcfg': {'BT10a'}, 'bt8-red-nondoc': {'BT10b'}, 'bt8-red-nondf0': {'BT10c'}, 'bt8-red-nondf1': {'BT10d'},
 'bt8-red-vnband201': {'BT15'}, 'bt8-red-vnband199': {'BT15'}, 'bt6-red-vnnolive': {'BT1'},
 'bt7-red-noverifiednow': {'BT3', 'BT5', 'BT6'}, 'bt7-red-liveonly': {'BT3', 'BT5', 'BT6'}, 'bt7-red-vnnoband': {'BT3'}, 'bt7-red-vnnocfgkey': {'BT6'},
 'bt6-red-noverifiednow': {'BT1'},
 'f8-red-noumdeviation': {'B1', 'B2', 'B3', 'B4', 'B5'}, 'f8-red-umdevr7': {'B1', 'B2', 'B3', 'B4', 'B5'}, 'f8-red-bandloose': {'B5'}, 'f8-red-bandtight': {'C1'},
}
EXACT = {'f10-red-rev', 'lr-red-rev', 'bt8-red-rev'}
SURVIVE_OK = {'f5-red-noumstatus': 'f6-red-noumstatus', 'bt6-red-liveonly': 'bt7-red-liveonly'}   # as fix8 / fix9
RETIRED = {('lr', 'urnoconf')}   # PROD-009: a wide fresh relay source keeps the label, so no relay row can tell UrNoConf apart; findings10 C1 kills it
# P0 reads the LIVE devnet Pyth ETH push account (age <= 3600 s): external data. A green run may fail only P0, and only if the
# reviewed ELF 1aebb524 (which passed P0 in fix9) fails P0 in the same batch window (run lf14-f4-envcheck-rev).
ENV_ROWS = {'P0'}
rid = lambda r: r.split('.', 1)[0]
def parse(path):
    d = {}
    for l in open(path):
        mm = re.match(r'^(\S+): exit (\d+) \| (.*?) \| elf (\S+) \| rows failed: ?(.*)$', l.rstrip('\n'))
        if mm: d[mm.group(1)] = (int(mm.group(2)), mm.group(3), mm.group(4), {rid(r) for r in mm.group(5).split()})
    return d
old = {}
for k, (rc, tot, elf, rows) in parse(OLDF).items():
    mm = re.match(r'lf13-(?:(f8|f7|f6|f5|f4|f3|lr|gate)-)?red-([a-z0-9]+)$', k)
    if mm and rows and mm.group(2) != 'rev':
        key = (mm.group(1) or 'red', mm.group(2)); nk = (f'{key[0]}-red-{key[1]}' if key[0] != 'red' else f'red-{key[1]}')
        if nk not in NEW and key not in RETIRED: old[key] = rows
cur = parse(S); bad = 0
for k, (rc, tot, elf, rows) in sorted(cur.items()):
    suf = k.split('-', 1)[1]; ok = True
    if '-green-' in k:
        ok = rc == 0 and not rows
        ev = cur.get('lf14-f4-envcheck-rev')
        if not ok and rows and rows <= ENV_ROWS and ev and rows <= ev[3]:
            ok = True; print(f'  {k}: ENV only {sorted(rows)}: live devnet feed stale; reviewed ELF fails the same rows (lf14-f4-envcheck-rev)')
    elif k == 'lf14-f4-envcheck-rev': ok = rc != 0 and rows <= ENV_ROWS; print(f'  {k}: env probe on reviewed ELF, rows {sorted(rows)}')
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
        if exp is None: print(f'  {k}: no fix9 record for this mutant/suite; RED with {sorted(rows)}')
        elif not (exp & rows): ok = False; print(f'  {k}: none of its fix9 rows fail now (fix9 {sorted(exp)}; now {sorted(rows)})')
    print(('OK  ' if ok else 'BAD ') + f'{k}: exit {rc} | {tot} | failed {len(rows)}')
    bad += not ok
want = {'lf14-' + s for s in NEW} | {('lf14-red-' + m) if kd == 'red' else f'lf14-{kd}-red-{m}' for (kd, m) in old}
for k in sorted(want - set(cur)): print(f'BAD {k}: expected run missing from summary'); bad += 1
print(f'{len(cur)} runs, {len(want - set(cur))} expected runs missing, {bad} bad'); sys.exit(1 if bad else 0)
