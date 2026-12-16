#!/usr/bin/env python3
# Check the launcher v10-r11 (lane lean-launcher-fix11) batch summary: every GREEN run clean; the RED runs on the r11-reviewed launcher ELF
# 7028afb3 fail EXACTLY on the r11 behaviour rows (findings11, relay fr5); every r10 / r11 mutant run RED with its named killing rows failing
# (subset); carried-over mutants (rebuilt on the r11 code) fail at least one row that killed them in the fix10 batch (e2e/out/launcher-r10-summary.txt,
# committed by fix10); every expected run present. Rows are matched by their ID (the text before the first '.').
import re, sys, os
S = sys.argv[1]; OLDF = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out/launcher-r10-summary.txt')
F11_REV = {'U1n', 'U6n', 'A5n', 'G0G1', 'G3', 'W1', 'S1b', 'S1'}
LR_REV = {'RH1n', 'RU2n', 'RU7n', 'RG0', 'RA0', 'RA1', 'RA3'}
NEW = {
 'f11-red-rev': F11_REV, 'lr-red-rev': LR_REV,
 # findings11 (adapter class): r10 mutants repointed to the r11 edges, r11 mutants
 'f11-red-band201': {'E2', 'E3'}, 'f11-red-band199': {'E1'}, 'f11-red-bandonesidedhi': {'E2'}, 'f11-red-bandonesidedlo': {'E3'},
 'f11-red-bandloose': {'E2', 'E3'}, 'f11-red-bandtight': {'E1'},
 'f11-red-umnounreadable': {'U1', 'U6', 'G2', 'W2', 'A5'}, 'f11-red-umgapstrips': {'U2', 'U2c', 'W0', 'C1', 'U1n', 'G0G1'},
 'f11-red-urnostale': {'U1', 'U6', 'G2', 'W2', 'A5'}, 'f11-red-urnograce': {'U2', 'U2c', 'G0G1', 'W1', 'U1n', 'G3'},
 'f11-red-urgrace2x': {'U1n', 'U6n', 'A5n', 'G0G1', 'G3', 'W1'},
 'f11-red-urnoconf': {'C1'}, 'f11-red-urnoratio': {'W3'}, 'f11-red-urnopin': {'U5', 'U5b'}, 'f11-red-urnoagetest': {'U2c'}, 'f11-red-urworstbase': {'U6'},
 'f11-red-urgrace5s': {'U1', 'U6', 'G2', 'W2', 'A5'}, 'f11-red-urgracege': {'G0G1', 'W1'}, 'f11-red-urgracefuture': {'W5'},
 'f11-red-urconflt': {'C0'}, 'f11-red-urconfplus1': {'C1'},
 'f11-red-urscalerevert': {'A1', 'A2', 'A2b', 'A3', 'A4', 'A5', 'A6'}, 'f11-red-urnorange': {'A3', 'A4'}, 'f11-red-urnosign': {'A2b'},
 'f11-red-urratiostrips': {'W3'}, 'f11-red-urbadstrips': {'W0', 'W4', 'A1', 'A2', 'A2b', 'A3', 'A4', 'A6', 'C1'},
 'f11-red-umagenograce': {'S0', 'S1b', 'S1'}, 'f11-red-umageplus5': {'S2'}, 'f11-red-umagelt': {'S1'},
 'f11-red-umgrace300': {'S1b', 'S1'}, 'f11-red-umageminus1': {'S1'}, 'f11-red-umageplus1': {'S2'},
 # relay fr5 (relay class): r10 mutants repointed, r11 mutants, and the relay-age mutants whose r10 row RH1 changed meaning
 'lr-red-umnounreadable': {'RD0', 'RD0b', 'RU1', 'RU2', 'RU7', 'RG1', 'RH1'}, 'lr-red-umgapstrips': {'RU3', 'RU4', 'RU8', 'RU2n', 'RU7n', 'RG0'},
 'lr-red-urnostale': {'RU2', 'RU7', 'RG1'}, 'lr-red-urnograce': {'RU3', 'RU2n', 'RU7n', 'RG0'}, 'lr-red-urgrace2x': {'RU2n', 'RU7n', 'RG0'},
 'lr-red-urgrace5s': {'RU2', 'RU7', 'RG1'}, 'lr-red-urgracege': {'RG0'},
 'lr-red-urnohalt': {'RD0', 'RD0b', 'RU1', 'RH1'}, 'lr-red-urnopin': {'RU5'}, 'lr-red-urbadstrips': {'RU4', 'RU8'}, 'lr-red-urhaltlast': {'RD0c'},
 'lr-red-norelayversion': {'RV1'}, 'lr-red-urscalerevert': {'RU8'},
 'lr-red-umrelaygraceold': {'RH1n', 'RA0', 'RA1', 'RA3'}, 'lr-red-umrelaynohold': {'RH1n', 'RA0', 'RA1', 'RA3'}, 'lr-red-umrelayholdms': {'RA2'},
 'lr-red-umgrace300': {'RA1'}, 'lr-red-umageminus1': {'RA1'}, 'lr-red-umageplus1': {'RA2'},
 'lr-red-umagenograce': {'RH1n', 'RA0', 'RA1', 'RA3'}, 'lr-red-umageplus5': {'RA2'}, 'lr-red-umagelt': {'RA1'},
 'lr-red-noumage': {'RA2'}, 'lr-red-relayage150': {'RH0'}, 'lr-red-relayagenocap': {'RA1', 'RA3'},
 # BufferTranche mutants (rebuilt: BufferTranche shares legRead, so its ELF moved with r11) on the same rows as r10
 'bt8-red-hasf1false': {'BT7'}, 'bt8-red-hasf1true': {'BT8'}, 'bt8-red-f1nocursor': {'BT7'}, 'bt8-red-minaccts17': {'BT9'},
 'bt8-red-vnnolive': {'BT12'}, 'bt8-red-vngapok': {'BT11'}, 'bt8-red-vnnocheckcfg': {'BT14'}, 'bt8-red-urnohalt': {'BT13'},
 'bt8-red-nondlcfg': {'BT10a'}, 'bt8-red-nondoc': {'BT10b'}, 'bt8-red-nondf0': {'BT10c'}, 'bt8-red-nondf1': {'BT10d'},
 'bt8-red-vnband201': {'BT15'}, 'bt8-red-vnband199': {'BT15'}, 'bt6-red-vnnolive': {'BT1'},
 'bt7-red-noverifiednow': {'BT3', 'BT5', 'BT6'}, 'bt7-red-liveonly': {'BT3', 'BT5', 'BT6'}, 'bt7-red-vnnoband': {'BT3'}, 'bt7-red-vnnocfgkey': {'BT6'},
 'bt6-red-noverifiednow': {'BT1'},
 'f8-red-noumdeviation': {'B1', 'B2', 'B3', 'B4', 'B5'}, 'f8-red-umdevr7': {'B1', 'B2', 'B3', 'B4', 'B5'}, 'f8-red-bandloose': {'B5'}, 'f8-red-bandtight': {'C1'},
}
EXACT = {'f11-red-rev', 'lr-red-rev'}
SURVIVE_OK = {'f5-red-noumstatus': 'f6-red-noumstatus', 'bt6-red-liveonly': 'bt7-red-liveonly'}   # as fix8-fix10
# r11: UrGrace3x retired (3 x maxAge = 180 s = the r11 grace maxAge + 120 s at the canonical maxAge 60, which Activate requires); UrNoConf
# stays retired on the relay suite (fix10: a wide fresh relay source keeps the label; findings11 C1 kills it)
RETIRED = {('lr', 'urnoconf'), ('lr', 'urgrace3x'), ('f10', 'urgrace3x')}
ENV_ROWS = {'P0'}   # f4 P0 reads the LIVE devnet Pyth ETH push account (external data): see fix10 check-mutants-r10.py
rid = lambda r: r.split('.', 1)[0]
def parse(path):
    d = {}
    for l in open(path):
        mm = re.match(r'^(\S+): exit (\d+) \| (.*?) \| elf (\S+) \| rows failed: ?(.*)$', l.rstrip('\n'))
        if mm: d[mm.group(1)] = (int(mm.group(2)), mm.group(3), mm.group(4), {rid(r) for r in mm.group(5).split()})
    return d
old = {}
for k, (rc, tot, elf, rows) in parse(OLDF).items():
    mm = re.match(r'lf14-(?:(f8|f7|f6|f5|f4|f3|lr|gate)-)?red-([a-z0-9]+)$', k)
    if mm and rows and mm.group(2) != 'rev':
        key = (mm.group(1) or 'red', mm.group(2)); nk = (f'{key[0]}-red-{key[1]}' if key[0] != 'red' else f'red-{key[1]}')
        if nk not in NEW and key not in RETIRED: old[key] = rows
cur = parse(S); bad = 0
for k, (rc, tot, elf, rows) in sorted(cur.items()):
    suf = k.split('-', 1)[1]; ok = True
    if '-green-' in k:
        ok = rc == 0 and not rows
        ev = cur.get('lf15-f4-envcheck-rev')
        if not ok and rows and rows <= ENV_ROWS and ev and rows <= ev[3]:
            ok = True; print(f'  {k}: ENV only {sorted(rows)}: live devnet feed stale; reviewed ELF fails the same rows (lf15-f4-envcheck-rev)')
    elif '-ctl-' in k: ok = rc == 0 and not rows; print(f'  {k}: control on the reviewed ELF (suite edited in r11 must still pass there)')
    elif k == 'lf15-f4-envcheck-rev': ok = rc != 0 and rows <= ENV_ROWS; print(f'  {k}: env probe on reviewed ELF, rows {sorted(rows)}')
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
        if exp is None: print(f'  {k}: no fix10 record for this mutant/suite; RED with {sorted(rows)}')
        elif not (exp & rows): ok = False; print(f'  {k}: none of its fix10 rows fail now (fix10 {sorted(exp)}; now {sorted(rows)})')
    print(('OK  ' if ok else 'BAD ') + f'{k}: exit {rc} | {tot} | failed {len(rows)}')
    bad += not ok
want = {'lf15-' + s for s in NEW} | {('lf15-red-' + m) if kd == 'red' else f'lf15-{kd}-red-{m}' for (kd, m) in old}
for k in sorted(want - set(cur)): print(f'BAD {k}: expected run missing from summary'); bad += 1
print(f'{len(cur)} runs, {len(want - set(cur))} expected runs missing, {bad} bad'); sys.exit(1 if bad else 0)
