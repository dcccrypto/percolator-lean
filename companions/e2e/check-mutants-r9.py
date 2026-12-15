#!/usr/bin/env python3
# Check the launcher v10-r9 (fix9) batch summary: every mutant run RED with its named rows failing, every GREEN run clean, the RED runs on the
# r9-reviewed ELFs exactly on the new behaviour rows. Carried-over mutants: at least one row that killed them in the fix8 batch
# (fix8 evidence/launcher-r8-summary.txt) must fail now, unless listed in REKEY (rows whose expectation the r9 owner decision changed).
import re, sys, os
S = sys.argv[1]; OLDF = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out/launcher-r8-summary.txt')
U_RED = {'U1.leg-126s-beyond-grace-stripped', 'U3.wide-conf-80bps-stripped', 'U4.ratio-above-max-price-stripped', 'U6.ratio-quote-leg-126s-stripped', 'U7.ratio-quote-leg-wide-conf-stripped'}
R_RED = {'RD0.halted-relay-source-unchanged-unverified', 'RU1.halted-relay-mv5-source+1.5pct-in-band-unverified', 'RU2.relay-source-126s-beyond-grace-unverified', 'RU4.relay-source-conf-80bps-unverified'}
NEW = {  # label suffix -> rows that must fail (EXACT: and no others)
 'f9-red-rev': U_RED, 'lr-red-rev': R_RED, 'bt8-red-rev': {'BT10.duplicated-verify-account-aliased', 'BT13.halted-relay-init-refused'},
 'f9-red-band201': {'E2.band-1-unit-above-edge-stripped', 'E3.band-1-unit-below-edge-stripped'},
 'f9-red-band199': {'E1.band-edges-exactly-200bps-kept'},
 'f9-red-bandonesidedhi': {'E2.band-1-unit-above-edge-stripped'},
 'f9-red-bandonesidedlo': {'E3.band-1-unit-below-edge-stripped'},
 'f9-red-bandloose': {'E2.band-1-unit-above-edge-stripped', 'E3.band-1-unit-below-edge-stripped'},
 'f9-red-bandtight': {'E1.band-edges-exactly-200bps-kept'},
 'f9-red-umnounreadable': U_RED, 'lr-red-umnounreadable': R_RED,
 'f9-red-umgapstrips': {'U2.gap-under-grace-kept', 'U2c.gap-66s-price-off-band-kept'}, 'lr-red-umgapstrips': {'RU3.relay-source-gap-under-grace-keeps-label'},
 'f9-red-urnostale': {'U1.leg-126s-beyond-grace-stripped', 'U6.ratio-quote-leg-126s-stripped'}, 'lr-red-urnostale': {'RU2.relay-source-126s-beyond-grace-unverified'},
 'f9-red-urnograce': {'U2.gap-under-grace-kept', 'U2c.gap-66s-price-off-band-kept'}, 'lr-red-urnograce': {'RU3.relay-source-gap-under-grace-keeps-label'},
 'f9-red-urgrace3x': {'U1.leg-126s-beyond-grace-stripped', 'U6.ratio-quote-leg-126s-stripped'}, 'lr-red-urgrace3x': {'RU2.relay-source-126s-beyond-grace-unverified'},
 'f9-red-urnoconf': {'U3.wide-conf-80bps-stripped', 'U7.ratio-quote-leg-wide-conf-stripped'}, 'lr-red-urnoconf': {'RU4.relay-source-conf-80bps-unverified'},
 'f9-red-urnoratio': {'U4.ratio-above-max-price-stripped'},
 'lr-red-urnohalt': {'RD0.halted-relay-source-unchanged-unverified', 'RU1.halted-relay-mv5-source+1.5pct-in-band-unverified'},
 'f9-red-urnopin': {'U5.forged-or-wrong-feed-id-stale-leg-refused'}, 'lr-red-urnopin': {'RU5.forged-stale-source-refused-keeps-label'},
 'f9-red-urnoagetest': {'U2c.gap-66s-price-off-band-kept'},
 'f9-red-urworstbase': {'U7.ratio-quote-leg-wide-conf-stripped'},
 'bt8-red-hasf1false': {'BT7.ratio-market-19-accounts-init-lands'}, 'bt8-red-hasf1true': {'BT8.ratio-market-18-accounts-not-enough-keys'},
 'bt8-red-f1nocursor': {'BT7.ratio-market-19-accounts-init-lands'}, 'bt8-red-minaccts17': {'BT9.17-accounts-invalid-instruction-data'},
 'bt8-red-nonondup': {'BT10.duplicated-verify-account-aliased'}, 'bt8-red-vnnolive': {'BT12.stale-mark-fresh-feed-in-band-refused'},
 'bt8-red-vngapok': {'BT11.gap-66s-leg-init-refused'}, 'bt8-red-vnnocheckcfg': {'BT14.older-version-launcher-cfg-refused'},
 'bt8-red-urnohalt': {'BT13.halted-relay-init-refused'}, 'bt6-red-vnnolive': {'BT1.stale-mark-verified-byte-refused'},
 'bt7-red-noverifiednow': {'BT3.verified-byte-mark-far-from-feed-refused', 'BT5.forged-leg-refused', 'BT6.other-launcher-cfg-refused'},
 'bt7-red-liveonly': {'BT3.verified-byte-mark-far-from-feed-refused', 'BT5.forged-leg-refused', 'BT6.other-launcher-cfg-refused'},
 'bt7-red-vnnoband': {'BT3.verified-byte-mark-far-from-feed-refused'}, 'bt7-red-vnnocfgkey': {'BT6.other-launcher-cfg-refused'},
 'bt6-red-noverifiednow': {'BT1.stale-mark-verified-byte-refused'},
 'f8-red-noumdeviation': {'B1.mv100-feed-74pct-stripped', 'B2.mv20-feed-12pct-stripped', 'B3.mv10-feed-7pct-stripped', 'B4.mv100-feed+70pct-mark-below-stripped', 'B5.mv10-just-outside-band-stripped'},
 'f8-red-umdevr7': {'B1.mv100-feed-74pct-stripped', 'B2.mv20-feed-12pct-stripped', 'B3.mv10-feed-7pct-stripped', 'B4.mv100-feed+70pct-mark-below-stripped', 'B5.mv10-just-outside-band-stripped'},
 'f8-red-bandloose': {'B5.mv10-just-outside-band-stripped'}, 'f8-red-bandtight': {'C1.mv10-inside-band-kept'},
 'lr-red-umdevr7': {'RT1.relay-hold-lag-past-band-unverified'},   # r9: RD2 strips through the halt now, RT1 (unhalted hold) still needs the band
 'lr-red-noumdeviation': R_RED | {'RD1.frozen-relay-mark-moving-source-unverified', 'RD2.halted-relay-mv5-source+2.5pct-unverified', 'RT1.relay-hold-lag-past-band-unverified'},
}
EXACT = {'f9-red-rev', 'lr-red-rev', 'bt8-red-rev'}
SURVIVE_OK = {'f5-red-noumstatus': 'f6-red-noumstatus',  # f5 UM4: v10's age clause masks the status clause; f6 W1 kills it (as fix8)
              'bt6-red-liveonly': 'bt7-red-liveonly'}  # findings6 tests only the live conjunct, which LiveOnly keeps; findings7 BT3/BT5/BT6 kill it (fix8: same)
REKEY = {'RD0.halted-relay-source-unchanged-keeps-label': 'RD0.halted-relay-source-unchanged-unverified', 'RD2c.halted-relay-mv5-source+1.5pct-keeps-label': 'RU1.halted-relay-mv5-source+1.5pct-in-band-unverified'}
def parse(path):
    d = {}
    for l in open(path):
        mm = re.match(r'^(\S+): exit (\d+) \| (.*?) \| elf (\S+) \| rows failed: ?(.*)$', l.rstrip('\n'))
        if mm: d[mm.group(1)] = (int(mm.group(2)), mm.group(3), mm.group(4), set(mm.group(5).split()))
    return d
old = {}
for k, (rc, tot, elf, rows) in parse(OLDF).items():
    mm = re.match(r'lf12-(?:(f8|f7|f6|f5|f4|f3|lr|gate)-)?red-([a-z0-9]+)$', k)
    if mm and rows and mm.group(2) != 'r8': old[(mm.group(1) or 'red', mm.group(2))] = {REKEY.get(r, r) for r in rows}
cur = parse(S); bad = 0
for k, (rc, tot, elf, rows) in sorted(cur.items()):
    suf = k.split('-', 1)[1]; ok = True
    if '-green-' in k: ok = rc == 0 and not rows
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
        if exp is None: print(f'  {k}: no fix8 record for this mutant/suite; RED with {sorted(rows)}')
        elif not (exp & rows): ok = False; print(f'  {k}: none of its fix8 rows fail now (fix8 {sorted(exp)}; now {sorted(rows)})')
    print(('OK  ' if ok else 'BAD ') + f'{k}: exit {rc} | {tot} | failed {len(rows)}')
    bad += not ok
want = {'lf13-' + s for s in NEW} | {('lf13-red-' + m) if kd == 'red' else f'lf13-{kd}-red-{m}' for (kd, m) in old}
for k in sorted(want - set(cur)): print(f'BAD {k}: expected run missing from summary'); bad += 1
print(f'{len(cur)} runs, {len(want - set(cur))} expected runs missing, {bad} bad'); sys.exit(1 if bad else 0)
