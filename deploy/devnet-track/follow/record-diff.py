#!/usr/bin/env python3
"""record-diff.py REPO OLD NEW : do the accounts of Core (DEX, market, portfolio, position) keep their bytes between two revisions?
Exit 0: same fields at the same places. 10: changed, so live accounts cannot be read by the new programs and an in-place upgrade is impossible. 2: a record was not found."""
import re, subprocess, sys
W = {'u8': 1, 'u16': 2, 'u32': 4, 'u64': 8, 'i64': 8, 'pubkey': 32}
def records(rev):
    out = {}; show = lambda f: subprocess.run(['git', '-C', sys.argv[1], 'show', f'{rev}:{f}'], capture_output=True, text=True).stdout
    new = 'build Percolator.Core.Program ' in show('scripts/build-and-test.sh')   # for a while both layouts were in his tree; the rewritten Core reads Records.lean
    for f in ('Percolator/Records.lean', 'Percolator/Layout.lean')[::1 if new else -1]:
        s = show(f)
        for m in re.finditer(r'^svm_struct (\w+)[^\n]*where\n((?:[ \t]+[^\n]*\n|[ \t]*\n)*)', s, re.M):
            n = {'PortfolioHeader': 'Portfolio'}.get(m[1], m[1])
            if n in ('Dex', 'Market', 'Portfolio', 'Leg') and n not in out:
                out[n] = {int(o): (a, W[t]) for a, t, o in re.findall(r'^\s*\|?\s*(\w+)\s*:\s*(\w+)\s*@\s*(\d+)', m[2], re.M)}
    if len(out) != 4: print('records not found in', rev, sorted(out)); sys.exit(2)
    return out
size = lambda r: (max(o + w for o, (_, w) in r.items()) + 7) // 8 * 8
a, b = records(sys.argv[2]), records(sys.argv[3]); bad = 0
for n in ('Dex', 'Market', 'Portfolio', 'Leg'):
    fa, fb = {f: (o, w) for o, (f, w) in a[n].items()}, {f: (o, w) for o, (f, w) in b[n].items()}
    moved = [f for f in fa if f in fb and fa[f] != fb[f]]; gone = [f for f in fa if f not in fb]
    if size(a[n]) != size(b[n]) or moved or set(fa.values()) - set(fb.values()): bad = 1; print(f'{n}: {size(a[n])} -> {size(b[n])} bytes, {len(moved)} fields moved, gone or renamed: {", ".join(gone) or "none"}')
print('RECORDS CHANGED: accounts made by the old program cannot be read by the new one. No upgrade in place; it needs new accounts or a migration of every account, and new clients.' if bad else 'records: same bytes'); sys.exit(10 if bad else 0)
