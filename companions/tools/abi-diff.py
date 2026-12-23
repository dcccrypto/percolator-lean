#!/usr/bin/env python3
"""abi-diff.py REPO OLD NEW [--json FILE] : wire/ABI diff of the Lean programs between two git revisions.

Reads program sources only (git show; nothing is checked out or built). Compares, per namespace:
  - every `def|abbrev NAME : UIntN := LITERAL` (offsets, sizes, magics, error codes, limits, op codes, events)
  - `structure`/record declarations in Percolator/Layout.lean, as text
  - program entry dispatch (op constant -> handler name)
Changes in size/offset/magic/op/error constants are ABI; handler renames are informational.
Not covered: account order and count, writable/signer flags, layout of instruction data. Read those by hand.
Exit: 0 no ABI change, 10 ABI change, 2 tool error (bad revision, or a program namespace with nothing parsed).
"""
import json, re, subprocess, sys
SKIP = re.compile(r'Verify/|/Proofs/|/Audit/|/Abi/|AuditChecker|Audit\.lean$|Check\.lean$')
LIT = r'(0x[0-9A-Fa-f_]+|[0-9][0-9_]*)'
CONST = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:def|abbrev)\s+([A-Za-z0-9_\'.]+)\s*:\s*(UInt(?:8|16|32|64)|Nat|Int)\s*:=\s*(.+?)\s*(?:--.*)?$')
NS = re.compile(r'^\s*namespace\s+(\S+)')
END = re.compile(r'^\s*end\s+(\S+)')
DISP = re.compile(r'(?:if|else if)\s+op\s*==\s*([A-Za-z0-9_.]+)')

def git(repo, *a):
    r = subprocess.run(['git', '-C', repo, *a], capture_output=True, text=True)
    if r.returncode:
        print(r.stderr, file=sys.stderr)
        sys.exit(2)
    return r.stdout

def strip(src):  # drop block comments, keep line structure
    return re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), src, flags=re.S)

def norm(v):
    v = v.strip()
    m = re.fullmatch(LIT, v)
    return int(v.replace('_', ''), 0) if m else re.sub(r'\s+', ' ', v)

def scan(repo, rev):
    consts, disp, layout, n = {}, {}, '', 0
    for f in git(repo, 'ls-tree', '-r', '--name-only', rev, 'Percolator').split('\n'):
        if not f.endswith('.lean') or SKIP.search(f): continue
        n += 1
        src = strip(git(repo, 'show', f'{rev}:{f}'))
        if f == 'Percolator/Layout.lean': layout = src
        ns, last = [], None
        for line in src.split('\n'):
            if m := NS.match(line): ns.append(m.group(1)); continue
            if m := END.match(line):
                if ns and ns[-1].split('.')[-1] == m.group(1).split('.')[-1]: ns.pop()
                continue
            if m := CONST.match(line):
                # private Impl sub-namespaces moved between files; key on program + last namespace
                key = '.'.join(x for x in '.'.join(ns).split('.') if x not in ('Impl', 'Percolator')) + '.' + m.group(1)
                consts[key] = (norm(m.group(3)), f)
            if last:
                h = line.strip()
                if h: disp['.'.join(ns) + ':' + last] = h.split()[0]; last = None
            if m := DISP.search(line):
                rest = line.split('then', 1)[1].strip() if 'then' in line else ''
                if rest: disp['.'.join(ns) + ':' + m.group(1)] = rest.split()[0]
                else: last = m.group(1)
    structs = {m.group(1): re.sub(r'--.*', '', m.group(0)) for m in
               re.finditer(r'^(?:declare_\w+|solana_\w+|structure)\s+(\w+).*?(?=^\S|\Z)', layout, flags=re.S | re.M)}
    if not consts: print(f'nothing parsed at {rev}', file=sys.stderr); sys.exit(2)
    return consts, disp, layout, structs, n

def main():
    a = [x for x in sys.argv[1:] if not x.startswith('--')]
    out = sys.argv[sys.argv.index('--json') + 1] if '--json' in sys.argv else None
    if out: a.remove(out)
    repo, old, new = a
    c0, d0, l0, s0, n0 = scan(repo, old); c1, d1, l1, s1, n1 = scan(repo, new)
    print(f'# ABI diff {old} -> {new}   ({n0} / {n1} program files, {len(c0)} / {len(c1)} constants)')
    chg = [(k, c0[k][0], c1[k][0], c1[k][1]) for k in sorted(c0) if k in c1 and c0[k][0] != c1[k][0]]
    # moved = same last-two-components name and same value elsewhere
    tail = lambda k: '.'.join(k.split('.')[-2:]) if '.' in k else k
    v0 = {}; v1 = {}
    for k, (v, f) in c0.items(): v0.setdefault(tail(k), set()).add(str(v))
    for k, (v, f) in c1.items(): v1.setdefault(tail(k), set()).add(str(v))
    name1 = {}; [name1.setdefault(k.split('.')[-1], set()).add(str(v)) for k, (v, _) in c1.items()]
    name0 = {}; [name0.setdefault(k.split('.')[-1], set()).add(str(v)) for k, (v, _) in c0.items()]
    gone = [k for k in sorted(c0) if k not in c1 and str(c0[k][0]) not in name1.get(k.split('.')[-1], ())]
    add = [k for k in sorted(c1) if k not in c0 and str(c1[k][0]) not in name0.get(k.split('.')[-1], ())]
    print('\n## Changed constants');   [print(f'  {k}: {a} -> {b}   [{f}]') for k, a, b, f in chg]
    print('\n## Removed constants');   [print(f'  {k} = {c0[k][0]}   [{c0[k][1]}]') for k in gone]
    print('\n## Added constants');     [print(f'  {k} = {c1[k][0]}   [{c1[k][1]}]') for k in add]
    print('\n## Core Layout.lean:', 'IDENTICAL (comments aside)' if re.sub(r'--.*|import.*|\s+', '', l0) == re.sub(r'--.*|import.*|\s+', '', l1) else 'CHANGED')
    print('\n## Op table')
    for k in sorted(set(d0) | set(d1)):
        if d0.get(k) != d1.get(k): print(f'  {k}: {d0.get(k)} -> {d1.get(k)}')
    abi = bool(chg or gone or add or set(d0) ^ set(d1))
    if out: json.dump({'changed': chg, 'removed': gone, 'added': add, 'ops': [d0, d1]}, open(out, 'w'), indent=1, default=str)
    sys.exit(10 if abi else 0)
main()
