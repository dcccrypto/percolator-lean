#!/usr/bin/env python3 -I -B
"""Assemble ci/feedrelay-mutants.tsv (checked by ci/check-feedrelay-mutants.py) from the campaign's result files (add-on checklist item 4).
Usage: feedrelay_mutants_table.py --mut <dir with results.tsv (build rows)> --stage main=<tsv> --stage id=<tsv> --stage cm=<tsv> --stage long=<tsv> [--batch id=<kill-table.tsv>] [--batch cm=<kill-table.tsv>] --equiv <tsv> ... > ci/feedrelay-mutants.tsv
  stage files: runner output `id <TAB> e2e-<suite> <TAB> KILLED|SURVIVED <TAB> detail` (ci/run-feedrelay-mutants.py, one simnet per mutant: the reference)
  batch files: the fast one-simnet drivers' tables `id <TAB> KILLED|SURVIVED|EQUIVALENT <TAB> first failing row ...` (used only when the runner has no row for that id and suite)
  equiv files: `id <TAB> EQUIVALENT <TAB> reason` (independently reviewed). A mutant killed by any stage is KILLED, whatever an equivalence file says.
Verdict per generated mutant: KERNEL / INVALID (build stage), KILLED (first killing suite in the order main, id, cm, ex, gd, long, atk), EQUIVALENT, else UNKNOWN (the gate refuses it)."""
import re, subprocess, sys, os
C = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
a = sys.argv[1:]; mut = None; stages = []; batch = []; equiv = []
i = 0
while i < len(a):
    if a[i] == '--mut': mut = a[i+1]; i += 2
    elif a[i] == '--stage': stages.append(a[i+1].split('=', 1)); i += 2
    elif a[i] == '--batch': batch.append(a[i+1].split('=', 1)); i += 2
    elif a[i] == '--equiv': equiv.append(a[i+1]); i += 2
    else: sys.exit('bad arg ' + a[i])
gen = subprocess.run([sys.executable, '-I', '-B', C + '/ci/gen-feedrelay-mutants.py', 'list', C + '/Companions/FeedRelay.lean'], capture_output=True, text=True, cwd=C, check=True).stdout
rows = [l.split('\t') for l in gen.split('\n') if l]
build = {}
for l in open(mut + '/results.tsv'):
    f = l.rstrip('\n').split('\t')
    if len(f) >= 3 and f[1] == 'build': build[f[0]] = (f[2], f[3] if len(f) > 3 else '')
kills = {}; surv = {}   # id -> {suite: row}
fatal = set()           # (id, suite) whose kill is a fatal simulation failure: `row` is then the last row that PASSED before it
named = {}              # (id, suite) -> a real FAIL row, when some run of that suite has one
def fam(row): return row
for suite, path in stages:
    if not os.path.exists(path): continue   # a stage that has not run yet
    for l in open(path):
        f = l.rstrip('\n').split('\t')
        if len(f) < 3 or not f[1].startswith('e2e-'): continue
        s = f[1][4:]
        d = f[3] if len(f) > 3 else ''
        if f[2] == 'KILLED':
            m = re.match(r'FATAL after (\S+)', d)
            row = m.group(1) if m else d
            row = row.rstrip(':')
            if re.match(r'(FR-CAP(?:60)?|FR-HZ\d+|FALL\d*)\.', row): continue   # timing-class rows are flaky under campaign load (they 'killed' mutants whose ELF is byte-identical to the head; FR-HZ0 asserts a landing gap of 11..13 slots): never a kill
            if not m: named.setdefault((f[0], s), row)
            elif s not in kills.get(f[0], {}): fatal.add((f[0], s))
            kills.setdefault(f[0], {}).setdefault(s, row)
for suite, path in batch:
    for l in open(path):
        f = l.rstrip('\n').split('\t')
        if len(f) >= 3 and f[1] == 'KILLED':
            m = re.match(r'FATAL after (\S+)', f[2])
            if m: fatal.add((f[0], suite + '-batch'))
            kills.setdefault(f[0], {}).setdefault(suite + '-batch', m.group(1) if m else f[2])
eq = {}
for p in equiv:
    for l in open(p):
        f = l.rstrip('\n').split('\t')
        if len(f) >= 3 and f[1] == 'EQUIVALENT' and not l.startswith('#'): eq[f[0]] = f[2]
order = ['main', 'id', 'cm', 'ex', 'gd', 'long', 'atk', 'id-batch', 'cm-batch']
out = []
for r in rows:
    mid = r[0]; st, det = build.get(mid, ('UNBUILT', ''))
    if st == 'KERNEL': out.append(r + ['KERNEL', '-', det])
    elif st == 'INVALID': out.append(r + ['INVALID', '-', det or 'does not build'])
    elif st == 'BUILT':
        k = kills.get(mid, {})
        # a suite with a FAIL row is preferred over one that only failed fatally
        s = next((x for x in order if x in k and ((mid, x) not in fatal or (mid, x) in named)), None) or next((x for x in order if x in k), None)
        if s:
            row = named.get((mid, s), k[s]); suite = s.replace('-batch', '')
            why = f'killed by the {s} run' if (mid, s) not in fatal or (mid, s) in named else f'killed by the {s} run: fatal simulation failure (no FAIL row); {row} is the last row that passed before it'
            out.append(r + ['KILLED', f'{suite}:{row}', why + (' (batch driver table; the runner has no row yet)' if s.endswith('-batch') else '')])
        elif mid in eq: out.append(r + ['EQUIVALENT', '-', eq[mid]])
        else: out.append(r + ['UNKNOWN', '-', 'no result'])
    else: out.append(r + ['UNKNOWN', '-', 'no build row'])
for o in out: print('\t'.join(o))
