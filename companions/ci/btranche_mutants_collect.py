#!/usr/bin/env python3
"""Merge a sweep's <out>/build.tsv and <out>/runs/*.result into ci/btranche-mutants-result.tsv (the committed result that
ci/check_btranche_mutants.py checks). Usage: btranche_mutants_collect.py <out-dir> [> ci/btranche-mutants-result.tsv]
A built mutant with no result yet is written as PENDING (the check refuses it)."""
import os, re, sys
out = sys.argv[1]
rows = []
for l in open(f'{out}/build.tsv'):
    f = l.rstrip('\n').split('\t')
    rows.append((f[0], f[1], f[2] if len(f) > 2 else ''))
bytype = {r[0]: r for r in rows}
res = {}
for r in rows:
    mid, st, det = r
    if st != 'ELF':
        continue
    p = f'{out}/runs/{mid}.result'
    if not os.path.exists(p):
        res[mid] = ('PENDING', ''); continue
    t = open(p).read().strip()
    m = re.match(rf'^{mid}: (KILLED-FATAL|KILLED) (\S+) (.*?) \| elf (\S+)$', t)
    if m:
        res[mid] = ('KILLED', f'{m.group(2)} {m.group(3).split()[0] if m.group(1) == "KILLED" else "FATAL"} | elf {m.group(4)}'); continue
    m = re.match(rf'^{mid}: SURVIVED all (\d+) suites \| elf (\S+)$', t)
    if m:
        res[mid] = ('SURVIVED', f'all {m.group(1)} suites | elf {m.group(2)}'); continue
    res[mid] = ('ERROR', t[:100])
for mid, st, det in rows:
    if st == 'ELF':
        s, d = res[mid]
    elif st.startswith('DUP-OF:'):
        s, d = (f'DUP-OF:{st[7:]}', det)
    elif st == 'REJECTED':
        why = 'certifier (lean-svm TraceSpillSafe)' if 'TraceSpillSafe' in det else ('lean elaboration timeout' if 'heartbeats' in det else 'does not build')
        s, d = 'REJECTED', f'{why}: {det[:100]}'
    else:
        s, d = st, det
    print(f'{mid}\t{s}\t{d}')
