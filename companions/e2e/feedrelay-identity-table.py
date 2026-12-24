#!/usr/bin/env python3 -I -B
"""Kill table for the FeedRelay `id` suite from the per-mutant logs of feedrelay-identity-batch.sh.

  feedrelay-identity-table.py RUNS_DIR IDS_FILE [EQUIV_TSV]   -> TSV on stdout:
    id, verdict (KILLED / SURVIVED / EQUIVALENT / INFRA), row (first FAIL row = the row the per-mutant runner records),
    input-row (first FAIL row that needs no forged program-owned state, i.e. not ID.forged.*; '-' if only forged rows fail), failing-rows
A SURVIVED id listed in EQUIV_TSV (e2e/feedrelay-identity-equivalent.tsv) is reported EQUIVALENT; a KILLED id listed there is an error.
"""
import os, re, sys

runs, ids_file = sys.argv[1], sys.argv[2]
equiv = {}
if len(sys.argv) > 3:
    for l in open(sys.argv[3], encoding='utf-8'):
        if l.startswith('#') or not l.strip(): continue
        c = l.rstrip('\n').split('\t'); equiv[c[0]] = c[2]
bad = 0
for mid in open(ids_file).read().split():
    p = os.path.join(runs, mid + '.log')
    if not os.path.exists(p): print(f'{mid}\tINFRA\tno log\t-\t0'); bad += 1; continue
    t = open(p, errors='replace').read()
    fails = re.findall(r'^FAIL (\S+?):', t, re.M)
    fatal = re.search(r'FEEDRELAY E2E: \d+ ok / \d+ failed \(fatal\)', t)
    done = re.search(r'FEEDRELAY E2E: \d+ ok / \d+ failed', t)
    if fails or fatal:
        if mid in equiv: print(f'ERROR: {mid} is killed but listed as equivalent', file=sys.stderr); bad += 1
        first = fails[0] if fails else 'FATAL after ' + (re.findall(r'^ok\s+(\S+?):', t, re.M) or ['start'])[-1]
        inp = next((f for f in fails if not f.startswith('ID.forged.')), first if not fails else '-')   # a fatal stop = a world-building send (no forged state) failed
        print(f'{mid}\tKILLED\t{first}\t{inp}\t{len(fails)}')
    elif done:
        print(f'{mid}\t{"EQUIVALENT" if mid in equiv else "SURVIVED"}\t-\t-\t0')
    else:
        print(f'{mid}\tINFRA\tno verdict\t-\t0'); bad += 1
sys.exit(1 if bad else 0)
