#!/usr/bin/env python3
"""Merge a sweep into ci/btranche-mutants-result.tsv (the committed result that ci/check_btranche_mutants.py checks).
Usage: btranche_mutants_collect.py <out-dir[,out-dir]> <runs-dir[,runs-dir]> [refine.tsv] > ci/btranche-mutants-result.tsv
  <out-dir>/build.tsv   builder statuses (ci/btranche_mutants_build.py)
  <runs-dirs>/<id>.result  the per-stage per-mutant result of the staged sweep (each stage dir is seeded with the kills of the stages before it, so the
                        last stage dir holds, per mutant, the first kill or the survival of the whole chain: main, f10, f11, f3..f9)
  refine.tsv            ci/btranche_mutants_refine.py output: a class-A mutant whose gain/loss refinement proof the kernel refuses is KILLED by `refine`
A built mutant with no result is written as PENDING (the check refuses it)."""
import os, re, sys
out, runs = sys.argv[1], sys.argv[2].split(',')   # runs: comma list of stage dirs; a kill in ANY of them wins, else the first dir's result
refine = {}
if len(sys.argv) > 3:
    for l in open(sys.argv[3]):
        f = l.rstrip('\n').split('\t')
        if len(f) >= 2: refine[f[0]] = (f[1], f[2] if len(f) > 2 else '')
rows = []
for od in out.split(','):   # <out-dir> may be a comma list of build dirs (the first 467 mutants, then the ones appended after council round 1)
    for l in open(f'{od}/build.tsv'):
        f = l.rstrip('\n').split('\t')
        rows.append((f[0], f[1], f[2] if len(f) > 2 else ''))
res = {}
for mid, st, det in rows:
    if st != 'ELF':
        continue
    ts = [open(f'{r}/{mid}.result').read().strip() for r in runs if os.path.exists(f'{r}/{mid}.result')]
    if not ts:
        res[mid] = ('PENDING', ''); continue
    t = next((x for x in ts if re.match(rf'^{mid}: KILLED', x)), ts[0])
    m = re.match(rf'^{mid}: (KILLED-FATAL|KILLED) (\S+) (.*?) \| elf (\S+)$', t)
    if m:
        res[mid] = ('KILLED', f'{m.group(2)} {m.group(3).split()[0] if m.group(1) == "KILLED" else "FATAL"} | elf {m.group(4)}'); continue
    m = re.match(rf'^{mid}: SURVIVED all (\d+) suites \| elf (\S+)$', t)
    if m:
        res[mid] = ('SURVIVED', f'all {m.group(1)} suites | elf {m.group(2)}'); continue
    res[mid] = ('ERROR', t[:100])
# a class-A survivor of every on-chain suite that the refinement proof refuses and that is not argued equivalent is a kernel kill (a real arithmetic change)
equiv = set()
if os.path.exists('ci/btranche-mutants-equiv.tsv'):
    equiv = {l.split('\t')[0] for l in open('ci/btranche-mutants-equiv.tsv') if l.strip()}
for mid, (r, d) in refine.items():
    if r == 'REFINE-KILLED' and res.get(mid, ('',))[0] == 'SURVIVED' and mid not in equiv:
        res[mid] = ('KILLED', 'refine gainSplitU_refines (Lean kernel refuses the refinement file against the mutant: ' + d[:50] + ') | elf ' + res[mid][1].split('elf ')[-1])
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
