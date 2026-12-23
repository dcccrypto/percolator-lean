#!/usr/bin/env python3
# Check the BufferTranche v7 deposit-guard mutants (lane beta/bt-text r13, council lean-buffertranche-r12 veto A5, decision PROD-028).
# Input: a summary with one line per run, "<name>: exit N | <summary> | elf <sha16> | rows failed: <ids>" (e2e/run-btranche-r13.sh result lines), plus a
# line "head: <sha16>" naming the v7 ELF (ci/btranche-elf-hashes.txt). Every mutant (make-variants-btranche-r13.sh) must
#  - be a different ELF from the head,
#  - fail ALL its named f9 rows as assertions (a "D1.fatal" row alone, or before the named rows, does not count),
#  - and no other row than the named ones and the cascade (D1.fatal, D1.cons, D1.boundary-cons) may fail.
# r16 (council r13 stated limit): + Bt13NoStage1 (the first require removed), killed on D1.boundary-over-refused and D1.inflation-refused; D1.boundary-stage2-refused stays green.
# r14 (pre-review v7 MED-2): + Bt13NoStage2 (the second require removed), killed on D1.boundary-stage2-refused; NoGuard and Tol10 land that deposit too.
# Usage: check-bt-mutants-r13.py <summary>
import re, sys
EXP = {
  'noguard': {'D1.inflation-refused', 'D1.victim-funds-intact', 'D1.boundary-over-refused', 'D1.boundary-stage2-refused'},   # the guard removed: the inflated deposit lands
  'tol10':   {'D1.boundary-over-refused', 'D1.boundary-stage2-refused'},                                                       # 10 bp tolerance: a loss of 1.011 bp lands
  'tol0':    {'D1.boundary-under-lands'},                                                        # zero tolerance: a loss of 0.934 bp is refused
  'nostage2': {'D1.boundary-stage2-refused'},                                                    # the second require removed: a deposit that only it refuses lands (r14)
  'nostage1': {'D1.inflation-refused', 'D1.victim-funds-intact', 'D1.boundary-over-refused'},   # the first require removed: qa > credit/10000 wraps the second require's bound, the deposit lands (r16)
}
runs, head = {}, None
for l in open(sys.argv[1]):
    l = l.rstrip('\n')
    m = re.match(r'^head: (\S+)$', l)
    if m: head = m.group(1); continue
    m = re.match(r'^(\S+): exit (\d+) \| (.*?) \| elf (\S+) \| rows failed: ?(.*)$', l)
    if m: runs[m.group(1)] = (int(m.group(2)), m.group(3), m.group(4), set(m.group(5).split()))
bad = []
if not head: bad.append('no "head: <sha16>" line')
for k, want in EXP.items():
    r = runs.get(k)
    if not r: bad.append(f'{k}: no run'); continue
    rc, summ, elf, failed = r
    if elf == head: bad.append(f'{k}: the mutant ELF is the head ELF {elf}')
    if rc == 0: bad.append(f'{k}: exit 0 (not killed)')
    if not want <= failed: bad.append(f'{k}: named rows did not all fail: want {sorted(want)}, failed {sorted(failed)}')
    extra = failed - want - {'D1.fatal', 'D1.cons', 'D1.boundary-cons', 'D1.stage2-cons'}
    if extra: bad.append(f'{k}: unexpected failing rows {sorted(extra)}')
for k in runs:
    if k not in EXP: bad.append(f'{k}: not an expected mutant')
print('\n'.join(bad) if bad else f'OK: {len(EXP)} mutants killed on their named rows (head {head})')
sys.exit(1 if bad else 0)
