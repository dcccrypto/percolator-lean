#!/usr/bin/env python3
"""Re-check the ledger-arithmetic mutants (class A) against the GAIN refinement theorem (Companions/BufferTrancheRefine.lean,
`gainSplitU_refines`: gainSplitU/gainRemU == the proven Nat model `settle`). The refinement module imports Companions.BufferTranche, so the
head build proves it of the shipped code only; here the same file is compiled against each mutant module (import, namespace and `open`
rewritten to Companions.Variants.<ID>). A mutant for which the kernel refuses the file is REFINE-KILLED (a kernel kill, like the
PROOF-KILLED mutants of lossSplitU); one that still compiles is REFINE-PASS: the mutated gain code still equals the Nat model on the
theorem's premises (equivalent there; outside the premises it needs the written argument in ci/btranche-mutants-equiv.tsv).
Usage: btranche_mutants_refine.py <build-dir> <out.tsv> [--only id,id]     (build-dir = ci/btranche_mutants_build.py output, with obj/<id>/)
"""
import os, re, subprocess, sys
C = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PIN = os.environ.get('PIN_DIR', os.path.expanduser('~/leanmig/src/percolator-lean-a653dcf'))
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
LEAN = subprocess.run(['elan', 'which', 'lean'], cwd=C, env=ENV, capture_output=True, text=True).stdout.strip()
BASE_LP = f'{PIN}/.lake/packages/lean-svm/.lake/build/lib/lean:{PIN}/.lake/build/lib/lean:{C}/.lake/build/lib/lean'


def main():
    out = os.path.abspath(sys.argv[1]); res = sys.argv[2]
    only = set(filter(None, (sys.argv[4] if len(sys.argv) > 4 and sys.argv[3] == '--only' else '').split(',')))
    src = open(f'{C}/Companions/BufferTrancheRefine.lean').read()
    rows = []
    # head first: the refinement file must compile against the unmutated module (else every mutant would look killed)
    for l in open(f'{C}/ci/btranche-mutants.tsv'):
        f = l.rstrip('\n').split('\t')
        if f[1] != 'A' or (only and f[0] not in only):
            continue
        mid = f[0]; lib = f'{out}/obj/{mid}/.lake/build/lib/lean'
        if not os.path.exists(f'{lib}/Companions/Variants/{mid}.olean'):
            rows.append((mid, 'NO-OLEAN', 'variant module does not compile (PROOF-KILLED or REJECTED at build)')); continue
        s = src.replace('Companions.BufferTranche', f'Companions.Variants.{mid}')
        d = f'{out}/refine/{mid}'; os.makedirs(d, exist_ok=True)
        open(f'{d}/R.lean', 'w').write(s)
        r = subprocess.run([LEAN, 'R.lean'], cwd=d, env=dict(ENV, LEAN_PATH=f'{lib}:{BASE_LP}'), capture_output=True, text=True, timeout=1800)
        log = r.stdout + r.stderr
        m = re.search(r':(\d+):(\d+): error: (.*)', log)
        rows.append((mid, 'REFINE-PASS' if r.returncode == 0 else 'REFINE-KILLED', '' if r.returncode == 0 else f'line {m.group(1) if m else "?"}: {(m.group(3) if m else log[:100])[:100]}'))
        print(rows[-1], flush=True)
    with open(res, 'w') as w:
        for r in rows:
            w.write('\t'.join(r) + '\n')


main()
