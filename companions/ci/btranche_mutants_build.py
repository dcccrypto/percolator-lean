#!/usr/bin/env python3
"""Build every mutant of ci/btranche_mutants.py (add-on checklist item 4), P at a time, without lake (each module is compiled with `lean`
straight into an own object dir, so builds do not wait for lake's workspace lock). The head is built the same way and must give the
certified ELF (ci/btranche-elf-hashes.txt) first, which proves the recipe is the shipped one.
Usage: ci/btranche_mutants_build.py <out-dir> [--only id,id] [-j N]
Output: <out-dir>/elfs/<id>.so and <out-dir>/build.tsv (id <TAB> status <TAB> detail), status:
  ELF           built and certified by lean-svm (refinement CERTIFIED), hash differs from the head and from every earlier mutant
  SAME-AS-HEAD  byte-identical to the certified head ELF: the edit changes no behaviour (equivalent)
  DUP-OF:<id>   byte-identical to an earlier mutant (killed or not with it)
  PROOF-KILLED  the Lean kernel refused it: first error is inside a theorem
  REJECTED      does not compile or certify; not a kill, never counted
"""
import argparse, concurrent.futures as cf, hashlib, os, re, subprocess, sys

C = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PIN = os.environ.get('PIN_DIR', os.path.expanduser('~/leanmig/src/percolator-lean-a653dcf'))
LSB = f'{PIN}/.lake/packages/lean-svm/.lake/build/bin/lean-svm'
HOME_ELAN = os.path.expanduser('~/.elan/bin')
ENV = dict(os.environ, PATH=HOME_ELAN + ':' + os.environ['PATH'])
LEAN = subprocess.run(['elan', 'which', 'lean'], cwd=C, env=ENV, capture_output=True, text=True).stdout.strip()
BASE_LP = f'{PIN}/.lake/packages/lean-svm/.lake/build/lib/lean:{PIN}/.lake/build/lib/lean:{C}/.lake/build/lib/lean'


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def build_one(out, mid, src_text, mod):
    """compile `src_text` as module <mod>; returns (status, detail, elf_path)"""
    obj = f'{out}/obj/{mid}'
    lib = f'{obj}/.lake/build/lib/lean'   # lean-svm finds the module's .olean under ./.lake/build/lib/lean of its cwd
    os.makedirs(f'{lib}/' + os.path.dirname(mod.replace('.', '/')), exist_ok=True)
    # the cwd's .lake/build/lib/lean must hold every Companions.* module lean-svm imports: link the lake-built ones, own dir for Variants
    os.makedirs(f'{lib}/Companions', exist_ok=True)
    for n in os.listdir(f'{C}/.lake/build/lib/lean'):
        if n != 'Companions' and not os.path.lexists(f'{lib}/{n}'):
            os.symlink(f'{C}/.lake/build/lib/lean/{n}', f'{lib}/{n}')
    for n in os.listdir(f'{C}/.lake/build/lib/lean/Companions'):
        if n != 'Variants' and not n.startswith('BufferTranche.') and not os.path.lexists(f'{lib}/Companions/{n}'):   # never link (and so never overwrite) the lake-built BufferTranche
            os.symlink(f'{C}/.lake/build/lib/lean/Companions/{n}', f'{lib}/Companions/{n}')
    open(f'{obj}/lean-toolchain', 'w').write(open(f'{C}/lean-toolchain').read())
    srcdir = f'{out}/src/{mid}'
    os.makedirs(srcdir, exist_ok=True)
    f = f'{srcdir}/{mod.split(".")[-1]}.lean'
    open(f, 'w').write(src_text)
    ol = f'{lib}/{mod.replace(".", "/")}.olean'
    r = subprocess.run([LEAN, '-o', ol, '-i', ol[:-6] + '.ilean', os.path.basename(f)], cwd=srcdir, env=dict(ENV, LEAN_PATH=BASE_LP), capture_output=True, text=True)
    log = r.stdout + r.stderr
    open(f'{out}/logs/{mid}.lean.log', 'w').write(log)
    if r.returncode != 0:
        m = re.search(r':(\d+):(\d+): error: (.*)', log)
        ln = int(m.group(1)) if m else 0
        kind = '?'
        lines = src_text.split('\n')
        for i in range(min(ln, len(lines)) - 1, -1, -1):
            h = re.match(r'^(?:@\[[^\]]*\]\s*)?(?:private )?(theorem|lemma|def|abbrev|instance)\b', lines[i])
            if h:
                kind = h.group(1); break
        st = 'PROOF-KILLED' if kind in ('theorem', 'lemma') else 'REJECTED'
        return st, f'line {ln} in {kind}: {(m.group(3) if m else log[:100])[:110]}', None
    elf = f'{out}/elfs/{mid}.so'
    r = subprocess.run([LSB, 'build', mod, f'{mod}.entrypoint', '-o', elf, '--certify'], cwd=obj, env=dict(ENV, LEAN_PATH=f'{lib}:{BASE_LP}'), capture_output=True, text=True)
    log = r.stdout + r.stderr
    open(f'{out}/logs/{mid}.svm.log', 'w').write(log)
    if r.returncode != 0 or 'refinement   : CERTIFIED' not in log:
        return 'REJECTED', 'lean-svm: ' + (next((l.strip() for l in log.split('\n') if re.search('error|FAIL|not certified|fail', l, re.I)), '')[:110]), None
    return 'ELF', sha(elf), elf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out'); ap.add_argument('--only', default=''); ap.add_argument('-j', type=int, default=4); ap.add_argument('--heartbeats', type=int, default=0, help='prepend set_option maxHeartbeats N (mutants that only time out at the default 200000)')
    a = ap.parse_args()
    out = os.path.abspath(a.out)
    for d in ('elfs', 'logs', 'src', 'obj'):
        os.makedirs(f'{out}/{d}', exist_ok=True)
    os.chdir(C)
    sys.path.insert(0, f'{C}/ci')
    import btranche_mutants as bm
    chk = subprocess.run([sys.executable, 'ci/btranche_mutants.py', 'check'], capture_output=True, text=True)
    if chk.returncode:
        print(chk.stdout, chk.stderr, 'FAIL: ci/btranche-mutants.tsv is not what the generator makes from the source'); sys.exit(1)
    lines, res = bm.gen(open('Companions/BufferTranche.lean').read())
    # head, built by the same recipe
    st, det, elf = build_one(out, 'head', '\n'.join(lines), 'Companions.BufferTranche')
    certified = open('ci/btranche-elf-hashes.txt').read().split()[0]
    if st != 'ELF' or det != certified:
        print(f'FAIL: the head built here is {st} {det}, not the certified {certified}'); sys.exit(1)
    os.rename(elf, f'{out}/elfs/head.so'); head = det
    print('head', head, '== certified', flush=True)
    only = set(filter(None, a.only.split(',')))
    todo = [m for m in res if not only or m['id'] in only]
    def work(m):
        body = list(lines)
        for i, t in m['new'].items():
            body[i] = t
        s = '\n'.join(body)
        if a.heartbeats:
            s = s.replace('namespace Companions.BufferTranche', f'set_option maxHeartbeats {a.heartbeats}\nnamespace Companions.BufferTranche', 1)
        s = s.replace('namespace Companions.BufferTranche', f"namespace Companions.Variants.{m['id']}").replace('end Companions.BufferTranche', f"end Companions.Variants.{m['id']}")
        return m['id'], build_one(out, m['id'], s, f"Companions.Variants.{m['id']}")
    rows = {}
    with cf.ThreadPoolExecutor(a.j) as ex:
        for k, (mid, r) in enumerate(ex.map(work, todo)):
            rows[mid] = r
            if k % 25 == 0:
                print(k, mid, r[0], flush=True)
    seen = {}
    with open(f'{out}/build.tsv', 'w') as w:
        for m in todo:
            st, det, elf = rows[m['id']]
            if st == 'ELF':
                if det == head:
                    st, det = 'SAME-AS-HEAD', det; os.remove(elf)
                elif det in seen:
                    st, det = f'DUP-OF:{seen[det]}', det; os.remove(elf)
                else:
                    seen[det] = m['id']
            w.write(f"{m['id']}\t{st}\t{det}\n")
    import collections
    print(collections.Counter(r[0].split(':')[0] for r in rows.values()))


main()
