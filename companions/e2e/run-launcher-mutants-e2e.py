#!/usr/bin/env python3
"""run-launcher-mutants-e2e.py (PROD-052 checklist item 4): run built mutant ELFs through a Launcher e2e suite in batches.
usage: e2e/run-launcher-mutants-e2e.py IDFILE ELFDIR OUT.tsv [--suite L|F3|F5|...] [--workers N] [--chunk K] [--base]
Each batch = one simnet + one Toly deploy (e2e/e2e-launcher-mutants.sh, through e2e/e2e-on-core.sh: the certified a653dcf six, live mainnet
feature set), then each mutant ELF ELFDIR/Gm<ID>.so deployed at a fresh program id and the suite run until its first failing row.
OUT.tsv rows: ID<TAB>KILLED|GREEN|INFRA<TAB>rows<TAB>seconds<TAB>suite.   --base runs the head ELF (ci/elf-hashes.txt) under the ids in IDFILE (control).
Each batch runs under `heavy run` (the shared capacity gate)."""
import sys, os, subprocess, threading, queue
W = os.environ.get('C') or os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
H = os.path.expanduser('~'); HEAD_ELF = os.environ.get('HEAD_ELF', f'{W}/build/percolator_launcher_c0377405.so')
def testfile(s): return 'launcher-e2e.ts' if s == 'L' else 'launcher-alias-e2e.ts' if s == 'A' else ('launcher-funding-longrun-e2e.ts' if s == 'FL' else f'launcher-guards-{s}-e2e.ts' if s[:2] in ('GA','GB','GC','GD','GE','GF') else f'launcher-findings{s[1:]}-e2e.ts')
def main():
    a = sys.argv[1:]; idf, elfd, outp = a[0], a[1], a[2]; opt = lambda k, d: a[a.index(k) + 1] if k in a else d
    suite = opt('--suite', 'L'); nw = int(opt('--workers', '3')); ck = int(opt('--chunk', '12')); base = '--base' in a
    done = set(l.split('\t')[0] for l in open(outp)) if os.path.exists(outp) else set()
    ids = [l.strip() for l in open(idf) if l.strip() and l.strip() not in done]
    chunks = [ids[i:i + ck] for i in range(0, len(ids), ck)]; q = queue.Queue(); [q.put(c) for c in enumerate(chunks)]; lock = threading.Lock()
    def worker(slot):
        port = int(os.environ.get('PORT_BASE', '29100')) + 10 * slot
        while True:
            try: n, c = q.get_nowait()
            except queue.Empty: return
            label = f'cmb-{suite.lower()}-{os.getpid()}-{n}'; res = f'{W}/e2e/out/{label}.res'
            args = [f'{i}={HEAD_ELF if base else f"{elfd}/Gm{i}.so"}' for i in c]
            env = dict(os.environ, MUT_ARGS=' '.join(args), RPC_PORT=str(port), RESULT=res, TEST=testfile(suite), PATH=f'{H}/.elan/bin:' + os.environ['PATH'])
            lf = open(f'{W}/e2e/out/{label}.stdout', 'w')
            subprocess.run(['heavy', 'run', '--name', 'cl-' + label, '--mem', '6', '--', './e2e-on-core.sh', 'e2e-launcher-mutants.sh', label], cwd=f'{W}/e2e', env=env, stdout=lf, stderr=subprocess.STDOUT)
            got = {}
            if os.path.exists(res):
                for l in open(res):
                    p = l.rstrip('\n').split('\t'); got[p[0]] = p
            with lock:
                with open(outp, 'a') as o:
                    for i in c:
                        p = got.get(i, [i, 'INFRA', 'batch ended before this mutant', '0'])
                        o.write('\t'.join(p[:4] + [suite]) + '\n')
    ts = [threading.Thread(target=worker, args=(s,)) for s in range(nw)]; [t.start() for t in ts]; [t.join() for t in ts]
main()
