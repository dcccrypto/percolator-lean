#!/usr/bin/env python3 -I -B
"""Run the generated FeedRelay mutants (ci/gen-feedrelay-mutants.py) and record, for each one, who kills it.
Local campaign tool (needs the Lean pin, surfpool and the e2e tree); CI only checks the committed result table (ci/check-feedrelay-mutants.py).

  run-feedrelay-mutants.py build  IDS|all   build each mutant: lean elaboration (kernel checks every theorem: a changed pure decision function breaks its
                                            link theorem = KERNEL kill), then the sBPF ELF (no certification: not needed to kill)
  run-feedrelay-mutants.py e2e    IDS|all   run the e2e suites on each built ELF, stopping at the first FAIL row: main, then long, then atk (only survivors go on)
Env: JOBS (default 4), WORK (default <lane>/mut), SLOT_MS (surfpool slot time, default 100), PORT_BASE (default 19800), PIN_DIR.
Result lines go to $WORK/results.tsv:  id <TAB> stage <TAB> verdict <TAB> detail.
"""
import os, re, subprocess, sys, time, shutil, signal, concurrent.futures as cf, threading

C = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # companions/
HOME = os.path.expanduser('~')
PIN = os.environ.get('PIN_DIR', HOME + '/leanmig/src/percolator-lean-a653dcf')
WORK = os.environ.get('WORK', HOME + '/leanmig/lanes/checklist-feedrelay/mut')
JOBS = int(os.environ.get('JOBS', '4'))
SUITES = (os.environ.get('SUITES') or 'main,long,atk').split(',')   # e2e stages to run, in order (a stage runs only for survivors of the one before)
E2E_RES = os.environ.get('E2E_RESULTS')   # e2e verdicts go here instead of results.tsv (a separate file per screening stage)
SLOT = os.environ.get('SLOT_MS', '100')
PORT0 = int(os.environ.get('PORT_BASE', '19800'))
LSB = PIN + '/.lake/packages/lean-svm/.lake/build/bin/lean-svm'
ENV = dict(os.environ, PATH=HOME + '/.elan/bin:' + os.environ['PATH'])
LP = PIN + '/.lake/packages/lean-svm/.lake/build/lib/lean:' + PIN + '/.lake/build/lib/lean'
IGNORE = set((os.environ.get('IGNORE_ROWS') or '').split(','))  # rows that fail on the UNMUTATED ELF at the campaign slot time (timing-sensitive)
lock = threading.Lock()
os.makedirs(WORK, exist_ok=True)


def record(*cols):
    with lock:
        with open((E2E_RES if E2E_RES and str(cols[1]).startswith('e2e') else WORK + '/results.tsv'), 'a') as f:
            f.write('\t'.join(str(c) for c in cols) + '\n')


def manifest():
    out = subprocess.run([sys.executable, '-I', '-B', C + '/ci/gen-feedrelay-mutants.py', 'list', C + '/Companions/FeedRelay.lean'],
                         capture_output=True, text=True, cwd=C, check=True).stdout
    return [l.split('\t') for l in out.split('\n') if l]


def theorem_spans(path):
    """Line ranges (1-based, inclusive) of top-level theorem blocks of the ORIGINAL file; mutants keep every line number."""
    L = open(path).read().split('\n'); spans = []; i = 0
    while i < len(L):
        if re.match(r'(theorem|lemma|private theorem|protected theorem)\b', L[i]):
            j = i + 1
            while j < len(L) and (not L[j].strip() or L[j].startswith((' ', '\t'))):
                j += 1
            spans.append((i + 1, j)); i = j
        else:
            i += 1
    return spans


def gen_one(mid, d):
    # one mutant source: regenerate through the generator API (same code path as the committed manifest)
    r = subprocess.run([sys.executable, '-I', '-B', C + '/ci/gen-feedrelay-mutants.py', 'one', mid, C + '/Companions/FeedRelay.lean'],
                       capture_output=True, text=True, cwd=C)
    if r.returncode: raise RuntimeError(r.stderr)
    open(f'{d}/src/Companions/Variants/FM{mid}.lean', 'w').write(r.stdout)


def do_build(row, spans):
    try:
        _do_build(row, spans)
    except Exception as e:
        record(row[0], 'build', 'ERROR', repr(e)[:200])
    finally:
        LD = C + '/.lake/build/lib/lean/Companions/Variants'
        for e in ('olean', 'ilean'):
            try: os.remove(f'{LD}/FM{row[0]}.{e}')
            except OSError: pass


def _do_build(row, spans):
    mid = row[0]; d = f'{WORK}/{mid}'
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d + '/lib/Companions/Variants'); os.makedirs(d + '/src/Companions/Variants')
    gen_one(mid, d)
    mod = f'Companions.Variants.FM{mid}'
    t0 = time.time()
    LD = C + '/.lake/build/lib/lean/Companions/Variants'; os.makedirs(LD, exist_ok=True)
    p = subprocess.run(['lake', 'env', 'lean', f'--root={d}/src', '-o', f'{LD}/FM{mid}.olean', '-i', f'{LD}/FM{mid}.ilean', f'{d}/src/Companions/Variants/FM{mid}.lean'],
                       capture_output=True, text=True, cwd=C, env=ENV, timeout=900)
    errs = re.findall(r'FM%s\.lean:(\d+):\d+: error: (.*)' % re.escape(mid), p.stdout + p.stderr)
    if p.returncode != 0 or errs:
        in_thm = [(int(l), m) for l, m in errs if any(a <= int(l) <= b for a, b in spans)]
        out_thm = [(int(l), m) for l, m in errs if not any(a <= int(l) <= b for a, b in spans)]
        if in_thm and not out_thm:
            record(mid, 'build', 'KERNEL', f'theorem at line {in_thm[0][0]}: {in_thm[0][1][:100]}')
        elif out_thm:
            record(mid, 'build', 'INVALID', f'line {out_thm[0][0]}: {out_thm[0][1][:100]}')
        else:
            record(mid, 'build', 'INVALID', (p.stdout + p.stderr)[-200:].replace('\n', ' '))
        shutil.rmtree(d, ignore_errors=True); return
    so = f'{d}/fm_{mid}.so'
    env = dict(ENV, LEAN_PATH=f'{LP}:{C}/.lake/build/lib/lean')
    q = subprocess.run([LSB, 'build', mod, mod + '.entrypoint', '-o', so], capture_output=True, text=True, cwd=C, env=env, timeout=900)
    if q.returncode != 0 or not os.path.exists(so):
        record(mid, 'build', 'INVALID', 'lean-svm: ' + (q.stdout + q.stderr)[-200:].replace('\n', ' ')); shutil.rmtree(d, ignore_errors=True); return
    for e in ('olean', 'ilean'):
        try: os.remove(f'{LD}/FM{mid}.{e}')
        except OSError: pass
    sha = subprocess.run(['shasum', '-a', '256', so], capture_output=True, text=True).stdout[:64]
    shutil.move(so, f'{WORK}/fm_{mid}.so')
    shutil.rmtree(d, ignore_errors=True)
    record(mid, 'build', 'BUILT', f'{sha} {int(time.time()-t0)}s')


def kill_tree(p, port):
    try: os.killpg(p.pid, signal.SIGTERM)
    except Exception: pass
    time.sleep(2)
    try: os.killpg(p.pid, signal.SIGKILL)
    except Exception: pass
    # by PID only (no pkill): the simnet listening on this port
    for q in subprocess.run(['pgrep', '-f', rf'surfpool start.* -p {port}( |$)'], capture_output=True, text=True).stdout.split():
        try: os.kill(int(q), signal.SIGKILL)
        except Exception: pass


def run_suite(mid, test, slot, tag):
    port = PORT0 + 10 * slot
    flags = subprocess.run([C + '/tools/live-svm/features/surfpool-flags.sh', 'mainnet'], capture_output=True, text=True).stdout.strip() + f' -t {SLOT}'
    env = dict(os.environ, RPC_PORT=str(port), SURF_FLAGS=flags, FEED_RELAY_SO=f'{WORK}/fm_{mid}.so', TEST=test)
    label = f'm{tag}-{mid}'
    log = f'{WORK}/{mid}.{tag}.log'
    f = open(log, 'w')
    p = subprocess.Popen(['./e2e/e2e-feedrelay.sh', label], cwd=C, env=env, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
    verdict = None; t0 = time.time(); pos = 0
    while True:
        time.sleep(2)
        txt = open(log, errors='replace').read()
        fails = [x for x in re.findall(r'^FAIL (\S+?):', txt, re.M) if x not in IGNORE]
        if fails:
            verdict = ('KILLED', fails[0]); break
        if p.poll() is not None:
            txt = open(log, errors='replace').read()
            fails = [x for x in re.findall(r'^FAIL (\S+?):', txt, re.M) if x not in IGNORE]
            if fails: verdict = ('KILLED', fails[0])
            elif re.search(r'(FEEDRELAY|ATTACKER) E2E: \d+ ok / \d+ failed \(fatal\)', txt):
                oks = re.findall(r'^ok\s+(\S+?):', txt, re.M); verdict = ('KILLED', 'FATAL after ' + (oks[-1] if oks else 'start'))
            elif re.search(r'(FEEDRELAY|ATTACKER) E2E: \d+ ok / \d+ failed', txt): verdict = ('SURVIVED', re.search(r'(\d+) ok / (\d+) failed', txt).group(0))
            else: verdict = ('INFRA', (re.findall(r'FAILED: .*', txt) or ['no verdict'])[-1][:100])
            break
        if time.time() - t0 > 2400:
            verdict = ('INFRA', 'timeout'); break
    kill_tree(p, port); f.close()
    shutil.rmtree(f'{C}/e2e/out/feedrelay-{label}', ignore_errors=True)
    shutil.rmtree(f'{HOME}/leanmig/keys/feedrelay-local-{label}', ignore_errors=True)
    for g in os.listdir(C + '/e2e/out'):
        if g.startswith(f'run-feedrelay-{label}-'): os.remove(f'{C}/e2e/out/{g}')
    return verdict


def do_e2e(mid, slot):
    if not os.path.exists(f'{WORK}/fm_{mid}.so'):
        return
    ALL = {'main': 'feedrelay-e2e.ts', 'long': 'feedrelay-longrun-e2e.ts', 'atk': 'feedrelay-atk-r8-e2e.ts', 'id': 'feedrelay-identity-e2e.ts', 'cm': 'feedrelay-crankmath-e2e.ts', 'ex': 'feedrelay-extra-e2e.ts', 'gd': 'feedrelay-guards-e2e.ts'}
    for tag in SUITES:
        test = ALL[tag]
        for attempt in (1, 2):
            v = run_suite(mid, test, slot, tag)
            if v[0] != 'INFRA': break
        record(mid, 'e2e-' + tag, v[0], v[1])
        if v[0] != 'SURVIVED': return


def main():
    cmd, sel = sys.argv[1], sys.argv[2]
    rows = manifest()
    ids = [r[0] for r in rows] if sel == 'all' else (sel.split(',') if not os.path.isfile(sel) else open(sel).read().split())
    byid = {r[0]: r for r in rows}
    spans = theorem_spans(C + '/Companions/FeedRelay.lean')
    done = set()
    rf = (E2E_RES if (cmd == 'e2e' and E2E_RES) else WORK + '/results.tsv')
    if os.path.exists(rf):
        for l in open(rf):
            c = l.rstrip('\n').split('\t')
            if cmd == 'e2e' and not c[1].startswith('e2e'): continue
            if c[1] == cmd or (cmd == 'e2e' and c[2] in ('KILLED',)):
                done.add(c[0])
            if cmd == 'e2e' and c[2] == 'SURVIVED' and c[1] == 'e2e-' + SUITES[-1]: done.add(c[0])
    todo = [i for i in ids if i in byid and i not in done]
    if cmd == 'build':
        with cf.ThreadPoolExecutor(JOBS) as ex:
            list(ex.map(lambda i: do_build(byid[i], spans), todo))
    elif cmd == 'e2e':
        built = set(l.split('\t')[0] for l in open(WORK + '/results.tsv') if l.split('\t')[1:3] == ['build', 'BUILT'])
        todo = [i for i in todo if i in built]
        slots = list(range(JOBS)); q = []
        def worker(k):
            for n in range(k, len(todo), JOBS):
                do_e2e(todo[n], k)
        with cf.ThreadPoolExecutor(JOBS) as ex:
            list(ex.map(worker, range(JOBS)))


main()
