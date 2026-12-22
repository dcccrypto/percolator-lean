#!/usr/bin/env python3
"""run-pushfeed-mutants.py: which PushFeed mutants does the LiteSVM suite kill (add-on checklist item 4)?

For every DIFF row of the make-pushfeed-mutants.sh TSV (id status sha256 size note) run
  cargo test --release pushfeed        (in tools/scenario-harness, through ~/orch-lab/bin/heavy)
with SCENARIO_ELF_OVERRIDE=pushfeed=<build/pf-mut/Gm<id>.so>:  any failing test = KILLED (killer = first failing test),
all tests pass = SURVIVED. Other make statuses (IDENTICAL, BUILD-FAIL, ELF-FAIL) are copied without a run.
Output rows (id op fn line status killer note) are appended to OUT as they finish; rows already in OUT are skipped (resumable).
A run that is neither a clean pass nor a failing test (cargo build error, 0 tests matched, timeout) is reported on stderr as ERROR
and not written, so the next run retries it.
Usage: run-pushfeed-mutants.py MAKE.tsv [OUT.tsv] [--ids ID,ID] [--filter pushfeed] [--elf-dir DIR] [--timeout SEC]
"""
import os, re, subprocess, sys, argparse
HERE = os.path.dirname(os.path.abspath(__file__)); C = os.path.dirname(HERE)
ap = argparse.ArgumentParser()
ap.add_argument('make_tsv'); ap.add_argument('out', nargs='?', default=os.path.join(HERE, 'pushfeed-mutants.tsv'))
ap.add_argument('--ids'); ap.add_argument('--filter', default='pushfeed')
ap.add_argument('--elf-dir', default=os.path.join(C, 'build', 'pf-mut')); ap.add_argument('--timeout', type=int, default=3600)
a = ap.parse_args()
HEAVY = os.environ.get('HEAVY', os.path.expanduser('~/orch-lab/bin/heavy'))
HARNESS = os.path.join(C, 'tools', 'scenario-harness')
TARGET = os.environ.get('CARGO_TARGET_DIR', os.path.expanduser('~/leanmig/lanes/pushfeed-build/cargo-target'))
sites = {}
for l in subprocess.run([sys.executable, os.path.join(HERE, 'gen_pushfeed_mutants.py'), os.path.join(C, 'Companions', 'PushFeed.lean'), '/dev/null', '--list'],
                        capture_output=True, text=True, check=True).stdout.splitlines():
    f = l.split('\t'); sites[f[0]] = f
rows = [l.rstrip('\n').split('\t') for l in open(a.make_tsv) if l.strip()]
want = set(a.ids.split(',')) if a.ids else None
done = set(l.split('\t')[0] for l in open(a.out)) if os.path.exists(a.out) else set()

def emit(id, status, killer='-', note='-'):
    s = sites.get(id, [id, '?', '?', '?'])
    with open(a.out, 'a') as f: f.write('\t'.join([id, s[1], s[2], s[3], status, killer, note]) + '\n')
    print(id, status, killer, flush=True)

for r in rows:
    id, st = r[0], r[1]
    if id in done or (want and id not in want): continue
    if st != 'DIFF': emit(id, st, '-', (r[4] if len(r) > 4 else '-')[:120]); continue
    so = os.path.join(a.elf_dir, f'Gm{id}.so')
    if not os.path.exists(so): print(id, 'ERROR no ELF', so, file=sys.stderr); continue
    env = dict(os.environ, SCENARIO_ELF_OVERRIDE=f'pushfeed={so}', CARGO_TARGET_DIR=TARGET)
    try:
        p = subprocess.run([HEAVY, 'run', '--prio', '5', '--name', f'pf-kill-{id}', '--mem', '6', '--', 'cargo', 'test', '--release', a.filter],
                           cwd=HARNESS, env=env, capture_output=True, text=True, timeout=a.timeout)
    except subprocess.TimeoutExpired:
        print(id, 'ERROR timeout', file=sys.stderr); continue
    out = p.stdout + '\n' + p.stderr
    failed = re.findall(r'^test (\S+) \.\.\. FAILED', out, re.M)
    ran = sum(int(m[0]) + int(m[1]) for m in re.findall(r'test result: \w+\. (\d+) passed; (\d+) failed', out))
    if failed: emit(id, 'KILLED', failed[0], f'{len(failed)} failing')
    elif p.returncode == 0 and ran > 0: emit(id, 'SURVIVED', '-', f'{ran} tests passed')
    else:
        err = next((l for l in out.splitlines() if re.search(r'error(\[|:)', l)), f'exit {p.returncode}, {ran} tests ran')
        print(id, 'ERROR', err[:160], file=sys.stderr)
