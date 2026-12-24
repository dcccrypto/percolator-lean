#!/usr/bin/env python3
"""make-proof-ci.py TREE [GROUPS] : write .github/proof-groups/gN.txt (topological order) and .github/workflows/proofs.yml into TREE.

The whole library does not fit one 6 h runner, so it builds in chained groups that pass .lake on through the cache.
The last group also builds every root (Percolator, Core.Check), so a green run covers all modules."""
import pathlib, re, sys

T = pathlib.Path(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 6
mods = {str(p.relative_to(T))[:-5].replace('/', '.'): p for p in [T / 'Percolator.lean', *T.glob('Percolator/**/*.lean')]}
IMP = re.compile(r'^\s*(?:public )?(?:meta )?import (?:all )?([A-Za-z0-9_.]+)', re.M)
deps = {m: [i for i in IMP.findall(p.read_text()) if i in mods] for m, p in mods.items()}
# sources that are only kept so that our add-ons compile (his vault and matcher, removed upstream) name proof files that are gone: leave them out, and what imports them
gone = {m for m, p in mods.items() if any(i.startswith('Percolator.') and i not in mods for i in IMP.findall(p.read_text()))}
while True:
    more = {m for m in mods if m not in gone and any(i in gone for i in deps[m])}
    if not more: break
    gone |= more
if gone: print('left out (imports that do not exist):', *sorted(gone))
mods = {m: p for m, p in mods.items() if m not in gone}
depth = {}
def d(m):
    if m not in depth: depth[m] = 1 + max((d(i) for i in deps[m]), default=0)
    return depth[m]
order = sorted(mods, key=lambda m: (d(m), m))
roots = [m for m in ('Percolator', 'Percolator.Core.Check', 'Percolator.Verify.PromiseMasterIndex') if m in mods]
order = [m for m in order if m not in roots]
size = {m: mods[m].stat().st_size for m in order}; total = sum(size.values())
groups, cur, acc = [], [], 0
for m in order:
    cur.append(m); acc += size[m]
    if acc >= total / N and len(groups) < N - 1: groups.append(cur); cur, acc = [], 0
groups.append(cur + roots)
g = T / '.github/proof-groups'; g.mkdir(parents=True, exist_ok=True)
for i, x in enumerate(groups, 1): (g / f'g{i}.txt').write_text('\n'.join(x) + '\n')
assert sum(map(len, groups)) == len(mods)

HEAD = """name: track-proofs
on:
  push:
    branches: ['ci/track-proofs-**']
permissions:
  contents: read
concurrency:
  group: ${{ github.workflow }}-${{ github.ref }}
  cancel-in-progress: true
jobs:
"""
JOB = """  g@I@:
    runs-on: ubuntu-latest
    timeout-minutes: 350
@NEEDS@    env:
      LEAN_NUM_THREADS: 4
    steps:
      - uses: actions/checkout@v4
      - name: Toolchain, swap
        run: |
          curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
          sudo fallocate -l 24G /mnt/swap2 && sudo chmod 600 /mnt/swap2 && sudo mkswap /mnt/swap2 && sudo swapon /mnt/swap2
      - name: Restore build cache
        uses: actions/cache/restore@v4
        with:
          path: .lake
          key: lake-${{ github.ref_name }}-${{ github.sha }}-g@I@
          restore-keys: |
@RESTORE@            lake-${{ github.ref_name }}-
            lake-ci/track-proofs-
      - name: Build group @I@
        timeout-minutes: 325
        run: |
          set +e
          lake build $(xargs < .github/proof-groups/g@I@.txt) > /tmp/p.log 2>&1
          rc=$?
          grep -E "^✖|^error|sorryAx|declaration uses" /tmp/p.log | sort -u | cut -c1-300 | head -200
          tail -1 /tmp/p.log
          if grep -q "declaration uses 'sorry'" /tmp/p.log; then rc=1; fi
          exit $rc
      - name: Save build cache
        if: always()
        uses: actions/cache/save@v4
        with:
          path: .lake
          key: lake-${{ github.ref_name }}-${{ github.sha }}-g@I@
      - name: Upload log
        if: always()
        uses: actions/upload-artifact@v4
        with:
          name: build-log-g@I@
          path: /tmp/p.log
"""
out = HEAD
for i in range(1, N + 1):
    needs = '' if i == 1 else f"    needs: g{i-1}\n    if: ${{{{ !cancelled() }}}}\n"
    rest = '' if i == 1 else f"            lake-${{{{ github.ref_name }}}}-${{{{ github.sha }}}}-g{i-1}\n"
    out += JOB.replace('@I@', str(i)).replace('@NEEDS@', needs).replace('@RESTORE@', rest)
w = T / '.github/workflows'; w.mkdir(parents=True, exist_ok=True); (w / 'proofs.yml').write_text(out)
print(f'{len(mods)} modules in {N} groups:', [len(x) for x in groups])
