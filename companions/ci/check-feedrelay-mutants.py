#!/usr/bin/env python3 -I -B
"""CI gate for the automatic FeedRelay mutant set (add-on checklist item 4; ci/gen-feedrelay-mutants.py).

ci/feedrelay-mutants.tsv holds one row per generated mutant, columns:
  id, line, op, before, after, source-hash16, verdict, killer, detail
The gate fails unless
  1. the first six columns equal what the generator produces from Companions/FeedRelay.lean now (the set cannot be edited by hand and cannot go stale);
  2. every mutant has exactly one row, with a verdict KERNEL, KILLED, INVALID or EQUIVALENT (no SURVIVED, no UNKNOWN);
  3. KERNEL rows name a theorem line that is inside a `theorem` block of FeedRelay.lean (the mutant fails to elaborate there);
  4. KILLED rows name a suite (main / id / cm / ex / gd / long / atk / hr / hl) and a row id whose family prefix (text before the first '.') appears in that suite's source file;
  5. EQUIVALENT rows carry a written reason of at least 25 characters, and INVALID rows the compiler message (the mutant does not build, so no ELF exists).
The killing runs themselves (build + surfpool e2e) are a local campaign (ci/run-feedrelay-mutants.py); their logs are under e2e/out/feedrelay-mutants/.
"""
import os, re, subprocess, sys

C = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(C, 'Companions/FeedRelay.lean')
SUITE = {'main': 'e2e/feedrelay-e2e.ts', 'long': 'e2e/feedrelay-longrun-e2e.ts', 'atk': 'e2e/feedrelay-atk-r8-e2e.ts', 'sim': 'tests/FeedRelayFundingSim.lean',
         'id': 'e2e/feedrelay-identity-e2e.ts', 'cm': 'e2e/feedrelay-crankmath-e2e.ts', 'ex': 'e2e/feedrelay-extra-e2e.ts', 'gd': 'e2e/feedrelay-guards-e2e.ts',
         'hr': 'tools/scenario-harness/tests/relay_funding_units.rs', 'hl': 'tools/scenario-harness/tests/funding_spacing_limits.rs'}
table = sys.argv[1] if len(sys.argv) > 1 else os.path.join(C, 'ci/feedrelay-mutants.tsv')

gen = subprocess.run([sys.executable, '-I', '-B', os.path.join(C, 'ci/gen-feedrelay-mutants.py'), 'list', SRC], capture_output=True, text=True, cwd=C)
if gen.returncode: sys.exit('FAIL: generator: ' + gen.stderr[-300:])
want = [l.split('\t') for l in gen.stdout.split('\n') if l]
have = [l.split('\t') for l in open(table, encoding='utf-8').read().split('\n') if l]
bad = []
if [h[:6] for h in have] != want:
    ids_w = {w[0]: w for w in want}; ids_h = {h[0]: h for h in have}
    for i in sorted(set(ids_w) | set(ids_h))[:15]:
        if ids_w.get(i) != (ids_h.get(i) or [None])[:6]: bad.append('manifest differs at ' + i)
    bad.append('the committed table does not equal the regenerated mutant set (%d vs %d rows)' % (len(have), len(want)))

L = open(SRC, encoding='utf-8').read().split('\n')
thm = []; i = 0
while i < len(L):
    if re.match(r'(theorem|lemma|private theorem|protected theorem)\b', L[i]):
        j = i + 1
        while j < len(L) and (not L[j].strip() or L[j].startswith((' ', '\t'))): j += 1
        thm.append((i + 1, j)); i = j
    else: i += 1
src_txt = {k: open(os.path.join(C, v), encoding='utf-8').read() for k, v in SUITE.items()}
cnt = {}
for h in have:
    if len(h) != 9: bad.append('%s: %d columns, want 9' % (h[0] if h else '?', len(h))); continue
    mid, verdict, killer, detail = h[0], h[6], h[7], h[8]
    cnt[verdict] = cnt.get(verdict, 0) + 1
    if verdict == 'KERNEL':
        m = re.match(r'theorem at line (\d+)', detail)
        if not (m and any(a <= int(m.group(1)) <= b for a, b in thm)): bad.append(mid + ': KERNEL without a theorem line inside a theorem block')
    elif verdict == 'KILLED':
        m = re.match(r'(main|long|atk|sim|id|cm|ex|gd|hr|hl):(\S+)$', killer)
        if not m: bad.append(mid + ': KILLED without suite:row'); continue
        fam = m.group(2).split('.')[0]
        if fam not in src_txt[m.group(1)]: bad.append('%s: row family %s not found in %s' % (mid, fam, SUITE[m.group(1)]))
    elif verdict == 'EQUIVALENT':
        if len(detail.strip()) < 25: bad.append(mid + ': EQUIVALENT without a written reason')
    elif verdict == 'INVALID':
        if len(detail.strip()) < 8: bad.append(mid + ': INVALID without the compiler message')
    else:
        bad.append('%s: verdict %r (want KERNEL / KILLED / INVALID / EQUIVALENT)' % (mid, verdict))
if bad:
    print('\n'.join(bad[:40])); sys.exit('FAIL: %d problem(s) in %s' % (len(bad), table))
print('feedrelay mutants ok: %d generated, %s; every one killed, invalid or justified-equivalent' % (len(have), ', '.join('%d %s' % (v, k) for k, v in sorted(cnt.items()))))
