#!/usr/bin/env python3
"""CI/offline check of the committed BufferTranche mutation result (add-on checklist item 4).

Inputs (all committed):
  ci/btranche-mutants.tsv          the manifest the generator makes from Companions/BufferTranche.lean (ci/btranche_mutants.py check)
  ci/btranche-mutants-result.tsv   one row per manifest id: id <TAB> status <TAB> detail
  ci/btranche-mutants-equiv.tsv    id <TAB> reason: a mutant that no suite kills and that is argued equivalent (ASSUMED by reading, listed)
Statuses: KILLED (detail = "<suite> <first failing row> | elf <sha256>"; suite `harness` = a test of tools/scenario-harness run with the mutant ELF as SCENARIO_ELF_OVERRIDE, row = the failing test function), PROOF-KILLED (the Lean kernel refused it), SAME-AS-HEAD (the certified
ELF is byte-identical, so the edit changes no behaviour), DUP-OF:<id> (byte-identical to another mutant that is KILLED), REJECTED (does not
compile or certify: not a kill, never counts), SURVIVED (must be in the equivalence list, else this check fails).
This is a consistency check of builder-written files, not an attestation: the kills are the builder's local runs (e2e/run-btranche-mutant.sh,
ci/btranche-mutants-run.sh) and the table says on which suite and row each one died.
Exit 1 on: a manifest that differs from the source, an id missing from or not in the manifest, an unknown status, a SURVIVED mutant without an
equivalence line, a DUP-OF pointing at a non-KILLED id, a KILLED row without a suite and row name, or an equivalence line for a mutant that is KILLED.
"""
import os, re, subprocess, sys, collections

os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
ok = subprocess.run([sys.executable, 'ci/btranche_mutants.py', 'check'], capture_output=True, text=True)
print(ok.stdout.strip() or ok.stderr.strip())
bad = []
if ok.returncode:
    bad.append('manifest differs from the generator output')
man = [l.rstrip('\n').split('\t') for l in open('ci/btranche-mutants.tsv')]
ids = [m[0] for m in man]
res = {}
for l in open('ci/btranche-mutants-result.tsv'):
    f = l.rstrip('\n').split('\t')
    if len(f) < 2:
        bad.append(f'bad result line: {l[:60]!r}'); continue
    if f[0] in res:
        bad.append(f'{f[0]}: twice in the result')
    res[f[0]] = (f[1], f[2] if len(f) > 2 else '')
equiv = {}
if os.path.exists('ci/btranche-mutants-equiv.tsv'):
    for l in open('ci/btranche-mutants-equiv.tsv'):
        f = l.rstrip('\n').split('\t')
        if len(f) >= 2 and f[0]:
            equiv[f[0]] = f[1]
for i in ids:
    if i not in res:
        bad.append(f'{i}: no result')
for i in res:
    if i not in ids:
        bad.append(f'{i}: not in the manifest')
cnt = collections.Counter()
for i, (st, det) in res.items():
    base = st.split(':')[0]
    cnt[base] += 1
    if base not in ('KILLED', 'PROOF-KILLED', 'SAME-AS-HEAD', 'DUP-OF', 'REJECTED', 'SURVIVED'):
        bad.append(f'{i}: unknown status {st}')
    if base == 'KILLED' and not re.match(r'^(main|f[3-9]|f10|f11|f12|f13|refine|harness) \S+', det):
        bad.append(f'{i}: KILLED without "<suite> <row>": {det[:60]!r}')
    if base == 'DUP-OF':
        tgt = st.split(':', 1)[1]
        if res.get(tgt, ('',))[0] != 'KILLED':
            bad.append(f'{i}: DUP-OF {tgt} which is not KILLED')
    if base == 'SURVIVED' and i not in equiv:
        bad.append(f'{i}: SURVIVED and not argued equivalent')
    if i in equiv and base not in ('SURVIVED', 'REJECTED'):
        bad.append(f'{i}: in the equivalence list but {st}')
print('mutants', len(ids), dict(cnt), 'equivalence lines', len(equiv))
if bad:
    print('\n'.join('FAIL: ' + b for b in bad[:60])); sys.exit(1)
print('OK')
