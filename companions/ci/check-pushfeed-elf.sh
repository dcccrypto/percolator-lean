#!/bin/bash
# Rebuild + certify the PushFeed ELF from source (build-pushfeed.sh, lean-svm --certify) and compare its sha256 with ci/pushfeed-elf-hashes.txt
# (= the ELF deployed on devnet and the one the scenario harness runs: tools/scenario-harness/elfs/pushfeed.so must be the same bytes).
# Then the committed mutant table ci/pushfeed-mutants.tsv must cover exactly the sites the generator lists for this source (id, op, fn, line),
# every row has a final status, and every EQUIVALENT id carries an argument in proofs/pushfeed/MUTANTS-batch{1,2}.md.
set -euo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then export PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
./build-pushfeed.sh | tee /tmp/elf-pushfeed.log
grep -q "refinement   : CERTIFIED" /tmp/elf-pushfeed.log || { echo "FAIL: PushFeed ELF not CERTIFIED"; exit 1; }
# ci/pushfeed-elf-hashes.txt = "sha256  size  path" (3 columns, so not shasum -c)
read -r H Z P < ci/pushfeed-elf-hashes.txt
[ "$(shasum -a 256 "$P" | cut -c1-64)" = "$H" ] && [ "$(wc -c < "$P" | tr -d ' ')" = "$Z" ] || { echo "FAIL: rebuilt $P is not the pinned ELF $H ($Z B)"; shasum -a 256 "$P"; exit 1; }
echo "ELF ok: $P = $H ($Z B)"
[ "$(shasum -a 256 tools/scenario-harness/elfs/pushfeed.so | cut -c1-64)" = "$H" ] || { echo "FAIL: tools/scenario-harness/elfs/pushfeed.so is not the pinned ELF $H"; exit 1; }
python3 - <<'PY'
import subprocess, sys, re
gen = [l.split('\t')[:4] for l in subprocess.run([sys.executable, 'ci/gen_pushfeed_mutants.py', 'Companions/PushFeed.lean', '/dev/null', '--list'], capture_output=True, text=True, check=True).stdout.splitlines() if l.strip()]
tab = [l.rstrip('\n').split('\t') for l in open('ci/pushfeed-mutants.tsv') if l.strip() and not l.startswith('#')]
g = {r[0]: r for r in gen}; t = {r[0]: r for r in tab}
bad = [i for i in g if i not in t] + [i for i in t if i not in g] + [i for i in g if i in t and t[i][:4] != g[i]]
if bad: sys.exit('FAIL: mutant table != generator sites for this source: %s' % bad[:10])
st = {}
for r in tab:
    if r[4] not in ('KILLED', 'EQUIVALENT', 'ELF-FAIL'): sys.exit('FAIL: %s has status %s' % (r[0], r[4]))
    if r[4] == 'KILLED' and r[5] in ('', '-'): sys.exit('FAIL: %s KILLED without a killer test' % r[0])
    if r[4] == 'ELF-FAIL' and not re.match(r'compile error \(Companions\.Variants\.Pf%s\.entrypoint\): .*(certification failed|TraceSpillSafe violation)' % r[0], r[5]):
        sys.exit('FAIL: %s ELF-FAIL without the certifying compiler refusal for that mutant' % r[0])
    st[r[4]] = st.get(r[4], 0) + 1
args = open('proofs/pushfeed/MUTANTS-batch1.md').read() + open('proofs/pushfeed/MUTANTS-batch2.md').read()
eq = set()
for l in args.splitlines():
    if 'EQUIVALENT' in l:
        m = re.match(r'^\| ((?:\d{3}[A-Z]{2,3} ?)+)\|', l)
        if m: eq |= set(m.group(1).split())
miss = [r[0] for r in tab if r[4] == 'EQUIVALENT' and r[0] not in eq]
if miss: sys.exit('FAIL: EQUIVALENT without an argument: %s' % miss)
print('mutant table ok: %d sites == generator; %s' % (len(tab), st))
PY
