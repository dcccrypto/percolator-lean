#!/usr/bin/env python3
"""follow-pins.py REPO OLD NEW [--removed-ok] : compare Toly's own certified program hashes (TypedCertifiedIndex.lean) between two revisions.
Exit 0: every program we deploy has the same bytes. 10: at least one changed. 2: cannot read the index.
--removed-ok: a program of ours that NEW does not have any more is named and not counted (he took the vault and OracleAmm out on 23 Dec 2026, #409)."""
import re, subprocess, sys
OURS = {'core': 'percolator', 'percolatorVault': 'percolator_vault', 'insuranceModule': 'insurance_module', 'rewardModule': 'reward_module', 'oracleAdapter': 'oracle_adapter', 'oracleAmmMatcher': 'oracle_amm_matcher'}
def pins(rev, gone=()):
    r = subprocess.run(['git', '-C', sys.argv[1], 'show', f'{rev}:Percolator/Verify/TypedCertifiedIndex.lean'], capture_output=True, text=True)
    p = dict(re.findall(r'\|\s*\.(\w+)\s*=>\s*"([0-9a-f]{64})"', r.stdout))
    miss = [k for k in OURS if k not in p and k not in gone]
    if r.returncode or miss: print('cannot read pins at', rev, 'missing', miss, 'found', sorted(p)); sys.exit(2)
    return p
GONE = ('percolatorVault', 'oracleAmmMatcher') if '--removed-ok' in sys.argv else ()
a, b = pins(sys.argv[2]), pins(sys.argv[3], GONE); n = 0
for k in GONE:
    if k not in b: a.pop(k, None); print(f'REMOVED upstream: {k}')
for k in sorted(set(a) | set(b)):
    if a.get(k) != b.get(k):
        n += k in OURS; print(f"{'DEPLOYED' if k in OURS else 'not deployed by us'}: {k} {a.get(k, '-')[:8]} -> {b.get(k, '-')[:8]}")
print(f'{n} of our {len(OURS)} programs changed'); sys.exit(10 if n else 0)
