#!/usr/bin/env python3
"""pin-two.py TREE CORE.so ADAPTER.so : write the size and sha256 of our Core and oracle adapter builds into the certified-index files."""
import sys, re, hashlib
t = sys.argv[1]; V = t + '/Percolator/Verify/'
def sub(f, pats):
    s = open(f).read()
    for a, v in pats:
        s, k = re.subn(a, lambda m: m.group(1) + v + m.group(3), s); assert k == 1, (f, a, k)
    open(f, 'w').write(s)
for so, key, mod in ((sys.argv[2], 'core', 'Core'), (sys.argv[3], 'oracleAdapter', 'OracleAdapter')):
    b = open(so, 'rb').read(); h, n = hashlib.sha256(b).hexdigest(), str(len(b))
    sub(V + f'TypedCertified{mod}.lean', [(r'(def expectedElfSize : Nat := )(\d+)()', n), (r'(def expectedSha256Hex : String :=\s*")([0-9a-f]{64})(")', h)])
    sub(V + 'TypedCertifiedIndex.lean', [(rf'(\| \.{key} => )(\d+)(\b)', n), (rf'(\| \.{key} => ")([0-9a-f]{{64}})(")', h)])
    print(key, n, h)
