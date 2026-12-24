#!/usr/bin/env python3
"""pin-core.py TREE CORE.so : write the size and sha256 of our Core build into the tree's two certified-index files. Only the Core pin may change."""
import sys, re, hashlib
t, so = sys.argv[1:]; b = open(so, 'rb').read(); h, n = hashlib.sha256(b).hexdigest(), str(len(b))
def sub(f, pats):
    s = open(f).read()
    for a, v in pats:
        s, k = re.subn(a, lambda m: m.group(1) + v + m.group(3), s); assert k == 1, (f, a, k)
    open(f, 'w').write(s)
V = t + '/Percolator/Verify/'
sub(V + 'TypedCertifiedCore.lean', [(r'(def expectedElfSize : Nat := )(\d+)()', n), (r'(def expectedSha256Hex : String := ")([0-9a-f]{64})(")', h)])
sub(V + 'TypedCertifiedIndex.lean', [(r'(\| \.core => )(\d+)(\b)', n), (r'(\| \.core => ")([0-9a-f]{64})(")', h)])
print('core pin', n, h)
