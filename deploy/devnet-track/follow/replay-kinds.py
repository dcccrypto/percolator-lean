#!/usr/bin/env python3
"""replay-kinds.py ROWS.tsv KNOWN.txt : differences between the old and the new programs on real accounts, against the reviewed ones.
Prints one line; new kinds are named and exit 1."""
import sys
kinds = lambda p: {"\t".join([a[0], *a[2:5]]) for a in (l.rstrip("\n").split("\t") for l in open(p)) if len(a) >= 5 and a[4] != "same state"}
got, known = kinds(sys.argv[1]), {l.rstrip("\n") for l in open(sys.argv[2]) if l.strip() and l[0] != "#"}
new = sorted(got - known)
print(f"  differences on real accounts: {len(got)} kinds, {len(new)} not reviewed before (reviewed list: {sys.argv[2]})")
for k in new: print("    NEW " + k.replace("\t", " | "))
sys.exit(1 if new else 0)
