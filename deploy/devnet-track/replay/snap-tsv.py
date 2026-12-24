#!/usr/bin/env python3
"""snap-tsv.py SNAP.json MANIFEST.json OUT.tsv PROGRAMS.tsv : flat tables for devnet_replay"""
import json, base64, sys
s = json.load(open(sys.argv[1])); m = json.load(open(sys.argv[2]))
with open(sys.argv[3], 'w') as f:
    f.write(f"slot\t{s['slot']}\t{s['time']}\n")
    for k, a in s['accounts'].items(): f.write('\t'.join([k, a['owner'], str(a['lamports']), a['program'] or '-', base64.b64decode(a['data']).hex() or '-']) + '\n')
with open(sys.argv[4], 'w') as f:
    for n, p in m['programs'].items(): f.write(f"{n}\t{p['id']}\n")
