#!/usr/bin/env python3
"""mark-floor.py SNAP.json : before the upgrade to the #405 rule. Lists every open market with positions whose mark cannot take a full step
(mark * maxMoveBps < 10,000), and those in the band where a crank is refused afterwards (10,000 - maxMoveBps .. 9,999). Exit 1 if any is in the band.
Also lists sides that a bankruptcy has reduced (open interest below the raw positions) in a market with funding: there each funded crank rounds the payer up by one K unit for each raw unit."""
import json, base64, struct, sys, collections
s = json.load(open(sys.argv[1])); u = lambda d, o: struct.unpack_from('<Q', d, o)[0]; CORE = 'ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT'
n = collections.Counter(); band = []; low = []; adl = []; fund = 0
for k, v in s['accounts'].items():
    if v['owner'] != CORE: continue
    d = base64.b64decode(v['data'])
    if len(d) != 464: continue
    st, mark, mv, oi, f = d[4], u(d, 80), u(d, 160), u(d, 208) + u(d, 216), u(d, 344); n[(st, oi > 0)] += 1
    if oi == 0: continue
    if f >> 32 & 0xffff:
        fund += 1
        if u(d, 208) < u(d, 224) or u(d, 216) < u(d, 232): adl.append((k, mark, u(d, 208), u(d, 224), u(d, 216), u(d, 232)))
    p = mark * mv
    if p < 10_000: low.append((k, st, mark, mv))
    if 10_000 - mv <= p < 10_000: band.append(k)
print('slot', s['slot'], 'markets by (status, has positions):', dict(n)); print('with positions and a funding cap:', fund); print('below one full step:', low); print('with funding and a reduced side:', adl); print('in the refused band:', band)
sys.exit(1 if band else 0)
