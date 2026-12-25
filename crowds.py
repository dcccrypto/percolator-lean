#!/usr/bin/env python3
"""crowds.py JOURNAL.. : one JSON line per run, in dollars, worked out by the second model. creator = trading pool + share of the fees (without the creator's $200 in the loss buffer, `cbuf`)."""
import json, sys, os, hashlib, table, model2
for p in sys.argv[1:]:
    n = os.path.basename(p)[:-6]
    try:
        r = table.row((n, p)); atk = None; pay = {}; ends = {}; nopen = nno = nroom = 0; hb = []
        for l in open(p):
            if '"names"' in l: atk = [i + 1 for i, x in enumerate(json.loads(l)['styles']) if x in ('atk', 'crumb')]
            elif '"k":"dep"' in l or '"k":"wd"' in l: e = json.loads(l); pay[e['who']] = pay.get(e['who'], 0) + int(e['amt']) * (1 if e['k'] == 'wd' else -1)
            elif '"k":"orderno"' in l: e = json.loads(l); nno += not e['ro']; nroom += (not e['ro']) and str(e['code']) == '1024'
            elif '"k":"end"' in l: ends = json.loads(l)
        T = {i: v / 1e6 for i, v in pay.items() if i and i not in atk}
        r.update(atk=sum(pay.get(i, 0) for i in atk) / 1e6, honest=sum(T.values()), hwon=sum(v > 0 for v in T.values()), hlost=sum(v < 0 for v in T.values()), noroom=nroom, norder=nno, pushes=ends.get('pushes', 0), noPrice=ends.get('noPrice', 0), minutes=ends.get('tot', {}).get('minuteWithoutPrice', 0), stuck=ends.get('stuck'), cbuf=None, path=ends.get('path', 0), both=ends.get('bothRounds', 0), parts=ends.get('bothParts', 0))
        s, _ = model2.run(p); c = s.st.get('creator'); r['cbuf'] = (c[1] - c[0]) / 1e6 if c else 0
        r.update(floor=s.stat.get('floor', 0), deadPool=s.stat.get('deadPool', 0), doors=s.stat.get('doors', 0), first1=s.first, broke=s.stat.get('broke', 0), **{k: s.stat.get(k, 0) for k in ('ownAll', 'ownFar', 'ownHeavy', 'widened', 'overOwn', 'kept', 'keptLate', 'refusedWishes', 'keptWorst', 'ownPast', 'unlimited')}, same=hashlib.sha256(b''.join(l for l in open(p, 'rb') if l[6:9] not in (b'doo', b'dex', b'sta', b'und', b'end'))).hexdigest()[:16])
        print(json.dumps(r))
    except Exception as x: print(json.dumps(dict(name=n, bad=99, first=[repr(x)[:200]])))
