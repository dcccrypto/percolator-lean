"""mkruns11.py : wave 11, writes runs.txt. c26 (and c25): (1) both-sides holder with small sides that grow to half of the pool, then a push; (2) size limit by depth (a side of 20 dollars) with a big pool: does it still hold after the price ran by itself; three days."""
b = 'PX=px/USELESS.json P0=1 RULE=1 SPREAD=100 SEED=1 NT=0 RATE=0'; out = []; f = lambda x: str(x).replace('.', '_')
for h, e in (('c26', 'elfs'), ('c25', 'elfs25')):
    for x, k in ((5, 50), (10, 20), (20, 10), (3, 95)):
        for m in (1.4, 1.8): out.append(f'grow_{h}_{x}_{k}_{f(m)}-USELESS-100-1 DAYS=1 POOL=1000 CAP=100000 BOTH={x}:{x} BOTHPART={k} BOTHMORE={m} HEAD={h} ELFS={e} ' + b)
    for x in (4, 10, 30, 100):
        for m in (1.2, 1.5): out.append(f'cap20_{h}_{x}_{f(m)}-USELESS-100-1 DAYS=1 POOL=5000 CAP=20 BOTH={x}:{x} BOTHMORE={m} HEAD={h} ELFS={e} ' + b)
    out += [f'cap20_{h}_plain{f(g)}-USELESS-100-1 DAYS=1 POOL=5000 CAP=20 PUSH={g}:240 PUSHPART=100 HEAD={h} ELFS={e} ' + b for g in (.2, .5)]
open('runs.txt', 'w').write('\n'.join(x + ' KEEP=1' for x in out) + '\n'); print(len(out))
