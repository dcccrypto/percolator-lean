"""mkruns10.py : wave 10, writes runs.txt. The both-sides holder alone, one day: the price runs x-fold (pushed, or by itself), the losing side leaves, then one more plain push of the DEX pool with the pool on half its money. c26 and c25."""
b = 'PX=px/USELESS.json P0=1 CAP=100000 RULE=1 SPREAD=100 SEED=1 NT=0 RATE=0 POOL=1000 DAYS=1'; out = []
for h, e in (('c26', 'elfs'), ('c25', 'elfs25')):
    for x in (1.5, 2.5, 5, 10, 50):
        for m in (1.2, 1.4, 1.8, 3): out.append(f'more_{h}_{str(x).replace(".", "_")}_{str(m).replace(".", "_")}-USELESS-100-1 BOTH={x}:{x} BOTHMORE={m} HEAD={h} ELFS={e} ' + b)
    for x in (20, 50, 100, 300): out.append(f'pure_{h}_{x}-USELESS-100-1 BOTH={x}:{x} HEAD={h} ELFS={e} ' + b)
    for g in ('0.8:1440', '0.8:240', '0.2:240'): out.append(f'plain_{h}_{g.replace(".", "_").replace(":", "_")}-USELESS-100-1 PUSH={g} PUSHPART=100 HEAD={h} ELFS={e} ' + b)
open('runs.txt', 'w').write('\n'.join(x + ' KEEP=1' for x in out) + '\n'); print(len(out))
