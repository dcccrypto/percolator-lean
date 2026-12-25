"""mkruns12.py : wave 12, writes runs.txt. c26: made-up prices that run and then fall (or fall and then jump) within a minute, with a one-sided crowd, so that winners are closed by force far from the mark (the 10 % limit)."""
import json, math
P = {}
for name, top, back in (('up3', 3, .5), ('up2', 2, .7), ('down', .35, 2.2), ('up5', 5, .3)):
    x = [1.0] * 120
    for d in range(6):
        for m in range(240):
            up = min(1, m / 45); v = math.exp(math.log(top) * up); 
            if m > 45: v = top * (back if (m // 7) % 2 else 1)            # every 7 minutes there and back
            if m > 120: v = 1
            x.append(v)
    P[name] = x; json.dump(x, open(f'px/syn-{name}.json', 'w'))
out = [f'band_{n}_{s}_{int(b > 0)}-syn-100-{s} PX=px/syn-{n}.json DAYS=1 P0=1 POOL=1000 CAP=100000 RULE=1 SPREAD=100 SEED=1 NT=12 RATE=30 BIAS={b} STYLE=random HEAD=c26 ELFS=elfs KEEP=1'.replace('SEED=1', f'SEED={s}') for n in P for s in (1, 2, 3) for b in (1, -1)]
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out))
