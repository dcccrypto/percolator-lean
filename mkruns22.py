"""mkruns22.py : the clash that c32 changed: owners ask with a limit within WORST % of the price while the pool closes winners; q32_ / q31_."""
p = {v: f' HEAD=c{v} TREE=companions31 CORE=core30 ELFS=elfs{v}' for v in (32, 31)}; R = []; i = 0
g = lambda a, b: ','.join(f'{x / 1440:.4f}-{(x + b) / 1440:.4f}' for x in range(150, 1000, a))
for d in 'nm':
    for n in range(4, 10):
        for s, b, w, x in ((3, .1, 1, ''), (4, .3, 2, ' LATER=1'), (5, .5, 1, f' LAZY={g(6, 2)}'), (6, .2, 4, ' CRUMB=0.1'), (7, .4, 1, f' LAZY={g(9, 4)}')):
            i += 1; b = b if d == 'n' else -b; l = f'PX=px/syn-{d}{n}.json SEED={s + 10 * n} BIAS={b} P0=1 DAYS=0.75 CAP=1000000 RULE=1 SPREAD=100 NT=30 STYLE=random RATE=40 HOLD=300 BUF=2000 OWN=1 CRUMB=0.05 POOL=20000 AWAY=0.1-0.7 WORST={w} KEEN=0.4 KEEP=1{x}'; R += [f'q{v}_{i} {l}{p[v]}' for v in (32, 31)]
open('runs22.txt', 'w').write('\n'.join(R) + '\n'); print(len(R), max(map(len, R)))
