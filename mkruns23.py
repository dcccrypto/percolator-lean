"""mkruns23.py : (instead of set 22) the cases in which c30 wrote over the most wishes, other seeds, with owners who ask with a limit once the pool closes winners; every second one with a keeper that pauses, so that wishes go stale. r32_, a quarter also on c31 (r31_)."""
p = {v: f' HEAD=c{v} TREE=companions31 CORE=core30 ELFS=elfs{v}' for v in (32, 31)}; R = []; i = 0
g = lambda a, b: ','.join(f'{x / 1440:.4f}-{(x + b) / 1440:.4f}' for x in range(200, 1000, a))
for n, b, x in (('n8', .1, ''), ('n6', .1, ''), ('n6', .3, ' BOTH=2:0 BOTHCUT=10'), ('n9', .1, ''), ('n4', .1, ''), ('n8', .3, ' BOTH=2:0 BOTHCUT=10')):
    for s in range(14):
        i += 1; l = f'PX=px/syn-{n}.json SEED={s + 100} BIAS={b} P0=1 DAYS=0.75 CAP=1000000 RULE=1 SPREAD=100 NT=30 STYLE=random RATE=40 HOLD=300 BUF=2000 OWN=1 CRUMB=0.05 POOL=20000 AWAY=0.24-0.65 WORST={(.5, 2, 1)[s % 3]} KEEN={(.3, .6)[s % 2]} KEEP=1{x}' + (f' LAZY={g(4, 2)}' if s % 4 == 1 else f' LAZY={g(7, 3)}' if s % 4 == 3 else '')
        R += [f'r32_{i} {l}{p[32]}'] + ([f'r31_{i} {l}{p[31]}'] if i % 4 == 0 else [])
open('runs23.txt', 'w').write('\n'.join(R) + '\n'); print(len(R))
