"""mkruns13.py : the launch pair (Core baf7946f + controller c30 51c4a1ab, closed dex), writes runs.txt. A: every scenario of the first result on the frozen c26 (a26_) and on the pair (a30_). B: the 426 runs of c26f on the pair, same names.
C: ordinary crowds and the one who knows the price at 1 % and 2 %, three seeds (the create page's numbers). D: a keeper that sleeps, prices that jump there and back (seats under Core's margin with a better source, dead units), both."""
import re
new = ' HEAD=c30 TREE=companions30 CORE=core30 ELFS=elfs30'; old = ' HEAD=c26f'; A, B, C, D = [], [], [], []
q = [x for x in re.findall(r'"([a-z0-9]+ (?:SYN|PX)=[^"]*)"', open('../quick.sh').read())]
S = [l.strip() for f in ('../scen.txt', '../study.txt') for l in open(f) if l.strip() and l[0] != '#'] + ['q' + x for x in q]
for l in S: A += [f'a26_{l} KEEP=1' + old, f'a30_{l} KEEP=1' + new]
B = [l.strip().replace(' HEAD=c26f', '').replace(' ELFS=elfs', '') + new for l in open('runs-c26f.txt') if l.strip()]
have = {l.split()[0] for l in B}
C = [l.strip() + new for f in ('runs1.txt', 'runs2.txt') for l in open(f) if re.match(r'(mix|many|few|long|trend|seer)-\w+-(100|200)-[123] ', l) and l.split()[0] not in have]
z = 'DAYS=1 P0=1 CAP=100000 RULE=1 SPREAD=100 NT=24 STYLE=random'
for i, x in enumerate([f'PX=px/syn-{p}.json SEED={s} RATE=60 BIAS={b} LAZY={y} POOL={o} BUF=1000 {z}' for p in ('up5', 'down', 'up3') for s, b, y, o in ((3, -1, '0.1-0.14,0.27-0.31,0.44-0.48', 1000), (4, 1, '0.1-0.14,0.27-0.31,0.44-0.48', 5000), (5, 0, '0.0-0.0001', 5000), (6, 0, '0.2-0.23,0.5-0.53', 20000))]): D += [f'd26_{i} {x} KEEP=1' + old, f'd30_{i} {x} KEEP=1' + new]
G = [('b1', 20000, 24, 0, 80, s) for s in (1, 2, 3, 4)] + [('b2', 1000, 24, 0, 80, s) for s in (2, 3, 4)] + [('b3', 1000, 2, 1, 80, s) for s in (3, 4, 5)] + [('b3', 5000, 6, 0, 80, s) for s in (6, 7)] + [('b4', n, 1, b, 90, s) for n, b, s in ((2000, 1, 7), (1000, 1, 8), (1000, -1, 9), (5000, 1, 10), (20000, 1, 11), (2000, 0, 12))] + [('b4', 1000, 2, 0, 90, 13)]
for i, (f, o, n, b, r, s) in enumerate(G):
    x = f'PX=px/syn-{f}.json P0=1 DAYS=1 CAP=100000 RULE=1 SPREAD=100 SEED={s} NT={n} STYLE=random RATE={r} HOLD=300 BUF=2000 POOL={o} BIAS={b} LAZY={open("px/syn-" + f + ".lazy").read()}'; D += [f'z26_{i} {x} KEEP=1' + old, f'z30_{i} {x} KEEP=1' + new]
R = A + D + B + C; assert len({l.split()[0] for l in R}) == len(R); open('runs.txt', 'w').write('\n'.join(R) + '\n'); print(len(q), len(A), len(D), len(B), len(C), len(R))
