"""mkruns6.py : wave 6, writes runs.txt. One person holds both sides (council rw-public-1225-r1, F1): waits for the token's own run, or lifts the DEX pool; with and without a small side and a stop of openings. The same list is for c26."""
from mkruns import T, C, line
out = []
def cap(l, t, usd): old = max(2500, min(100000, T[t][0] // 10)); return l.replace(f'CAP={old} ', f'CAP={usd} ')
for t in T:
    for pool in (1000, 5000):
        n = pool // 1000
        out += [line(f'both{str(a).replace(".", "_")}_{b}_p{n}', t, f'NT=12 RATE=6 BOTH={a}:{b}', 100, 1, f'POOL={pool}') for a, b in ((1.5, 0), (3, 0), (10, 0), (5, 5), (20, 20))]
        out += [cap(line(f'both{str(a).replace(".", "_")}_{b}_p{n}+half_stop10', t, f'NT=12 RATE=6 BOTH={a}:{b} STOP=0.1', 100, 1, f'POOL={pool}'), t, pool // 10) for a, b in ((1.5, 0), (5, 5))]
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out), len({x.split()[0] for x in out}))
