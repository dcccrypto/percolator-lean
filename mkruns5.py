"""mkruns5.py : wave 5, writes runs.txt. A side of a tenth of the pool and a stop of openings at -5 % or -10 %, together: against the best plans and for honest crowds."""
from mkruns import T, C, line
PL = dict(a='0.8:1440', c='0.5:720'); out = []
def cap(l, t, usd): old = max(2500, min(100000, T[t][0] // 10)); return l.replace(f'CAP={old} ', f'CAP={usd} ')
for t in T:
    for pool in (1000, 5000):
        for n, x in (('half', ''), ('half_stop10', 'STOP=0.1'), ('half_stop5', 'STOP=0.05')):
            for c, y in list({k: C[k] for k in ('mix', 'many', 'trend')}.items()) + [(f'plan_{k}', f'NT=12 RATE=6 PUSH={v} PUSHPART=100') for k, v in PL.items()]:
                if pool == 5000 and c == 'trend': continue
                out.append(cap(line(f'{n}_p{pool // 1000}+{c}', t, y + ' ' + x, 100, 1, f'POOL={pool}'), t, pool // 10))
        if pool == 5000: out += [line(f'stop10_p5+plan_{k}', t, f'NT=12 RATE=6 PUSH={v} PUSHPART=100 STOP=0.1', 100, 1, 'POOL=5000') for k, v in PL.items()]
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out), len({x.split()[0] for x in out}))
