"""mkruns2.py SPREAD : wave 2, writes runs.txt. One choice of the creator is changed at a time (SPREAD fixed), then other pushers, a third seed, and the price rule on and off."""
import sys
from mkruns import T, C, line
S = int(sys.argv[1]); V = dict(base='', lev2='LEVS=200,200,200', lev3='LEVS=300,300,300', pool5k='POOL=5000', pool25k='POOL=25000', buf50='BUF=50', buf1k='BUF=1000')
out = [line(f'{v}+{c}', t, C[c] + ' ' + x, S, seed) for seed in (1, 2) for v, x in V.items() for c in ('mix', 'trend', 'push') if not (v == 'base') for t in T]
half = lambda t: max(1250, min(100000, T[t][0] // 10) // 2)
out += [line(f'cap50+{c}', t, C[c], S, seed).replace(f'CAP={max(2500, min(100000, T[t][0] // 10))}', f'CAP={half(t)}') for seed in (1, 2) for c in ('mix', 'trend') for t in T]
out += [line(f'push{int(x * 100)}', t, f'NT=12 RATE=6 PUSH={x}:30', s, 1) for x in (.05, .3) for s in (100, 200, 300) for t in T]
out += [line('norule', t, C['mix'], s, 1).replace('RULE=1', 'RULE=0') for s in (100, 300) for t in T]
out += [line(c, t, x, s, 3) for s in (100, 200, 300) for c, x in C.items() for t in T]
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out), len({x.split()[0] for x in out}))
