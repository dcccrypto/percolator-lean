"""mkp1.py : wave 1 of push-stop. The servers' stop (GUARD) against the plain pusher and honest crowds, same names, seeds and settings as economics' c26f runs."""
from mkruns import T, C, line
G = dict(g10='0.1:0.08:0:-1', g10n='0.1:0.08:2:-1', g10nd='0.1:0.08:2:720', g15n='0.15:0.13:2:-1'); P = lambda v: f'NT=12 RATE=6 PUSH={v} PUSHPART=100'; out = []
for g, v in G.items():
    x = f'GUARD={v} HEAD=c26f'
    for t in T:
        out += [line(f'{g}+{c}', t, C[c] + ' ' + x, 100, 1) for c in ('mix', 'many', 'trend')] + [line(f'{g}+pool5k+{c}', t, C[c] + ' ' + x, 100, 1, 'POOL=5000') for c in ('mix', 'trend')]
        for k, p in (('a', '0.8:1440'), ('c', '0.5:720')): out += [line(f'{g}+plan_{k}', t, P(p) + ' ' + x, 100, 1), line(f'{g}+plan_{k}_p5', t, P(p) + ' ' + x, 100, 1, 'POOL=5000')]
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out), len({o.split()[0] for o in out}))
