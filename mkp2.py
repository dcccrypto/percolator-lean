"""mkp2.py : wave 2 of push-stop. a) the stop as built (final loss.ts), b) somebody who only wants a market shut, c) price from two windows, d) a gain waits, e) no rule at all (for the hedge, worked out from the journals)."""
from mkruns import T, C, line
P = lambda v, h=0: f'NT=12 RATE=6 PUSH={v} PUSHPART=100' + (f' PUSHHOLD={h}' if h else ''); out = []; L = lambda tag, t, x, more='': out.append(line(tag, t, x + f' DEPTH={T[t][0]}', 100, 1, more))
safe = lambda t: f'CAP={max(10.5, T[t][0] * 0.00035):.2f}'
for t in T:
    G = 'GUARD=0.1:0.08:2:-1 HEAD=c26f'
    for c in ('mix', 'many', 'trend'): L(f'g10n+{c}', t, C[c] + ' ' + G)
    for c in ('mix', 'trend'): L(f'g10n+pool5k+{c}', t, C[c] + ' ' + G, 'POOL=5000')
    for k, p in (('a', '0.8:1440'), ('c', '0.5:720')): L(f'g10n+plan_{k}', t, P(p) + ' ' + G); L(f'g10n+plan_{k}_p5', t, P(p) + ' ' + G, 'POOL=5000')
    for g, v in (('g10', '0.1:0.08:0:-1'), ('g10n', '0.1:0.08:2:-1')):
        for x in ('0.5', '1.5'):
            for n, m in (('p1', ''), ('p5', 'POOL=5000'), ('safe', safe(t))): L(f'shut{x}_{g}_{n}', t, P(x + ':0') + f' PUSHQUIT=1 GUARD={v} HEAD=c26f', m)
    for tag, x, h in (('win60', 'WIN=60', 62), ('win360', 'WIN=360', 362), ('wait60', 'WAITGAIN=60', 61), ('wait360', 'WAITGAIN=360', 361)):
        for c in ('mix', 'trend'): L(f'{tag}+{c}', t, C[c] + f' {x} HEAD=c26f')
        L(f'{tag}+plan_c', t, P('0.5:720', h) + f' {x} HEAD=c26f'); L(f'{tag}+plan_c_p5', t, P('0.5:720', h) + f' {x} HEAD=c26f', 'POOL=5000')
    for c in ('mix', 'many', 'trend'): L(f'bare+{c}', t, C[c] + ' HEAD=c26f')
    L('bare+pool5k+mix', t, C['mix'] + ' HEAD=c26f', 'POOL=5000')
    for k, p in (('a', '0.8:1440'), ('c', '0.5:720')): L(f'bare+plan_{k}', t, P(p) + ' HEAD=c26f'); L(f'bare+plan_{k}_p5', t, P(p) + ' HEAD=c26f', 'POOL=5000')
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out), len({o.split()[0] for o in out}))
