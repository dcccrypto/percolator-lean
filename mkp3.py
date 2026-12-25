"""mkp3.py : wave 3 of push-stop: the stop after the independent read (gains on paper count for nothing, withdrawals by the program's records), alone (g10) and with the shrinking room (g10n), and shutting a market."""
from mkruns import T, C, line
P = lambda v: f'NT=12 RATE=6 PUSH={v} PUSHPART=100'; out = []; L = lambda tag, t, x, more='': out.append(line(tag, t, x + f' HEAD=c26f DEPTH={T[t][0]}', 100, 1, more)); safe = lambda t: f'CAP={max(10.5, T[t][0] * 0.00035):.2f}'
for t in T:
    for g, v in (('g10', '0.1:0.08:0:-1'), ('g10n', '0.1:0.08:2:-1')):
        G = f' GUARD={v}'
        for c in ('mix', 'many', 'trend'): L(f'{g}+{c}', t, C[c] + G)
        for c in ('mix', 'trend'): L(f'{g}+pool5k+{c}', t, C[c] + G, 'POOL=5000')
        for k, p in (('a', '0.8:1440'), ('c', '0.5:720')): L(f'{g}+plan_{k}', t, P(p) + G); L(f'{g}+plan_{k}_p5', t, P(p) + G, 'POOL=5000')
        for x in ('0.5', '1.5'):
            for n, m in (('p1', ''), ('p5', 'POOL=5000'), ('safe', safe(t))): L(f'shut{x}_{g}_{n}', t, P(x + ':0') + f' PUSHQUIT=1' + G, m)
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out), len({o.split()[0] for o in out}))
