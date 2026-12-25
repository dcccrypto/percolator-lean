"""mkruns8.py : wave 8, writes runs.txt. c26: the both-sides holder (wave 6), the plans with and without a stop, the break-even line (part of wave 7) and honest crowds (part of wave 1), same names as on c25."""
import runpy, sys
from mkruns import T, C, line
runpy.run_path('mkruns6.py'); out = open('runs.txt').read().split('\n')[:-1]
runpy.run_path('mkruns7.py'); out += [x for x in open('runs.txt').read().split('\n') if x and x.split('+')[0] in ('line1', 'line2') and x.split('-')[0].split('_')[-1] in 'be']
P = lambda v: f'NT=12 RATE=6 PUSH={v} PUSHPART=100'
for t in T:
    out += [line(c, t, C[c], 100, 1) for c in ('mix', 'many', 'trend')] + [line(f'pool5k+{c}', t, C[c], 100, 1, 'POOL=5000') for c in ('mix', 'trend')]
    for k, v in (('a', '0.8:1440'), ('c', '0.5:720')):
        out += [line(f'plan_{k}', t, P(v), 100, 1), line(f'plan_{k}_p5', t, P(v), 100, 1, 'POOL=5000'), line(f'stop10_p1+plan_{k}', t, P(v) + ' STOP=0.1', 100, 1), line(f'stop10_p5+plan_{k}', t, P(v) + ' STOP=0.1', 100, 1, 'POOL=5000')]
out = [x + ' HEAD=c26' for x in out]; open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out), len({x.split()[0] for x in out}))
