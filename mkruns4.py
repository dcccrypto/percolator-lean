"""mkruns4.py : wave 4, writes runs.txt. The thriftiest plans (thrift.py) on the real programs, every remedy against them, and what each remedy costs honest crowds. CAP is given as a share of ONE side of the DEX pool."""
from mkruns import T, C, line
S6 = ('USELESS', 'mihao', 'JOB', 'ZReaL', 'MEOWI', 'Cheese'); out = []; PL = dict(a='0.8:1440', b='0.2:1080', c='0.5:720')
P = lambda k: f'NT=12 RATE=6 PUSH={PL[k]} PUSHPART=100'
def cap(l, t, share): old = max(2500, min(100000, T[t][0] // 10)); return l.replace(f'CAP={old} ', f'CAP={max(5, round(T[t][0] / 2 * share))} ')
def days(l, d): t = l.split()[0].split('-')[1]; return l.replace(f'DAYS={T[t][1]} ', f'DAYS={min(d, T[t][1])} ')
K = dict(util8='UTIL=800', util8k0='UTIL=800 KINK=0', stop10='STOP=0.1', stop20='STOP=0.2'); A = dict(avg60='AVG=60', avg300='AVG=300', avg20='AVG=20')
for t in T:
    out += [line(f'plan_{k}', t, P(k), 100, 1) for k in PL] + [line(f'plan_a_p{n}', t, P('a'), 100, 1, f'POOL={n}000') for n in (5, 25)]
    for c in ('mix', 'many', 'trend'):
        out += [line(f'{k}+{c}', t, C[c] + ' ' + x, 100, 1) for k, x in K.items()]
        if c != 'many': out += [days(line(f'{k}+{c}', t, C[c] + ' ' + x, 100, 1), 2) for k, x in A.items()]
    for pc in (.002, .005, .01, .02, .05):
        for pool in (1000, 5000): out += [cap(line(f'cap{pc * 100:g}_p{pool // 1000}+{c}', t, C[c], 100, 1, f'POOL={pool}'), t, pc) for c in ('mix', 'many')]
        if pc <= .01: out += [cap(line(f'cap{pc * 100:g}_p5+plan_{k}', t, P(k), 100, 1, 'POOL=5000'), t, pc) for k in ('a', 'c')]
for t in S6:
    for k in ('a', 'b'):
        out += [line(f'{n}+plan_{k}', t, P(k) + ' ' + x, 100, 1) for n, x in K.items()] + [line(f'spread3+plan_{k}', t, P(k), 300, 1)]
    out += [days(line(f'{n}+plan_d', t, 'NT=12 RATE=6 PUSH=0.2:360 PUSHPART=100 ' + x, 100, 1), 2) for n, x in A.items()]
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out), len({x.split()[0] for x in out}))
