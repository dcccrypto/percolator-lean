"""mkruns15.py : what the council named as not covered, on c31 (x31_) and on c30 (x30_) with the same harness. k: winners in a two-sided market, order servers away, a stranger who hands the pool one unit at a time (N1). w: a week of real prices with the order servers away for
hours. v: the same with the both-sides holder and the pusher. g: the pool's owner pays in again and again in the middle of an attack, q: the same without. s: the both-sides holder leaves in small parts."""
import json, os
for n in range(4, 10):
    x = json.load(open(f'px/syn-n{n}.json')); json.dump([1 / y for y in x], open(f'px/syn-m{n}.json', 'w'))
T = dict(USELESS=7, mihao=7, ZReaL=7, AgenC=7, Punch=7, JOB=7, MEOWI=7, Cheese=4.2, Qavvi=2.2, Grinch=2.4, DOUGH=1.75); C = {}
for l in open('runs14.txt'):
    a = l.split()
    if a[0].startswith('mix-') and a[0].endswith('-100-1'): C[a[0].split('-')[1]] = [z for z in a if z.startswith(('CAP=', 'P0='))]
R = []; p31 = ' HEAD=c31 TREE=companions31 CORE=core30 ELFS=elfs31'; p30 = ' HEAD=c30 TREE=companions31 CORE=core30 ELFS=elfs30'
def two(n, x, keep=''): R.append(f'{n[0]}31_{n[1:]} {x}{keep}{p31}'); R.append(f'{n[0]}30_{n[1:]} {x}{keep}{p30}')
def one(n, x): R.append(f'{n[0]}31_{n[1:]} {x}{p31}')
K = 'P0=1 DAYS=0.75 CAP=1000000 RULE=1 SPREAD=100 NT=30 STYLE=random RATE=40 HOLD=300 BUF=2000 OWN=1 CRUMB=0.05 POOL=20000 AWAY=0.24-0.6'; i = 0
for d in 'nm':
    for n in range(4, 10):
        for s, b, x in ((1, .1, ''), (2, .3 if d == 'n' else -.3, ' BOTH=2:0 BOTHCUT=10')): i += 1; two(f'k{i}', f'PX=px/syn-{d}{n}.json SEED={s + 10 * n} BIAS={b} {K}{x}', ' KEEP=1')
A = {7: '0.5-0.75,1.6-2.1,3.2-3.4,4.4-4.9,6.1-6.3', 4.2: '0.5-0.75,1.6-2.1,3.2-3.5', 2.4: '0.4-0.65,1.1-1.5,1.9-2.1', 2.2: '0.4-0.65,1.1-1.5,1.8-2', 1.75: '0.25-0.5,0.8-1.2,1.4-1.55'}
G = {7: '0.6:300,1.1:500,1.7:300,2.3:1000,3.3:500,4.5:1000,5.2:500', 4.2: '0.6:300,1.1:500,1.7:300,2.3:1000,3.3:500', 2.4: '0.4:300,0.9:500,1.2:300,1.7:1000', 2.2: '0.4:300,0.9:500,1.2:300,1.7:1000', 1.75: '0.3:300,0.6:500,0.9:300,1.3:1000'}
for t, d in T.items():
    b = f'PX=px/{t}.json DAYS={d} {" ".join(C[t])} RULE=1 SPREAD=100 NT=12 RATE=6'
    for c, x in (('mix', ''), ('long', ' STYLE=random BIAS=1'), ('trend', ' STYLE=trend')): two(f'w{c}-{t}', f'{b}{x} SEED=1 POOL=1000 OWN=1 CRUMB=0.05 AWAY={A[d]}')
    for c, x in (('both3_0', ' BOTH=3:0'), ('both5_5', ' BOTH=5:5 BOTHCUT=20'), ('push', ' PUSH=0.8:1440')): one(f'v{c}-{t}', f'{b}{x} SEED=1 POOL=5000 OWN=1 AWAY={A[d]}')
    for c, x in (('both5_5', ' BOTH=5:5'), ('push', ' PUSH=0.8:720'), ('trend', ' STYLE=trend')): one(f'g{c}-{t}', f'{b}{x} SEED=1 POOL=1000 GROW={G[d]}'); one(f'q{c}-{t}', f'{b}{x} SEED=1 POOL=1000')
    for c, x in (('5_5_5', ' BOTH=5:5 BOTHCUT=5'), ('5_5_40', ' BOTH=5:5 BOTHCUT=40'), ('2_20_40', ' BOTH=2:20 BOTHCUT=40')): one(f's{c}-{t}', f'{b}{x} SEED=1 POOL=5000')
assert len({l.split()[0] for l in R}) == len(R); open('runs.txt', 'w').write('\n'.join(R) + '\n'); print(len(R))
