"""mkruns.py : writes runs.txt. A token's CAP = a tenth of its DEX depth (at least $2,500), as the registrar sets it."""
import sys
T = dict(USELESS=(1397177, 7, 1), mihao=(125868, 7, 1), Punch=(102439, 7, 1), AgenC=(97984, 7, 1), JOB=(67588, 7, 1), ZReaL=(52046, 7, 1), MEOWI=(30850, 7, 1), Qavvi=(28183, 2.18, 10), Cheese=(25109, 4.17, 10), Grinch=(19713, 2.42, 10), DOUGH=(18110, 1.75, 10))
C = dict(mix='NT=12 RATE=6', few='NT=3 RATE=3', many='NT=40 RATE=6', long='NT=12 RATE=6 BIAS=1', trend='NT=12 RATE=12 STYLE=trend', seer='NT=12 RATE=24 STYLE=seer', push='NT=12 RATE=6 PUSH=0.1:30')
def line(tag, t, extra, spread, seed, more=''):
    d, days, p0 = T[t]; return f'{tag}-{t}-{spread}-{seed} PX=px/{t}.json DAYS={days} P0={p0} CAP={max(2500, min(100000, d // 10))} RULE=1 SPREAD={spread} SEED={seed} {extra} {more}'.strip()
if __name__ == '__main__':
    out = [line(c, t, x, s, seed) for seed in (1, 2) for s in (100, 200, 300, 150) for c, x in C.items() for t in T]; open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out))
