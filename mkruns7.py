"""mkruns7.py : wave 7, writes runs.txt. Is the break-even line right on the real programs? The pusher alone, pools of 0.5, 1, 2 and 4 times 0.85 % of one side of the DEX pool (the line at a fee of 0.25 %), four plans, tokens with 7 days."""
from mkruns import T, line
PL = dict(a='0.8:1440', b='0.2:1080', c='0.5:720', e='0.12:720'); out = []
for t in ('mihao', 'Punch', 'AgenC', 'JOB', 'ZReaL', 'MEOWI'):
    for m in (.5, 1, 2, 4):
        p = max(60, round(T[t][0] / 2 * .0085 * m)); out += [line(f'line{str(m).replace(".", "_")}+plan_{k}', t, f'NT=1 RATE=0 PUSH={v} PUSHPART=100', 100, 1, f'POOL={p}') for k, v in PL.items()]
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out), len({x.split()[0] for x in out}))
