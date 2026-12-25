"""mkruns3.py : wave 3, writes runs.txt. A pusher who pushes less often (the loss book leaves room for a few pushes a day), and the creator's choices where they can bind: pools of $5,000 and $25,000."""
from mkruns import T, C, line
cap = lambda t: max(2500, min(100000, T[t][0] // 10)); out = []
P = lambda x, g: f'NT=12 RATE=6 PUSH={x}:{g}'
for t in T:
    out += [line(f'thrift{g}', t, P(.1, g), 100, 1) for g in (120, 240, 480)] + [line('thrift240', t, P(.1, 240), s, 1) for s in (200, 300)] + [line('big240', t, P(.3, 240), 100, 1)]
    for p, n in ((5000, '5k'), (25000, '25k')):
        out += [line(f'p{n}thrift240', t, P(.1, 240), s, 1, f'POOL={p}') for s in (100, 300)]
        for v, x, k in (('lev2', 'LEVS=200,200,200', 1), ('lev3', 'LEVS=300,300,300', 1), ('cap50', '', 2), ('cap25', '', 4), ('buf50', 'BUF=50', 1), ('buf1k', 'BUF=1000', 1)):
            for c in ('mix', 'trend', 'push'):
                if v[:3] == 'buf' and c == 'mix': continue
                for seed in ((1, 2) if p == 25000 and v[:3] != 'buf' else (1,)): out.append(line(f'p{n}{v}+{c}', t, C[c] + ' ' + x, 100, seed, f'POOL={p}').replace(f'CAP={cap(t)}', f'CAP={cap(t) // k}'))
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out), len({x.split()[0] for x in out}))
