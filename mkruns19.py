"""mkruns19.py : c32 (forced closes keep the owner's worst price). runs19: k32 = k31 on c32; l32_ / l31_: owners who ask with a worst price (WORST = at most so many % from the price), half of them later than the pool. runs20: the 888 on c32. runs21: w, v, g, s on c32."""
p32 = ' HEAD=c32 TREE=companions31 CORE=core30 ELFS=elfs32'; p31 = ' HEAD=c31 TREE=companions31 CORE=core30 ELFS=elfs31'
to32 = lambda l: l.replace('31_', '32_', 1).replace('HEAD=c31', 'HEAD=c32').replace('ELFS=elfs31', 'ELFS=elfs32')
B = [l.strip() for l in open('runs15.txt') if l.strip()]; A = [l.strip() for l in open('runs14.txt') if l.strip()]
R = [to32(l) for l in B if l.startswith('k31_')]; i = 0
for d in 'nm':
    for n in range(4, 10):
        for s, b, w, x in ((1, .1, 5, ''), (2, .3 if d == 'n' else -.3, 12, ' LATER=1 BOTH=2:0 BOTHCUT=10')):
            i += 1; l = f'PX=px/syn-{d}{n}.json SEED={s + 10 * n} BIAS={b} P0=1 DAYS=0.75 CAP=1000000 RULE=1 SPREAD=100 NT=30 STYLE=random RATE=40 HOLD=300 BUF=2000 OWN=1 CRUMB=0.05 POOL=20000 AWAY=0.12-0.6 WORST={w}{x} KEEP=1'; R += [f'l32_{i} {l}{p32}', f'l31_{i} {l}{p31}']
open('runs19.txt', 'w').write('\n'.join(R) + '\n')
a = lambda l: to32(l) if l[:4] in ('a31_', 'd31_', 'z31_') else l.replace('HEAD=c31', 'HEAD=c32').replace('ELFS=elfs31', 'ELFS=elfs32')
A = [a(l) for l in A]; open('runs20.txt', 'w').write('\n'.join(A) + '\n'); W = [to32(l) for l in B if l[:4] in ('w31_', 'v31_', 'g31_', 's31_')]; open('runs21.txt', 'w').write('\n'.join(W) + '\n'); print(len(R), len(A), len(W))
assert all('ELFS=elfs32' in l and 'HEAD=c32' in l for l in A + W)
