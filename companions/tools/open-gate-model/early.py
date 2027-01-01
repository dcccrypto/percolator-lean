# What is left for somebody who sees the exchange before the price is posted on chain. One week of 1 s closes without a large jump (Binance, 17-23 Dec
# 2026; DATA as in band.py). A bot that never misses: it opens half the pool as soon as the exchange is THR bps ahead of the mark and the gate lets it in,
# and closes at the mark, for free, when the mark has arrived. Half the pool is the most that pays no crowd fee. The trader pays 30 bps (Core's fee 10 for
# each side and the pool's net spread 10), so the pool loses what he makes and 20 bps more. The mark follows the relay's EWMA; the source is posted every P seconds.
# A model, not a test on the program. Printed: percent of the pool in 7 days, for the best THR of 36, 40, 50, 70 (best for him), with and without the gate.
from concurrent.futures import ProcessPoolExecutor
from band import load
def run(a):
    s,C,P,band=a; p=load(s); best=None; T=(36,40,50,70); st=[[0,0.0,0,0.0] for _ in T]; m=e=src=p[0]; acc=0.0
    for i,x in enumerate(p):
        if i%P==0: src=x
        acc+=1.0
        while acc>=C:
            acc-=C; e+=(src-e)*0.5; lim=m*0.0006; g=e-m; m+= g if abs(g)<=lim else (lim if g>0 else -lim)
        gap=(x-m)/m*1e4; shut=band is not None and abs(src-m)/m*1e4>band
        for k,q in zip(T,st):
            if q[0]==0:
                if abs(gap)>k and not shut: q[0]=1 if gap>0 else -1; q[1]=m
            elif gap*q[0]<=1: q[2]+=1; q[3]+=q[0]*(m-q[1])/q[1]*1e4-30; q[0]=0
    r=[(q[3]*0.5/100,-(q[3]+20*q[2])*0.5/100,q[2],k) for k,q in zip(T,st)]; b=max(r); w=min(r,key=lambda y:y[1])
    return f'{s} crank {C:>4}s post {P:>2}s band {str(band):>4}: trader {b[0]:6.2f} % (above {b[3]} bps, {b[2]} orders); worst for the pool {w[1]:6.2f} % ({w[2]} orders)'
if __name__=='__main__':
    J=[(s,c,q,b) for s in ('BTCUSDT','ETHUSDT','SOLUSDT') for c,q in ((0.8,1),(5,1),(5,20),(20,20)) for b in (None,10,20,30)]
    with ProcessPoolExecutor(6) as ex:
        for r in ex.map(run,J): print(r,flush=True)
