# What is left for somebody who sees the exchange before the price is posted on chain. One calm week of 1 s closes (Binance, 17-23 Dec 2026; DATA as in band.py).
# He opens when the gate lets him in and the exchange is ahead of the mark by more than his cost, takes the best size, and leaves for free when the mark
# is at the price that he saw. Cost: 30 bps and up to 43 bps more for the crowd fee as he fills the pool (73 bps for all of it: council, control row).
# Printed: his profit in percent of the pool per week, with and without the gate. A model, not a test on the program.
import sys; from concurrent.futures import ProcessPoolExecutor
from band import load
def run(a):
    s,C,P,band=a; p=load(s); m=e=src=p[0]; acc=0.0; won=0.0; n=0; pos=None
    for i,x in enumerate(p):
        if i%P==0: src=x
        acc+=1.0
        while acc>=C:
            acc-=C; e+=(src-e)*0.5; lim=m*0.0006; g=e-m; m+= g if abs(g)<=lim else (lim if g>0 else -lim)
        if pos:
            side,m0,size,cost,goal,t0=pos
            if (m-goal)*side>=0 or i-t0>1800: won+=size*((m-m0)/m0*1e4*side-cost); n+=1; pos=None
        elif band is None or abs(src-m)/m*1e4<=band:
            d=(x-m)/m*1e4; g=abs(d)
            if g>30: size=min(1.0,(g-30)/86); pos=(1 if d>0 else -1,m,size,30+43*size,x-(x-m)*0.02,i)
    return f'{s} crank {C:>4}s post {P:>2}s band {str(band):>4}: {n:4d} orders, {won/100:7.3f} % of the pool a week'
if __name__=='__main__':
    J=[(s,c,q,b) for s in ('BTCUSDT','ETHUSDT','SOLUSDT') for c,q in ((0.8,1),(5,1),(5,20),(20,20)) for b in (None,20,30,40)]
    with ProcessPoolExecutor(6) as ex:
        for r in ex.map(run,J): print(r,flush=True)
