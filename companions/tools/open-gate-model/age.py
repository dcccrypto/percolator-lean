# How old may the source be when somebody opens? Anybody may post a Pyth price, also one that is some seconds old, as long as it is newer than the one on
# chain. So the strongest bot looks for a second within the last AGE seconds (and after the last post) whose price is still within the band of the mark,
# posts it, and opens at the mark, while the exchange is already THR bps further. Otherwise as early.py: half the pool, 30 bps of cost, the best THR of four;
# the keeper posts every P seconds and cranks every C. Band 20 bps. Without AGE limit = 40 as in the first version of the gate.
from concurrent.futures import ProcessPoolExecutor
from band import load
def run(a):
    s,C,P,A=a; p=load(s); T=(36,40,50,70); st=[[0,0.0,0,0.0] for _ in T]; m=e=src=p[0]; last=0; acc=0.0; shut=0
    for i,x in enumerate(p):
        if i%P==0: src=x; last=i
        acc+=1.0
        while acc>=C:
            acc-=C; e+=(src-e)*0.5; lim=m*0.0006; g=e-m; m+= g if abs(g)<=lim else (lim if g>0 else -lim)
        gap=(x-m)/m*1e4; shut+=abs(gap)>20; can=None
        for k,q in zip(T,st):
            if q[0]==0:
                if abs(gap)>k:
                    if can is None: can=any(abs(p[j]-m)/m*1e4<=20 for j in range(max(last,i-A,0),i+1))
                    if can: q[0]=1 if gap>0 else -1; q[1]=m
            elif gap*q[0]<=1: q[2]+=1; q[3]+=q[0]*(m-q[1])/q[1]*1e4-30; q[0]=0
    r=[(q[3]*0.5/100,-(q[3]+20*q[2])*0.5/100,q[2],k) for k,q in zip(T,st)]; b=max(r); w=min(r,key=lambda y:y[1])
    return f'{s} crank {C}s post {P:>2}s age {A:>2}s: trader {b[0]:6.2f} %, pool {w[1]:7.2f} % ({w[2]} orders); shut for an honest order with a price of this second {100*shut/len(p):.2f} % of the time'
if __name__=='__main__':
    J=[(s,5,q,A) for s in ('BTCUSDT','ETHUSDT','SOLUSDT') for q in (5,20) for A in (1,2,3,5,10,40)]
    with ProcessPoolExecutor(6) as ex:
        for r in ex.map(run,J): print(r,flush=True)
