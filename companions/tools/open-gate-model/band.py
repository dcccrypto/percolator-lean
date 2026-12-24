# What a band costs honest users: share of time in which an open is refused (|source on chain - mark| > band), one week of 1 s closes (Binance).
# The mark follows the relay's EWMA (alpha 50 % per crank) and a source that is posted only every P seconds.
# DATA = a folder with Binance's daily 1s kline files, SYMBOL-2026-12-DD.zip.
import os,sys,zipfile,csv,io
from concurrent.futures import ProcessPoolExecutor
D=os.environ['DATA']
DAYS=[f'2026-12-{d}' for d in range(17,24)]; B=(10,20,30,40)
def load(s):
    out=[]
    for d in DAYS:
        with zipfile.ZipFile(f'{D}/{s}-{d}.zip') as z:
            with z.open(z.namelist()[0]) as f: out+=[float(r[4]) for r in csv.reader(io.TextIOWrapper(f)) if r[0].isdigit()]
    return out
def run(a):
    s,C,P=a; p=load(s); m=e=src=p[0]; acc=0.0; n=[0]*4; mx=[0]*4; cur=[0]*4; drift=[0,0,0]
    for i,x in enumerate(p):
        if i%P==0: src=x
        acc+=1.0
        while acc>=C:
            acc-=C; e+=(src-e)*0.5; lim=m*0.0006; g=e-m; m+= g if abs(g)<=lim else (lim if g>0 else -lim)
        gap=abs(src-m)/m*1e4
        for j,b in enumerate(B):
            if gap>b: n[j]+=1; cur[j]+=1; mx[j]=max(mx[j],cur[j])
            else: cur[j]=0
        t=abs(x-m)/m*1e4   # what somebody who sees the exchange has over the mark, whatever is on chain
        if gap<=20: drift[0]+=t>30
        if gap<=30: drift[1]+=t>30
        if gap<=40: drift[2]+=t>30
    N=len(p); return f'{s} crank {C:>4}s post {P:>2}s: '+'; '.join(f'band {b}: {100*k/N:.3f}% longest {l}s' for b,k,l in zip(B,n,mx))+' | open AND exchange >30 bps from the mark at band 20/30/40: '+'/'.join(f'{100*k/N:.3f}%' for k in drift)
if __name__=='__main__':
    J=[(s,c,q) for s in ('BTCUSDT','ETHUSDT','SOLUSDT') for c,q in ((0.8,1),(5,1),(5,20),(20,20))]
    with ProcessPoolExecutor(6) as ex:
        for r in ex.map(run,J): print(r,flush=True)
