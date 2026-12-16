# port of client/risk-plan.ts closeAllPlan (case 5 netting check) for the ADL5 scenario:
# alice long h via RC (LP short h); P2P l1 long X vs s1 short X; s1 liquidated (mode 0): oiL=h, rawL=h+X, short side oi=raw=h.
# then sh sells k via RC (hand-off on the short side): LP raw h-k, sh raw k. Want c=q±1 with Core not netting.
import random
def cdiv(a,b): return (a+b-1)//b
def lcc(r,oi,raw): return 0 if raw==0 else (r if oi>=raw else r*oi//raw)
def cap(r,oi,raw):
    if r==0 or oi==0 or raw==0: return 0
    return min(r,oi) if oi==raw else min(r*oi//raw,oi)
def propRed(q,rl,rm,oi):
    if oi==0 or rm==0: return rl
    if oi==rm: return min(q,rl)
    c=cdiv(q*rm,oi); return min(1 if c==0 else c, rl)
def capRed(oi,rm,rl,q):
    if not(q<=oi and rl>0 and rm>0): return 0
    c=min(rl,oi) if oi==rm else min(rl*oi//rm,oi)
    if q>c: return 0
    red= rl if q==c else propRed(q,rl,rm,oi)
    return red if red>0 and rl>=red and rm>=red else 0
def nets(h,X,c):
    oiL,rawL,oiS,rawS=h,h+X,h,h
    q=cap(h,oiL,rawL); cc=cap(c,oiS,rawS)
    if abs(q-cc)!=1: return None
    mm=min(q,cc); rL=capRed(oiL,rawL,h,mm); rS=capRed(oiS,rawS,c,mm)
    if rL==0 or rS==0: return (q,cc,False,'red0')
    oL,oS,mL,mS=oiL-mm,oiS-mm,rawL-rL,rawS-rS
    if not(oL<=mL and oS<=mS): return (q,cc,False,'oi>raw')
    if h-rL>0 and lcc(h-rL,oL,mL)==0: return (q,cc,False,'dust-t')
    if c-rS>0 and lcc(c-rS,oS,mS)==0: return (q,cc,False,'dust-lp')
    ok = cap(h-rL,oL,mL)==q-mm
    return (q,cc,ok,'cap' if not ok else '')
random.seed(7); found=[]
for _ in range(200000):
    h=random.randint(2_000_000,6_000_000); X=random.randint(1_000_000,6_000_000)
    q=cap(h,h,h+X)
    for c in (q-1,q+1):
        if c<=0 or c>=h: continue
        r=nets(h,X,c)
        if r and not r[2]: found.append((h,X,c,r)); break
    if len(found)>=8: break
for f in found: print(f)
print('found',len(found))
