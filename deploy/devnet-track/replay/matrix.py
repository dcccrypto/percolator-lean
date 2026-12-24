"""matrix.py PART PARTS : put the model chain in every state a stopped step can leave, then do only what the script prints.
state = vault program/vault size x which other programs are new x exit armed (none, on the old program, on the new one) x buffers there or gone x direction.
PASS = within 10 steps both programs and vaults are all new (320 B) or all old (304 B), nothing forbidden was ever live, no exit was forgotten."""
import itertools,re,struct,sys; from sim import *
def force(c,vault,sizes,mix,arm,bufs):
    with c.L:
        t=c.st['prog']; sl=c.slot()
        for p,n in ((CORE,'core'),(AMM,'amm'),(TR,'tr')): e=c.elf[n+('1' if p in mix else '0')]; t[p]=[e,max(len(e),t[p][1]),sl]
        t[VID]=[c.elf[vault],max(len(c.elf[vault]),t[VID][1]),sl]
        for i,p in enumerate(PINS): z=sizes[i%len(sizes)]; c.st['v'][p]=c.st['v'][p][:304]+bytes(z-304)
        if arm: c.st['ctx'][PINS[1]]=9
        if arm=='new': c.st['v'][PINS[1]]=c.st['v'][PINS[1]][:304]+struct.pack('<QQ',1,77)
        if not bufs: c.st['buf']={}
        c.trace.clear(); c.commit(); c.bad.clear()   # old/320 is a start here, not something the script made
def one(tag,vault,sizes,mix,arm,bufs,d):
    c=mk(tag,{},1); L=[]; shutil.rmtree(c.W+'/work'); shutil.copytree(T.W+'/work',c.W+'/work'); c.st=copy.deepcopy(T.st); c.auth=T.auth   # after prepare and rollback-prepare, made once
    force(c,vault,sizes,mix,arm,bufs); start=c.trace[-1]; settled=None
    for i in range(10):
        main,prep=('cutover','prepare') if d=='new' else ('rollback','rollback-prepare')
        r=step(c,main); L.append((main,)+r); m=r[1]
        if r[0]==0: settled=d; break
        if 'Finish or cancel it first' in m or 'finish or cancel that exit' in m.lower():
            with c.L:
                if c.live()=='old': [c.st['ctx'].__setitem__(p,0) for p in PINS]; c.commit(); c.trace.append('EXIT DONE')
        if 'Go forward: prepare' in m: d='new'
        elif 'Go back: rollback-prepare' in m: d='old'
        main,prep=('cutover','prepare') if d=='new' else ('rollback','rollback-prepare')
        r=step(c,prep); L.append((prep,)+r)
    time.sleep(.5); z={len(x) for x in c.st['v'].values()}; k=c.live(); o={p:next(n for n,e in c.elf.items() if e==c.st['prog'][p][0])[-1] for p in (CORE,AMM,TR)}
    good=settled and ((k,z,set(o.values()))==(('new',{320},{'1'}) if settled=='new' else ('old',{304},{'0'})))
    bad=[b for b in c.bad if not (start=='old/320' and b=='SIZE old/320')]
    # the state the case starts from is not the script's doing, as long as it never comes back to it
    if start in ('old/320','old/304+320') and c.trace.count(start)==1: bad=[b for b in bad if b!='SIZE '+start]
    return ('PASS' if good and not bad else 'FAIL'),tag,bad[:3],'end',k,sorted(z),' > '.join(c.trace),L
V=[('old',[304]),('mig',[304]),('mig',[304,320]),('mig',[320]),('new',[320]),('old',[320]),('old',[304,320])]
M={'oldrest':(),'core':(CORE,),'coreamm':(CORE,AMM),'newrest':(CORE,AMM,TR)}
cases=[]
for (v,z),(mn,m),arm,b,d in itertools.product(V,M.items(),(None,'old','new'),(True,False),('new','old')):
    if arm=='new' and z==[304]: continue                 # a new field needs the longer vault
    if arm=='old' and (v,z)==('new',[320]): continue     # that is the forgotten exit itself
    if v=='old' and 320 in z and (arm or d=='new'): continue   # the state of the round 3 veto: only the way back is offered
    if z==[304,320] and arm=='new': continue             # the armed vault may be the short one
    cases.append((f"{v}-{'+'.join(map(str,z))}-{mn}-{arm}-{'bufs' if b else 'nobufs'}-{'fwd' if d=='new' else 'back'}",v,z,m,arm,b,d))
if __name__=='__main__':
    a,n=int(sys.argv[1]),int(sys.argv[2]); pick=sys.argv[3:]; r=[]; T=mk(f'template{a}',{},1)
    for s in ('prepare','rollback-prepare'): assert step(T,s)[0]==0
    for x in ([y for y in cases if y[0] in pick] if pick else cases[a::n]):
        try: q=one(*x)
        except Exception as e: q=('ERROR',x[0],repr(e))
        r.append(q[0]); print(*q[:-1] if q[0]!='FAIL' else q[:-1],flush=True)
        if q[0]!='PASS': [print('     ',l,flush=True) for l in (q[-1] if isinstance(q[-1],list) else [q[-1]])]
    print('part',a,'of',n,{k:r.count(k) for k in set(r)},'of',len(cases),'cases in all')
