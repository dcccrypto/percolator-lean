"""extra.py : what the council found in round 5, each from a clean start. An exit that starts at the worst moment, a program nobody planned for, a buffer that is gone. Every case also has the decoy exit of sim.py in the matcher accounts."""
import sys,struct; from sim import *
import matrix as mx
def base(tag,new=False,st=False):
    c=mk(tag,{},1); shutil.rmtree(c.W+'/work'); shutil.copytree(mx.T.W+'/work',c.W+'/work'); c.st=copy.deepcopy(mx.T.st); c.auth=mx.T.auth
    mx.force(c,'new' if new else 'old',[320] if new else [304],mx.M['newrest'] if new else (),None,True,st); return c
def progs(c): return {p:next(n for n,e in c.elf.items() if e==c.st['prog'][p][0]) for p in (CORE,AMM,VID,TR)}
def late(c,when):
    def cb(m):
        if when(m): c.cb=None; c.arm()
    c.arm_cb=cb; return cb
def go(c,name,cb=None,env={}):
    real=step.__globals__; f=c.rpc
    if cb:
        def rpc(m,p):
            if cb and c.live()=='old' and cb(m,c): c.arm()
            return f(m,p)
        c.rpc=rpc
    r=step(c,name,env=env); c.rpc=f; return r
core_new=lambda c: c.st['prog'][CORE][0]==c.elf['core1']; amm_new=lambda c: c.st['prog'][AMM][0]==c.elf['amm1']
def late_case(tag,when,st):
    c=base(tag,st=st); L=[go(c,'cutover',when)]; armed='ARM' in c.trace
    ok=armed and L[0][0]==2 and c.live()=='old' and 'FORGOTTEN EXIT' not in c.bad and not c.bad
    env={}
    for s in ('rollback-prepare','rollback'):
        r=step(c,s,env=env); L.append((s,)+r)
        if r[0] and 'LEAVE_USED=yes goes back without them' in c.out: env={'LEAVE_USED':'yes'}; r=step(c,s,env=env); L.append((s,)+r)
        ok=ok and r[0]==0
    c.st['ctx'][PINS[0]]=0
    for s in ('prepare','cutover','verify'): r=step(c,s); L.append((s,)+r); ok=ok and r[0]==0
    return ok and not c.bad and c.live()=='new',c,L
C={}
for st in (False,True):
    x='-stranger' if st else ''
    C['late-core'+x]=lambda t,st=st: late_case(t,lambda m,c: core_new(c),st)                                            # between Core and the vault step
    C['late-last-tx'+x]=lambda t,st=st: late_case(t,lambda m,c: m=='sendTransaction' and core_new(c) and amm_new(c),st)   # after the last look, as the migrator is sent
def rogue(tag,new,name):
    c=base(tag,new=new); c.st['prog'][VID]=[c.elf['rogue'],7000,1]; c.commit(); c.bad.clear(); b=progs(c); r=step(c,name); return r[0]==2 and progs(c)==b,c,[r]
C['rogue-check']=lambda t: rogue(t,False,'check'); C['rogue-prepare']=lambda t: rogue(t,False,'prepare'); C['rogue-cutover']=lambda t: rogue(t,False,'cutover'); C['rogue-rollback']=lambda t: rogue(t,True,'rollback')
def nofw(tag):   # a stopped way back: migrator live, a vault uses the new fields, the buffer of the new vault program is gone
    c=base(tag,new=True); c.st['prog'][VID]=[c.elf['mig'],7000,1]; c.st['v'][PINS[0]]=c.st['v'][PINS[0]][:304]+struct.pack('<QQ',1,77)
    k=subprocess.run([E+'/bin/solana-keygen','pubkey',c.W+'/work/keys/fw-percolator_vault.json'],capture_output=True,text=True).stdout.strip(); assert c.st['buf'].pop(k,None); c.commit(); c.bad.clear(); b=progs(c); r=step(c,'rollback'); L=[r]; ok=r[0]==2 and progs(c)==b
    for s in ('prepare','cutover','verify'): r=step(c,s); L.append((s,)+r); ok=ok and r[0]==0
    return ok and not c.bad,c,L
C['rollback-no-fw']=nofw
def forgotten(tag): # an exit that the new vault program does not know: verify must not say ok
    c=base(tag,new=True); c.st['ctx'][PINS[0]]=9; c.commit(); r=step(c,'verify'); return r[0]==2,c,[r]
C['verify-forgotten']=forgotten
def decoy(tag): c=base(tag); L=[step(c,'check'),step(c,'cutover'),step(c,'verify')]; return all(r[0]==0 for r in L) and not c.bad,c,L
C['decoy']=decoy
if __name__=='__main__':
    mx.T=mk('template-x',{},1); n=0
    for s in ('prepare','rollback-prepare'): assert step(mx.T,s)[0]==0
    for k in (sys.argv[1:] or C):
        try: ok,c,L=C[k](os.environ.get('SDIR','s')+'-'+k)
        except Exception as e: ok,L=False,[repr(e)]; c=None
        n+=ok; print('PASS' if ok else 'FAIL',k,c and c.bad[:2],c and ' > '.join(c.trace)); ok or [print('     ',l) for l in L]
    print(n,'pass of',len(sys.argv[1:] or C))
