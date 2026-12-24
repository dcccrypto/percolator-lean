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
# ---- round 6: an RPC that hides accounts, SOL sent to a used buffer address, a buffer of somebody else, two of our vaults that exclude each other
def addr(c,n): return subprocess.run([E+'/bin/solana','--config','/dev/null','address','-k',f'{c.W}/work/keys/{n}.json'],capture_output=True,text=True).stdout.strip()
def hidden(tag):   # an exit runs on our vault, the scan of the matcher program comes back empty
    c=base(tag); c.st['ctx'][PINS[0]]=9; c.commit(); c.hide=True; r=step(c,'cutover'); return r[0]==2 and c.live()=='old' and not core_new(c) and not c.bad,c,[r]
C['scan-hides-exit']=hidden
def dusted(tag):   # the buffers of the cutover are used up; a stranger sends SOL to every one of those addresses; then a new prepare after a rollback, and forward again
    c=base(tag); L=[step(c,'cutover')]; c.dust={addr(c,n) for n in ('percolator','oracle_amm_matcher','percolator_vault','vault_migrator')}-set(c.st['buf'])
    L+=[step(c,s) for s in ('rollback-prepare','rollback','prepare','cutover','verify')]; return bool(c.dust) and all(r[0]==0 for r in L) and c.live()=='new' and not c.bad,c,L
C['dusted-buffer']=dusted
def foreign(tag):  # the bytes are right, the authority is somebody else's: found before anything is replaced, prepare repairs it
    c=base(tag); c.foreign={addr(c,'percolator_vault')}; L=[step(c,'cutover')]; ok=L[0][0]==2 and c.live()=='old' and not core_new(c)
    L+=[step(c,s) for s in ('prepare','cutover','verify')]; return ok and all(r[0]==0 for r in L[1:]) and not c.bad,c,L
C['foreign-buffer']=foreign
def both(tag):     # migrator live, one vault of ours uses the new fields, another has an exit of the old program: say that no way is open, not "run it again"
    c=base(tag); mx.force(c,'mig',[320],mx.M['newrest'],None,True,False); c.st['v'][PINS[3]]=c.st['v'][PINS[3]][:304]+struct.pack('<QQ',1,7); c.st['ctx'][PINS[0]]=9; c.commit()
    r=step(c,'cutover'); return r[0]==2 and 'neither way is open' in c.out and c.live()=='mig',c,[r]
C['both-ways-closed']=both
# ---- cases of the council seats on #70
import base64,glob,signal,threading,time
def acc(o,d): return {'owner':o,'lamports':1,'data':[base64.b64encode(d).decode(),'base64']}
def unusable(c): return glob.glob(c.W+'/work/keys/*.unusable*')
def halfway(tag):  # half-written buffers of ours are finished at the same address, forward and back
    c=base(tag); L=[]; ok=True
    for n,s in (('percolator','prepare'),('percolator_vault','prepare'),('rb-percolator','rollback-prepare'),('fw-percolator_vault','rollback-prepare')):
        a=addr(c,n); b=c.st['buf'][a]; c.st['buf'][a]=b[:len(b)//2]+bytes(len(b)-len(b)//2); c.commit(); r=step(c,s); L.append((n,)+r); ok=ok and r[0]==0 and addr(c,n)==a and c.st['buf'][a]==b and not unusable(c)
    return ok,c,L
C['half-written']=halfway
def rbdust(tag):   # SOL to every used address, the ones of the way back too, then the whole way once more
    c=base(tag); L=[step(c,s) for s in ('cutover','rollback')]; names=[os.path.basename(p)[:-5] for p in glob.glob(c.W+'/work/keys/*.json')]; c.dust={addr(c,n) for n in names}-set(c.st['buf']); rb=any(n.startswith('rb-') and addr(c,n) in c.dust for n in names)
    L+=[step(c,s) for s in ('prepare','cutover','verify','rollback-prepare','rollback','verify-old')]; return rb and all(r[0]==0 for r in L) and c.live()=='old' and not c.bad,c,L
C['dusted-way-back']=rbdust
def unread(kind):  # an account on the way to the exit cannot be read, or is not what it should be: nothing is replaced
    def f(tag):
        c=base(tag); c.st['ctx'][PINS[0]]=9; c.commit(); c.hide=True; g=c.rpc; b=progs(c); pf={b58(d[72:104]) for d in c.st['v'].values()}
        def rpc(m,p):
            r=g(m,p)
            if m=='getMultipleAccounts' and 'result' in r[1]:
                v=r[1]['result']['value']; first=p[0][0] in pf
                if kind=='portfolio-null' and first: v[0]=None
                if kind=='portfolio-garbage' and first: v[0]['data'][0]=base64.b64encode(bytes(400)).decode()
                if kind=='context-null' and not first: v[0]=None
                if kind=='context-short' and not first: v[0]['data'][0]=base64.b64encode(b'MRET'+bytes(200)).decode()
                if kind=='context-of-another-program' and not first: v[0]=acc(CORE,b'MRET'+bytes(1852))
                if kind=='context-without-name' and not first: v[0]=acc(AMM,b'FAKE'+bytes(1852))
                if kind=='portfolio-of-another-program' and first: v[0]=acc(AMM,b'PFLO'+bytes(396))
                if kind=='one-missing': v.pop()
                if kind=='no-list': r[1]['result']['value']=None
            return r
        c.rpc=rpc; r=step(c,'cutover'); return r[0]==2 and progs(c)==b and not c.bad,c,[r]
    return f
for k in ('portfolio-null','portfolio-garbage','portfolio-of-another-program','context-null','context-short','context-of-another-program','context-without-name','one-missing','no-list'): C['unread-'+k]=unread(k)
def migstuck(tag): # migrator live, the matcher accounts stay unreadable: the way back is open
    c=base(tag); mx.force(c,'mig',[320],mx.M['newrest'],None,True,False); g=c.rpc
    c.rpc=lambda m,p: (200,{'result':{'context':{'slot':c.slot()},'value':[None]*len(p[0])}}) if m=='getMultipleAccounts' else g(m,p)
    a=step(c,'cutover'); r=step(c,'rollback'); return a[0]==2 and r[0]==0 and c.live()=='old' and not c.bad,c,[a,r]
C['migrator-unreadable-go-back']=migstuck
def rbforeign(n):  # a buffer of the way back that is not ours: rollback changes nothing, rollback-prepare repairs it
    def f(tag):
        c=base(tag,new=True); c.foreign={addr(c,n)}; b=progs(c); L=[step(c,'rollback')]; ok=L[0][0]==2 and progs(c)==b
        L+=[step(c,s) for s in ('rollback-prepare','rollback','verify-old')]; return ok and all(r[0]==0 for r in L[1:]) and not c.bad,c,L
    return f
for n in ('rb-percolator','rb-migrator','rb-vault_migrator','fw-percolator_vault','rb-earn_tranche'): C['foreign-'+n]=rbforeign(n)
def bothback(tag): # neither way is open: rollback says so too
    c=base(tag); mx.force(c,'mig',[320],mx.M['newrest'],None,True,False); c.st['v'][PINS[3]]=c.st['v'][PINS[3]][:304]+struct.pack('<QQ',1,7); c.st['ctx'][PINS[0]]=9; c.commit(); r=step(c,'rollback'); return r[0]==2 and 'neither way is open' in c.out and c.live()=='mig',c,[r]
C['both-ways-closed-rollback']=bothback
def orphan(tag):   # prepare is killed while its look at a dusted address is on the way, the next prepare finishes, then the old answer arrives: the new key stays
    c=base(tag); n='percolator_vault'; a=addr(c,n); c.st['buf'].pop(a); c.dust={a}; c.commit(); g=c.rpc; ev=threading.Event(); held=threading.Event()
    def rpc(m,p):
        r=g(m,p)
        if m=='getAccountInfo' and p[0]==a and not held.is_set(): held.set(); ev.wait(40)
        return r
    c.rpc=rpc; e={**os.environ,'KEY':KEY,'RPC_URL':f'http://127.0.0.1:{c.port}','WORK':c.W+'/work','CLUSTER':'local','PLAN':c.W+'/plan.tsv','WEB3':W3,'SOLANA':E+'/bin/solana','READ_WAIT':'60'}
    q=subprocess.Popen(['bash',E+'/'+os.environ.get('SDIR','s')+'/upgrade.sh','prepare'],env=e,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,start_new_session=True); held.wait(60); os.kill(q.pid,signal.SIGKILL); q.wait()
    L=[step(c,'prepare')]; k=addr(c,n); ev.set(); time.sleep(6); same=addr(c,n)==k and k in c.st['buf']; L.append(step(c,'cutover')); return same and all(r[0]==0 for r in L) and not c.bad,c,L
C['late-answer-keeps-key']=orphan
def empty(tag):    # an account of the loader without any bytes at a buffer address: not a buffer, prepare takes a new address
    c=base(tag); a=addr(c,'percolator'); c.st['buf'].pop(a); c.commit(); g=c.rpc
    c.rpc=lambda m,p: (200,{'result':{'context':{'slot':c.slot()},'value':acc(LD,b'')}}) if m=='getAccountInfo' and p[0]==a else g(m,p)
    L=[step(c,s) for s in ('prepare','cutover','verify')]; return all(r[0]==0 for r in L) and addr(c,'percolator')!=a and not c.bad,c,L
C['empty-loader-account']=empty
if __name__=='__main__':
    mx.T=mk(f'template-x{os.getpid()}',{},1); n=0
    for s in ('prepare','rollback-prepare'): assert step(mx.T,s)[0]==0
    for k in (sys.argv[1:] or C):
        try: ok,c,L=C[k](os.environ.get('SDIR','s')+'-'+k)
        except Exception as e: ok,L=False,[repr(e)]; c=None
        n+=ok; print('PASS' if ok else 'FAIL',k,c and c.bad[:2],c and ' > '.join(c.trace)); ok or [print('     ',l) for l in L]
    print(n,'pass of',len(sys.argv[1:] or C))
