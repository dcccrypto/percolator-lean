"""model chain + real upgrade.sh/chain.mjs (naps /10). usage: sim.py SEED | sim.py case NAME"""
import sys,os,json,base64,hashlib,random,struct,threading,time,subprocess,signal,shutil,copy
from http.server import ThreadingHTTPServer,BaseHTTPRequestHandler
E=os.path.dirname(os.path.abspath(__file__)); AL='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
def b58(b):
    n=int.from_bytes(b,'big'); s=''
    while n: n,r=divmod(n,58); s=AL[r]+s
    return '1'*(len(b)-len(b.lstrip(b'\0')))+s
def d58(s):
    n=0
    for c in s: n=n*58+AL.index(c)
    return n.to_bytes(32,'big')
LD='BPFLoaderUpgradeab1e11111111111111111111111'; SYS='1'*32
CORE='ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT'; AMM='ETWjNLCCfc6XNJYHrdbRwZ1Ds43tMdTseA5GkRfbHJjf'; VID='9WMBu7CpDBv6bAnDjzJPH6p5kEiQTgqffZfDUcrpkuDC'; TR='6EHdZbHXRmsY8tpoYfLga7QX58Py3kgVn3SNm3qE63DK'
STR='9i2CiumFW9NUCaqscH47YTqihQu1GnbaRXhwruyWwWbp'   # a stranger's vault
PINS=open(E+'/s/vaults.txt').read().split(); CTX=lambda k:b58(hashlib.sha256(b'ctx'+k.encode()).digest()); W3='/Users/khubair/leanmig/lanes/repin-latest-1223/w/comp/companions/node_modules/@solana/web3.js'
SLOT=.04
class Chain:
    def __init__(s,W,f,seed):
        s.f=f; s.r=random.Random(seed); s.L=threading.RLock(); s.t0=time.time(); s.W=W; s.bh={}; s.sig={}; s.bad=[]; s.trace=[]; s.hold=None; s.hide=False; s.dust=set(); s.foreign=set(); s.sends=0; s.armed=False
        def elf(n,size): b=bytearray(random.Random(n).randbytes(size-1)+b'\1'); b[48:52]=struct.pack('<I',3); return bytes(b)
        s.elf={'rogue':elf('rogue',6100),'core0':elf('core0',3000),'core1':elf('core1',9000),'amm0':elf('amm0',3000),'amm1':elf('amm1',3100),'old':elf('old',6000),'mig':elf('mig',1300),'new':elf('new',7000),'tr0':elf('tr0',4000),'tr1':elf('tr1',4100)}
        for k,v in s.elf.items(): open(f'{W}/{k}.so','wb').write(v)
        rows=[('percolator',CORE,'core0','core1'),('oracle_amm_matcher',AMM,'amm0','amm1'),('vault_migrator',VID,'old','mig'),('percolator_vault',VID,'mig','new'),('earn_tranche',TR,'tr0','tr1')]
        h=lambda k: hashlib.sha256(s.elf[k]).hexdigest()
        open(W+'/plan.tsv','w').write('#x\n'+''.join(f'{n}\t{i}\t{h(o)}\t{len(s.elf[o])}\t{h(w)}\t{len(s.elf[w])}\t{W}/{w}.so\n' for n,i,o,w in rows))
        s.st={'slot':0,'prog':{p:[s.elf[k],len(s.elf[k]),0] for p,k in ((CORE,'core0'),(AMM,'amm0'),(VID,'old'),(TR,'tr0'))},'buf':{},'v':{},'ctx':{}}
        for i,p in enumerate(PINS):
            d=bytearray(304); d[:4]=b'PVLT'; d[8:40]=d58(CORE); d[72:104]=random.Random(i).randbytes(32); s.st['v'][p]=bytes(d); s.st['ctx'][p]=0
        s.hist=[(0,copy.deepcopy(s.st))]; s.pda={}
        s.seen()
        o=s
        class H(BaseHTTPRequestHandler):
            protocol_version='HTTP/1.1'
            def log_message(*a): pass
            def do_POST(self):
                q=json.loads(self.rfile.read(int(self.headers['content-length'])))
                try: c,r=o.rpc(q['method'],q.get('params') or [])
                except LookupError as e: c,r=200,{'error':{'code':-32016,'message':str(e)}}
                b=json.dumps({'jsonrpc':'2.0','id':1,**r}).encode()
                try: self.send_response(c); self.send_header('content-length',str(len(b))); self.end_headers(); self.wfile.write(b)
                except OSError: pass
        s.srv=ThreadingHTTPServer(('127.0.0.1',0),H); s.srv.daemon_threads=True; s.port=s.srv.server_address[1]; threading.Thread(target=s.srv.serve_forever,daemon=True).start()
    def slot(s): return int((time.time()-s.t0)/SLOT)+10
    def live(s): return next((k for k in('old','mig','new','rogue') if s.elf[k]==s.st['prog'][VID][0]),'?')
    def seen(s):
        k=s.live(); z=sorted({len(s.st['v'][p]) for p in PINS}); t=f"{k}/{'+'.join(map(str,z))}"
        if not s.trace or s.trace[-1]!=t: s.trace.append(t)
        if (k=='old' and 320 in z) or (k=='new' and 304 in z): s.bad.append(f'SIZE {t}')
        if k=='new' and any(s.st['ctx'][p] and not any(d[304:]) for p,d in s.st['v'].items()): s.bad.append('FORGOTTEN EXIT')
    def commit(s): s.st['slot']=s.slot(); s.hist.append((s.st['slot'],copy.deepcopy(s.st))); s.seen()
    def arm(s):   # a user arms an AMM exit through whatever vault program is live
        with s.L:
            k=s.live(); p=PINS[0]
            if k=='mig' or s.st['ctx'][p]: return False
            s.st['ctx'][p]=9
            if k=='new': s.st['v'][p]=s.st['v'][p][:304]+struct.pack('<QQ',1,77)
            s.trace.append('ARM'); s.commit(); return True
    def h(s,k): return s.r.random()<s.f.get(k,0)
    def apply(s,raw,sig):
        with s.L:
            if sig in s.sig: return
            o=1+64; ns=raw[o]; o+=3; n=raw[o]; o+=1; K=[b58(raw[o+32*i:o+32*i+32]) for i in range(n)]; o+=32*n; bh=b58(raw[o:o+32]); o+=32; sl=s.slot()
            if sl>s.bh.get(bh,-1): return
            c=raw[o]; o+=1; ix=[]
            for _ in range(c):
                p=raw[o]; m=raw[o+1]; a=list(raw[o+2:o+2+m]); o+=2+m; l=raw[o]; o+=1; ix.append((K[p],[K[x] for x in a],raw[o:o+l])); o+=l
            new=copy.deepcopy(s.st); err=None; what=''
            for i,(p,a,d) in enumerate(ix):
                if p==LD:
                    g=new['prog'].get(a[1]); op=struct.unpack('<I',d[:4])[0]
                    if g[2]==sl: err=i; break
                    if op==3:
                        if a[2] in s.foreign: err=i; break
                        b=new['buf'].pop(a[2],None)
                        if b is None or len(b)>g[1]: err=i; break
                        new['prog'][a[1]]=[b,len(b),sl]; what='upgrade'
                    else: g[1]+=struct.unpack('<I',d[4:8])[0]; g[2]=sl
                elif p==VID:
                    if new['prog'][VID][0]!=s.elf['mig'] or new['prog'][VID][2]==sl: err=(i,9); break
                    for x in a[1:]:
                        v=new['v'][x]
                        if d[0]==1:
                            if any(v[304:]): err=(i,4); break
                            new['v'][x]=v[:304]
                        elif len(v)==304: new['v'][x]=v+bytes(16)
                    if err: break
            s.sig[sig]=(sl,None if err is None else {'InstructionError':[err[0],{'Custom':err[1]}] if isinstance(err,tuple) else [err,'InvalidArgument']})
            if err is None: s.st=new; s.commit()
    def view(s,p):
        w=(p[-1].get('minContextSlot') or 0) if p and isinstance(p[-1],dict) else 0; now=s.slot()
        if s.h('lag'):
            c=max(0,now-s.r.randint(1,250))
            if c<w: raise LookupError('Minimum context slot has not been reached')
            return c,[x for sl,x in s.hist if sl<=c][-1]
        if now<w: raise LookupError('Minimum context slot')
        return now,s.st
    def rpc(s,m,p):
        if s.cb and s.cb(m): pass
        if m not in('x_write','getGenesisHash'):
            if s.h('fail'): return 500,{'error':{'code':1,'message':'oops'}}
            if s.h('hang'): time.sleep(1)
        ok=lambda v:(200,{'result':v})
        if m=='getGenesisHash': return ok('Loca1Genesis1111111111111111111')
        if m=='x_write':
            if p[0] in s.dust: return 200,{'error':{'code':-2,'message':'Buffer account is not owned by the BPF Upgradeable Loader'}}   # what the CLI says to an address that only holds SOL
            with s.L: s.st['buf'][p[0]]=base64.b64decode(p[1]); s.auth=p[2]; s.commit()
            return ok(1)
        if m=='sendTransaction':
            raw=base64.b64decode(p[0]); sig=b58(raw[1:65]); s.sends+=1
            if s.h('drop'): return ok(sig)
            dl=s.r.uniform(0,5) if s.h('late') else .05
            threading.Timer(dl,s.apply,(raw,sig)).start()
            return (500,{'error':{}}) if s.h('lost') else ok(sig)
        with s.L:
            if m=='getLatestBlockhash':
                c,_=s.view([]); b=b58(random.randbytes(32).replace(b'\0',b'\1')); s.bh[b]=c+150; return ok({'context':{'slot':c},'value':{'blockhash':b,'lastValidBlockHeight':c+150}})
            if m=='getEpochInfo': c,_=s.view([]); return ok({'absoluteSlot':c,'blockHeight':c})
            if m=='getMinimumBalanceForRentExemption': return ok(3000000)
            if m=='getSignatureStatuses':
                c,_=s.view([]); x=s.sig.get(p[0][0]); return ok({'context':{'slot':c},'value':[None if not x or x[0]>c else {'slot':x[0],'err':x[1],'confirmationStatus':'confirmed'}]})
            c,t=s.view(p); wrap=lambda v: ok({'context':{'slot':c},'value':v}); A=lambda o,d:{'owner':o,'lamports':1,'data':[base64.b64encode(d).decode(),'base64']}
            if m=='getProgramAccounts':
                if p[0]==VID: return wrap([{'pubkey':k,'account':A(VID,d)} for k,d in t['v'].items()])
                out=[]
                for k,e in t['ctx'].items():
                    d=bytearray(1856); d[:4]=b'MRET'; d[80:112]=t['v'][k][72:104]; struct.pack_into('<Q',d,320,e); out.append({'pubkey':CTX(k),'account':A(AMM,bytes(d))})
                if s.hide: return wrap([])   # an RPC that leaves accounts out of a scan
                # somebody else's running exit that carries the portfolio key of one of our vaults in a field its owner is free to fill (feedId)
                d=bytearray(1856); d[:4]=b'MRET'; d[80:112]=b'\7'*32; struct.pack_into('<Q',d,320,5); d[488:520]=t['v'][PINS[2]][72:104]; out.append({'pubkey':STR,'account':A(AMM,bytes(d))})
                return wrap(out)
            if m=='getMultipleAccounts':
                pf={b58(d[72:104]):k for k,d in t['v'].items()}; cx={CTX(k):k for k in t['ctx']}; res=[]
                for q in p[0]:
                    if q in pf: d=bytearray(400); d[:4]=b'PFLO'; d[112:144]=d58(CTX(pf[q])) if pf[q] in t['ctx'] else bytes(32); res.append(A(CORE,bytes(d)))
                    elif q in cx: d=bytearray(1856); d[:4]=b'MRET'; struct.pack_into('<Q',d,320,t['ctx'][cx[q]]); res.append(A(AMM,bytes(d)))
                    else: res.append(None)
                return wrap(res)
            if m=='getAccountInfo':
                k=p[0]; au=d58(s.auth) if getattr(s,'auth',None) else bytes(32)
                if k in t['prog']:
                    q=hashlib.sha256(k.encode()).digest(); s.pda[b58(q)]=k; return wrap(A(LD,struct.pack('<I',2)+q))
                if k in PDA: k0=PDA[k]
                elif k in s.pda: k0=s.pda[k]
                else: k0=None
                if k0: b,cap,sl=t['prog'][k0]; return wrap(A(LD,struct.pack('<IQ',3,sl)+b'\1'+AUTH+b+bytes(cap-len(b))))
                if k in t['buf']: return wrap(A(LD,struct.pack('<I',1)+b'\1'+(b'\5'*32 if k in s.foreign else AUTH)+t['buf'][k]))
                if k in s.dust: return wrap(A(SYS,b''))
                return wrap(None)
        return 200,{'error':{'code':-1,'message':m}}
KEY=E+'/key.json'
if not os.path.exists(KEY): subprocess.run([E+'/bin/solana-keygen','new','--no-bip39-passphrase','--silent','-o',KEY],check=True)
AUTH=d58(subprocess.run([E+'/bin/solana','--config','/dev/null','address','-k',KEY],capture_output=True,text=True).stdout.strip())
PDA=json.loads(subprocess.run(['node','-e',f"const w=require('{W3}');const o={{}};for(const p of {json.dumps([CORE,AMM,VID,TR])})o[w.PublicKey.findProgramAddressSync([new w.PublicKey(p).toBuffer()],new w.PublicKey('{LD}'))[0].toBase58()]=p;console.log(JSON.stringify(o))"],capture_output=True,text=True).stdout)
def step(c,name,kill=None,env={}):
    """kill=(callable(method)->bool , sig, group)"""
    e={**os.environ,'KEY':KEY,'RPC_URL':f'http://127.0.0.1:{c.port}','WORK':c.W+'/work','CLUSTER':'local','PLAN':c.W+'/plan.tsv','SERVICES_STOPPED':'yes','WEB3':W3,'SOLANA':E+'/bin/solana','READ_WAIT':'25',**env}
    c.cb=None; o=open(c.W+'/out.txt','a'); o.write(f'##### {name}\n'); o.flush(); pos=o.tell()
    q=subprocess.Popen(['bash',E+'/'+os.environ.get('SDIR','s')+'/upgrade.sh',name],env=e,stdout=o,stderr=subprocess.STDOUT,start_new_session=True)
    if kill:
        w,sg,grp=kill
        def cb(m):
            if w(m):
                c.cb=None; c.trace.append('KILL')
                try: (os.killpg if grp else os.kill)(q.pid,sg)
                except ProcessLookupError: pass
        c.cb=cb
    try: rc=q.wait(240)
    except subprocess.TimeoutExpired: os.killpg(q.pid,9); q.wait(); rc='TIMEOUT'
    c.cb=None; o.close(); t=open(c.W+'/out.txt').read()[pos:].strip().split('\n'); last=[x for x in t if 'STOP' in x or 'done' in x or 'ok' in x][-1:] or t[-1:]
    c.out='\n'.join(t); return rc,last[0][:330]
def mk(tag,f,seed):
    W=f'{E}/runs/{tag}'; shutil.rmtree(W,ignore_errors=True); os.makedirs(W+'/work'); c=Chain(W,f,seed); c.cb=None; return c
def converge(c,d,log,n=8):
    prep,st=('prepare','cutover') if d=='new' else ('rollback-prepare','rollback')
    for i in range(n):
        log.append((prep,)+step(c,prep)); r=step(c,st); log.append((st,)+r)
        if r[0]==0: return True
    return False
