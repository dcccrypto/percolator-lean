"""mendtree.py COMMIT OUT: the program of COMMIT with the proofs from before it. Mend in build order; where that fails, his own
repair is shown and counted as paid. Afterwards every touched file is compiled again by plain `lean`. Run inside the source tree."""
import re,sys,os,json,subprocess,collections,time,difflib,threading
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)));import importlib;mend=importlib.import_module(os.environ.get('MENDER') or 'mend')
C,OUT=sys.argv[1],sys.argv[2];BUD=float(os.environ.get('BUDGET','120'));BED=os.environ['BED'];W=int(os.environ.get('WORKERS','3'))
LIB='.lake/build/lib/lean/'
def sh(*a,**k): return subprocess.run(a,capture_output=True,text=True,**k)
def git(*a): 
    r=sh('git',*a);assert r.returncode==0,r.stderr;return r.stdout
def words(s): return [t for t in mend.tk(s) if not t.isspace() and not t.startswith('--')]
def hunks(a,b,small=12):
    a,b=words(a),words(b);o=[]
    for op,i,j,k,l in difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes():
        if op!='equal' and j-i<=small and l-k<=small: o.append((tuple(a[max(0,i-2):i]),tuple(a[i:j]),tuple(b[k:l]),tuple(a[j:j+2])))
    return o
lock=threading.Lock();learned=collections.Counter();log=open(OUT,'a')
def note(**k):
    with lock: log.write(json.dumps(k,ensure_ascii=False)+'\n');log.flush()
def pool():
    with lock: t=collections.Counter(learned)
    m=collections.Counter()
    for (l,a,b,r),n in t.items(): m[(a,b)]+=n
    return [[list(l),list(a),list(b),list(r)] for (l,a,b,r),n in sorted(t.items(),key=lambda x:(-m[(x[0][1],x[0][2])],-x[1],x[0]))[:400]]
name=lambda t:(re.search(r'\b(?:theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+([^\s:({\[]+)',t) or [None,None])[1]
# ---- the files
SYN=None
if C.startswith('ten'):
    SYN=json.load(open(os.path.dirname(os.path.abspath(__file__))+'/ten.json'))[int(C[3:])];t_=open(SYN['file']).read()
    if 'replace' in SYN: assert t_.count(SYN['replace'][0])==1;t2=t_.replace(*SYN['replace'])
    else:
        L_=t_.split('\n');a_,b_=SYN['swap'];i_=next(i for i in range(len(L_)) if L_[i].strip()==a_ and L_[i+1].strip()==b_);L_[i_],L_[i_+1]=L_[i_+1],L_[i_];t2='\n'.join(L_)
    open(SYN['file'],'w').write(t2)
    for h in hunks(t_,t2,40): learned[h]+=1
diff=[] if SYN else [l.split('\t') for l in git('diff','--name-status','--no-renames',C+'^',C,'--','Percolator','*.lean').split('\n') if '\t' in l]
isp=lambda f:'/Proofs/' in f
for s,f in diff:
    if not isp(f) and s=='M':
        for h in hunks(git('show',f'{C}^:{f}'),git('show',f'{C}:{f}')):
            if h[1] and h[2] and len(h[1])<=3 and len(h[2])<=3: learned[h]+=1
TPL=collections.Counter()
if hasattr(mend,'templates'):
    for s_,f in diff:
        if not isp(f) and s_=='M': TPL.update(mend.templates(git('show',f'{C}^:{f}'),git('show',f'{C}:{f}')))
truth={}
for s,f in diff:
    if isp(f):
        truth[f]=open(f).read() if os.path.exists(f) else ''
        if s=='M': git('checkout','-q',C+'^','--',f)
        elif s=='D': git('checkout','-q',C+'^','--',f)
files=[f for f in git('ls-files','*.lean').split() if f.startswith('Percolator')]+[f for s,f in diff if s=='D' and isp(f)]
files=[f for f in dict.fromkeys(files) if os.path.exists(f)];mod=lambda f:f[:-5].replace('/','.')
M={mod(f):f for f in files};imp={m:[x for x in re.findall(r'^(?:public )?import ([\w.]+)',open(f).read(),re.M) if x in M] for m,f in M.items()}
changed={mod(f) for s,f in diff if isp(f) and os.path.exists(f)}
import functools
@functools.lru_cache(None)
def dirty(m): return m in changed or (SYN is not None and M[m]==SYN['file']) or any(dirty(x) for x in imp[m])
ROOT=os.environ.get('ROOTS','').split(',')
todo={m for m in M if isp(M[m]) and dirty(m) and (ROOT==[''] or M[m].split('/')[1] in ROOT)}
CHECK=bool(os.environ.get('CHECK'))
ONLY=json.load(open(os.path.dirname(os.path.abspath(__file__))+'/only.json')).get(C) if os.environ.get('ONLY') else None
if ONLY:
    def deep(m,o):
        if m in todo and m not in o:
            o.add(m)
            for x in imp[m]: deep(x,o)
        return o
    todo=set().union(*[deep(mod(f),set()) for f in ONLY])
new_in_truth={f for s,f in diff if isp(f) and s=='A'}
def compile_(m):
    f=M[m];o=LIB+f[:-5]+'.olean';os.makedirs(os.path.dirname(o),exist_ok=True)
    return sh('lean','-R','.','-o',o,'-i',LIB+f[:-5]+'.ilean',f)
def commands(src):
    """the declarations of a file as (name, text)"""
    o=[];cur=[]
    for l in src.split('\n'):
        if re.match(r'\S',l) and cur and not (cur[-1].startswith('@[') or cur[-1].rstrip().endswith('-/') and re.match(r'(@\[|private|theorem|def|lemma|abbrev|structure|instance|open|noncomputable|set_option)',l)) and not re.match(r'(where|termination_by|decreasing_by|\)|\]|\}|⟩|-/)',l): o.append('\n'.join(cur));cur=[]
        cur.append(l)
    o.append('\n'.join(cur));return [(name(x),x.strip()) for x in o if x.strip()]
DN=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)',re.M)
@functools.lru_cache(None)
def clo(m):
    o=set()
    for x in imp[m]: o.add(x);o|=clo(x)
    return frozenset(o)
def known(m,before,old):
    own=[x.group(2) for x in DN.finditer(before)];want={w.split('.')[-1] for w in words(old) if len(w)>3 and re.match(r'[^\W\d]',w)};o=list(own)
    for y in clo(m):
        for x in DN.finditer(open(M[y]).read()):
            if x.group(2).split('.')[-1] in want: o.append(x.group(2))
    return list(dict.fromkeys(o))[:500]
def freshof(f,n,t): return []
NEWDEFS=[]
for s_,f_ in diff:
    if not isp(f_) and s_ in 'MA':
        ds=lambda x:{y.group(2) for y in DN.finditer(x) if y.group(1) in('def','abbrev')}
        NEWDEFS+=sorted(ds(git('show',f'{C}:{f_}'))-(ds(git('show',f'{C}^:{f_}')) if s_=='M' else set()))
def work(m):
    f=M[m];t0=time.time();r=compile_(m)
    if r.returncode==0: note(file=f,what='holds',s=round(time.time()-t0,1));return
    src=open(f).read();b=src.encode();tr=dict((n,x) for n,x in commands(truth.get(f,src)) if n);old={n for n,_ in commands(src)};inserted=set()
    p=subprocess.Popen(['lean','--run',BED+'/Mend.lean',f,m],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=open(OUT+'.'+os.path.basename(f)+'.err','w'),text=True,bufsize=1)
    cnt=[0,0,0,0,0]
    def ask(t,ms,take=False,lint=False,stop=False):
        p.stdin.write(json.dumps(dict(text=t,ms=int(ms),take=take,lint=lint,stop=stop))+'\n');p.stdin.flush()
        l=p.stdout.readline()
        if not l: raise EOFError('Lean stopped')
        r=json.loads(l);cnt[0]+=1
        # every 12th try once more from the beginning: does taking up a proof in the middle change the verdict?
        if CHECK and not take and not lint and not r.get('parse') and cnt[0]%12==0:
            p.stdin.write(json.dumps(dict(text=t,ms=int(ms),fresh=True))+'\n');p.stdin.flush();q=json.loads(p.stdout.readline())
            a=lambda x:(x['ok'],[] if stop else [(e['a'],e['m'][:80]) for e in x['errs'][:1]])
            cnt[1]+=1;cnt[2]+=r['ms'];cnt[3]+=q['ms']
            if not r['cut'] and not q['cut'] and a(r)!=a(q): cnt[4]+=1;note(file=f,what='CHECK differs',kept=a(r),fresh=a(q),errs=r['errs'][:2],errs2=q['errs'][:2])
        return r
    edits=[]
    for l in p.stdout:
        if not l.startswith('{'): sys.stderr.write(l);continue
        j=json.loads(l)
        if j['kind']!='broken': continue
        t=j['text'];n=name(t);thm=j['val'] is not None
        # only theorems are mended. A check, a command or a definition that fails is reported, never edited.
        if not thm:
            T=commands(truth.get(f,src));x=next((y for a,y in T if a==n and n),None);ok=False
            if x is not None and x!=t: ok=ask(x,600000,True)['ok']
            else: ask('section end',600000,True)
            note(file=f,name=n or t[:60],what='definition, his text' if ok else 'command fails',thm=False,err=(j['errs'] or [{}])[0].get('m','')[:160])
            if ok: edits.append((j['from'],j['to'],x))
            continue
        M_=mend.Mender(ask,pool(),BUD,int(min(20000,max(4000,5*j['ms']))),fresh=freshof(f,n,t),names=known(m,src[:len(b[:j['from']].decode())],t),defs=NEWDEFS[:8],**(dict(tpl=[k for k,_ in TPL.most_common(40)]) if hasattr(mend,'templates') else {}));t1=time.time()
        how,ts=M_.go(t,j['val']) if hasattr(M_,'statement') else M_.go(t);err=j['errs'][0]['m'][:160] if j['errs'] else 'cut'
        if how:
            x=''.join(ts);ask(x,600000,True);paid=False
        elif SYN:
            # nobody has repaired this one: what stands behind it is tried with its statement taken for granted
            r=ask(t[:len(t.encode()[:j['val']].decode())]+':= sorry',600000,True);x=t;paid=True
            if [e for e in r['errs'] if 'declaration uses' not in e['m']]: note(file=f,name=n,what='statement does not hold up',err=r['errs'][0]['m'][:200])
        else:
            # his own repair, with the new helpers that stand before it in his file
            T=commands(truth.get(f,src));k=next((i for i,(a,_) in enumerate(T) if a==n and n),None)
            if k is None: x=t;ask('section end',600000,True);note(file=f,name=n,what='gone',thm=thm,err=err);edits.append((j['from'],j['to'],''));continue
            pre=[y for a,y in T[:k] if a and a not in old and a not in inserted and re.search(r'\b(theorem|lemma|def|abbrev|structure|instance)\b',y)]
            inserted|={a for a,_ in T[:k]};x='\n\n'.join(pre+[T[k][1]]);r=ask(x,600000,True);paid=True
            if not r['ok']: note(file=f,name=n,what='his repair fails here',err=(r['errs'] or [{}])[0].get('m','')[:200])
        with lock: learned.update(hunks(t,x if not paid else tr.get(n,x)))
        edits.append((j['from'],j['to'],x if not (SYN and paid) else t[:len(t.encode()[:j['val']].decode())]+':= sorry'))
        note(file=f,name=n,what='paid' if paid else 'mended',how=how,thm=thm,stmt=bool(thm and j['errs'] and j['errs'][0]['a']<j['val']),tries=M_.n,s=round(time.time()-t1,1),err=err,same_as_his=' '.join(x.split())==' '.join(tr.get(n,'').split()),text=x if not paid else None,best=getattr(M_,'best',None) if paid else None,changed=getattr(M_,'changed',None),warns=getattr(M_,'warns',None))
    rc=p.wait()
    if cnt[1]: note(file=f,what='CHECK',pairs=cnt[1],ms_kept=cnt[2],ms_fresh=cnt[3],differ=cnt[4])
    for a,z,x in sorted(edits,reverse=True): b=b[:a]+x.encode()+b[z:]
    open(f,'wb').write(b);r=compile_(m)
    note(file=f,what='compiles' if r.returncode==0 else 'FAILS',rc=rc,warn=[l[:200] for l in r.stdout.split('\n') if ': warning' in l and 'declaration uses' not in l][:5],err=r.stdout[:400] if r.returncode else '',s=round(time.time()-t0,1))
need=set()
def up(m):
    for x in imp[m]:
        if x not in need and x not in todo: need.add(x);up(x)
for m in todo: up(m)
t0=time.time();r=sh('lake','build',*sorted(need)) if need else None
if r is not None and r.returncode: sys.exit('the rest does not build: '+r.stdout[-1500:])
note(what='rest built',n=len(need),s=round(time.time()-t0,1))
done=set(M)-todo;run={};ex=ThreadPoolExecutor(W)
# files that are new in the commit are his work, they are not mended
for f in new_in_truth:
    if mod(f) in M: changed.discard(mod(f))
print(len(todo),'files to look at');left=set(todo)
while left or run:
    for m in sorted(left):
        if all(x in done for x in imp[m]): run[ex.submit(work,m)]=m;left.discard(m)
    if not run: print('stuck',len(left));break
    fin,_=wait(run,return_when=FIRST_COMPLETED)
    for x in fin:
        m=run.pop(x);done.add(m)
        if x.exception(): note(file=M[m],what='error',err=repr(x.exception())[:300])
