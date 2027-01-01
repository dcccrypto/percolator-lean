"""gen.py SRC OUT N SEED SHARDS [FOLDERS]: a random sample of theorems with candidate proofs, one jobs file per source file."""
import re,sys,os,json,random,math,collections,difflib
SRC,OUT,N,SEED,SH=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
ONLY=sys.argv[6].split(',') if len(sys.argv)>6 else None
decl=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped|unsafe|partial|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|example|macro|syntax|elab|elab_rules|macro_rules|namespace|end|section|open|variable|include|omit|universe|set_option|import|attribute|mutual|#\w+|accounts|public|module)\b|^/-|^--|^@\[')
tok=re.compile(r"[A-Za-z_\u03b1-\u03c9\u2080-\u2089'!?.\w]+|\S")
def value_at(t):
    """offset of the top-level := or the first top-level | of a declaration, skipping the name"""
    d=0;i=0;n=len(t);q=re.match(r'[\s\S]*?\b(?:theorem|lemma)\s+\S+',t);i=q.end()
    while i<n:
        c=t[i]
        if t.startswith('--',i): i=t.find('\n',i); i=n if i<0 else i; continue
        if c in '([{⟨⦃⟦': d+=1
        elif c in ')]}⟩⦄⟧': d-=1
        elif d==0 and t.startswith(':=',i):
            # a `let x := v` in the statement is not the value
            line=t[t.rfind('\n',0,i)+1:i]
            if not re.search(r'\b(let|have)\b[^;]*$',line): return i
        elif d==0 and c=='|' and t[t.rfind('\n',0,i)+1:i].strip()=='' : return i
        i+=1
    return None
T=[];F={}
for d,_,fs in os.walk(SRC+'/Percolator'):
    for f in sorted(fs):
        if not f.endswith('.lean'): continue
        p=os.path.join(d,f);r=os.path.relpath(p,SRC);s=open(p).read();L=s.split('\n')
        F[r]=[x.replace('.','/')+'.lean' for x in re.findall(r'^(?:public )?import ([\w.]+)',s,re.M) if x.startswith('Percolator')]
        i=0
        while i<len(L):
            m=decl.match(L[i])
            if m and m.group(1) in('theorem','lemma'):
                j=i+1
                while j<len(L) and not decl.match(L[j]): j+=1
                t='\n'.join(L[i:j]).rstrip();k=value_at(t);q=re.search(r'\b(?:theorem|lemma)\s+(\S+)',t)
                if k and q:
                    ln=i+1+t[:q.start(1)].count('\n')
                    T.append(dict(file=r,line=ln,name=q.group(1),stmt=t[q.end(1):k],val=t[k:],lines=t[k:].count('\n')+1,at=i))
                i=j
            else: i+=1
import functools
@functools.lru_cache(None)
def clo(f):
    o=set()
    for g in F.get(f,[]): o.add(g);o|=clo(g)
    return frozenset(o)
pool=[t for t in T if '/Proofs/' in t['file'] and (not ONLY or t['file'].split('/')[1] in ONLY)]
pool.sort(key=lambda t:(t['file'],t['line']));random.seed(SEED);S=random.sample(pool,min(N,len(pool)))
df=collections.Counter()
for t in T: t['tk']=tok.findall(t['stmt']);t['bag']=collections.Counter(t['tk']);df.update(t['bag'].keys())
idf={w:math.log(len(T)/c)+.1 for w,c in df.items()}
for t in T: t['norm']=math.sqrt(sum((c*idf[w])**2 for w,c in t['bag'].items())) or 1
def near(t,k=10):
    ok=clo(t['file']);r=[]
    for u in T:
        if u['file']==t['file'] and u['line']<t['line'] or u['file'] in ok:
            a,b=(t['bag'],u['bag']) if len(t['bag'])<len(u['bag']) else (u['bag'],t['bag'])
            r.append((sum(c*b[w]*idf[w]**2 for w,c in a.items() if w in b)/t['norm']/u['norm'],u['file'],u['line'],u))
    r.sort(key=lambda x:x[:3],reverse=True);return r[:k]
def carry(u,t):
    m={}
    for op,a,b,c,d in difflib.SequenceMatcher(None,u['tk'],t['tk'],autojunk=False).get_opcodes():
        if op=='replace' and b-a==d-c:
            for x,y in zip(u['tk'][a:b],t['tk'][c:d]):
                if re.match(r'[^\W\d]',x): m.setdefault(x,y)
    return ''.join(m.get(w,w) for w in re.split(r"([A-Za-z_\w'!?.]+)",u['val'])) if m else u['val']
BASE=[("grind","by grind"),("omega","by intros; omega"),("simp_all","by intros; simp_all"),("decide","by decide"),("rfl","by intros; rfl"),
 ("bv_decide","by intros; bv_decide (timeout := 20)"),("aesop","by aesop"),("grind_s","by grind +suggestions"),("exact","by intros; exact?")]
def strip(v): return v[2:].strip() if v.startswith(':=') else None
by=collections.defaultdict(list);meta=[]
for t in S:
    c=[dict(id=i,text=x) for i,x in BASE]+[dict(id='oracle',text='')]
    sims=[]
    for n,(w,_,_,u) in enumerate(near(t)):
        sims.append(round(w,3));a=strip(u['val']);b=strip(carry(u,t))
        seen=[]
        for k,x in(('m',b),('p',a)):
            if x and x not in seen: seen.append(x);c.append(dict(id=f't{n}{k}',text=x))
    by[t['file']].append(dict(line=t['line'],cands=c));meta.append(dict(file=t['file'],line=t['line'],name=t['name'],lines=t['lines'],sims=sims))
os.makedirs(OUT,exist_ok=True);json.dump(meta,open(OUT+'/sample.json','w'))
fs=sorted(by);random.Random(1).shuffle(fs)
for n,f in enumerate(fs):
    d=f'{OUT}/{n%SH}';os.makedirs(d,exist_ok=True)
    open(f"{d}/{f.replace('/','+')}.jobs",'w').write('\n'.join(json.dumps(j,ensure_ascii=False) for j in sorted(by[f],key=lambda j:j['line']))+'\n')
print('theorems parsed',len([t for t in T if '/Proofs/' in t['file']]),'pool',len(pool),'sample',len(S),'files',len(by),'proof lines all',sum(t['lines'] for t in pool),'sim>0.8:',sum(m['sims'][:1]>[.8] for m in meta))
print(collections.Counter(m['file'].split('/')[1] for m in meta))
