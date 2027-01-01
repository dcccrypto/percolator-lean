"""mend.py FILE JOBS OUT: mend old proofs by small edits at the first error. No model, no network; Lean judges every try."""
import re,sys,json,subprocess,os,time,heapq,collections,difflib
TK=re.compile(r"\s+|--[^\n]*|[^\W\d][\w'!?\u2080-\u2089]*(?:\.[\w'!?\u2080-\u2089]+)*|\.(?:\d+)(?:\.\d+)*(?![\w])|\d+|[^\w\s]|\w+")
def tk(s): return TK.findall(s)
def real(ts): return [i for i,t in enumerate(ts) if not t.isspace() and not t.startswith('--')]
OPEN={'⟨':'⟩','(':')','[':']','{':'}'}
def match(ts,i):
    d=0
    for j in range(i,len(ts)):
        if ts[j] in OPEN: d+=1
        elif ts[j] in OPEN.values():
            d-=1
            if d==0: return j
    return None
def commas(ts,i,j):
    d=0;r=[]
    for k in range(i+1,j):
        if ts[k] in OPEN: d+=1
        elif ts[k] in OPEN.values(): d-=1
        elif ts[k]==',' and d==0: r.append(k)
    return r
LEAF=['omega','assumption','simp_all','grind','rfl','decide','(intros; simp_all; done)','(constructor <;> assumption)']
class Mender:
    def __init__(s,ask,pool,budget,tryms):
        s.ask=ask;s.pool=pool;s.t0=time.time();s.budget=budget;s.ms=tryms;s.n=0;s.seen={}
    def left(s): return s.budget-(time.time()-s.t0)
    def ev(s,ts):
        t=''.join(ts)
        if t in s.seen: return None
        s.n+=1;r=s.ask(t,int(max(1000,min(s.ms,s.left()*1000))));s.seen[t]=1
        if r['ok']: return (0,0,[],r)
        e=r['errs'] or [dict(a=0,b=0,m='cut')]
        if r.get('cut'): return (10**6,9,e,r)
        b=t.encode();rest=len(real(tk(b[max(e[0]['a'],0):].decode(errors='ignore'))))
        if r.get('parse'): rest+=10**5
        return (rest,len(e),e,r)
    def apply_all(s,ts,ctx):
        for l,a,b,r in s.pool:
            if not a and ctx==0: continue
            i=0
            while i<len(ts):
                R=real(ts);P={p:k for k,p in enumerate(R)};L=[ts[p] for p in R];n=len(a);hit=None
                for k in range(i,len(L)-n+1):
                    if L[k:k+n]==a and (not ctx or (L[max(0,k-ctx):k]==l[-ctx:] and L[k+n:k+n+ctx]==r[:ctx])): hit=k;break
                if hit is None: break
                # an insertion that is there already is left alone
                if not a and L[hit:hit+len(b)]==b: i=hit+1;continue
                if n: ts=ts[:R[hit]]+s.glue(b)+ts[R[hit+n-1]+1:]
                else: ts=ts[:R[hit]]+s.glue(b)+[' ']+ts[R[hit]:] if hit<len(R) else ts+[' ']+s.glue(b)
                i=hit+len(b)+1
        return ts
    def glue(s,b):
        o=[]
        for x in b:
            if o and not(x in ',)]}⟩' or o[-1] in '([{⟨' or x.startswith('.') and not x=='.'): o.append(' ')
            o.append(x)
        return o
    def edits(s,ts,errs):
        """possible small changes, the likely ones first"""
        t=''.join(ts);b=t.encode();A=len(b[:max(0,errs[0]['a'])].decode(errors='ignore'));B=len(b[:max(0,errs[0]['b'])].decode(errors='ignore'))
        pos=[];c=0
        for x in ts: pos.append(c);c+=len(x)
        R=real(ts)
        if not R: return
        ia=next((k for k,i in enumerate(R) if pos[i]+len(ts[i])>A),len(R)-1);ib=max(ia,max((k for k,i in enumerate(R) if pos[i]<B),default=ia))
        ls=t.rfind('\n',0,A)+1;ka=next((k for k,i in enumerate(R) if pos[i]>=ls),ia);ka=min(ka,ia)
        msg=errs[0]['m'];L=[ts[i] for i in R]
        def sub(k,n,new):
            if n: return ts[:R[k]]+s.glue(new)+ts[R[k+n-1]+1:]
            return ts[:R[k]]+s.glue(new)+[' ']+ts[R[k]:] if k<len(R) else ts+[' ']+s.glue(new)
        near=sorted(range(max(0,ka-2),min(len(L),max(ib,ia)+25)),key=lambda k:(abs(k-ia)))
        # 1 edits known from this change: same words, with and without the words around them
        for w in(1,0):
            for k in near:
                for l,a,bb,r in s.pool:
                    n=len(a)
                    if n and L[k:k+n]==a and (not w or L[max(0,k-1):k]==l[-1:] or L[k+n:k+n+1]==r[:1]): yield sub(k,n,bb)
                    if not n and w and (L[max(0,k-1):k]==l[-1:] and L[k:k+1]==r[:1]): yield sub(k,0,bb)
        # 2 an unknown name: the closest known one
        m=re.search(r"[Uu]nknown (?:identifier|constant) `([^`]+)`",msg)
        if m:
            for l,a,bb,r in s.pool:
                if len(a)==1 and len(bb)==1 and a[0].split('.')[-1]==m.group(1).split('.')[-1]:
                    for k in near:
                        if L[k].split('.')[-1]==a[0].split('.')[-1]: yield sub(k,1,bb)
        # 3 patterns and tuples: one part more or less, here or where a name of this step was bound
        names={x for x in L[ka:ib+12] if re.match(r'[^\W\d]',x)}|{x.split('.')[0] for x in L[ka:ib+12]}
        spots=[]
        for k in range(max(0,ka-3),min(len(L),ib+40)):
            if L[k]=='⟨': spots.append((0,abs(k-ia),k))
        for k in range(ia,-1,-1):
            if L[k]=='⟨':
                j=match(L,k)
                if j and names&set(L[k:j]) : spots.append((1,ia-k,k))
        # the innermost one around the error first
        for k in range(ia,-1,-1):
            if L[k]=='⟨':
                j=match(L,k)
                if j and j>=ia: spots.append((-1,ia-k,k));break
        done=set()
        for _,_,k in sorted(spots)[:10]:
            if k in done: continue
            done.add(k);j=match(L,k)
            if not j: continue
            cs=commas(L,k,j);parts=[k]+cs+[j];pat=any(x in('obtain','rintro','rcases','fun','intro','⟨') for x in L[max(0,k-2):k]) 
            idx=list(range(len(parts)-1))
            idx.sort(key=lambda q:(0 if names&set(L[parts[q]+1:parts[q+1]]) else 1,-q))
            for hole in(['_'] if pat else ['?_','_',]):
                for q in idx[:14]: yield sub(parts[q]+1,0,[hole,','])
                for many in range(1,7): yield sub(j,0,[',',hole]*many)
                for many in(2,3,4): yield sub(k+1,0,[hole,',']*many)
            for q in idx[:14]:
                if len(parts)>2:
                    if q<len(cs): yield ts[:R[parts[q]+1]]+ts[R[parts[q+1]+1]:]
                    else: yield ts[:R[parts[q]]]+ts[R[parts[q+1]]:]
        # 3b the part that does not fit is looked up in the library
        if ib>=ia and ('mismatch' in msg or 'nknown' in msg or 'nvalid' in msg or 'failed to' in msg):
            e=ib
            if L[ia] in OPEN: e=match(L,ia) or ib
            whole=ts[:R[ia]]+tk('(by exact?)')+ts[R[min(e,len(R)-1)]+1:]
            yield whole
            if L[ka] in('exact','refine','apply','rw','simpa'): yield tk(t[:ls+len(re.match(r'[ ·]*',t[ls:]).group(0))]+'exact?'+t[(t.find('\n',max(A,B-1)) if t.find('\n',max(A,B-1))>=0 else len(t)):])
        # 4 projections, here and in the names of the step
        for k in near:
            x=L[k];m=re.match(r"^(.*?)((?:\.[12])+)$",x)
            if m:
                h,p=m.group(1),m.group(2);q=[p+'.1',p+'.2','.2'+p,p[:-2]+'.2'+p[-2:],p[2:],p[:-2]]+[p[:i]+('.2' if p[i:i+2]=='.1' else '.1')+p[i+2:] for i in range(len(p)-2,-1,-2)]
                for y in dict.fromkeys(q): yield sub(k,1,[h+y]) if h+y else ts
            elif k>=ka and x in names and re.match(r'^[a-z]\w*$',x) and ('mismatch' in msg):
                for y in('.1','.2'): yield sub(k,1,[x+y])
        # 5 one argument, binder or name more or less
        for k in near[:16]:
            if re.match(r"[\w⟨(_]",L[k]) and k>0 and L[k] not in('by','at','with',':=','=>'): yield sub(k,0,['_'])
        for k in near[:12]:
            if re.match(r"^[\w.'!?]+$",L[k]) and L[k] not in('by','at','with','exact','rw','simp','refine','obtain','have','fun'): yield ts[:R[k]]+ts[R[k]+1:]
        # 6 a rewrite rule less
        for k in near:
            if L[k]=='[' and L[max(0,k-1)] in('rw','only','simp','simp_all','grind','dsimp','erw') or (L[k]=='[' and k>=2 and L[k-2]=='simp'):
                j=match(L,k)
                if j:
                    parts=[k]+commas(L,k,j)+[j]
                    for q in range(len(parts)-1):
                        if len(parts)>2: yield (ts[:R[parts[q]+1]]+ts[R[parts[q+1]+1]:]) if q<len(parts)-2 else ts[:R[parts[q]]]+ts[R[parts[q+1]]:]
        # 7 the step is left to the automation, or something is added behind it
        le=t.find('\n',max(A,B-1));le=len(t) if le<0 else le;ind=re.match(r'[ ·]*',t[ls:]).group(0);body=t[ls+len(ind):le]
        flat=' '*len(ind)
        if 'unsolved goals' in msg:
            for x in LEAF: yield tk(t[:le]+(' <;> ' if False else '\n'+flat+'all_goals ')+x+t[le:])
            if B>=len(t)-1 or True:
                for x in LEAF[:4]: yield tk(t.rstrip()+'\n  all_goals '+x)
        if body and not body.startswith(('have','obtain','intro','rintro','theorem',':=')):
            for x in LEAF: yield tk(t[:ls+len(ind)]+x+t[le:])
            yield tk(t[:ls]+t[le+1:])
    def go(s,old):
        ts=tk(old);best=None;start=[('old',ts)]
        r=s.ev(ts)
        if r[3]['ok']: return 'passes',ts
        q=[];c=0
        def put(ts,r,d):
            nonlocal c
            c+=1;heapq.heappush(q,((r[0],r[1],d,c),ts,r,s.edits(ts,r[2]),d))
        put(ts,r,0);s.first=r[2][0]
        for w in(2,1,0):
            x=s.apply_all(ts,w)
            if x!=ts:
                r=s.ev(x)
                if r is None: continue
                if r[3]['ok']: return f'known{w}',x
                put(x,r,1)
        while q and s.left()>0 and s.n<1500:
            key,ts,r,gen,d=heapq.heappop(q);moved=False
            for _ in range(60):
                x=next(gen,None)
                if x is None or s.left()<=0: break
                y=s.ev(x)
                if y is None: continue
                if y[3]['ok']: return 'search',x
                if y[0]<r[0] or (y[0]==r[0] and y[1]<r[1]):
                    put(x,y,d+1);moved=True
                    if y[0]<r[0]: break
            else: moved=True
            # come back to this state later, behind the ones that got further
            if moved: 
                c+=1;heapq.heappush(q,((key[0]+5,key[1],key[2],c),ts,r,gen,d))
        return None,None
def main():
    f,jobs,out=sys.argv[1:4];budget=float(os.environ.get('BUDGET','120'));bed=os.environ['BED']
    J={j['line']:j for j in map(json.loads,open(jobs))};todo=out+'.ask'
    done={json.loads(l)['line'] for l in open(out)} if os.path.exists(out) else set()
    J={k:v for k,v in J.items() if k not in done}
    if not J: return
    open(todo,'w').write(''.join(json.dumps(dict(line=l,cands=[dict(id='ask',text='')]))+'\n' for l in sorted(J)))
    p=subprocess.Popen(['lean','--run',bed+'/Replay.lean',f,todo,out+'.x','30'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    def ask(t,ms):
        p.stdin.write(json.dumps(dict(text=t,ms=ms))+'\n');p.stdin.flush();l=p.stdout.readline()
        if not l: raise EOFError
        return json.loads(l)
    with open(out,'a') as h:
        for l in p.stdout:
            if not l.startswith('{"ask"'):
                if ': error' in l: sys.stderr.write(l)
                continue
            ln=json.loads(l)['ask'];j=J[ln];rec=dict(line=ln,name=j['name'],commit=j['commit'])
            try:
                a=ask(j['old'],60000)
                rec['passes']=a['ok'];rec['oldms']=a['ms']
                if not a['ok']:
                    rec['err']=(a['errs'] or [{}])[0].get('m','cut')[:200]
                    for nm in('pool0','pool1'):
                        m=Mender(ask,j[nm],budget,15000);how,ts=m.go(j['old'])
                        rec[nm]=dict(how=how,tries=m.n,s=round(time.time()-m.t0,1),text=''.join(ts) if ts else None)
                        if how: break
                p.stdin.write('stop\n');p.stdin.flush()
            except EOFError: rec['crash']=True
            h.write(json.dumps(rec,ensure_ascii=False)+'\n');h.flush()
            if rec.get('crash'): break
    p.stdin.close();rc=p.wait();n=len({json.loads(l)['line'] for l in open(out)})
    if rc or n<len(J)+len(done): sys.exit(f'{f}: harness ended with {rc}, {n} of {len(J)+len(done)} theorems answered')
if __name__=='__main__': main()
