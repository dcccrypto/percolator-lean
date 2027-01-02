"""mend4.py FILE JOBS OUT: mend old proofs by small edits at the first error. No model, no network; Lean judges every try."""
import re,sys,json,subprocess,os,time,heapq,collections,difflib
TK=re.compile(r"\s+|--[^\n]*|:=|=>|<;>|<\|>|\|>\.|\|>|<\||&&|\|\||==|!=|<=|>=|\.\.|[^\W\d][\w'!?\u2080-\u2089]*(?:\.[\w'!?\u2080-\u2089]+)*|\.(?:\d+)(?:\.\d+)*(?![\w])|\d+|[^\w\s]|\w+")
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
def names_near(L,a,b): return {x.split('.')[0] for x in L[a:b+12] if re.match(r'[^\W\d]',x)}
PERM=" | ".join("exact h"+".2"*i+e for i in range(14) for e in(".1","")) 
PERM="(refine ⟨fun h => ?_, fun h => ?_⟩ <;> (repeat' apply And.intro) <;> first | "+PERM+")"
def operands(L,k):
    """the two sides of the operator at k"""
    stop=set('⟨⟩()[]{},;')|{':=','=>','↔','→',':','||','&&','∨','∧','<;>','=','by','fun','have','exact','show','·'} if L[k] in('∨','∧') else set('⟨⟩()[]{},;')|{':=','=>','↔','→',':','||','&&','∨','∧','<;>','by','fun','have','exact','show','·','='}
    if L[k] in('∨','∧'): stop.discard('=')
    cl={v:o for o,v in OPEN.items()}
    a=k-1;d=0
    while a>=0:
        if L[a] in cl: d+=1
        elif L[a] in OPEN:
            if d==0: break
            d-=1
        elif d==0 and L[a] in stop: break
        a-=1
    b=k+1;d=0
    while b<len(L):
        if L[b] in OPEN: d+=1
        elif L[b] in cl:
            if d==0: break
            d-=1
        elif d==0 and L[b] in stop: break
        b+=1
    return a+1,b
WILD='\x00'
def isname(x): return bool(re.match(r"^[^\W\d][\w'.!?]*$",x))
def templates(a,b):
    """what a change of the program teaches beyond its exact words: [W == F] became [g W] for any W. `a`, `b`: texts."""
    w=lambda t:[x for x in tk(t) if not x.isspace() and not x.startswith('--')];a,b=w(a),w(b);O=difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes();o=collections.Counter()
    for q in range(len(O)-2):
        x,y,z=O[q:q+3]
        if x[0]=='equal' or y[0]!='equal' or z[0]=='equal' or y[2]-y[1]!=1 or not isname(a[y[1]]): continue
        l=a[x[1]:x[2]]+[WILD]+a[z[1]:z[2]];r=b[x[3]:x[4]]+[WILD]+b[z[3]:z[4]]
        if 1<len(l)<=8 and len(r)<=8 and any(isname(v) for v in l): o[(tuple(l),tuple(r))]+=1
    return o
def parts(pool):
    """x.old became x.new somewhere: the field has a new name, whatever stands before it"""
    o=collections.Counter()
    for l,a,b,r in pool:
        if len(a)==1 and len(b)==1 and isname(a[0]) and isname(b[0]) and a!=b:
            x,y=a[0].split('.'),b[0].split('.')
            if len(x)==len(y) and sum(u!=v for u,v in zip(x,y))==1:
                u,v=next((u,v) for u,v in zip(x,y) if u!=v)
                if len(u)>2 and not u.isdigit(): o[(u,v)]+=1
    return [k for k,_ in o.most_common(20)]
def comm(ts):
    """`simp only [.. or_eq_true ..]` also gets the law that swaps the sides"""
    t=''.join(ts);o=re.sub(r'\[((?:[^\[\]])*or_eq_true)',r'[or_comm, \1',t);return tk(re.sub(r'\[((?:[^\[\]])*and_eq_true)',r'[and_comm, \1',o))
class Mender:
    def learned(s,ts):
        """the change of the program, carried over to these words: everything at once, then one by one"""
        P=parts(s.pool);o=[]
        def one(ts,uv,bare):
            u,v=uv;r=[]
            for x in ts:
                if isname(x) and ('.' in x or bare): x='.'.join([v if q==u and (i or bare) else q for i,q in enumerate(x.split('.'))])
                r.append(x)
            return r
        def tpl(ts,l,r):
            i=0
            while True:
                R=real(ts);L=[ts[q] for q in R];h=next((k for k in range(i,len(L)-len(l)+1) if all(x==WILD and isname(L[k+q]) or x==L[k+q] for q,x in enumerate(l))),None)
                if h is None: return ts
                w=L[h+l.index(WILD)];ts=ts[:R[h]]+s.glue([w if x==WILD else x for x in r])+ts[R[h+len(l)-1]+1:];i=h+len(r)
        base=s.apply_all(ts,1)
        for start in(ts,base):
            for bare in(0,1):
                x=start
                for uv in P: x=one(x,uv,bare)
                o.append(x);y=x
                for l,r in s.tpl: y=tpl(y,l,r)
                o.append(y)
        for l,r in s.tpl: o.append(tpl(ts,l,r))
        for uv in P: o+=[one(ts,uv,0),one(ts,uv,1)]
        return [x for x in o if x!=ts]
    def __init__(s,ask,pool,budget,tryms,fresh=(),names=(),defs=(),tpl=()):
        s.tpl=[(list(l),list(r)) for l,r in tpl][:40]
        s.names=list(names);s.defs=list(defs)
        s.tag=None;s.pairs=[];s.best=None;s.fresh=list(fresh);s.ask=ask;s.pool=pool;s.t0=time.time();s.budget=budget;s.ms=tryms;s.n=0;s.seen={}
    def left(s): return s.budget-(time.time()-s.t0)
    def ev(s,ts,better=None):
        """`better`: does this outcome look like progress? If not, Lean may stop at the first error: a full run can only look worse."""
        t=''.join(ts)
        if t in s.seen: return None
        s.n+=1;s.seen[t]=1;ms=lambda:int(max(1000,min(s.ms,s.left()*1000)))
        if better:
            y=s.look(t,s.ask(t,ms(),stop=True))
            if y[3]['ok'] or not better(y): return y
        return s.look(t,s.ask(t,ms()))
    def look(s,t,r):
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
        # 1b two neighbours have changed places: in a tuple or pattern of this step or of the one that bound its names, in a list, in an `and`
        if 'mismatch' in msg or 'nsolved' in msg or 'pattern' in msg or 'failed' in msg:
            nm={x.split('.')[0] for x in L[ka:ib+12] if re.match(r'[^\W\d]',x)};c=[]
            for k in range(min(len(L)-1,ib+60),-1,-1):
                if L[k]!='⟨': continue
                j=match(L,k)
                if not j: continue
                cs=[k]+commas(L,k,j)+[j]
                if len(cs)<3: continue
                for q in range(len(cs)-2):
                    x,y=L[cs[q]+1:cs[q+1]],L[cs[q+1]+1:cs[q+2]]
                    if x==y or not x or not y or len(x)+len(y)>60: continue
                    hot=bool(nm&({w.split('.')[0] for w in x+y}));binds=any(w in('obtain','rintro','rcases','fun') for w in L[max(0,k-3):k])
                    inside=k<=ib and j>=ia
                    c.append((not(inside or(hot and binds)),not hot,abs(k-ia),q,cs[q],cs[q+1],cs[q+2]))
            # the pair that holds the failing word itself comes first
            c.sort(key=lambda x:(not(x[4]<ia<x[6] and x[6]-x[4]<30),)+x)
            mk=lambda c0,c1,c2:ts[:R[c0]+1]+ts[R[c1]+1:R[c2]]+[',',' ']+[w for w in ts[R[c0]+1:R[c1]]]+ts[R[c2]:]
            isn=lambda k:re.match(r"^[a-zA-Z_][\w']*$",L[k]) and L[k]!='_'
            kinds=[[k for k in range(1,ia) if isn(k) and L[k-1]=='have'],[k for k in range(1,ia) if isn(k) and (L[k-1]=='intro' or L[k-1] in('⟨',',') and L[k+1:k+2] in(['⟩'],[',']))]]
            # the names of this step, each with the one bound next to it, where they are bound
            for bind in kinds:
                for i in [i for i in range(len(bind)-1,-1,-1) if L[bind[i]] in nm][:4]:
                    for j in(i+1,i-1):
                        if 0<=j<len(bind) and L[bind[i]]!=L[bind[j]]: o=list(ts);x,y=bind[i],bind[j];o[R[x]],o[R[y]]=o[R[y]],o[R[x]];yield o
            pr=lambda c0,c1,c2:(tuple(L[c0+1:c1]),tuple(L[c1+1:c2]))
            # an exchange that helped before comes first, in both directions
            c.sort(key=lambda x:not(pr(*x[4:]) in s.pairs or pr(*x[4:])[::-1] in s.pairs))
            first=[x for x in c if pr(*x[4:]) in s.pairs or pr(*x[4:])[::-1] in s.pairs]
            for x in first: s.tag=pr(*x[4:]);yield mk(*x[4:])
            s.tag=None
            # the same two neighbours at several places at once
            g=collections.OrderedDict()
            for x in c: g.setdefault(frozenset(pr(*x[4:])),[]).append(x[4:])
            n_=0
            for key_,pl in g.items():
                pl=sorted(set(pl))
                if len(key_)!=2 or not 2<=len(pl)<=4 or not any(w.split('.')[0] in nm for q in key_ for w in q): continue
                n_+=1
                if n_>6: break
                for bits in sorted(range(1,2**len(pl)),key=lambda b:-bin(b).count('1')):
                    if bin(bits).count('1')<2: continue
                    o=list(ts);hs=[pl[i] for i in range(len(pl)) if bits>>i&1]
                    if any(hs[i][2]>hs[i+1][0] and not(hs[i+1][2]<=hs[i][1]) for i in range(len(hs)-1)): continue
                    if any(hs[i][0]<hs[j][0]<hs[i][2] for i in range(len(hs)) for j in range(len(hs)) if i!=j): continue
                    for c0,c1,c2 in sorted(hs,reverse=True): o=o[:R[c0]+1]+o[R[c1]+1:R[c2]]+[',',' ']+o[R[c0]+1:R[c1]]+o[R[c2]:]
                    s.tag=pr(*pl[0]);yield o
            s.tag=None
            for x in c[:70]: s.tag=pr(*x[4:]);yield mk(*x[4:])
            s.tag=None
            # two bound names change places where they are bound: `have a := ..` and `have b := ..`, patterns, `intro`
            seen2=set()
            for dist in(1,2,3):
                for bind in kinds:
                    for i in [i for i in range(len(bind)-1,-1,-1) if L[bind[i]] in nm][:8]:
                        for j in(i-dist,i+dist):
                            if not 0<=j<len(bind): continue
                            x,y=sorted((bind[i],bind[j]))
                            if L[x]==L[y] or (x,y) in seen2: continue
                            seen2.add((x,y));o=list(ts);o[R[x]],o[R[y]]=o[R[y]],o[R[x]];yield o
            # a swap where the names are bound together with one where they are used
            b_=[x for x in c if x[4]<ka][:6];u_=[x for x in c if x[4]>=ka][:6]
            for x in b_:
                for y in u_:
                    if x[6]<y[4]: yield ts[:R[x[4]]+1]+ts[R[x[5]]+1:R[x[6]]]+[',',' ']+ts[R[x[4]]+1:R[x[5]]]+ts[R[x[6]]:R[y[4]]+1]+ts[R[y[5]]+1:R[y[6]]]+[',',' ']+ts[R[y[4]]+1:R[y[5]]]+ts[R[y[6]]:]
            # names of `fun`, `intro` and of case lines
            for k in range(min(len(L)-2,ib+6),max(0,ka-60),-1):
                if re.match(r"^[a-z_][\w']*$",L[k]) and re.match(r"^[a-z_][\w']*$",L[k+1]) and L[k]!=L[k+1] and k and (L[k-1] in('fun','intro','rintro') or L[k-1][0].isalpha()) and {L[k],L[k+1]}&nm: yield sub(k,2,[L[k+1],L[k]])
            # the two sides of an operator: at all places with the same sides, then one by one
            seen_=[]
            for k in range(len(L)):
                if L[k] in('||','&&','∨','∧'):
                    a_,b_=operands(L,k);x,y=L[a_:k],L[k+1:b_]
                    if x and y and x!=y and len(x)+len(y)<50: seen_.append((a_,k,b_,x,y))
            def turn(hs):
                o=list(ts)
                for a_,k,b_,x,y in sorted(hs,reverse=True): o=o[:R[a_]]+s.glue(y)+[' ',L[k],' ']+s.glue(x)+o[R[b_-1]+1:]
                return o
            flat_=[h for i,h in enumerate(seen_) if i==0 or h[0]>=seen_[i-1][2]]
            if flat_ and len(flat_)<12:
                yield turn(flat_);yield comm(turn(flat_))
                for op in('||','&&','∨','∧'):
                    g=[h for h in flat_ if L[h[1]]==op]
                    if g and len(g)<len(flat_): yield turn(g);yield comm(turn(g))
                for h in flat_[:6]: yield turn([h])
            for k in range(max(0,ka),min(len(L),ib+2)):
                if L[k]=='Iff.rfl':
                    # two neighbours of a chain of `and` have changed places: said as a person would
                    for n in range(1,13):
                        for rest in(['r'],[]):
                            h=[f'h{i}' for i in range(1,n+2)];u=h+rest;v=h[:n-1]+[h[n],h[n-1]]+rest;c=lambda x:'⟨'+', '.join(x)+'⟩'
                            yield ts[:R[k]]+tk(f'⟨fun {c(u)} => {c(v)}, fun {c(v)} => {c(u)}⟩')+ts[R[k]+1:]
                    yield ts[:R[k]]+tk('(by '+PERM+')')+ts[R[k]+1:]
            # the same facts in another order: left to the automation
            for k in range(max(0,ka),min(len(L),ib+2)):
                if L[k]=='Iff.rfl':
                    for w in('(by simp only [and_comm, and_left_comm, and_assoc])','(by constructor <;> (intro h; simp_all))','(by grind)','(by constructor <;> (intro h; grind))'): yield ts[:R[k]]+tk(w)+ts[R[k]+1:]
            m=re.search(r"The argument\n\s+([\s\S]*?)\nhas type",msg)
            if m:
                w=[x for x in tk(m.group(1)) if not x.isspace()]
                for k in range(max(0,ka-2),min(len(L),ib+20)):
                    if w and len(w)<30 and L[k:k+len(w)]==w:
                        e=''.join(ts[R[k]:R[k+len(w)-1]+1])
                        for v in(f'⟨({e}).2, ({e}).1⟩',f'(by have := {e}; simp_all)',f'(by have := {e}; grind)',f'(by have := {e}; simpa [and_comm, and_left_comm, and_assoc, Bool.or_comm, Bool.and_comm] using this)'): yield ts[:R[k]]+tk(v)+ts[R[k+len(w)-1]+1:]
                        break
        # 1d two names change places where they are used in the same way: `f 8 a .. f 8 b`
        u=[k for k in range(max(1,ka-40),min(len(L),ib+60)) if isname(L[k]) and L[k] not in('by','at','with','fun','from','exact','have','refine','trivial')];c=[]
        for x in u:
            for y in u:
                if x<y<=x+60 and L[x]!=L[y] and L[x-1]==L[y-1] and L[x+1:x+2]==L[y+1:y+2] and L[x-1] not in('⟨',','): c.append((abs(x-ia)+abs(y-ia),x,y))
        for _,x,y in sorted(c)[:40]: o=list(ts);o[R[x]],o[R[y]]=o[R[y]],o[R[x]];yield o
        # 1c groups of lines change places: here, and where the names of this step were bound
        ln=t.split('\n');li=t.count('\n',0,A);ind=lambda x:len(x)-len(x.lstrip(' ·'))
        nm={x.split('.')[0] for x in L[ka:ib+12] if re.match(r'[^\W\d]',x)}
        at_=[li,li-1]+[i for i in range(li-1,0,-1) if nm&set(re.findall(r"[^\W\d][\w']*",ln[i])) and re.match(r'\s*(have|obtain|rcases|refine|exact|·)',ln[i])][:6]+[li-2,li-3]
        for i0 in dict.fromkeys(at_):
            for g1,g2 in((1,1),(2,2),(1,2),(2,1),(3,3),(4,4)):
                for st in range(i0-g1-g2+1,i0+1):
                    if st<1 or st+g1+g2>len(ln): continue
                    u,v=ln[st:st+g1],ln[st+g1:st+g1+g2]
                    if u==v or not u[0].strip() or not v[0].strip() or ind(u[0])!=ind(v[0]): continue
                    if any(ind(x)<ind(u[0]) for x in u+v): continue
                    yield tk('\n'.join(ln[:st]+v+u+ln[st+g1+g2:]))
        # 2 an unknown name: the closest known one
        m=re.search(r"[Uu]nknown (?:identifier|constant) `([^`]+)`",msg)
        if m:
            for l,a,bb,r in s.pool:
                if len(a)==1 and len(bb)==1 and a[0].split('.')[-1]==m.group(1).split('.')[-1]:
                    for k in near:
                        if L[k].split('.')[-1]==a[0].split('.')[-1]: yield sub(k,1,bb)
        # 2a what the message names: the argument that does not fit, the field that is missing
        m=re.search(r"The argument\n\s+([\s\S]*?)\nhas type",msg) or re.search(r"Type mismatch\n\s+([\s\S]*?)\nhas type",msg)
        if m:
            w=[x for x in tk(m.group(1)) if not x.isspace()]
            if w and len(w)<40:
                hits=[k for k in range(max(0,ka-4),min(len(L),ib+40)) if L[k:k+len(w)]==w];hits.sort(key=lambda k:abs(k-ia))
                for k in hits[:2]:
                    e=''.join(ts[R[k]:R[k+len(w)-1]+1]);paren=len(w)>1 and L[k-1:k]==['('] and L[k+len(w):k+len(w)+1]==[')']
                    at=lambda x:ts[:R[k]]+tk(x)+ts[R[k+len(w)-1]+1:]
                    q='('+e+')' if len(w)>1 else e
                    for x in(q+'.1',q+'.2',q+'.2.1',q+'.2.2','(fun _ => '+e+')','(fun _ _ => '+e+')','('+q+' _)','('+q+' _ _)',q+'.symm',q+'.mp',q+'.mpr','(.inl '+q+')','(.inr '+q+')','⟨_, '+e+'⟩','⟨'+e+', _⟩','(.of_eq '+q+')','(by simpa using '+e+')','(by simp_all)','(by omega)','(by assumption)','(by grind)','(by exact?)','(by first | exact '+e+' | (apply '+q+' <;> assumption))'): yield at(x)
        m=re.search(r"Fields missing: ((?:`[^`]+`(?:, )?)+)",msg)
        if m:
            add=', '.join(f+' := by first | assumption | rfl | omega | simp_all | exact?' for f in re.findall(r'`([^`]+)`',m.group(1)))
            for k in range(min(len(L)-1,ib+60),ia-1,-1):
                if L[k]=='}': yield sub(k,0,[','])[:0] or tk(''.join(ts[:R[k]]).rstrip()+', '+add+' '+''.join(ts[R[k]:]));break
        # 2a' a function that takes one thing more than it did: a name the program has got, one of the statement, or `_`
        m=re.search(r"The argument\n\s+([\s\S]*?)\nhas type\n\s+([\s\S]*?)\n(?:of sort [^\n]*\n)?(?:but|of)",msg)
        if m and ('in the application' in msg or 'mismatch' in msg):
            w=[x for x in tk(m.group(1)) if not x.isspace()];c=list(dict.fromkeys(s.fresh+[x for l,a,bb,r in s.pool if len(bb)-len(a) in(1,2) for x in bb if isname(x) and x not in a and '.' not in x]+[x for x in L if re.match(r"^[a-z][\w']*$",x) and x not in('by','at','with','fun','from','exact','have','refine','rw','simp','only','intro','obtain','show','apply','cases','if','then','else','let','rintro','rfl','omega','decide')]))[:16]
            hits=[k for k in range(max(0,ka-4),min(len(L),ib+40)) if L[k:k+len(w)]==w];hits.sort(key=lambda k:abs(k-ia))
            for k in hits[:2]:
                fn='→' in m.group(2);e=''.join(ts[R[k]:R[k+len(w)-1]+1])
                for x in ['_']+c:
                    if fn: yield ts[:R[k]]+tk('('+e+' '+x+')')+ts[R[k+len(w)-1]+1:]
                    yield sub(R.index(R[k]),0,[x]) if not(k and L[k-1]=='(' and len(w)>1) else sub(k-1,0,[x])
        if 'Insufficient number of fields' in msg or 'nsolved goals' in msg:
            for k in range(ia,min(len(L),ib+2)):
                if L[k]=='⟨':
                    j=match(L,k)
                    if j:
                        for many in(1,2,3): yield ts[:R[j]]+tk(', (by first | assumption | rfl | omega | simp_all | exact?)'*many)+ts[R[j]:]
                        break
        # 2aa a name of this step that is gone or does not fit: names of the file that look like it, or the same name elsewhere
        if s.names:
            for k in sorted(range(ka,min(len(L),ib+10)),key=lambda k:abs(k-ia)):
                x=L[k]
                if len(x)>3 and re.match(r"[^\W\d]",x) and ('_' in x or '.' in x or (m2:=re.search(r"nknown (?:identifier|constant) `([^`]+)`",msg)) and m2.group(1)==x):
                    c=[n for n in s.names if n.split('.')[-1]==x.split('.')[-1] and n!=x][:4]+[n for n in difflib.get_close_matches(x,s.names,8,.55) if n!=x]
                    for n in dict.fromkeys(c): yield sub(k,1,[n])
                if '.' in x and re.match(r"[^\W\d]",x) and not x.endswith('.'):
                    yield sub(k,1,[x.split('.',1)[1]])
        # 2ab definitions that the program has got: opened in this step
        for x in s.defs[:8]:
            for k in range(ka,min(len(L),ib+4)):
                if L[k]=='[': yield sub(k+1,0,[x,','])
            ind0=re.match(r'[ ·]*',t[ls:]).group(0)
            if ls: yield tk(t[:ls+len(ind0)]+f'(try unfold {x} at *); '+t[ls+len(ind0):])
        # 2ac a pattern name that now holds more than it did
        for x in sorted({L[k] for k in range(ka,min(len(L),ib+2)) if re.match(r"^[a-z][\w']*$",L[k])},key=lambda x:x not in msg):
            for k in range(ia,0,-1):
                if L[k]==x and L[k-1] in('⟨',',') and k+1<len(L) and L[k+1] in('⟩',','):
                    for n in(['⟨','_',',',x,'⟩'],['⟨',x,',','_','⟩'],['⟨',x,'⟩'],['⟨','_',',','_',',',x,'⟩']): yield sub(k,1,n)
                    break
        # 2b a name that the statement has got since, or an insertion known from this change, handed on as an argument or a part
        new=list(dict.fromkeys(s.fresh+[bb[0] for l,a,bb,r in s.pool if not a and len(bb)==1 and re.match(r"[^\W\d]",bb[0])]))[:5]
        for x in new:
            for k in range(ka,min(len(L),ib+14)):
                if k and re.match(r"[\w⟨(_?.@]",L[k]) and re.match(r"[\w⟩).'!]",L[k-1][-1]) and L[k] not in('by','at','with','fun','from'): yield sub(k,0,[x])
            for k in range(ka,min(len(L),ib+40)):
                if L[k]=='⟩': yield sub(k,0,[',',x])
        # 2c the line of a case: one more name somewhere in front of the arrow
        for k in range(ia,-1,-1):
            if L[k]=='=>':
                h=k-1
                while h>0 and L[h]!='|' and L[h]!='fun' and k-h<45: h-=1
                if L[h] in('|','fun'):
                    for z in range(k,h+(1 if L[h]=='|' else 0),-1): yield sub(z,0,['_'])
                    for z in range(k-1,h+1,-1):
                        if re.match(r"^[\w']+$",L[z]): yield ts[:R[z]]+ts[R[z]+1:]
                break
        for k in range(ia,max(-1,ia-400),-1):
            if L[k] in('intro','rintro') and names_near(L,ka,ib)&set(L[k+1:k+14]):
                e=k+1
                while e<len(L) and re.match(r"^[\w'⟨⟩,-]+$",L[e]) and '\n' not in ''.join(ts[R[e-1]:R[e]]): e+=1
                for z in range(e,k,-1): yield sub(z,0,['_'])
                break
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
                if not pat and hole=='?_': yield sub(j,0,tk(', (by first | assumption | exact?)'.replace(' ','\x00')) if False else [',','(','by','first','|','assumption','|','exact?',')'])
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
            if comm(ts)!=ts: yield comm(ts)
            for x in LEAF: yield tk(t[:le]+(' <;> ' if False else '\n'+flat+'all_goals ')+x+t[le:])
            if B>=len(t)-1 or True:
                for x in LEAF[:4]: yield tk(t.rstrip()+'\n  all_goals '+x)
        if body and not body.startswith(('have','obtain','intro','rintro','theorem',':=')):
            for x in LEAF: yield tk(t[:ls+len(ind)]+x+t[le:])
            yield tk(t[:ls]+t[le+1:])
    def go(s,old,val=None):
        """`val`: the byte where the proof begins. What stands before it is the statement: the search never touches it."""
        s.warns=[];s.changed=None;pre='';ask=s.ask
        if val:
            b=old.encode();pre,old=b[:val].decode(),b[val:].decode()
            holds=lambda p:all('declaration uses' in e['m'] for e in ask(p+':= sorry',60000)['errs'])
            if not holds(pre):
                # it does not even parse or elaborate: only what the program itself has renamed may change in it
                new=s.statement(pre,holds)
                if new is None: return None,None
                s.changed=new;pre=new
            k=len(pre.encode())
            def inner(t,ms,**o):
                r=ask(pre+t,ms,**o)
                for w in('errs','warns'): r[w]=[dict(e,a=max(0,e['a']-k),b=max(0,e['b']-k)) for e in r.get(w,[])]
                return r
            s.ask=inner
        how,ts=s.found(old)
        if how and (how!='passes' or s.changed):
            x=s.polish(''.join(ts),old);how,ts=(how,[x]) if x else (None,None)
        s.ask=ask
        return ('statement' if how=='passes' and s.changed else how),([pre]+ts if how else ts)
    def statement(s,pre,holds):
        ts=tk(pre);c=[s.apply_all(ts,w) for w in(2,1,0)]+s.learned(ts);keep=s.pool
        for l,a,b,r in keep[:60]:
            if a and (len(a)>1 or len(a[0])>1): s.pool=[[[],a,b,[]]];c.append(s.apply_all(ts,0))
            elif not a: s.pool=[[l,a,b,r]];c.append(s.apply_all(ts,1))
        s.pool=keep;seen={pre}
        for x in map(''.join,c):
            if x in seen: continue
            seen.add(x);s.n+=1
            if holds(x): return x
    def polish(s,t,old=''):
        """`first | a | b` becomes the alternative that closes it, and what the linter says is cleaned"""
        i=0
        while True:
            T=tk(t);R=real(T);L=[T[k] for k in R]
            h=[k for k in range(len(L)-1) if L[k]=='by' and L[k+1]=='first'][i:]
            if not h or s.n>6000: break
            k=h[0];par=k and L[k-1]=='(';e=match(L,k-1) if par else None
            if e is None:
                d=0;e=k+2
                while e<len(L) and not(d==0 and (L[e] in(',','}','⟩',')') or '\n' in ''.join(T[R[e-1]:R[e]]))): d+=(L[e] in OPEN)-(L[e] in OPEN.values());e+=1
            alts=[];d=0;cur=None
            for q in range(k+2,e):
                if L[q]=='|' and d==0: cur=[];alts.append(cur);continue
                d+=(L[q] in OPEN)-(L[q] in OPEN.values())
                if cur is not None: cur.append(q)
            a,z=(R[k-1],R[e]+1) if par else (R[k],R[e-1]+1);hit=False
            for c in alts:
                if not c: continue
                b=''.join(T[R[c[0]]:R[c[-1]]+1]);w=b if b=='rfl' else b[6:] if b.startswith('exact ') and ' ' not in b[6:] else '('+b[6:]+')' if b.startswith('exact ') else '(by '+b+')' if par else 'by '+b
                x=''.join(T[:a])+w+''.join(T[z:]);s.n+=1
                if s.ask(x,30000)['ok']: t=x;hit=True;break
            if not hit: i+=1
        # no more than is needed: spaces are tidied, and a changed line goes back to what it was where the proof holds without
        was=old.split('\n');now=t.split('\n')
        tidy=[l if l in was else re.match(r'\s*',l).group(0)+re.sub(r' {2,}(?!--)',' ',l.strip()).replace(' ,',',') for l in now]
        if tidy!=now and s.ask('\n'.join(tidy),30000)['ok']: now=tidy
        if len(was)==len(now):
            d=[i for i in range(len(was)) if was[i]!=now[i]]
            if len(d)>1:
                for i in d[:16]:
                    x=now[:i]+[was[i]]+now[i+1:];s.n+=1
                    if s.ask('\n'.join(x),30000)['ok']: now=x
        t='\n'.join(now)
        for _ in range(8):
            r=s.ask(t,60000,lint=True)
            # the last word has a run from the beginning, without anything kept from earlier tries
            if not r['ok']: return None
            s.warns=[w['m'] for w in r.get('warns',[])]
            for w in r.get('warns',[]):
                b=t.encode();u=b[w['a']:w['b']].decode(errors='ignore');x=None
                if 'unused variable' in w['m'] and re.match(r"^[\w']+$",u): x=(b[:w['a']]+b'_'+b[w['b']:]).decode()
                elif 'simp argument is unused' in w['m']:
                    l,z=b[:w['a']].decode(),b[w['b']:].decode();x=l+re.sub(r'^\s*,\s*','',z) if re.match(r'\s*,',z) else re.sub(r',\s*$','',l)+z
                if x and s.ask(x,60000)['ok']: t=x;break
            else: break
        return t
    def found(s,old):
        how,ts=s.find(old)
        if how and how!='passes' and 'exact?' in ''.join(ts):
            # `exact?` is a search, not a proof: put in what it found. Where that does not hold, this is no mend.
            s.n+=1;r=s.ask(''.join(ts),30000);t=''.join(ts);h=[re.sub(r'^[\s\S]*?Try this:\s*(?:\[\w+\]\s*)?','',x).strip() for x in r.get('hints',[])]
            if r['ok']:
                for x in h: t=t.replace('exact?',re.sub(r'\s*\n\s*',' ',x),1)
                t=re.sub(r'\(by first \| assumption \| rfl \| omega \| simp_all \| exact (?!\?)','(by first | assumption | rfl | omega | simp_all | exact ',t)
                # an alternative that was never reached
                t=t.replace(' | exact?','')
                if 'exact?' not in t and s.ask(t,30000)['ok']: return how,[t]
            return None,None
        return how,ts
    def find(s,old):
        """All single edits first (most repairs are one), then edits on top of the states that got furthest."""
        ts=tk(old);r=s.ev(ts)
        if r[3]['ok']: return 'passes',ts
        size=len(real(ts));s.first=r[2][0];q=[];c=0
        def key(x,y,d):
            # words lost are no progress: a deletion must not look better than a repair
            return y[0]+3*max(0,size-len(real(x)))+2*d+(3*y[1])
        def put(x,y,d,tags=()):
            nonlocal c
            c+=1;heapq.heappush(q,(key(x,y,d),c,x,y,d,tags))
        put(ts,r,0)
        for w in(2,1,0):
            x=s.apply_all(ts,w)
            if x!=ts:
                y=s.ev(x)
                if y is None: continue
                if y[3]['ok']: return f'known{w}',x
                put(x,y,1)
        for x in s.learned(ts):
            if s.left()<=0: break
            y=s.ev(x)
            if y is None: continue
            if y[3]['ok']: return 'learned',x
            if key(x,y,1)<key(ts,r,0): put(x,y,1)
        # one known edit at all its places
        L=[ts[i] for i in real(ts)];one=[]
        for l,a,bb,rr in s.pool:
            if a and (a,bb) not in one and any(L[i:i+len(a)]==a for i in range(len(L))): one.append((a,bb))
        for a,bb in one[:60]:
            if s.left()<=0: break
            keep=s.pool;s.pool=[[[],a,bb,[]]];x=s.apply_all(ts,0);s.pool=keep;y=s.ev(x)
            if y is None: continue
            if y[3]['ok']: return 'known one',x
            if key(x,y,1)<key(ts,r,0): put(x,y,1)
        gen={};turn=0
        while q and s.left()>0 and s.n<6000:
            # best state first, in slices: as soon as an edit moves the error on, the search goes on from there
            turn+=1
            if turn%2==0:
                # every second slice goes to the state with the fewest edits: what looked like progress may be none
                e=min(q,key=lambda e:(e[4],e[0]));q.remove(e);heapq.heapify(q)
            else: e=heapq.heappop(q)
            _,i,x0,y0,d,tags=e;k0=key(x0,y0,d);g,spent=gen.pop(i,(None,0))
            if g is None:
                g=s.edits(x0,y0[2])
                if s.best is None or y0[0]<s.best[0]: s.best=(y0[0],d,s.n,y0[2][0]['m'][:600],''.join(x0))
            s.pairs=list(tags);end=True
            for _ in range(60):
                s.tag=None;x=next(g,None);tg=s.tag
                if x is None or s.left()<=0: break
                y=s.ev(x,lambda y:key(x,y,d+1)<k0)
                if y is None: continue
                spent+=1
                if y[3]['ok']: return 'search',x
                if key(x,y,d+1)<k0:
                    put(x,y,d+1,tags+((tg,) if tg and tg not in tags else ()))
                    if y[0]<y0[0]-3: end=False;break
            else: end=False
            if not end and spent<(500 if d==0 else 220): c+=1;gen[c]=(g,spent);heapq.heappush(q,(k0+spent/8,c,x0,y0,d,tags))
        return None,None
def main():
    f,jobs,out=sys.argv[1:4];budget=float(os.environ.get('BUDGET','120'));bed=os.environ['BED']
    J={j['line']:j for j in map(json.loads,open(jobs))};todo=out+'.ask'
    done={json.loads(l)['line'] for l in open(out)} if os.path.exists(out) else set()
    J={k:v for k,v in J.items() if k not in done}
    if not J: return
    open(todo,'w').write(''.join(json.dumps(dict(line=l,cands=[dict(id='ask',text='')]))+'\n' for l in sorted(J)))
    p=subprocess.Popen(['lean','--run',bed+'/Replay.lean',f,todo,out+'.x','30'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    def ask(t,ms,lint=False,stop=False):
        p.stdin.write(json.dumps(dict(text=t,ms=ms,stop=stop))+'\n');p.stdin.flush();l=p.stdout.readline()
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
                    rec['err']=(a['errs'] or [{}])[0].get('m','cut')[:200];rec['errs']=[e['m'] for e in a['errs'][:3]]
                    for nm in('pool0','pool1'):
                        m=Mender(ask,j[nm],budget,int(min(15000,max(4000,5*a['ms']))),j.get('fresh',[]),j.get('names',[]) if nm=='pool1' else [],j.get('defs',[]));how,ts=m.go(j['old'])
                        rec[nm]=dict(how=how,tries=m.n,s=round(time.time()-m.t0,1),text=''.join(ts) if ts else None)
                        if how: break
                p.stdin.write('stop\n');p.stdin.flush()
            except EOFError: rec['crash']=True
            h.write(json.dumps(rec,ensure_ascii=False)+'\n');h.flush()
            if rec.get('crash'): break
    p.stdin.close();rc=p.wait();n=len({json.loads(l)['line'] for l in open(out)})
    if rc or n<len(J)+len(done): sys.exit(f'{f}: harness ended with {rc}, {n} of {len(J)+len(done)} theorems answered')
if __name__=='__main__': main()
