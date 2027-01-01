"""mendjobs.py SRC PRIOR OUT SHARDS: jobs for mend.py. The true new proofs go to answers.json only."""
import sys,json,os,re,collections,difflib,subprocess,random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)));import mend
SRC,PR,OUT,SH=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]);P=json.load(open(PR))
def g(*a): return subprocess.run(['git','-C',SRC,*a],capture_output=True,text=True,check=True).stdout
def tk(s): return [t for t in mend.tk(s) if not t.isspace() and not t.startswith('--')]
def hunks(a,b):
    a,b=tk(a),tk(b);o=[]
    for op,i,j,k,l in difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes():
        if op!='equal' and j-i<=12 and l-k<=12: o.append((tuple(a[max(0,i-2):i]),tuple(a[i:j]),tuple(b[k:l]),tuple(a[j:j+2])))
    return o
def words(hs): return [h for h in hs if h[1] and h[2] and len(h[1])<=3 and len(h[2])<=3]
imp={f:re.findall(r'^(?:public )?import (Percolator[\w.]*)',open(SRC+'/'+f).read(),re.M) for f in g('ls-files','*.lean').split()}
import functools
@functools.lru_cache(None)
def depth(f): return 1+max([depth(x.replace('.','/')+'.lean') for x in imp.get(f,[]) if x.replace('.','/')+'.lean' in imp],default=0)
DN=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)',re.M)
text={f:open(SRC+'/'+f).read() for f in imp}
@functools.lru_cache(None)
def clo(f):
    o=set()
    for x in imp.get(f,[]):
        x=x.replace('.','/')+'.lean'
        if x in imp: o.add(x);o|=clo(x)
    return frozenset(o)
def known(p):
    t=text[p['file']];own=[m.group(2) for m in DN.finditer('\n'.join(t.split('\n')[:p['line']-1]))]
    want={w.split('.')[-1] for w in tk(p['old']) if len(w)>3 and re.match(r'[^\W\d]',w)};o=list(own)
    for f in clo(p['file']):
        for m in DN.finditer(text[f]):
            if m.group(2).split('.')[-1] in want: o.append(m.group(2))
    return list(dict.fromkeys(o))[:500]
newdefs={}
def defs(s): return {m.group(2) for m in DN.finditer(s) if m.group(1) in('def','abbrev')}
prog={}
for c in {p['commit'] for p in P}:
    hs=[];nd=[]
    for l in g('diff-tree','-r','--name-status','-M50',c+'^',c,'--','Percolator').split('\n'):
        x=l.split('\t')
        if len(x)<2 or x[0][0] not in 'MR' or '/Proofs/' in x[-1]: continue
        o_,n_=g('show',c+'^:'+x[1]),g('show',c+':'+x[-1]);hs+=words(hunks(o_,n_));nd+=sorted(defs(n_)-defs(o_))
    prog[c]=collections.Counter(hs);newdefs[c]=nd
def pool(*cs):
    t=collections.Counter()
    for c in cs: t.update(c)
    m=collections.Counter()
    for (l,a,b,r),n in t.items(): m[(a,b)]+=n
    return [[list(l),list(a),list(b),list(r)] for (l,a,b,r),n in sorted(t.items(),key=lambda x:(-m[(x[0][1],x[0][2])],-x[1],x[0]))[:400]]
by=collections.defaultdict(list)
for p in P: by[p['commit']].append(p)
jobs=collections.defaultdict(list);ans={}
for c,ps in by.items():
    ps.sort(key=lambda p:(depth(p['file']),p['file'],p['line']));seen=collections.Counter()
    for p in ps:
        own=collections.Counter(words(hunks(p['old_stmt'],p['stmt'])))
        jobs[p['file']].append(dict(line=p['line'],name=p['name'],commit=c,old=p['old'],names=known(p),defs=newdefs[c][:8],fresh=[x for x in dict.fromkeys(tk(p['stmt'])) if x not in set(tk(p['old_stmt'])) and re.match(r'^[^\W\d][\w\']*$',x) and re.search(r'[({]\s*(?:[\w\' ]+ )?'+re.escape(x)+r'(?: [\w\' ]+)?\s*:',p['stmt'])][:4],pool0=pool(own,prog[c]),pool1=pool(own,prog[c],seen)))
        ans[p['file']+':'+str(p['line'])]={k:p[k] for k in('name','commit','impl','same_stmt','new','title')}
        seen.update(hunks(p['old_stmt']+p['old'],p['stmt']+p['new']))
fs=sorted(jobs);random.Random(1).shuffle(fs);load=[0]*SH
for f in sorted(fs,key=lambda f:-len(jobs[f])):
    n=load.index(min(load));load[n]+=len(jobs[f]);d=f'{OUT}/{n}';os.makedirs(d,exist_ok=True)
    open(f"{d}/{f.replace('/','+')}.jobs",'w').write(''.join(json.dumps(j,ensure_ascii=False)+'\n' for j in sorted(jobs[f],key=lambda j:j['line'])))
json.dump(ans,open(os.path.dirname(OUT.rstrip('/'))+'/answers.json','w'),ensure_ascii=False)
print(len(P),'jobs in',len(fs),'files; load',load)
