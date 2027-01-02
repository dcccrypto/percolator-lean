"""draw.py SEED N SRC: N one-line changes of Impl by lot, one a file, none in a file that an earlier set used; added to ten.json.
A change: two checks that stand in neighbouring lines change places, or the sides of one `||` or `&&`."""
import json,os,random,re,subprocess,sys
B=os.path.dirname(os.path.abspath(__file__));seed,n,src=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3];T=json.load(open(B+'/ten.json'));used={x['file'] for x in T};P=[]
for f in subprocess.run(['git','-C',src,'ls-files','Percolator/*/Impl/*.lean'],capture_output=True,text=True,check=True).stdout.split():
    if f in used: continue
    t=open(src+'/'+f).read();L=t.split('\n');C=re.compile(r'^(\s+)((?:Query\.)?check|Scalar\.require) \S')
    for a,b in zip(L,L[1:]):
        x,y=C.match(a),C.match(b)
        if x and y and x.group(1)==y.group(1) and a!=b and not any(z.rstrip().endswith(('do','<|',':=')) for z in(a,b)) and sum(u.strip()==a.strip() and v.strip()==b.strip() for u,v in zip(L,L[1:]))==1: P.append(dict(file=f,swap=[a.strip(),b.strip()]))
    for m in re.finditer(r"(?<=[ (⟨])([\w.]+ (?:==|!=|<=|>=|<|>) [\w.]+) (\|\||&&) ([\w.]+ (?:==|!=|<=|>=|<|>) [\w.]+)(?=[,)\n ]|$)",t):
        o=f'{m.group(1)} {m.group(2)} {m.group(3)}'
        if t.count(o)==1 and not t[m.end():m.end()+3].strip().startswith(('|','&','+','-','*')) and not t[:m.start()].rstrip().endswith(('||','&&')): P.append(dict(file=f,replace=[o,f'{m.group(3)} {m.group(2)} {m.group(1)}']))
by={}
for p in P: by.setdefault(p['file'],[]).append(p)
r=random.Random(seed);F=sorted(by);r.shuffle(F);S=[r.choice(by[f]) for f in F[:n]]
print(len(P),'places in',len(F),'files;',len(S),'drawn')
for i,s in enumerate(S): print(len(T)+i,s['file'],[x[:70] for x in s.get('swap') or s['replace']])
if len(sys.argv)<5: json.dump(T+S,open(B+'/ten.json','w'),ensure_ascii=False,indent=1)
