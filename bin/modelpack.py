"""modelpack.py RESULTS OUT N SEED: N proofs broken by his Impl commits, by lot, as text for a small model; mended and unmended apart."""
import json,glob,os,sys,random,subprocess
W='/Volumes/Work2TB/lanes/toly-prover-0101/';A=json.load(open(W+'answers.json'));P={(p['file'],p['name'],p['commit']):p for p in json.load(open(W+'prior.json'))}
def g(*a): return subprocess.run(['git','-C',W+'up/percolator-lean',*a],capture_output=True,text=True,check=True).stdout
X=[];OLD={(i['file'],i['line']) for f in sys.argv[5:] for i in json.load(open(f))}
for f in sorted(glob.glob(sys.argv[1]+'/**/*.jsonl',recursive=True)):
    src=os.path.basename(f)[:-6].replace('+','/')
    for l in open(f):
        r=json.loads(l);a=A[f"{src}:{r['line']}"]
        if r.get('crash') or r['passes'] or not a['impl'] or a['commit']=='ad5a1154': continue
        if (src,r['line']) in OLD: continue
        X.append((src,r,bool(r['pool0']['how'] or r.get('pool1',{}).get('how'))))
random.seed(int(sys.argv[4]));S=random.sample(X,int(sys.argv[3]));os.makedirs(sys.argv[2],exist_ok=True);idx=[]
for i,(src,r,m) in enumerate(S):
    p=P[(src,r['name'],r['commit'])];c=p['commit'];prog=src.split('/')[1]
    d=g('diff','-U1',c+'^',c,'--',':(glob)Percolator/**/*.lean',':(exclude,glob)**/Proofs/**')
    parts=d.split('\ndiff --git ');parts.sort(key=lambda x:f'/{prog}/' not in x[:200]);d='\ndiff --git '.join(parts)[:9000]
    E='\n\n'.join(r.get('errs') or [r['err']])
    n=f"{'m' if m else 'u'}{i:02}";idx.append(dict(id=n,file=src,line=r['line'],name=r['name'],commit=c,mended=m,lines=p['old'].count('\n')+1))
    open(f'{sys.argv[2]}/{n}.md','w').write(f"# {n}: `{r['name']}` in {src}\n\n## What changed in the program and its pages\n```diff\n{d}\n```\n\n## Statement before\n```lean\ntheorem {p['name']}{p['old_stmt']}\n```\n\n## Statement now\n```lean\ntheorem {p['name']}{p['stmt']}\n```\n\n## Proof before (it fails now)\n```lean\n{p['old']}\n```\n\n## What Lean says\n```\n{E}\n```\n")
json.dump(idx,open(sys.argv[2]+'/index.json','w'),indent=1);print(len(X),'broken;',len(S),'drawn;',sum(x[2] for x in S),'mended by the tool')
