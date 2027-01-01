"""score300.py SAMPLE OUTDIR: what each method closes of the sample. Rules fixed before the first run:
counted only where the original proof passes in the bed; closed = kernel accepts, three standard axioms, no stub; 30 s a try."""
import json,sys,glob,collections,os
S={(m['file'],m['line']):m for m in json.load(open(sys.argv[1]))};R=collections.defaultdict(dict)
for f in glob.glob(sys.argv[2]+'/**/*.jsonl',recursive=True):
    src=os.path.basename(f)[:-6].replace('+','/')
    for l in open(f):
        j=json.loads(l)
        if j.get('line') and not j.get('start'): R[(src,j['line'])][j['id']]=j
T=[k for k in S if R.get(k,{}).get('orig',{}).get('ok')];print('sample',len(S),'replayed',sum(k in R for k in S),'original passes',len(T))
bad=[k for k in S if k in R and k not in T];print('original fails in the bed:',bad[:8])
def ok(k,i): j=R[k].get(i);return bool(j and j['ok'] and not j.get('ax'))
std=['grind','omega','simp_all','decide','rfl','aesop','grind_s','exact','bv_decide'];orc=['o_grind','o_simpgrind','o_simpomega']
C={i:{k for k in T if ok(k,i)} for i in std+orc};tr={k for k in T if any(i[0]=='t' and ok(k,i) for i in R[k])};C['transfer']=tr
go=C['grind']|C['omega'];n=len(T) or 1
def p(name,s): print(f'{name:34}{len(s):4} {100*len(s)/n:5.1f} %   beyond grind+omega {len(s-go):4} {100*len(s-go)/n:5.1f} %')
for i in std+orc+['transfer']: p(i,C[i])
s=set().union(*(C[i] for i in std));o=set().union(*(C[i] for i in orc));p('all standard together',s);p('oracle together',o);p('standard + transfer',s|tr);p('everything (ceiling of this kind)',s|tr|o)
p('bv_decide with compiler axiom',{k for k in T if R[k].get('bv_decide',{}).get('ok')})
B=collections.Counter();A=collections.Counter()
for k in T:
    b='1-3' if S[k]['lines']<=3 else '4-10' if S[k]['lines']<=10 else '11-30' if S[k]['lines']<=30 else '31+';A[b]+=1;B[b]+=k in (s|tr)
print('standard+transfer by length of his proof:',{b:f'{B[b]}/{A[b]}' for b in('1-3','4-10','11-30','31+')})
P=collections.Counter(k[0].split('/')[1] for k in T);print('by program:',{q:f"{sum(k[0].split('/')[1]==q for k in s|tr)}/{c}" for q,c in P.items()})
