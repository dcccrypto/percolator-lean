"""scoreall.py SAMPLE OUTDIR...: the 300 with every method. Same rules as score300.py."""
import json,glob,os,collections,sys
R=collections.defaultdict(dict)
for d in sys.argv[2:]:
    for f in glob.glob(d+'/**/*.jsonl',recursive=True):
        for l in open(f):
            j=json.loads(l)
            if j.get('line') and not j.get('start'): R[(os.path.basename(f)[:-6].replace('+','/'),j['line'])][j['id']]=j
S={(m['file'],m['line']):m for m in json.load(open(sys.argv[1]))}
T=[k for k in S if R[k].get('orig',{}).get('ok')];n=len(T);ok=lambda k,i:bool(R[k].get(i,{}).get('ok') and not R[k][i].get('ax'))
sel=lambda f:{k for k in T if any(f(i) and ok(k,i) for i in R[k])}
go=sel(lambda i:i in('grind','omega'));tot=sum(S[k]['lines'] for k in T)
def p(nm,s): print(f"{nm:44}{len(s):4} {100*len(s)/n:5.1f} %  beyond grind+omega {100*len(s-go)/n:5.1f} %  proof lines {100*sum(S[k]['lines'] for k in s)/tot:4.1f} %")
print('sample',len(S),'replayed',sum(bool(R[k]) for k in S),'counted',n)
ids=sorted({i for k in T for i in R[k] if i[0]!='t' and i!='orig'})
for i in ids: p(f"{i} (cut {sum(bool(R[k].get(i,{}).get('cut')) for k in T)})",sel(lambda x:x==i))
std={'grind','omega','simp_all','decide','rfl','aesop','grind_s','exact','bv_decide'}
p('all standard',sel(lambda i:i in std));p('scripts of near theorems',sel(lambda i:i[0]=='t'));real=sel(lambda i:i in std or i[0]=='t');p('STANDARD + SCRIPTS (can be built)',real)
p('o_ + p_ : told his lemma names',sel(lambda i:i[:2] in('o_','p_')));al=sel(lambda i:i!='orig');p('EVERYTHING (upper bound of this kind)',al)
for a,b in((1,3),(4,10),(11,30),(31,9999)): print(f'his proof {a}-{b} lines: buildable {sum(a<=S[k]["lines"]<=b for k in real)}, everything {sum(a<=S[k]["lines"]<=b for k in al)}, of {sum(a<=S[k]["lines"]<=b for k in T)}')
ms=lambda f:sum(R[k][i]['ms'] for k in T for i in R[k] if f(i))/1000/n
print(f'seconds per theorem: his own proof {ms(lambda i:i=="orig"):.1f}, all standard {ms(lambda i:i in std):.1f}')
H={'Governance','Reward','Incentives'}
for nm,f in(('tuning programs',lambda k:k[0].split('/')[1] in H),('others',lambda k:k[0].split('/')[1] not in H)): print(nm,sum(f(k) for k in real),sum(f(k) for k in al),'of',sum(f(k) for k in T))
