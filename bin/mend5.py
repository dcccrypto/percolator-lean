"""mend5.py FILE JOBS OUT: the engine of tool/mend.py on single theorems of today's tree (replayed by bed/Replay.lean), with the kinds of edit that led to each mend."""
import importlib.util,json,os,subprocess,sys,time
H=os.path.dirname(os.path.abspath(__file__));sp=importlib.util.spec_from_file_location('mendtool',os.environ.get('TOOL') or H+'/../tool/mend.py');T=importlib.util.module_from_spec(sp);sp.loader.exec_module(T)
tk=T.tokenize;templates=T.templates
KINDS=[k for k in('known_edits neighbours_change_places names_change_places line_groups_change_places unknown_names named_argument missing_fields one_more_argument more_tuple_fields similar_names opened_definitions wider_patterns new_names case_line_names intro_names pattern_parts more_tuple_fields projections swap_names_of_step swap_in_tuples swap_bound_names swap_where_bound_and_used swap_binder_names swap_operator_sides swap_in_iff reorder_by_automation rewrap_named_pair one_word_more_or_less fewer_rewrite_rules automation').split() if hasattr(T.Mender,k)]
class Mender(T.Mender):
    """the same search; `way` remembers which kind of edit made which text"""
    def __init__(s,*a,**k): super().__init__(*a,**k);s.parent={};s.now=None
    def edits(s,tokens,errs):
        o=''.join(tokens)
        for x in super().edits(tokens,errs): s.parent.setdefault(''.join(x),(o,s.now));yield x
    def find(s,old):
        how,x=super().find(old);s.way=[]
        t=''.join(x) if x else None;seen=set()
        while t in s.parent and t not in seen: seen.add(t);t,k=s.parent[t];s.way.append(k)
        s.way.append('' if how=='search' else str(how));return how,x
def kind(k):
    f=getattr(T.Mender,k)
    def g(s,*a):
        it=f(s,*a)
        while True:
            s.now=k
            try: x=next(it)
            except StopIteration: return
            if not (s.now or '').startswith(('swap','reorder','rewrap')): s.now=k
            yield x
    return g
for k in KINDS: setattr(Mender,k,kind(k))
def main():
    f,jobs,out=sys.argv[1:4];budget=float(os.environ.get('BUDGET','60'));bed=os.environ['BED']
    J={j['line']:j for j in map(json.loads,open(jobs))};todo=out+'.ask';done={json.loads(l)['line'] for l in open(out)} if os.path.exists(out) else set();J={k:v for k,v in J.items() if k not in done}
    if not J: return
    open(todo,'w').write(''.join(json.dumps(dict(line=l,cands=[dict(id='ask',text='')]))+'\n' for l in sorted(J)))
    p=subprocess.Popen(['lean','--run',bed+'/Replay.lean',f,todo,out+'.x','30'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    last=[0];cnt=[0]
    def TR(t,r):
        # which question makes Lean grow?
        if not os.environ.get('TRACE'): return
        try: m=int(next(l for l in open(f'/proc/{p.pid}/status') if l.startswith('VmRSS')).split()[1])//1024
        except Exception: m=-1
        if r is None or m>last[0]+150 or r['ms']>3000: open(out+'.trace','a').write(json.dumps(dict(mb=m,was=last[0],ms=r and r['ms'],cut=r and r['cut'],text=t),ensure_ascii=False)+'\n')
        last[0]=max(m,0);cnt[0]+=1
        if cnt[0]%200==0:
            S=dict(x.split(':',1) for x in open(f'/proc/{p.pid}/status'));A=next(x for x in open('/proc/meminfo') if 'MemAvail' in x).split()[1]
            open(out+'.trace','a').write(json.dumps(dict(asks=cnt[0],rss=int(S['VmRSS'].split()[0])//1024,anon=int(S['RssAnon'].split()[0])//1024,data=int(S['VmData'].split()[0])//1024,threads=int(S['Threads']),free=int(A)//1024))+'\n')
    def ask(t,ms,lint=False,stop=False):
        p.stdin.write(json.dumps(dict(text=t,ms=int(ms),stop=stop))+'\n');p.stdin.flush();l=p.stdout.readline()
        if not l: TR(t,None);raise EOFError
        TR(t,json.loads(l));return json.loads(l)
    SRC=open(f).read().split('\n');EARLY=lambda ln:[m.group(2) for m in T.DECLARATION.finditer('\n'.join(SRC[:int(ln)-1])) if m.group(1)=='theorem']
    with open(out,'a') as h:
        for l in p.stdout:
            if not l.startswith('{"ask"'):
                if ': error' in l: sys.stderr.write(l)
                continue
            ln=json.loads(l)['ask'];j=J[ln];rec=dict(line=ln,name=j['name'],commit=j['commit'])
            try:
                a=ask(j['old'],60000);rec['passes']=a['ok'];rec['oldms']=a['ms']
                if not a['ok']:
                    rec['err']=(a['errs'] or [{}])[0].get('m','cut')[:200];rec['errs']=[e['m'] for e in a['errs'][:3]]
                    for nm in('pool0','pool1'):
                        m=Mender(ask,j[nm],budget,int(min(20000,max(4000,5*a['ms']))),earlier=EARLY(ln) if nm=='pool1' else ());how,ts=m.go(j['old'])
                        rec[nm]=dict(how=how,way=getattr(m,'way',None),tries=m.n,s=round(time.time()-m.t0,1),text=''.join(ts) if ts else None)
                        if how: break
                p.stdin.write('stop\n');p.stdin.flush()
            except EOFError: rec['crash']=True
            h.write(json.dumps(rec,ensure_ascii=False)+'\n');h.flush()
            if rec.get('crash'): break
    p.stdin.close();rc=p.wait();n=len({json.loads(l)['line'] for l in open(out)})
    if rc or n<len(J)+len(done): sys.exit(f'{f}: harness ended with {rc}, {n} of {len(J)+len(done)} theorems answered')
if __name__=='__main__': main()
