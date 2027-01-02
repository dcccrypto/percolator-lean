"""real.py X OUT: the command itself, as a user runs it. X = a commit of the owner (its program, the proofs of before) or tenN (one
line of a program changed). Each round: run scripts/mend.py on all proof files that depend on the change; where a theorem is left, the
owner's own file goes in (for tenN: `sorry`), as if he or a model had done it, and the command runs again and learns from that."""
import functools,json,os,re,subprocess,sys,time
X,OUT=sys.argv[1:3];H=os.path.dirname(os.path.abspath(__file__));SECS=os.environ.get('BUDGET','60');ten=X.startswith('ten')
def sh(*a): return subprocess.run(a,capture_output=True,text=True)
def git(*a): r=sh('git',*a);assert r.returncode==0,r.stderr;return r.stdout
log=open(OUT,'a')
def note(**k): log.write(json.dumps(k,ensure_ascii=False)+'\n');log.flush()
rd=lambda f:open(f).read() if os.path.exists(f) else ''
def wr(f,t): os.makedirs(os.path.dirname(f),exist_ok=True);open(f,'w').write(t)
assert sh('python3',H+'/apply.py',X).returncode==0
truth={}
if not ten:
    for l in git('diff','--name-status','--no-renames',X+'^',X).splitlines():
        s,f=l.split('\t')
        if '/Proofs/' in f and f.endswith('.lean'):
            truth[f]=None if s=='D' else git('show',f'{X}:{f}')
            if s=='A': wr(f,truth[f])
base=git('rev-parse','HEAD').strip();prog={l.split('\t')[1] for l in git('diff','--name-status','--no-renames',base).splitlines()}
mod=lambda f:f[:-5].replace('/','.');F=[f for f in dict.fromkeys(git('ls-files','-co','--exclude-standard','Percolator/*.lean').split()) if os.path.exists(f)];M={mod(f):f for f in F}
imp={m:[x for x in re.findall(r'^(?:public )?(?:meta )?import (?:all )?([\w.]+)',rd(f),re.M) if x in M] for m,f in M.items()}
changed={mod(f) for f in prog|set(truth) if f in F}
@functools.lru_cache(None)
def dirty(m): return m in changed or any(dirty(x) for x in imp[m])
todo=sorted(m for m in M if '/Proofs/' in M[m] and dirty(m));os.makedirs('scripts',exist_ok=True)
for a in('mend.py','Mend.lean'): open('scripts/'+a,'w').write(rd(H+'/../tool/'+a))
DN=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)',re.M)
def decls(src):
    """name -> (kind, text) of each declaration"""
    o={};ms=list(DN.finditer(src))
    for m in ms:
        e=re.search(r'\n(?=\S)(?!\|)(?!where)(?!termination_by)',src[m.end():]);o[m.group(2)]=(m.group(1),src[m.start():m.end()+(e.start() if e else len(src))].rstrip())
    return o
before={M[m]:decls(rd(M[m])) for m in todo};seen=set();given=set();waiting=set();rounds=0;T0=time.time();print(len(todo),'proof files depend on the change',flush=True)
while rounds<24:
    rounds+=1;t=time.time();r=sh('python3','-B','scripts/mend.py','--since',base,'--secs',SECS,'--left','/tmp/left.json',*todo);O=r.stdout
    open(OUT+'.txt','a').write(f'== round {rounds}, {time.time()-t:.0f} s, exit {r.returncode}\n{O}{r.stderr[-3000:]}\n')
    done=re.findall(r'^mended  (\S+?):(\d+) (\S+) \((\d+) tries, (\d+) s\)',O,re.M);left=re.findall(r'^left    (\S+?):(\d+) (\S+):? ?(.*)',O,re.M);red=re.findall(r'^red     (\S+)',O,re.M)
    J={(x['file'],x['name']):x for x in json.load(open('/tmp/left.json'))} if os.path.exists('/tmp/left.json') else {}
    for f,l,n,k,s in done:
        if (f,n) in seen: continue
        seen.add((f,n));note(what='mended',file=f,name=n,thm=True,tries=int(k),s=int(s),how='',round=rounds,text=decls(rd(f)).get(n,('',''))[1],err='',stmt=False)
    new=0
    for f,l,n,e in left:
        n=n.rstrip(':');
        if (f,n) in seen or n=='-' or (f,n) in given: continue
        kind='definition' if e.startswith('no theorem') else 'not tried' if e.startswith('not tried') else 'paid'
        if kind=='definition' and not ten and f in truth: continue
        if kind=='not tried': waiting.add((f,n));continue
        seen.add((f,n));new+=1;note(what=kind,file=f,name=n,thm=kind!='definition',tries=0,s=0,how='',round=rounds,err=e[:300],proposal=(J.get((f,n)) or {}).get('proposal'),best=None)
    print(f'round {rounds}: {len(done)} mended, {len(left)} left, {len(red)} red, {time.time()-t:.0f} s',flush=True)
    if r.returncode==0: break
    touched=0
    for f in dict.fromkeys([x[0] for x in left]+red):
        t_=rd(f)
        if ten:
            for (g,n),x in J.items():
                if g==f and x['old'] in t_: t_=t_.replace(x['old'],x['statement']+' := by\n  sorry')
            # an audit would stop at the `sorry`, and the files behind would not be reached
            if 'sorry' in t_: t_=re.sub(r'(?m)^(?:/--(?:(?!-/)[\s\S])*-/\n)?#eval .*(?:\n[ \t]+\S.*)*','',t_)
        else:
            if f not in truth: continue
            # his text for each theorem or definition that is left, with the helpers that are new before it; the whole file only if that is not enough
            his=decls(truth[f] or '');own=[n.rstrip(':') for g,l,n,e in left if g==f and not e.startswith('not tried')];fit=[n for n in own if n in his and n in decls(t_)]
            if fit and len(fit)==len(own) and not any((f,n) in given for n in fit):
                order=list(his)
                for n in fit:
                    given.add((f,n));now=decls(t_);new=[x for x in order[:order.index(n)] if x not in now]
                    k=t_.index(now[n][1]);t_=t_[:k]+his[n][1]+t_[k+len(now[n][1]):]
                    a=k
                    m=re.search(r'(?:/--(?:(?!-/).)*-/\s*)$',t_[:k],re.S)
                    if m: a=m.start()
                    t_=t_[:a]+''.join(his[x][1]+'\n\n' for x in new)+t_[a:];note(what='his text',file=f,name=n,helpers=len(new))
            else: t_=truth[f] or '';note(what='his file',file=f)
        if t_!=rd(f): wr(f,t_);touched+=1
    if not touched: print('nothing more to give');break
for f,n in sorted(waiting-seen): note(what='not tried',file=f,name=n,thm=True,err='')
b=sh('lake','build',*todo);t=time.time()
note(what='end',rounds=rounds,exit=r.returncode,plain_build=b.returncode,s=round(time.time()-T0),files=len(todo));print('the end: command exit',r.returncode,'plain build',b.returncode,f'{time.time()-T0:.0f} s');print(b.stdout[-800:] if b.returncode else '')
