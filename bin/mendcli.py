#!/usr/bin/env python3
"""Mend the proofs that a change of a program broke. No model, no network: small edits of the old proof, Lean judges each.

  python3 -B scripts/mend.py [--since REV] [--secs 120] [MODULE ...]

Change the program, then run this. It builds MODULE (default: Percolator), and where a theorem under Proofs/ fails it looks for
a small edit of its old proof that holds: names and numbers that the change renamed, facts that changed places, a field or a
premise more or less. It writes the edit into the file, builds on, and ends with a list of the theorems that are left for you.
It only edits proofs: no definition, no Audit page, no Impl file. A statement that does not elaborate any more gets the names
that the program has got, nothing else, and is marked in the list. `git diff` shows all it did.
--since REV: the program changed since REV (default HEAD). --secs: time for one theorem.
"""
import argparse,collections,concurrent.futures,json,os,re,subprocess,sys,time
#ENGINE
from mend4 import *
#END
HERE=os.path.dirname(os.path.abspath(__file__))
def run(*a): return subprocess.run(a,capture_output=True,text=True)
def words(s): return [t for t in tk(s) if not t.isspace() and not t.startswith('--')]
def hunks(a,b,small):
    a,b=words(a),words(b);o=[]
    for op,i,j,k,l in difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes():
        if op!='equal' and j-i<=small and l-k<=small: o.append((tuple(a[max(0,i-2):i]),tuple(a[i:j]),tuple(b[k:l]),tuple(a[j:j+2])))
    return o
DN=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)',re.M)
def path(m): return m.replace('.','/')+'.lean'
class Tree:
    """what the change teaches: edits of the program, then also the repairs found on the way"""
    def __init__(s,since):
        s.edits=collections.Counter();s.defs=[];s.tpl=collections.Counter()
        d=run('git','diff','--name-status','--no-renames',since,'--','Percolator')
        if d.returncode: sys.exit(d.stderr)
        for l in d.stdout.splitlines():
            how,f=l.split('\t')[:2]
            if '/Proofs/' in f or not f.endswith('.lean') or how=='D': continue
            old=run('git','show',f'{since}:{f}').stdout if how=='M' else '';new=open(f).read()
            s.edits.update(h for h in hunks(old,new,40) if h[1] and h[2] and (len(h[1])<=3 and len(h[2])<=3 or len(d.stdout.splitlines())==1))
            if how=='M': s.tpl.update(templates(old,new))
            dd=lambda x:{m.group(2) for m in DN.finditer(x) if m.group(1) in('def','abbrev')}
            s.defs+=sorted(dd(new)-dd(old))
    def pool(s):
        m=collections.Counter()
        for (l,a,b,r),n in list(s.edits.items()): m[(a,b)]+=n
        return [[list(x) for x in h] for h,n in sorted(list(s.edits.items()),key=lambda x:(-m[(x[0][1],x[0][2])],-x[1],x[0]))[:400]]
    def names(s,f,before,old):
        """theorems and definitions that the proof could mean: earlier ones of its file, and imported ones with a name it uses"""
        want={w.split('.')[-1] for w in words(old) if len(w)>3};o=[m.group(2) for m in DN.finditer(before)];seen=set();todo=[open(f).read()]
        while todo:
            for m in re.findall(r'^(?:public )?import (Percolator[\w.]*)',todo.pop(),re.M):
                if m in seen or not os.path.exists(path(m)): continue
                seen.add(m);t=open(path(m)).read();todo.append(t);o+=[x.group(2) for x in DN.finditer(t) if x.group(2).split('.')[-1] in want]
        return list(dict.fromkeys(o))[:500]
def mend_file(tree,m,secs):
    f=path(m);src=open(f).read();b=src.encode();edits=[];left=[];done=[]
    p=subprocess.Popen(['lake','env','lean','--run',HERE+'/Mend.lean',f,m],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True,bufsize=1)
    def ask(t,ms,take=False,lint=False,stop=False):
        p.stdin.write(json.dumps(dict(text=t,ms=int(ms),take=take,lint=lint,stop=stop))+'\n');p.stdin.flush();l=p.stdout.readline()
        if not l: raise EOFError('Lean stopped')
        return json.loads(l)
    try:
        for l in p.stdout:
            if not l.startswith('{'): continue
            j=json.loads(l)
            if j['kind']!='broken': continue
            t=j['text'];n=(DN.search(t) or [None,None,t.split('\n')[0][:60]])[2];first=(j['errs'] or [{'m':'timeout'}])[0]['m'].split('\n')[0]
            if j['val'] is None: left.append((f,j['line'],n,'not a theorem: '+first));ask('section end',600000,True);continue
            M=Mender(ask,tree.pool(),secs,int(min(20000,max(4000,5*j['ms']))),names=tree.names(f,src[:len(b[:j['from']].decode())],t),defs=tree.defs[:8],tpl=[k for k,_ in tree.tpl.most_common(40)]);t1=time.time()
            how,ts=M.go(t,j['val'])
            if how:
                x=''.join(ts);tree.edits.update(hunks(t,x,12));edits.append((j['from'],j['to'],x));done.append((f,j['line'],n,M.n,time.time()-t1,(['its STATEMENT had to follow the change too: read it'] if M.changed else [])+[w for w in M.warns if not w.startswith('Variable name')]));ask(x,600000,True)
            else:
                # what stands behind it is tried with its statement taken for granted; this text is never written
                left.append((f,j['line'],n,first));ask(t[:len(t.encode()[:j['val']].decode())]+':= sorry',600000,True)
    except EOFError as e: left.append((f,0,'-',str(e)))
    p.stdin.close();p.wait()
    for a,z,x in sorted(edits,reverse=True): b=b[:a]+x.encode()+b[z:]
    if edits: open(f,'wb').write(b)
    return done,left
def main():
    a=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument('--since',default='HEAD');a.add_argument('--secs',type=float,default=120);a.add_argument('--jobs',type=int,default=3);a.add_argument('modules',nargs='*',default=['Percolator'])
    a=a.parse_args();top=run('git','rev-parse','--show-toplevel').stdout.strip();os.chdir(top);tree=Tree(a.since);seen=set();done=[];left=[]
    while True:
        r=run('lake','build',*a.modules);bad=[m for m in dict.fromkeys(re.findall(r'^✖ \[\d+/\d+\] \w+ (\S+)',r.stdout,re.M)) if m not in seen]
        for m in [m for m in bad if '.Proofs.' not in m]: print(f'{path(m)} does not build, and it is no proof page: yours');seen.add(m)
        bad=[m for m in bad if '.Proofs.' in m];seen|=set(bad)
        if not bad: break
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
            for d,l in ex.map(lambda m:mend_file(tree,m,a.secs),bad):
                done+=d;left+=l
                for f,n,x,k,s,w in d: print(f'mended  {f}:{n} {x} ({k} tries, {s:.0f} s)'+''.join(f'\n        {y.splitlines()[0]}' for y in w),flush=True)
                for f,n,x,e in l: print(f'left    {f}:{n} {x}: {e[:140]}',flush=True)
    print(f'{len(done)} mended, {len(left)} left'+('; what imports a file with a theorem that is left was not reached: repair it and run this again' if r.returncode else '; the build is green'));sys.exit(1 if r.returncode else 0)
if __name__=='__main__': main()
