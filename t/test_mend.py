"""The command on a tiny project: what it must mend, what it must leave alone, and what it must say."""
import json,os,shutil,subprocess,sys,tempfile,threading,time
H=os.path.dirname(os.path.abspath(__file__));D=tempfile.mkdtemp()+'/toy';shutil.copytree(H+'/toy',D);shutil.copytree(H+'/../tool',D+'/scripts');os.chdir(D)
def sh(*a): return subprocess.run(a,capture_output=True,text=True)
def git(*a): r=sh('git','-c','user.name=t','-c','user.email=t@t',*a);assert r.returncode==0,r.stderr;return r.stdout
G='Percolator/Bank/Impl/Gate.lean';P='Percolator/Bank/Proofs/Gate.lean';L='Percolator/Bank/Proofs/Later.lean';rd=lambda f:open(f).read()
def wr(f,*ab):
    t=rd(f)
    for a,b in ab: assert a in t,a;t=t.replace(a,b)
    open(f,'w').write(t)
git('init','-q');git('add','-A');git('commit','-qm','x');git('update-ref','refs/remotes/origin/main','HEAD');b=sh('lake','build','--wfail');assert b.returncode==0,b.stdout+b.stderr
def mend(*a):
    t=time.time();r=sh('python3','-B','scripts/mend.py','--secs','20',*a);print(r.stdout+r.stderr[-1500:]+f'-> exit {r.returncode}, {time.time()-t:.0f} s\n',flush=True);return r
bad=[]
def must(c,w):
    print(('ok    ' if c else 'WRONG ')+w,flush=True)
    if not c: bad.append(w)
ren=('oldAge','maxAge');old=rd(P)
# 1 a rename, two facts that change places, and a bound that gets weaker; the change is committed already
wr(G,ren,('p.feeBps < 100','p.feeBps ≤ 500'),('p.cash = 7 ∧ p.feeBps = 1','p.feeBps = 1 ∧ p.cash = 7'));git('commit','-qam','change')
r=mend('--left','/tmp/left.json',P,L);J={x['name']:x for x in json.load(open('/tmp/left.json'))}
must(r.returncode==1 and 'the build is red' in r.stdout,'red is said and the exit code is 1')
must('p.feeBps < 100 := by' in rd(P) and '500' not in rd(P),'no weaker bound is written into a statement')
must('theorem age_zero (p : Pool) (h : Open p) : p.maxAge = 0' in rd(P),'the new name of the program is in the statement')
must('STATEMENT' in r.stdout and 'p.maxAge = 0' in r.stdout,'and the list shows that statement')
must({'fee_small','needs_thought'}<=set(J),'both are in the tasks')
must('goal' in str(J.get('needs_thought',{}).get('hint')) and '⊢' in str(J.get('needs_thought',{}).get('hint')),'a task has the goal')
must('ready_cash' not in J and 'ready_fee' not in J,'two facts that changed places are mended')
# 2 the bound goes back: now all of it can be mended
wr(G,('p.feeBps ≤ 500','p.feeBps < 100'));r=mend(P,L)
must(r.returncode==0 and 'lake build --wfail passes' in r.stdout and sh('lake','build','--wfail').returncode==0,'all green, also with warnings as errors')
must(all(x in rd(L) for x in('have cash : p.cash = 7','have fee : p.feeBps = 1','⟨fee, cash, age⟩')),'a name that stands with its type keeps its fact')
# 3 you save a file while it runs
git('checkout','-q','HEAD~1','--','.');wr(G,('p.cash = 7 ∧ p.feeBps = 1','p.feeBps = 1 ∧ p.cash = 7'))
def save():
    while sh('pgrep','-f','Mend.lean '+P).returncode: time.sleep(.05)
    open(P,'a').write('-- mine\n')
t=threading.Thread(target=save);t.start();r=mend('--since','HEAD~1',P);t.join()
must(rd(P).endswith('-- mine\n') and 'you changed it meanwhile' in r.stdout,'what you save meanwhile is kept')
# 4 a warning is red, as in the gate
git('checkout','-q','HEAD~1','--','.');open(L,'a').write('theorem mine : 1 = 2 := sorry\n');r=mend('--since','HEAD~1',P,L)
must(r.returncode==1 and 'sorry' in r.stdout,'a `sorry` of yours is not green')
# 5 a build that can not start
r=mend('--since','HEAD~1','Percolator.Nothing');must(r.returncode==1 and 'Nothing' in r.stdout,'an error of lake is shown')
print('ALL HOLD' if not bad else f'{len(bad)} WRONG');sys.exit(bool(bad))
