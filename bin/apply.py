"""apply.py X: put change X on the working tree. tenN: one line of a program; else a commit: its program, the proofs of before."""
import json,os,subprocess,sys
X=sys.argv[1];g=lambda *a:subprocess.run(['git',*a],capture_output=True,text=True,check=True).stdout
if X.startswith('ten'):
    S=json.load(open(os.path.dirname(os.path.abspath(__file__))+'/ten.json'))[int(X[3:])];t=open(S['file']).read()
    if 'replace' in S: assert t.count(S['replace'][0])==1;t=t.replace(*S['replace'])
    else:
        L=t.split('\n');a,b=S['swap'];i=next(i for i in range(len(L)) if L[i].strip()==a and L[i+1].strip()==b);L[i],L[i+1]=L[i+1],L[i];t='\n'.join(L)
    open(S['file'],'w').write(t)
else:
    fs=[l.split('\t') for l in g('diff','--name-status','--no-renames',X+'^',X).splitlines()];g('checkout','-q',X+'^')
    for s,f in fs:
        if '/Proofs/' in f: continue
        if s=='D': os.remove(f)
        else:
            os.makedirs(os.path.dirname(f) or '.',exist_ok=True);open(f,'w').write(g('show',f'{X}:{f}'))
