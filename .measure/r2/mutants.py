# mutants.py [ID...] : each row of mutants.tsv, one at a time, on repo/companions; a mutant is caught only if its named row is red
import os,shutil,subprocess,sys
L=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); C=L+'/'+os.environ.get('TREE','fix')+'/companions'; M=C+'/orders-server-mut'
rows=[l.rstrip('\n').split('\t') for l in open(L+'/r2/mutant-defs.tsv')][1:]
only=sys.argv[1:]; bad=0
for i,rule,fl,old,new,kind,scene,row in rows:
    if only and i not in only: continue
    shutil.rmtree(M,ignore_errors=True); shutil.copytree(C+'/orders-server',M,ignore=shutil.ignore_patterns('node_modules'))
    old,new=old.replace('\\n','\n'),new.replace('\\n','\n'); p=M+'/'+fl; s=open(p).read()
    if s.count(old)!=1: print(i,'DOES NOT APPLY',s.count(old)); bad+=1; continue
    open(p,'w').write(s.replace(old,new))
    log=f'{L}/run/mutant-r2-{i}.log'
    if kind=='unit':
        t=C+'/e2e/.mut-unit.ts'; o=C+'/e2e/.mut-unit.mjs'
        open(t,'w').write(open(C+'/e2e/orders-server-unit.ts').read().replace('../orders-server/','../orders-server-mut/'))
        cmd=f'node_modules/.bin/esbuild e2e/.mut-unit.ts --bundle --platform=node --format=esm --packages=external --log-level=warning --outfile=e2e/.mut-unit.mjs && node --unhandled-rejections=warn e2e/.mut-unit.mjs'
    else:
        cmd=f'ONLY={scene} SERVER=orders-server-mut/server.ts CORE_SO={L}/elfs/core/percolator.so e2e/rw/run.sh orders-servers'
    with open(log,'w') as f: subprocess.run(cmd,shell=True,cwd=C,stdout=f,stderr=f)
    out=open(log).read(); red=any(l.strip().startswith('FAIL '+row) for l in out.split('\n'))
    bad+=not red; print(i,'killed' if red else 'SURVIVED',kind,row,'FAIL' if red else '','|',rule,flush=True)
    for x in ('e2e/.mut-unit.ts','e2e/.mut-unit.mjs'):
        if os.path.exists(C+'/'+x): os.remove(C+'/'+x)
shutil.rmtree(M,ignore_errors=True)
print('mutants:',len(only or rows)-bad,'killed,',bad,'not')
