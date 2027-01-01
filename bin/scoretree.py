"""scoretree.py DIR: exact replays and the ten changes. Only theorems count; a file must compile with plain lean afterwards."""
import json,glob,sys,collections,os
E=json.load(open(os.path.dirname(os.path.abspath(__file__))+'/ten.json'));T=collections.Counter()
for f in sorted(glob.glob(sys.argv[1]+'/**/*.jsonl',recursive=True)):
    L=[json.loads(l) for l in open(f)];n=os.path.basename(f)[:-6];c=collections.Counter(j['what'] for j in L)
    br=[j for j in L if j['what'] in('mended','paid') and j.get('thm')]
    fails={j['file'] for j in L if j['what'] in('FAILS','error')};m=[j for j in br if j['what']=='mended'];bad=[j for j in m if j['file'] in fails]
    print(f"{n:9} files {c['holds']+c['compiles']+c['FAILS']:4} hold {c['holds']:4} | broken {len(br):3} mended {len(m):3} (in a file that fails afterwards {len(bad)}) | same as his {sum(bool(j.get('same_as_his')) for j in m)} | files that fail {len(fails)} | other {dict((k,v) for k,v in c.items() if k not in('holds','compiles','FAILS','mended','paid','rest built'))}",E[int(n[3:])]['file'] if n.startswith('ten') else '')
    T['b']+=len(br);T['m']+=len(m);T['bad']+=len(bad)
    if '-v' in sys.argv:
        for j in br: print('    ',j['what'],j['how'],j['tries'],j['s'],j['file'].split('/')[-1],j['name'],'|',j['err'][:110].replace('\n',' '))
        for j in L:
            if j['what'] in('FAILS','error','command fails','his repair fails here','statement does not hold up'): print('     !',j['what'],j['file'].split('/')[-1],j.get('name'),(j.get('err') or '')[:170].replace('\n',' '))
print('broken',T['b'],'mended',T['m'],f"= {100*T['m']/max(1,T['b']):.0f} %",'of them in files that fail',T['bad'])
