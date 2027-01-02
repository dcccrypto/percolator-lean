"""The same tries with and without taking up earlier ones: same verdict, same first error? And how much faster?"""
import json,subprocess,os,sys,random
src=open('t/K.lean').read();i=src.index('theorem');good=src[i:].rstrip()
alt=[('⟨x, y⟩','⟨y, x⟩'),('⟨y, z⟩','⟨z, y⟩'),('obtain ⟨x, y, z⟩','obtain ⟨y, x, z⟩'),('constructor','refine ⟨?_, ?_⟩'),('exact ⟨y, z⟩','(first | exact ⟨z, y⟩ | omega)'),('have big','have _big'),('⟨x, y⟩','⟨y, by exact?⟩'),('⟨x, y⟩','⟨y, by sorry⟩'),('k : a < 5','k : a < 6'),('· have late1 ','· have late0 '),('· exact ⟨x','· skip\n    exact ⟨x')]
r=random.Random(1);T=[good]
for _ in range(60):
    t=good
    for a,b in r.sample(alt,r.randint(1,3)): t=t.replace(a,b)
    T.append(t)
p=subprocess.Popen(['lean','--run','bed/Mend.lean','t/K.lean','K'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
def ask(t,fresh,stop=False):
    p.stdin.write(json.dumps(dict(text=t,ms=60000,fresh=fresh,stop=stop))+'\n');p.stdin.flush();return json.loads(p.stdout.readline())
for l in p.stdout:
    print(l[:200].strip())
    if 'broken' in l: break
else: sys.exit('no broken theorem seen')
bad=0;a=b=c=0;oks=0
for t in T:
    x,y=ask(t,False),ask(t,True);z=ask(t+' ',False,True);c+=z['ms'];bad+=z['ok']!=y['ok'];a+=x['ms'];b+=y['ms'];oks+=y['ok']
    f=lambda z:(z['ok'],sorted((e['a'],e['m']) for e in z['errs']),z.get('hints'))
    if f(x)!=f(y): bad+=1;print('DIFFERS\n',t,'\n kept ',f(x),'\n fresh',f(y))
print(len(T),'tries,',oks,'hold,',bad,'differ; ms kept',a,'fresh',b,'stopped at the first error',c);p.kill();sys.exit(bad>0)
