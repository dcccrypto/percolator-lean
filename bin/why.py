"""why.py N: the unmended with the smallest true change (tuning programs only)"""
import json,difflib,re,sys
W='/Volumes/Work2TB/lanes/toly-prover-0101/';P={(p['file'],p['name']):p for p in json.load(open(W+'prior.json'))};U=json.load(open(W+'o/unmended.json'))
tk=lambda s:re.findall(r"[\w.'!?]+|\S",s);X=[]
for r in U:
    assert r['src'].split('/')[1] in('Governance','Reward','Incentives'),'held out, do not look'
    p=P[(r['src'],r['name'])];a,b=tk(p['old']),tk(p['new']);ch=sum(max(o[2]-o[1],o[4]-o[3]) for o in difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes() if o[0]!='equal');X.append((ch,r,p))
X.sort(key=lambda x:x[0]);print(len(X),'unmended, true change <=6:',sum(x[0]<=6 for x in X))
for ch,r,p in X[:int(sys.argv[1])]:
    q=r['pool1'];print('---',ch,r['commit'],r['name'],'tries',q['tries'],q['s'],'s |',r['err'][:120].replace('\n',' '))
    for l in list(difflib.unified_diff(p['old'].split('\n'),p['new'].split('\n'),n=0,lineterm=''))[3:7]:
        if l[0] in'+-': print('    ',l[:150])
