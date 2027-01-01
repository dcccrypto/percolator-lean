import sys,json
L=[json.loads(l) for l in open(sys.argv[1]) if l.strip().endswith('}')]
done={(j['line'],j['id']) for j in L if not j.get('start')}
with open(sys.argv[1],'a') as h:
    for j in L:
        if j.get('start') and (j['line'],j['id']) not in done: h.write(json.dumps(dict(line=j['line'],id=j['id'],ok=False,ms=0,cut=True,err='crash',ax=[]))+'\n')
