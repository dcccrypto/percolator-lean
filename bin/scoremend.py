"""scoremend.py ANSWERS OUTDIR: what the mender did. Broken = the earlier proof text fails today."""
import json,sys,glob,collections,os,statistics
A=json.load(open(sys.argv[1]));n=collections.Counter();rows=[];X=collections.defaultdict(collections.Counter)
for f in glob.glob(sys.argv[2]+'/**/*.jsonl',recursive=True):
    src=os.path.basename(f)[:-6].replace('+','/')
    for l in open(f):
        r=json.loads(l);a=A[f"{src}:{r['line']}"];assert a['name']==r['name'];r.update(src=src,a=a)
        kind='rename' if a['commit']=='ad5a1154' else 'impl' if a['impl'] else 'other'
        c=X[kind];c['all']+=1
        if r.get('crash'): c['crash']+=1;continue
        if r['passes']: c['still passes']+=1;continue
        c['broken']+=1;z='same' if a['same_stmt'] else 'changed';c['broken '+z]+=1
        p0,p1=r['pool0'],r.get('pool1',{})
        if p0['how']: c['mended from nothing']+=1
        if p0['how'] or p1.get('how'): c['mended']+=1;c['mended '+z]+=1;c['by '+(p1.get('how') or p0['how'])]+=1
        else: rows.append(r)
        r['kind']=kind
for k,c in X.items():
    print('##',k,dict(c));b=c['broken'] or 1;print(f"   mended {c['mended']}/{c['broken']} = {100*c['mended']/b:.0f} %; from nothing {c['mended from nothing']} = {100*c['mended from nothing']/b:.0f} %")
json.dump(rows,open('/Volumes/Work2TB/lanes/toly-prover-0101/o/unmended.json','w'),ensure_ascii=False)
print('errors of the unmended:',collections.Counter(r['err'].split('\n')[0][:50] for r in rows).most_common(14))
