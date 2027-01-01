import json,sys
W='/Volumes/Work2TB/lanes/toly-prover-0101/';A=json.load(open(W+'answers.json'))
for f in sys.argv[1:]:
    for l in open(f):
        r=json.loads(l);p0=r.get('pool0',{});p1=r.get('pool1',{})
        print(r['commit'],r['line'],r['name'][:34],'PASSES' if r.get('passes') else 'CRASH' if r.get('crash') else 'broken','|0:',p0.get('how'),p0.get('tries'),p0.get('s'),'|1:',p1.get('how'),p1.get('tries'),p1.get('s'),'|',r.get('err','')[:80].replace('\n',' '))
