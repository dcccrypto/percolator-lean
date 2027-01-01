"""pack.py FROM NAME SHARDS FOLDER,..: split jobs files of some folders into jobs/NAME/<n>.tgz by number of theorems"""
import sys,os,glob,tarfile
F,N,S,D=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4].split(',')
fs=[f for f in glob.glob(F+'/*/*.jobs') if os.path.basename(f).split('+')[1] in D];load=[0]*S;out=[[] for _ in range(S)]
for f in sorted(fs,key=lambda f:(-sum(1 for _ in open(f)),f)):
    n=load.index(min(load));load[n]+=sum(1 for _ in open(f))+1;out[n].append(f)
os.makedirs(f'jobs/{N}',exist_ok=True)
for n,l in enumerate(out):
    with tarfile.open(f'jobs/{N}/{n}.tgz','w:gz') as t:
        for f in l: t.add(f,os.path.basename(f))
print(len(fs),'files',load)
