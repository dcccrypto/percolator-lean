#!/usr/bin/env bash
# runmend.sh JOBSDIR PROCS: every jobs file of this shard, a few at a time; after a crash the rest goes on
set -uo pipefail
mkdir -p /tmp/jobs; tar -C /tmp/jobs -xzf "$1.tgz"; J=/tmp/jobs; P=$2; export BED=$GITHUB_WORKSPACE/bed O=/tmp/out; mkdir -p $O; cd /w/src
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 BED_IMPORTS=BedStub LEAN_NUM_THREADS=2
export LEAN_PATH="$(lake env printenv LEAN_PATH):$BED"
(cd $BED && lean -o BedStub.olean BedStub.lean) || exit 1
# memory: who is the biggest, swap included? Stop it before the machine dies.
cat > /tmp/watch.py <<'P'
import glob,os,signal,time
n=0
while True:
    time.sleep(1);n+=1;A=dict(l.split(':') for l in open('/proc/meminfo'));free=int(A['MemAvailable'].split()[0])//1024;T=[]
    for d in glob.glob('/proc/[0-9]*'):
        try: S=dict(l.split(':',1) for l in open(d+'/status'));T.append(((int(S['RssAnon'].split()[0])+int(S['VmSwap'].split()[0]))//1024,int(d[6:]),S['Name'].strip(),S['Threads'].strip(),open(d+'/cmdline').read().replace('\0',' ')[-90:]))
        except Exception: pass
    T.sort(reverse=True)
    if free<2500 or n%60==0: print(time.strftime('%T'),'free',free,'MB',T[:3],flush=True)
    if free<2000 and T[0][2] in('lean','python3'): print('KILL',T[0],flush=True);os.kill(T[0][1],signal.SIGKILL);time.sleep(3)
P
python3 /tmp/watch.py & W=$!
one(){ f=$(basename "$1" .jobs); o=$O/$f.jsonl; f=${f//+//}
  for k in 1 2 3 4; do ( ulimit -v 48000000; timeout 9000 python3 $GITHUB_WORKSPACE/bin/${MENDER:-mend}.py "$f" "$1" "$o" ) 2> "$o.err" && return 0; echo "$f: try $k: $(tail -c 300 "$o.err")"; done; }
export -f one
ls -S $J/*.jobs | xargs -P $P -I{} bash -c 'one {}'
kill $W; cat $O/*.jsonl | wc -l
m=0; for j in $J/*.jobs; do a=$(wc -l < "$j"); b=$(cat "$O/$(basename "$j" .jobs).jsonl" 2>/dev/null | wc -l); [ "$b" -ge "$a" ] || { echo "MISSING: $j $b of $a"; m=1; }; done; exit $m
