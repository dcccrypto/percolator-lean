"""pool.py JOBS FILTER.. : runs the lines of runs-all.txt whose name starts with one of FILTER, JOBS at once; skips what is there"""
import sys,subprocess,os,time
from concurrent.futures import ThreadPoolExecutor
J=int(sys.argv[1]); F=sys.argv[2:]; L=[l.split() for l in open('runs-all.txt') if l.strip()]; L=[x for x in L if any(x[0].startswith(f) for f in F) and not os.path.exists(f'out/{x[0]}.json')]; t0=time.time(); n=0
def go(x):
    global n; r=subprocess.run(['bash','one.sh',*x],capture_output=True,text=True); n+=1; print(f'{time.time()-t0:.0f}s {n}/{len(L)} {x[0]}',r.returncode,(r.stdout+r.stderr)[-160:].strip() if r.returncode else '',flush=True)
with ThreadPoolExecutor(J) as ex: list(ex.map(go,L))
