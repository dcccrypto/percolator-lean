"""prints the biggest processes, swap included; stops the biggest Lean or Python before the machine dies"""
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
