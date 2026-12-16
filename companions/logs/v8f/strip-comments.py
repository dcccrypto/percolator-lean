import re,sys
def strip(t):
    t=re.sub(r'/-.*?-/','',t,flags=re.S); t=re.sub(r'--[^\n]*','',t); return re.sub(r'\s+',' ',t)
import subprocess
bad=0
for f in sys.argv[1:]:
    old=subprocess.run(['git','show','HEAD:'+f],capture_output=True,text=True).stdout
    new=open(f).read()
    ok=strip(old)==strip(new); bad+= not ok
    print(('SAME-CODE ' if ok else 'CODE-DIFF ')+f)
sys.exit(bad)
