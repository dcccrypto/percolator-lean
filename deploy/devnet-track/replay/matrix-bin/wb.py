import sys,json,base64,subprocess,urllib.request
a=sys.argv[1:]; url=a[a.index('-u')+1]; f=a[a.index('write-buffer')+1]; k=a[a.index('--buffer')+1]; au=a[a.index('--keypair')+1]
import os; R=os.environ['AGAVE']+'/solana'
ad=lambda x: subprocess.run([R,'--config','/dev/null','address','-k',x],capture_output=True,text=True).stdout.strip()
q=urllib.request.Request(url,json.dumps({'jsonrpc':'2.0','id':1,'method':'x_write','params':[ad(k),base64.b64encode(open(f,'rb').read()).decode(),ad(au)]}).encode(),{'content-type':'application/json'})
try:
    if 'error' in json.loads(urllib.request.urlopen(q,timeout=30).read()): print('Error: Buffer account is not owned by the BPF Upgradeable Loader'); sys.exit(1)
except Exception as e: print('HTTP status',e); sys.exit(1)
