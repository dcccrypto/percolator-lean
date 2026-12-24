#!/usr/bin/env python3
"""devnet-dump.py OUT.json : read-only snapshot of every account our devnet programs own (plus the referenced token accounts), for local rehearsal."""
import json, sys, urllib.request, time
URL = 'http://127.0.0.1:8821/monitor'
m = json.load(open('/Users/khubair/leanmig/svc/lean-devnet/stack-manifest.public.json'))
def rpc(method, params):
    b = json.dumps({'jsonrpc': '2.0', 'id': 1, 'method': method, 'params': params}).encode()
    for n in range(6):
        try:
            d = json.load(urllib.request.urlopen(urllib.request.Request(URL, b, {'content-type': 'application/json'}), timeout=90))
            if 'result' in d: return d['result']
            err = str(d.get('error'))[:200]
        except Exception as e: err = str(e)[:200]
        time.sleep(2 + 2 * n)
    raise SystemExit(f'{method}: {err}')
acc = {}
def put(k, a, prog=None): acc[k] = {'owner': a['owner'], 'lamports': a['lamports'], 'data': a['data'][0], 'program': prog}
slot = rpc('getSlot', [{'commitment': 'confirmed'}])
SKIP = {'risk_controller_legacy', 'risk_controller_v8c'}
for n, p in m['programs'].items():
    if n in SKIP: continue
    r = rpc('getProgramAccounts', [p['id'], {'encoding': 'base64', 'commitment': 'confirmed'}])
    for x in r: put(x['pubkey'], x['account'], n)
    print(n, len(r), flush=True)
A = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
def b58(b):
    i = int.from_bytes(b, 'big'); s = ''
    while i: i, r = divmod(i, 58); s = A[r] + s
    return '1' * (len(b) - len(b.lstrip(b'\0'))) + s
import base64
want = {m['mint'], m['singletons']['dexVault'], m['singletons']['quoteMint']}
for k, a in list(acc.items()):
    d = base64.b64decode(a['data'])
    if a['program'] in ('percolator_vault', 'earn_tranche', 'buffer_tranche', 'launcher'):
        for o in range(0, min(len(d), 1024) - 31, 8):
            if any(d[o:o + 32]) and d[o:o + 24].count(0) < 8: want.add(b58(d[o:o + 32]))
want = [k for k in want if k not in acc]
for i in range(0, len(want), 100):
    ks = want[i:i + 100]
    r = rpc('getMultipleAccounts', [ks, {'encoding': 'base64', 'commitment': 'confirmed'}])['value']
    for k, a in zip(ks, r):
        if a and not a['executable']: put(k, a)
json.dump({'slot': slot, 'time': int(time.time()), 'accounts': acc}, open(sys.argv[1], 'w'))
print('slot', slot, 'accounts', len(acc))
