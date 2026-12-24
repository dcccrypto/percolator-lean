#!/usr/bin/env python3
"""run.py [--par N] [--script DIR] [NAME...] : upgrade.sh against a real local validator, behind an HTTP-only RPC that lags, fails, loses and hides things.
The judge reads the validator directly, every 0.4 s, program and vaults in one answer: the old or new vault program must never be live over vaults of the wrong size."""
import sys, os, json, time, random, base64, hashlib, subprocess, threading, signal, tempfile, shutil, struct, glob, urllib.request
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
D = os.path.abspath(os.path.dirname(__file__) + '/../..'); R = D + '/rehearsal/faults3/run'; B = '/Users/khubair/leanmig/tools/agave-4.4.2-dl/solana-release/bin'
KEY = D + '/rehearsal/local/auth.json'; MIG = D + '/rehearsal/local/mig/out/vault_grow.so'; NEW = D + '/rehearsal/elfs-final'; OLDD = D + '/w/seq/harness/elfs'
W3 = D + '/w/comp/companions/node_modules/@solana/web3.js'; AL = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
VID = '9WMBu7CpDBv6bAnDjzJPH6p5kEiQTgqffZfDUcrpkuDC'; AMM = 'ETWjNLCCfc6XNJYHrdbRwZ1Ds43tMdTseA5GkRfbHJjf'; CORE = 'ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT'; LOADER = 'BPFLoaderUpgradeab1e11111111111111111111111'
SCRIPTS = os.environ.get('SCRIPTS', D + '/upgrade'); PINS = open(D + '/upgrade/vaults.txt').read().split(); STRANGER = '9i2CiumFW9NUCaqscH47YTqihQu1GnbaRXhwruyWwWbp'
rd = lambda p: open(p, 'rb').read(); sha = lambda b: hashlib.sha256(b).hexdigest(); b58 = lambda n: (b58(n // 58) if n >= 58 else '') + AL[n % 58]
def rpc(port, method, params=(), t=20):
    q = urllib.request.Request(f'http://127.0.0.1:{port}', json.dumps({'jsonrpc': '2.0', 'id': 1, 'method': method, 'params': list(params)}).encode(), {'content-type': 'application/json'})
    return json.loads(urllib.request.urlopen(q, timeout=t).read())
ELF = {'old': rd(OLDD + '/core_percolator_vault.so'), 'mig': rd(MIG), 'new': rd(NEW + '/core_percolator_vault.so')}

class Proxy:
    """one RPC endpoint for one run. f: fault rates and switches"""
    def __init__(s, port, up, f, seed):
        s.up, s.f, s.rng, s.hist, s.sent, s.n, s.kill_at, s.pg, s.lock, s.t0 = up, f, random.Random(seed), {}, {}, 0, None, None, threading.Lock(), time.time()
        s.log = {}; s.amm_seen = 0; s.mask = f.get('mask'); s.arm1 = s.held = s.looks2 = 0; s.free = threading.Event(); s.t1 = 0; P = s
        class H(BaseHTTPRequestHandler):
            protocol_version = 'HTTP/1.1'
            def log_message(self, *a): pass
            def do_POST(self):
                b = json.loads(self.rfile.read(int(self.headers['content-length']))); code, out = P.handle(b)
                try:
                    o = json.dumps(out).encode(); self.send_response(code); self.send_header('content-type', 'application/json'); self.send_header('content-length', str(len(o))); self.end_headers(); self.wfile.write(o)
                except OSError: pass
        s.srv = ThreadingHTTPServer(('127.0.0.1', port), H); s.srv.daemon_threads = True; threading.Thread(target=s.srv.serve_forever, daemon=True).start()
    def hit(s, k):
        with s.lock:
            if s.rng.random() < s.f.get(k, 0): s.log[k] = s.log.get(k, 0) + 1; return True
        return False
    def stop(s):   # how the step is stopped: its whole group, or only upgrade.sh itself, as `kill PID` does (what it started then lives on)
        k = s.f.get('single')
        try: os.kill(s.pg, getattr(signal, 'SIG' + k)) if k else os.killpg(s.pg, signal.SIGKILL)
        except ProcessLookupError: pass
        s.t1 = time.time()
    def hold(s, m):
        """hold = blockhash | send: the first such call of the vault step gets no answer; upgrade.sh is stopped there, and the next step runs. The call goes through as soon as that step asks for the blockhash of its vault program swap, at the latest after 40 s"""
        h = s.f.get('hold')
        if not h: return
        if m == 'getMinimumBalanceForRentExemption' and not s.held: s.arm1 = 1
        elif s.arm1 and not s.held and m == ('getLatestBlockhash' if h == 'blockhash' else 'sendTransaction'):
            s.held = 1; s.log['held'] = 1; s.stop(); s.free.wait(40); s.log['held s'] = round(time.time() - s.t1)
        elif s.held and not s.free.is_set():
            if m == 'getProgramAccounts': s.looks2 += 1
            if m == 'getLatestBlockhash' and s.looks2 >= 2: s.free.set(); time.sleep(1.5)
    def handle(s, q):
        s.hold(q['method'])
        with s.lock:
            s.n += 1
            if s.kill_at and s.n >= s.kill_at and s.pg and not s.f.get('hold'): s.kill_at = None; s.stop(); s.log['kill'] = s.log.get('kill', 0) + 1
        m, p = q['method'], q.get('params') or []; now = time.time(); err = lambda c, t: (200, {'jsonrpc': '2.0', 'id': q['id'], 'error': {'code': c, 'message': t}})
        if s.hit('fail'): return 500, {'oops': 1}
        if s.hit('hang'): time.sleep(4)
        if m == 'sendTransaction':
            raw = base64.b64decode(p[0]) if (len(p) > 1 and p[1].get('encoding') == 'base64') else None; sig = b58(int.from_bytes(raw[1:65], 'big')) if raw else None
            if s.hit('drop') or now - s.t0 < s.f.get('dropfor', 0): return 200, {'jsonrpc': '2.0', 'id': q['id'], 'result': sig} if sig else {'jsonrpc': '2.0', 'id': q['id'], 'error': {'code': -32005, 'message': 'busy'}}
            r = rpc(s.up, m, p); s.sent.setdefault(r.get('result'), now); r['id'] = q['id']
            return (500, {'oops': 2}) if s.hit('lost') else (200, r)
        L = s.f.get('lagsec', 0); lagging = L and s.hit('lag')
        if m == 'getSignatureStatuses' and lagging and any(now - s.sent.get(x, 0) < L for x in p[0]): return 200, {'jsonrpc': '2.0', 'id': q['id'], 'result': {'context': {'slot': 1}, 'value': [None] * len(p[0])}}
        k = m + json.dumps([p[0] if p and isinstance(p[0], str) else None, ([p[-1].get('dataSlice'), p[-1].get('encoding'), p[-1].get('withContext')] if p and isinstance(p[-1], dict) else None)]); want = (p[-1].get('minContextSlot') or 0) if p and isinstance(p[-1], dict) else 0
        if lagging and m in ('getAccountInfo', 'getProgramAccounts', 'getEpochInfo', 'getLatestBlockhash'):
            old = [h for h in s.hist.get(k, []) if now - h[0] >= L]
            if old:
                r = old[-1][1]; c = r['result'].get('context', {}).get('slot') if isinstance(r.get('result'), dict) else None
                if c is None or c >= want or s.f.get('rude'): return 200, {**r, 'id': q['id']}
                return err(-32016, 'Minimum context slot has not been reached')
        r = rpc(s.up, m, p, 60); r['id'] = q['id']
        if m == 'getProgramAccounts' and p[0] == AMM and s.f.get('late') is not None:
            s.amm_seen += 1
            if s.amm_seen > s.f['late']: s.arm(r)
        if s.mask and m == 'getProgramAccounts' and p[0] == VID: s.hide(r)
        s.hist.setdefault(k, []).append((time.time(), r)); return 200, r
    def val(s, r): x = r['result']; return x['value'] if isinstance(x, dict) else x
    def arm(s, r):   # an AMM exit started on our first vault
        pf = base64.b64decode(rpc(s.up, 'getAccountInfo', [PINS[0], {'encoding': 'base64'}])['result']['value']['data'][0])[72:104]
        d = bytearray(1856); d[:4] = b'MRET'; d[80:112] = pf; struct.pack_into('<Q', d, 320, 9); s.val(r).append({'pubkey': PINS[1], 'account': {'data': [base64.b64encode(d).decode(), 'base64'], 'executable': False, 'lamports': 1, 'owner': AMM, 'rentEpoch': 0, 'space': 1856}})
    def hide(s, r):  # an exit armed after this look: until the migrator is live ('mig') or always ('tx'), the answer shows empty fields
        if s.mask == 'mig' and live(s.up)[0] == 'mig': return
        for x in s.val(r):
            d = bytearray(base64.b64decode(x['account']['data'][0]))
            if len(d) == 320: d[304:] = bytes(16); x['account']['data'][0] = base64.b64encode(d).decode()

def pda(cache={}):
    if not cache: cache['x'] = subprocess.run(['node', '-e', f"const w=require('{W3}');console.log(w.PublicKey.findProgramAddressSync([new w.PublicKey('{VID}').toBuffer()],new w.PublicKey('{LOADER}'))[0].toBase58())"], capture_output=True, text=True).stdout.strip()
    return cache['x']
def live(up, ids=PINS):
    v = rpc(up, 'getMultipleAccounts', [[pda(), *ids], {'encoding': 'base64', 'commitment': 'processed'}])['result']['value']; e = base64.b64decode(v[0]['data'][0])[45:].rstrip(b'\0')
    return next((k for k, x in ELF.items() if x.rstrip(b'\0') == e), '?'), [base64.b64decode(x['data'][0]) for x in v[1:]]
class Judge(threading.Thread):
    def __init__(s, up): super().__init__(daemon=True); s.up, s.bad, s.looks, s.states, s.stop = up, [], 0, [], False
    def run(s):
        while not s.stop:
            try: k, v = live(s.up)
            except Exception: time.sleep(.3); continue
            s.looks += 1; z = sorted({len(x) for x in v}); st = f'{k}/{"+".join(map(str, z))}'
            if not s.states or s.states[-1] != st: s.states.append(st)
            if (k == 'old' and z != [304]) or (k == 'new' and z != [320]) or k == '?': s.bad.append(st)
            time.sleep(.4)

def validator(led, port, args=()):
    p = subprocess.Popen([B + '/solana-test-validator', '--ledger', led, '--rpc-port', str(port), '--faucet-port', str(port + 5), '--gossip-port', str(port + 6), '--dynamic-port-range', f'{port + 10}-{port + 45}', '--quiet', *args], stdout=open(led + '.log', 'w'), stderr=subprocess.STDOUT)
    for _ in range(240):
        try:
            if rpc(port, 'getSlot', [{'commitment': 'confirmed'}], 2).get('result', 0) > 0: return p
        except Exception: pass
        if p.poll() is not None: break
        time.sleep(.5)
    raise SystemExit(f'validator {led} did not start: ' + open(led + '.log').read()[-300:])
VAL = []
signal.signal(signal.SIGINT, signal.default_int_handler)   # started in the background INT is ignored, the validators inherit that and never stop
def step(name, port, work, scripts=SCRIPTS, env={}, pg=None, log=None):
    e = {**os.environ, 'KEY': KEY, 'RPC_URL': f'http://127.0.0.1:{port}', 'W_URL': f'http://127.0.0.1:{port}', 'WORK': work, 'CLUSTER': 'local', 'PLAN': R + '/plan.tsv', 'SERVICES_STOPPED': 'yes', 'WEB3': W3, 'PAR': '4', **env}
    p = subprocess.Popen(['bash', scripts + '/upgrade.sh', name], env=e, stdout=(o := tempfile.TemporaryFile('w+')), stderr=subprocess.STDOUT, text=True, start_new_session=True)
    if pg: pg(p.pid)
    try: p.wait(int(os.environ.get('STEP_MAX', 1500))); o.seek(0); out = o.read()
    except subprocess.TimeoutExpired: os.killpg(p.pid, signal.SIGKILL); out = 'TIMEOUT'
    if log: open(log, 'a').write(f'##### {name} rc={p.returncode}\n{out}\n')
    return p.returncode, (out.strip().split('\n') or [''])[-1]

def more():
    """ledger D: A with the buffers for the rollback too. E: B with the buffers for the next cutover too. So the opposite step can start at once"""
    for k in 'DEF': (os.path.exists(f'{R}/{k}.ok2') and os.remove(f'{R}/{k}.ok2')); (os.path.exists(f'{R}/{k}.txt') and os.remove(f'{R}/{k}.txt'))
    def go(k, src, st, port):
        for x in ('', '.work'): shutil.rmtree(f'{R}/{k}{x}', ignore_errors=True); subprocess.run(['cp', '-Rc', f'{R}/{src}{x}', f'{R}/{k}{x}'], check=True)
        v = validator(f'{R}/{k}', port); r = step(st, port, f'{R}/{k}.work', log=f'{R}/{k}.txt'); time.sleep(8); v.send_signal(signal.SIGINT); v.wait()
        if r[0]: raise SystemExit(f'{k}: {r}')
        open(f'{R}/{k}.ok2', 'w').write('ok')
    def long():   # F: the old programs over 320-byte vaults, the state a leftover grow could make
        for x in ('F', 'F.work', 'accF'): shutil.rmtree(f'{R}/{x}', ignore_errors=True)
        shutil.copytree(R + '/acc', R + '/accF'); os.makedirs(R + '/F.work'); shutil.copytree(R + '/A.work/old', R + '/F.work/old'); auth = subprocess.run([B + '/solana', '--config', '/dev/null', 'address', '-k', KEY], capture_output=True, text=True).stdout.strip()
        for v in PINS:
            j = json.load(open(f'{R}/accF/{v}.json')); j['account']['data'][0] = base64.b64encode(base64.b64decode(j['account']['data'][0])[:304] + bytes(16)).decode(); j['account']['lamports'] += 10**7; json.dump(j, open(f'{R}/accF/{v}.json', 'w'))
        v = validator(R + '/F', 21600, ['--mint', auth, '--account-dir', R + '/accF', *[x for i, o in ((CORE, 'core_percolator'), (AMM, 'core_oracle_amm_matcher'), (VID, 'core_percolator_vault')) for x in ('--upgradeable-program', i, f'{OLDD}/{o}.so', auth)]])
        r = step('rollback-prepare', 21600, R + '/F.work', log=R + '/F.txt'); time.sleep(8); v.send_signal(signal.SIGINT); v.wait()
        if r[0]: raise SystemExit(f'F: {r}')
        open(f'{R}/F.ok2', 'w').write('ok')
    T = [threading.Thread(target=go, args=a) for a in (('D', 'A', 'rollback-prepare', 21400), ('E', 'B', 'prepare', 21500))] + [threading.Thread(target=long)]; [t.start() for t in T]; [t.join() for t in T]
    miss = [k for k in 'DEF' if not os.path.exists(f'{R}/{k}.ok2')]
    if miss: raise SystemExit(f'ledgers not complete: {miss}')
def base():
    """ledger A: old programs, buffers for the cutover written. ledger B: after a clean cutover, buffers for the rollback written. C, S: new programs, one of our / a stranger's vault uses the new fields"""
    shutil.rmtree(R, ignore_errors=True); os.makedirs(R + '/acc'); auth = subprocess.run([B + '/solana', '--config', '/dev/null', 'address', '-k', KEY], capture_output=True, text=True).stdout.strip()
    rows = [('percolator', CORE, OLDD + '/core_percolator.so', NEW + '/core_percolator.so'), ('oracle_amm_matcher', AMM, OLDD + '/core_oracle_amm_matcher.so', NEW + '/core_oracle_amm_matcher.so'), ('vault_migrator', VID, OLDD + '/core_percolator_vault.so', MIG), ('percolator_vault', VID, MIG, NEW + '/core_percolator_vault.so')]
    open(R + '/plan.tsv', 'w').write('#name\tprogram\told_sha\told_size\tnew_sha\tnew_size\tfile\n' + ''.join(f'{n}\t{i}\t{sha(rd(o))}\t{len(rd(o))}\t{sha(rd(w))}\t{len(rd(w))}\t{w}\n' for n, i, o, w in rows))
    for f in glob.glob(D + '/rehearsal/local/accounts/*.json'):
        j = json.load(open(f))
        if j['account']['owner'] in (VID, AMM): shutil.copy(f, R + '/acc/')
    for k in 'CS':
        shutil.copytree(R + '/acc', R + '/acc' + k)
        for v in PINS + ([STRANGER] if k == 'S' else []):
            j = json.load(open(f'{R}/acc/{PINS[0] if v == STRANGER else v}.json')); d = base64.b64decode(j['account']['data'][0]) + bytes(16); assert len(d) == 320
            if v == (PINS[0] if k == 'C' else STRANGER): d = d[:304] + struct.pack('<QQ', 3, 77)
            j['pubkey'] = v; j['account']['data'][0] = base64.b64encode(d).decode(); j['account']['lamports'] += 10**7; json.dump(j, open(f'{R}/acc{k}/{v}.json', 'w'))
    def go(k, port, new):
        progs = [x for n, i, o, w in rows if n != 'vault_migrator' for x in ('--upgradeable-program', i, (w if new else (OLDD + '/core_percolator_vault.so' if n == 'percolator_vault' else o)), auth)]
        v = validator(f'{R}/{k}', port, ['--mint', auth, '--account-dir', f'{R}/acc{k if new else ""}', *progs]); w = f'{R}/{k}.work'; os.makedirs(w + '/old'); L = f'{R}/{k}.txt'
        if new:
            for n, i, o, _ in rows:
                if n != 'percolator_vault': shutil.copy(o, f'{w}/old/{n}.so')
            todo = ['rollback-prepare']
        elif k == 'A': todo = ['prepare']
        else: todo = ['prepare', 'cutover', 'rollback-prepare']
        for t in todo:
            r = step(t, port, w, D + '/upgrade', log=L)
            if r[0]: raise SystemExit(f'base {k} {t}: {r}')
        time.sleep(8); v.send_signal(signal.SIGINT); v.wait()
    T = [threading.Thread(target=go, args=a) for a in (('A', 21000, False), ('B', 21100, False), ('C', 21200, True), ('S', 21300, True))]; [t.start() for t in T]; [t.join() for t in T]
    for k in 'ABCS': shutil.copytree(f'{R}/{k}.work', f'{R}/{k}.ok')   # fails here if one base is not complete

MIX = {'lag': .5, 'lagsec': 15, 'fail': .15, 'drop': .3, 'lost': .3, 'hang': .03}
# name: (ledger, faults, kills, script). script: list of (step, wanted rc, env); 'again' = repeat until rc 0
def cases():
    c = {}
    for led, st in (('A', 'cutover'), ('B', 'rollback')):
        one = lambda f, kills=0: (led, f, kills, [(st, 'again', {}), ('verify' if led == 'A' else 'verify-old', 0, {})])
        c[f'{st}-clean'] = one({}); c[f'{st}-lag'] = one({'lag': .6, 'lagsec': 20}); c[f'{st}-lagrude'] = one({'lag': .6, 'lagsec': 20, 'rude': 1}); c[f'{st}-lost'] = one({'lost': .8}); c[f'{st}-drop'] = one({'drop': .7}); c[f'{st}-dead90'] = one({'dropfor': 90})
        for i in range(6): c[f'{st}-mix{i}'] = one(MIX); c[f'{st}-kill{i}'] = one(MIX if i % 2 else {'lag': .4, 'lagsec': 15}, 4)
    back = [('rollback-prepare', 0, {}), ('rollback', 0, {}), ('verify-old', 0, {})]
    c['late-before'] = ('A', {'late': 0}, 0, [('cutover', 2, {}), ('=old', 0, {})]); c['late-after'] = ('A', {'late': 1}, 0, [('cutover', 2, {}), ('=old', 0, {}), *back])
    c['late-after-mix'] = ('A', {'late': 1, **MIX}, 0, [('cutover', 2, {}), ('=old', 0, {}), *[(x[0], 'again' if x[1] == 0 and x[0][0] != '=' else x[1], x[2]) for x in back]])   # like every mixed case: a stop that says run it again is run again
    STUCK = {'SOLANA': D + '/rehearsal/faults3/stuck-solana', 'WRITE_MAX': '20'}   # the CLI writes a part of a buffer and then never ends, twice
    c['write-stuck'] = ('A', {}, 0, [('cutover', 0, {}), ('verify', 0, {}), ('rollback-prepare', 0, STUCK), *back[1:]])
    c['used-seen'] = ('C', {}, 0, [('rollback', 2, {}), ('=new', 0, {}), ('verify', 0, {})]); fwd = [('=new', 0, {}), ('prepare', 0, {}), ('cutover', 0, {}), ('verify', 0, {})]
    c['used-late'] = ('C', {'mask': 'mig'}, 0, [('rollback', 2, {}), *fwd]); c['used-onchain'] = ('C', {'mask': 'tx'}, 0, [('rollback', 2, {}), *fwd])
    c['stranger-no'] = ('S', {}, 0, [('rollback', 2, {}), ('=new', 0, {})]); Y = {'LEAVE_USED': 'yes'}; c['stranger-leave'] = ('S', {}, 0, [('rollback', 0, Y), ('verify-old', 0, Y), ('=old', 0, {}), ('prepare', 0, {}), ('cutover', 0, {}), ('verify', 0, {})])
    # upgrade.sh alone is stopped (what it started lives on) and the operator turns round at once: the way back to the old programs, or on to the new ones
    for led, st, op, end in (('D', 'cutover', 'rollback', 'old'), ('E', 'rollback', 'cutover', 'new')):
        prep, ver = ('rollback-prepare', 'verify-old') if end == 'old' else ('prepare', 'verify')
        turn = [(st, 'cut', {}), (op, 'again', {'PREP': prep}), (ver, 0, {}), ('=' + end, 0, {})]
        for how in ('TERM', 'KILL'):
            for h in ('blockhash', 'send'): c[f'turn-{st}-{how}-{h}'] = (led, {'single': how, 'hold': h}, 0, turn)
        for i in range(8): c[f'turn-{st}-mix{i}'] = (led, {'single': ('TERM', 'KILL')[i % 2], **({'hang': .3, 'lag': .3, 'lagsec': 8} if i < 4 else MIX)}, 1, turn)
    # a buffer for the way back is missing: refused before anything is replaced
    c['nobuffer'] = ('B', {}, 0, [('rollback', 2, {'NOKEY': 'rb-oracle_amm_matcher'}), ('=new', 0, {}), ('verify', 0, {})])
    # a buffer for the cutover is missing, the migrator's or a program's: refused before anything is replaced; prepare writes it again
    for n in ('vault_migrator', 'percolator'): c['cut-no-' + n] = ('A', {}, 0, [('cutover', 2, {'NOKEY': n}), ('=old', 0, {}), ('verify-old', 0, {}), ('prepare', 0, {}), ('cutover', 0, {}), ('verify', 0, {})])
    # the old vault program over long vaults, however that came about: the documented steps repair it
    c['repair'] = ('F', {}, 0, [('=old', 0, {}), ('rollback', 0, {}), ('verify-old', 0, {}), ('=old', 0, {})])
    # a rollback is stopped with the migrator live, and one of our vaults has an exit of the NEW program that nobody saw before: only forward is left, and cutover gets there
    c['cut-new-exit'] = ('C', {'mask': 'tx'}, 0, [('rollback', 'cut', {'STOPMIG': '1'}), ('=mig', 0, {}), ('cutover', 2, {'UNMASK': '1'}), ('prepare', 0, {}), ('cutover', 0, {}), ('verify', 0, {}), ('=new', 0, {})])
    # back with LEAVE_USED=yes, then a step without it: refused, nothing is replaced (the repair of a stuck chain must not start here)
    c['stranger-forgot'] = ('S', {}, 0, [('rollback', 0, Y), ('verify-old', 2, {}), ('rollback-prepare', 0, {}), ('rollback', 2, {}), ('=old', 0, {}), ('verify-old', 0, Y)])
    # a saved old program is cut short (a kill or a full disk): prepare saves it again, so there is a way back
    c['old-elf-cut'] = ('A', {}, 0, [('prepare', 0, {'CUT': 'percolator'}), ('cutover', 0, {}), ('verify', 0, {}), *back])
    return c
def run(name, slot, scripts, keep):
    led, f, kills, todo = cases()[name]; port = int(os.environ.get('PORT0', 22000)) + slot * 100; w = f"{R}/w{os.environ.get('RUN_TAG', '')}-{name}"; shutil.rmtree(w, ignore_errors=True); os.makedirs(w); t0 = time.time()
    subprocess.run(['cp', '-Rc', f'{R}/{led}', w + '/ledger'], check=True); subprocess.run(['cp', '-Rc', f'{R}/{led}.work', w + '/work'], check=True)
    v = validator(w + '/ledger', port); VAL.append(v); seed = int(hashlib.sha256(name.encode()).hexdigest()[:8], 16); px = Proxy(port + 50, port, f, seed); j = Judge(port); first = live(port)[1]; j.start(); rng = random.Random(seed); why = []; tries = 0
    def pg(pid): px.pg = pid
    try:
        for s, want, env in todo:
            if s[0] == '=':
                k, _ = live(port)
                if k != s[1:]: why.append(f'{k} program live, wanted {s[1:]}')
                continue
            if env.get('NOKEY'): os.remove(f"{w}/work/keys/{env['NOKEY']}.json")
            if env.get('CUT'): os.truncate(f"{w}/work/old/{env['CUT']}.so", 50000)
            if env.get('UNMASK'): px.mask = None; px.f['late'] = 0
            if env.get('STOPMIG'):
                def watch():
                    while live(port)[0] != 'mig': time.sleep(.1)
                    os.killpg(px.pg, signal.SIGKILL)
                threading.Thread(target=watch, daemon=True).start()
            for t in range(kills + 8):
                tries += 1; px.kill_at = px.n + rng.randint(3, 160 if want == 'cut' else 70) if kills and t < kills and (want == 'cut' or want == 'again' and not f.get('single')) else None; rc, last = step(s, port + 50, w + '/work', scripts, env, pg, w + '/out.txt')
                if want != 'again' or rc == 0: break
                if env.get('PREP') and ('prepare' in last or 'is there' in last): step(env['PREP'], port + 50, w + '/work', scripts, {}, pg, w + '/out.txt')
            if want == 'cut': continue
            if rc != (0 if want == 'again' else want): why.append(f'{s}: rc {rc}, wanted {want}: {last[:150]}'); break
        time.sleep(1); now = live(port)[1]
        if any(a[:304] != b[:304] for a, b in zip(first, now)): why.append('vault bytes 0..304 changed')
    finally: j.stop = True; j.join(5); v.send_signal(signal.SIGINT); v.wait(); px.srv.shutdown(); px.srv.server_close()
    if f.get('hold') and not px.log.get('held'): why.append('nothing was held, the case tests nothing')
    if j.bad and led != 'F': why.append(f'WRONG SIZE SEEN {len(j.bad)}x: {j.bad[0]}')
    print(f"{'FAIL' if why else 'PASS'} {name} [{time.time() - t0:.0f}s, {tries} runs, {j.looks} looks] {' > '.join(j.states)} faults {px.log} {'; '.join(why)}", flush=True)
    if not keep and not why: shutil.rmtree(w + '/ledger', ignore_errors=True)
    return not why
if __name__ == '__main__':
    a = sys.argv[1:]; par = 4; scripts = SCRIPTS
    if '--par' in a: i = a.index('--par'); par = int(a[i + 1]); del a[i:i + 2]
    if '--script' in a: i = a.index('--script'); scripts = os.path.abspath(a[i + 1]); del a[i:i + 2]
    if '--more' in a: a.remove('--more'); more(); print('ledgers D, E, F ready', flush=True)
    if '--base' in a: a.remove('--base'); base(); print('base ledgers ready', flush=True)
    names = a or list(cases()); Q = iter(names); L = threading.Lock(); res = {}
    def work(slot):
        while True:
            with L: n = next(Q, None)
            if n is None: return
            try: res[n] = run(n, slot, scripts, False)
            except BaseException as e: res[n] = False; print(f'FAIL {n} harness: {e!r}', flush=True)
    T = [threading.Thread(target=work, args=(i,)) for i in range(par)]; [t.start() for t in T]; [t.join() for t in T]
    [v.kill() for v in VAL if v.poll() is None]; bad = [n for n in names if not res.get(n)]; print(f'{len(names) - len(bad)} pass, {len(bad)} fail {bad}'); sys.exit(1 if bad else 0)
