"""srv-mutants.py [name ...]: the order servers with one rule taken out each time, against the scenes that must turn red. Four at a time."""
import os,re,shutil,subprocess,sys,concurrent.futures as cf
C=os.path.abspath(os.environ["COMP"])+"/"; O=os.path.abspath(os.environ["OUT"])+"/"; os.makedirs(O,exist_ok=True); src=open(C+"orders-server/server.ts").read(); rul=open(C+"orders-server/rules.ts").read(); GW=os.environ["GW"]
# the rule for slots (28 Dec) comes first: a fifth word "rules" means the change is in rules.ts; "unit" is e2e/orders-server-unit.ts with its random test
M=[("one-source-is-enough","let y = all[1];","let y = all[0];","unit,node-line-in-use-goes-ahead","rules"),
("all-three-needed","let y = all[1];","let y = all[2];","unit","rules"),
("a-thousand-at-most","most = 5000n","most = 1000n","unit,node-line-far-behind","rules"),
("time-adds-to-the-slot","this.slot = y; this.at = now; return true;","this.slot = y + 3n; this.at = now; return true;","unit","rules"),
("a-slot-may-go-back","y <= this.slot ||","y === this.slot ||","unit","rules"),
("of-two-the-line-is-right",": near || this.pace(l)) y = l;",": true) y = l;","unit,node-line-and-http-differ","rules"),
("alone-it-contradicts-itself","!this.slot || n < 2 ? \"\" :","!this.slot ? \"\" :","unit,node-line-with-http-alone","rules"),
("alone-it-is-well","return !how && !!this.slot && n > 1;","return !how && !!this.slot;","unit","rules"),
("an-old-answer-is-a-new-one","y + (w === \"http\" ? since(now - this.httpAt, 11) : 0n)","y","unit,node-line-with-http-alone","rules"),
("one-good-word-saves-it","o.ms - Math.min(1000, ms)","0","unit","rules"),
("bad-time-a-second-at-most","how ? o.ms + ms","how ? o.ms + Math.min(1000, ms)","unit","rules"),
("ahead-is-fine","&& !(alone && this.pace(x)) ? \"ahead\"","&& !(alone && this.pace(x)) ? \"\"","unit","rules"),
("behind-is-fine",": x + 5n <= this.slot) ? \"behind\"",": x + 5n <= this.slot) ? \"\"","unit,node-line-lags","rules"),
("lags-by-twenty",": x + 5n <= this.slot)",": x + 20n <= this.slot)","unit,node-line-lags","rules"),
("its-old-word-counts","forget(who: string) { this.words.delete(who); }","forget(who: string) { }","unit,node-line-is-not-its-own-witness","rules"),
("the-next-line-is-off-too","this.line = line; this.off = { ms: 0, at: 0, how: \"\" };","this.line = line;","unit","rules"),
("the-lower-of-two","if (l !== undefined && l > y) {","if (false) {","unit,node-http-late","rules"),
("no-pace-with-http-alone",": near || this.pace(l)) y = l;",": near) y = l;","unit,node-http-late","rules"),
("near-is-enough","near && (!this.sure || this.pace(l))","near","unit","rules"),
("a-silent-one-pulls-back","(!s || y > s.x + since(now - s.at, 6))","true","unit","rules"),
("later-is-pace","if (who === this.line) this.lineAt = now;","this.lineAt = now;","unit","rules"),
("a-start-with-two-waits-for-ever","{ /* a start with two sources that differ by some slots: nobody can tell, and the line is what there is */ this.sure = { x, at: now }; this.stray.clear(); o.ms = 0; }","{ }","unit","rules"),
("a-start-with-any-two","&& x < h + 40n && x + 40n > h)",")","unit","rules"),
("the-only-line-leaves-soon","x + 10n <= h && !this.pace(x, true)","x + 5n <= h","unit","rules"),
("http-only-by-the-clock","% 2 === 0 || slots.waits()) askTip();","% 2 === 0) askTip();","ahead,node-line-with-http-alone"),
("http-asked-for-ever",["if (Math.round(Date.now() / 1000) % 2 === 0 || slots.waits()) askTip(); ticks(); }, 1005 - (Date.now() % 1000))","if (asking) return; asking = true;"],["askTip(); ticks(); }, 200)","asking = true;"],"node-line-with-http-alone"),
("asked-in-the-same-words",["Number(slot) + 2) - (silent % 8)) : silent % 8;"],["Number(slot) + 2)) : 0;"],"node-line-with-http-alone"),
("waits-for-any-slot-the-line-says","if (wild(said)) return false;","","node-line-says-one-wrong-slot"),
("last-word-by-a-wild-slot","BigInt(at) > s.o.lastSlot && !wild(at) &&","BigInt(at) > s.o.lastSlot &&","node-line-says-one-wrong-slot"),
("late-is-stuck","if (stuckAt && got.context.slot > readTo) { readTo = got.context.slot; stuckAt = now(); }","","node-line-nothing-can-be-read"),
("no-limit-for-the-hash","await Promise.race([conn.getLatestBlockhash(\"processed\"), sleep(2000).then(() => null)])","await conn.getLatestBlockhash(\"processed\")","node-line-a-question-hangs"),
("wild-news-of-a-new-seat",["if (wild(c.slot)) return;","e = e_ && !wild(e_.at) ? e_ : undefined"],["","e = e_"],"node-line-says-one-wrong-slot"),
("the-line-alone-refuses","if (!err || j.fell.has(sig)) return landed(sig, err, logs);","return landed(sig, err, logs);","node-line-says-refused"),
("reads-again-for-ever","else if (stuckAt && missed && now() - stuckAt > 15_000)","else if (false)","node-line-nothing-can-be-read"),
("a-wild-slot-counts","const wild = (s: number) => s > Number(slot) + 20 + Math.max(0, now() - slotAt) / 100","const wild = (s: number) => false","node-line-says-one-wrong-slot"),
("no-second-line","const next = all[skip % (all.length || 1)];","const next = undefined as any;","node-line-without-http"),
("one-address-counts-twice",["filter((x) => x !== saysIt)","heard(next, x)"],["filter(() => true)","heard(\"b\", x)"],"node-line-and-http-differ"),
("second-line-stays-with-a-dead-one","if (to && to !== saysIt) skip++;","","node-line-without-http"),
("wrong-line-is-kept","const how = slots.wrong(); if (how)","const how = slots.wrong(); if (false)","node-line-lags,node-line-swings,node-line-and-http-differ"),
("silent-http-counts-on","silent++; slots.forget(\"http\");","silent++;","node-line-http-was-ahead-once"),
("not-there-yet-is-no-word","-32016 ? min - 1 : 0","-32016 ? tip : 0","node-line-http-was-ahead-once"),
("line-that-is-off-counts-as-good","if (slots.with(BigInt(s.slot) - 1n, now()) && goodLine","slots.with(BigInt(s.slot) - 1n, now()); if (goodLine","node-line-and-http-differ"),
("silence-is-fine","if (now() - Math.max(wsUp || lineAt, newsAt) > ms) drop(`no slot for ${ms / 1000} s`); else if","if","node-line-falls-silent"),
("first-account-decides","from ? BigInt(got.context.slot) >= from : !older(got.context.slot, acc.get(ks[0].toBase58())?.at ?? 0);","got.context.slot >= (acc.get(ks[0].toBase58())?.at ?? 0) && BigInt(got.context.slot) >= from;","node-busy-pool"),
("signs-after-the-end","sign = () => { if (blind()) throw new Error(\"sign: no news from the chain\");","sign = () => {","node-goes-while-it-signs"),
("old-news-undo-lost","!older(Math.max(got.context.slot - 1, e?.at ?? 0), LOST[place(id)])","(e || got.context.slot > LOST[place(id)])","node-flood"),
("polite-end","code: e.code === 1000 ? 1006 : e.code","code: e.code","node-closes"),
("no-line-is-fine",["  w.on(\"error\", () => {}); // (an end always follows)","if (now() - goneAt > QUIET_MS) { goneAt = 0; log(\"no line for 10 s: a new one\"); afresh(); } return; }"],["  w.on(\"error\", () => {}); w.reconnect = false;","return; }"],"node-closes"),
("one-limit-for-all","const p = place(k); if (!older(e.at, LOST[p])) LOST[p] = e.at;","toldFrom = Math.max(toldFrom, e.at + 1);","node-flood"),
("lost-news-is-none"," && !older(Math.max(got.context.slot - 1, e?.at ?? 0), LOST[place(id)])) { if (!fits",") { if (!fits","node-flood"),
("refusals-are-fine","if (n >= 3) drop(`it refuses ${m}`);","","node-turns,node-start"),
("signs-before-reading","const blind = () => missed ||","const blind = () =>","node-reads-first"),
("reads-nothing-again","const done = !k.length || (await fresh(k, from));","const done = true;","node-news-missed,node-closed-seat"),
("signs-without-slots","const blind = () => missed || now() - slotAt > QUIET_MS;","const blind = () => false;","node-none,node-reads-first"),
("forgets-what-can-land","remember(seen + ord.FRESH_SLOTS); ","","node-start-behind"),
("one-slot-too-few","remember(seen + ord.FRESH_SLOTS); ","remember(seen + ord.FRESH_SLOTS - 1n); ","forgets,node-start-behind"),
("file-is-not-used","return answered > slot + START ? answered : slot + START;","return slot + START;","forgets,node-start-behind"),
("other-chain-too-near","OTHER_CHAIN = 10_000n","OTHER_CHAIN = 1_000n","node-start-behind"),
("closed-stays","if (y.keep || inUse(y)) return;","return;","node-closed-seat,node-untold"),
("closed-although-it-is-open","if (y.keep || inUse(y)) return;","if (y.keep) return;","node-http-wrong-accounts"),
("said-once-is-enough","if (now() - y.gone < GONE_MS) return;","","node-http-wrong-accounts"),
("the-round-puts-it-in",["if (round) { if (!y.a.data.equals(a.data)) round(y); } else if (!from || !y.was.has(stateOf(a)))"],["if (round && !y.a.data.equals(a.data)) round(y); if (!from || !y.was.has(stateOf(a)))"],"node-http-wrong-accounts"),
("an-old-state-is-news","(!from || !y.was.has(stateOf(a)))","(true)","node-http-wrong-accounts"),
("http-knows-best","if (!o || next! > o.seq) return log(","if (true) return log(","node-http-says-filled"),
("the-line-knows-the-seat","next = ord.seatFields(rc, got.value as any).seq; else","next = seqNow(o.seat); else","three:node-line-refused-and-an-old-seat"),
("http-names-any-slot","end = o ? Math.min(x.slot, Number(f ? f.seen + ord.FRESH_SLOTS : o.lastSlot) + 1) : 0","end = o ? x.slot : 0","node-http-says-filled-later"),
("no-seat-no-end","else if (slot > (f ? f.seen + ord.FRESH_SLOTS : o.lastSlot)) next = seqNow(o.seat); else await sleep(200);","else if (slot > o.lastSlot) next = o.seq + 1n; else await sleep(200);","node-http-says-filled-later"),
("asked-until-its-own-slot",["(j.s?.o.lastSlot ?? 0n) + 6n &&","f.seen + ord.FRESH_SLOTS + 6n)"],["(j.s?.o.lastSlot ?? 0n) &&","f.seen + ord.FRESH_SLOTS)"],"node-line-creeps-and-says-refused"),
("thirty-behind-is-none","LOST[place(id)])) { if (!fits","LOST[place(id)]) && at + 30 >= Number(slot)) { if (!fits","node-old-answer"),
("put-aside-and-forgotten","break; setAside(id, e); }","break; early.delete(id); }","node-old-answer"),
("ends-itself","setInterval(() => { if (blind()) log(","setInterval(() => { if (now() - slotAt > 120_000) process.exit(1); if (blind()) log(","node-none"),
("first-address-only","make(from, o), add","make(wsAddr[0], o), add","node-turns"),
("one-for-each-account","acc.set(id, { a, at, gone: 0,","conn.onAccountChange(k, () => {}, \"processed\"); acc.set(id, { a, at, gone: 0,","node-250"),
("waits-for-ever","if (now() - openAt > (mute < wsAddr.length ? QUIET_MS / 2 : QUIET_MS)) {","if (false) {","node-turns,node-start"),
("ten-seconds-for-each-address","(mute < wsAddr.length ? QUIET_MS / 2 : QUIET_MS)","QUIET_MS","node-start"),
("only-an-answer-within-a-second","conn.getSignatureStatuses([sig]).then((y) => { x ??= y.value[0]; })","const q = now(); conn.getSignatureStatuses([sig]).then((y) => { if (now() - q < 1000) x ??= y.value[0]; })","node-line-refused-http-apart"),
("tells-nobody-of-the-refusal","tellAll({ t: \"fell\", id, sig });","","node-line-refused-http-apart"),
("the-word-of-one-server-is-enough","(j.agreed ??= new Set()).add(sig); }","{ (j.agreed ??= new Set()).add(sig); landed(sig, { InstructionError: [0, { Custom: 1042 }] }, []); } }","node-line-a-server-says-refused"),
("signs-while-no-slot-comes","while (waits() && now() - slotAt > 2000) await sleep(50);","","node-no-slot-no-fill"),
("four-slots-at-once","s.x + 2n + since(","s.x + 4n + since(","unit,node-line-in-use-goes-ahead","rules"),
("one-quick-word-is-off-the-pace","STRAY_MS = 2000","STRAY_MS = 0","unit","rules"),
("no-round","if (blind()) return; let ks","return; let ks","node-untold"),
("old-news-count","if (older(c.slot, y.at)) return; /* (older than what was read) */","","node-told-before"),
("strangers-are-kept","const id = accountId.toBase58(), y = acc.get(id); if (!y) {","const id = accountId.toBase58(), y = acc.get(id); if (!y) { acc.set(id, { a: a as any, at: c.slot, gone: 0, was: new Set(), kind: FOLIO, used: now(), keep: false, wake: new Set() });","node-strangers"),
("reads-before-it-listens","while (missed || !taken() || !begin()) {","while (missed || !begin()) {","node-meanwhile"),
("forgotten-with-its-news","if (at + 100 >= Number(slot)) {","if (false) {","node-told-before"),
("news-before-lost","early.delete(id); early.set(id, { a, at: c.slot }); if (early","if (loading.has(id)) early.set(id, { a, at: c.slot }); if (early","node-told-before"),
("news-while-reading-lost","early.delete(id); early.set(id, { a, at: c.slot }); if (early","if (early","node-meanwhile"),
("led-while-asking",["j.sent === name && !doubt(id) && held(id)","!held(id) || doubt(id)) return; if (blind()"],["j.sent === name && held(id)","!held(id)) return; if (blind()"],"three:node-line-refused-and-not-again"),
("signed-while-asking","!held(x.id) || doubt(x.id)","!held(x.id)","three:node-line-refused-and-not-again"),
("the-next-one-does-not-wait","await settled(id); await stateReady","await stateReady","node-line-refused-one-hears-first"),
("no-word-after-its-refusal","if (!again && y &&","if (false && y &&","node-line-refused-one-hears-first"),
("second-does-not-wait-for-the-word","while (up().some((i) => i !== from && !j!.word.has(i)) && now() < j!.passed + WORD_MS && !j!.over) await sleep(5);","","node-line-two-orders-one-number"),
("noted-for-the-first-signature-only","[j, ...twins(j)].some((y) => [...y.against]","[j].some((y) => [...y.against]","two-orders-each-signed-twice"),
("one-more-at-the-very-end","const AGAIN_LEFT = 4n","const AGAIN_LEFT = LEFT","slow-chain"),
# with the word `fell` between the servers (round 6) four rules of round 5 are the second of two: so each is taken out together with it, and it alone. The two after them likewise with `LOST` and with the read before an order
("no-word-between-servers","tellAll({ t: \"fell\", id, sig });","","node-line-refused-http-apart"),
("led-while-asking+no-word",["tellAll({ t: \"fell\", id, sig });","j.sent === name && !doubt(id) && held(id)","!held(id) || doubt(id)) return; if (blind()"],["","j.sent === name && held(id)","!held(id)) return; if (blind()"],"three:node-line-refused-and-not-again"),
("signed-while-asking+no-word",["tellAll({ t: \"fell\", id, sig });","!held(x.id) || doubt(x.id)"],["","!held(x.id)"],"three:node-line-refused-and-not-again"),
("the-next-one-does-not-wait+no-word",["tellAll({ t: \"fell\", id, sig });","await settled(id); await stateReady"],["","await stateReady"],"node-line-refused-one-hears-first"),
("no-word-after-its-refusal+no-word",["tellAll({ t: \"fell\", id, sig });","if (!again && y &&"],["","if (false && y &&"],"node-line-refused-one-hears-first"),
("forgotten-with-its-news+nothing-lost",["if (at + 100 >= Number(slot)) {","if (!older(e.at, LOST[p])) LOST[p] = e.at;"],["if (false) {",""],"node-told-before")]
pick=[m for m in M if len(sys.argv)<2 or m[0] in sys.argv[1:]]; I,N=map(int,os.environ.get("SHARD","0/1").split("/")); pick=pick[I::N]
def one(m):
    n,a,b,only=m[:4]; inr=len(m)>4; a,b=([a],[b]) if isinstance(a,str) else (a,b); new=rul if inr else src; c=min(new.count(x) for x in a)
    for x,y in zip(a,b): new=new.replace(x,y)
    if c!=1: return n,None,f"NOT FOUND {c}"
    d=C+f"orders-server-mut-{n}/"; os.makedirs(d,exist_ok=True); shutil.copy(C+"orders-server/pays.ts",d); open(d+"rules.ts","w").write(new if inr else rul); open(d+"server.ts","w").write(src if inr else new); f=[]
    parts=only.split(",")
    if "unit" in parts:
        parts.remove("unit"); u=C+f"e2e/.unit-mut-{n}.ts"; t0=open(C+"e2e/orders-server-unit.ts").read(); assert "../orders-server/rules" in t0; open(u,"w").write(t0.replace("../orders-server/rules",f"../orders-server-mut-{n}/rules")); t=subprocess.run(["perl","-e","alarm 300; exec @ARGV","node_modules/.bin/tsx",u],cwd=C,stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout.decode(errors="replace"); os.remove(u); open(O+n+".unit.txt","w").write(t[:2_000_000]); f=["unit:"+x for x in re.findall(r"^FAIL (\S+)",t,re.M)]
        if f or not parts: return n,bool(f),", ".join(x.rstrip(":") for x in f)[:900] or t.strip().split("\n")[-1][:120]
    only=",".join(parts)
    three=only.startswith("three:"); only=only.replace("three:",""); e=dict(os.environ,GW=GW,NONE_MS="165000",**({"THREE":"1"} if three else {})); p=subprocess.run(["perl","-e","alarm 420; exec @ARGV","e2e/rw/run.sh","orders-servers"],cwd=C,env=dict(e,ONLY=only,SERVER=f"orders-server-mut-{n}/server.ts"),stdout=subprocess.PIPE,stderr=subprocess.STDOUT); t=p.stdout.decode(errors="replace"); open(O+n+".txt","w").write(t[:2_000_000])
    f+=re.findall(r"^FAIL (\S+)",t,re.M); return n,bool(f),", ".join(x.rstrip(":") for x in f)[:900] or t.strip().split("\n")[-1][:120]
live=[]
with cf.ThreadPoolExecutor(int(os.environ.get("JOBS","2"))) as ex:
    for n,red,w in ex.map(one,pick):
        print("KILLED" if red else "SURVIVED",n,"by" if red else "",w,flush=True); red or live.append(n)
print(len(pick)-len(live),"of",len(pick),"red",live)
