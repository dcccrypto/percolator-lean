# relay-mutants.py DIR OUT [relay] : one mistake at a time in posts.mjs against posts.test.mjs (no process), or with `relay` in relay.mjs against relay.test.mjs
import os,re,shutil,subprocess,sys,tempfile
from concurrent.futures import ThreadPoolExecutor
D,OUT=sys.argv[1],sys.argv[2]; F="relay" if sys.argv[3:]==["relay"] else "posts"; src=open(f"{D}/{F}.mjs").read()
M=[("no turns by seat","return a !== b ? a < b : x.born < y.born;","return x.born < y.born;"),
("closes not first","if (x.close !== y.close) return x.close;",""),
("repeats without a reserve","if (again && this.room > RESERVE)","if (again)"),
("repeat after confirmed","return !x.over && t - x.wanted < WANTED","return t - x.wanted < WANTED"),
("stale first posts go out","if (t - x.born > STALE && !x.second)","if (false)"),
("no bound on unanswered calls","if (this.owed.size >= OWED) { if (t - this.probed < PROBE) return; }",""),
("lost ones not first","if (lost) return go(lost, \"lost\");",""),
("reads wait for all posts","(first ? this.turn % 4 === 3 : !lost","(first ? false : !lost"),
("reads before what is lost",": !lost || this.turn % 2 === 1 ||",": true ||"),
("a slow node gets what is lost first"," || this.owed.size >= OWED / 2)",")"),
("an order that is over makes the next one a second","mine(y) && this.alive(y, t)","mine(y)"),
("an old answer is news","else if (at - x.last > 800)","else if (this.now() - x.last > 800)"),
("a refused order stays an old one","if (err) v.forEach((x) => this.refused(x));",""),
("a try that waits stays a second one","v[0].second = false; v[0].born = t;",""),
("a try that waits is as old as it came","v[0].born = t;","v[0].born = v[0].came;"),
("second fill counts as first","second: !!old","second: false"),
("past its slots"," && !(this.slot && x.slot && this.slot > x.slot + LIFE)",""),
("asks before it is overdue","t - x.last >= OVERDUE","t - x.last >= 100"),
("asks without a pause","if (t - this.asked < ASK) return [];",""),
("lost once, forgotten after a post","x.lost = !!x.missing;","x.lost = false;"),
("lost although the node knows it","if (s) x.lost = x.missing = false;","if (s) x.lost = true;"),
("lost ones not faster with room","this.room <= RESERVE ? EVERY : SOON","true ? EVERY : SOON"),
("lost ones fast without room","this.room <= RESERVE ? EVERY : SOON","false ? EVERY : SOON"),
("kept under its name","x = this.fills.get(id.raw); if (x)","x = this.named(id.sig)[0]; if (x)"),
("no signature looked at","if (!signed(id))","if (false)"),
("only the first signature looked at","return by.every(","return by.slice(0, 1).every("),
("a stranger's order is the order","y.order === id.order && mine(y)","y.order === id.order"),
("a third signer's try is a first","const mine = (y) => y.by.some(","const mine = (y) => y.by.every("),
("a stranger's post takes the seat's turn","let n = 0; for (const k of by) {","let n = 0; for (const k of [...this.seats.keys()].filter((q) => q.startsWith(seat)).map((q) => q.slice(seat.length))) {"),
("the word ends one of the two only","for (const x of v) x.over = true;","v[0].over = true;"),
("kept as it was written","raw: b.toString(\"base64\"), by","raw: String(raw), by"),
("reads in a queue",">= +this.reads[k].first","> +this.reads[k].first"),
("a read that a close waits for is like any other","+x.first >= +this.reads[k].first","(x.first === 2) >= (this.reads[k].first === 2)"),
("the question for all is like any other","+x.first >= +this.reads[k].first","!!x.first >= !!this.reads[k].first"),
("names are kept for ever","else this.names.delete(x.sig);","")]
if F=="relay": M=[("a confirmed read from what is kept",'o?.commitment === "processed" && o.minContextSlot','o?.minContextSlot'),
("the slot wanted is not looked at","&& o.minContextSlot === undefined;",";"),
("what is kept says the newest slot","slot: hashSlot }) , ctx","") if False else ("what is kept says the newest slot","const ctx = (slot) => ({ apiVersion: \"2.0.0\", slot })","const ctx = () => ({ apiVersion: \"2.0.0\", slot: hashSlot })"),
("a newest hash given out as final",'(newest(q.params?.[0]) || (q.params?.[0]?.commitment === "confirmed" && q.params[0].minContextSlot === undefined)) && sureHash',"sureHash") if False else ("a newest hash given out as final",'if (q.method === "getLatestBlockhash" && newest(q.params?.[0]) && hash','if (q.method === "getLatestBlockhash" && hash'),
("made-up names go into the shared question","sound(q.params[0], 64); const v","const v"),
("made-up accounts go into the shared question","sound([q.params[0]], 32); const k =","const k ="),
("more than 100 accounts in one question","if (!g || g.keys.length >= 100","if (!g || g.keys.length >= 1e9"),
("a name that the node has forgotten is no transaction","posts.names.has(q.params[0]) && !(","!("),
("nobody hears that a close waits",'r.headers["x-first"] === "1"',"false"),
("a slot that is no longer told ages the fills","posts.slot = now() - hashAt < 1000 ? hashSlot : 0;","posts.slot = hashSlot;"),
("what was heard before is forgotten","if (h) posts.confirmed(sig, h.err);",""),
("a read that waited too long is asked for again","await turn(first); /*","try { await turn(first); } catch { await turn(first); } /*"),
("a read that failed is waited for","return Promise.race([news,","return Promise.any([news,"),
("a wrong signature is passed on","if (sig === null) throw new Error(\"a signature is wrong\");","")]
def one(m):
    n,a,b=m; c=src.count(a)
    if c!=1: return f"NOT PUT IN  {n}: {c} places"
    with tempfile.TemporaryDirectory() as t:
        [shutil.copy(f"{D}/{f}",t) for f in ("posts.mjs","relay.mjs","posts.test.mjs","relay.test.mjs","test-tx.mjs")]; open(f"{t}/{F}.mjs","w").write(src.replace(a,b)); os.symlink(os.path.realpath(D+"/../node_modules"),t+"/node_modules")
        r=subprocess.run(["node","--test","--test-timeout=180000",f"{F}.test.mjs"],cwd=t,capture_output=True,text=True)
    red=sorted({re.sub(r"^(✖|not ok \\d+ -) | \\([\\d.]+ms\\)$","",l) for l in r.stdout.splitlines() if re.match(r"✖ |not ok",l) and "failing tests" not in l and ".test.mjs" not in l}) # (a file that was cut off is no row)
    return f"{'caught ' if red else 'LIVES  '} {n}: {len(red)} red; {(red or [''])[0][:110]}"
with ThreadPoolExecutor(2 if F=="relay" else 4) as x: v=list(x.map(one,M))
open(OUT,"w").write("\n".join(v)+"\n"); print("\n".join(v))
