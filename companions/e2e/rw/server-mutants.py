# server-mutants.py NAME : orders-server with one mistake put in, as orders-server-mut. Prints the scenes that have to see it
import shutil,sys
M={
 "done-at-processed":("if (sure) final(id, j, sig, logs); else say(","if (sure || !sure) final(id, j, sig, logs); else say(","sure,dropped"),
 "dead-line-not-asked":("now() - j.seen!.at > SURE_MS","now() - j.seen!.at > 1e9","sure"),
 "old-read-says-nothing-filled":("BigInt(got.context.slot) > o.lastSlot && !!a","!!a","sure"),
 "closed-seat-costs-nothing":("(x.gone ?? 0) > 1) return true","(x.gone ?? 0) > 99) return true","leave,shut-later,shut"),
 "one-wrong-word-is-enough":("(x.gone ?? 0) > 1) return true","(x.gone ?? 0) > 0) return true","sure,leave,shut"),
 "early-news-is-thrown-away":("recent.set(id, { a, slot: c.slot, t: now() }); return; }","return; }","sure,hello,reads,no-news,forgotten,late-news"),
}
a,b,only=M[sys.argv[1]]; shutil.copytree("orders-server","orders-server-mut"); p="orders-server-mut/server.ts"; s=open(p).read()
if s.count(a)!=1: sys.exit(f"{sys.argv[1]}: {s.count(a)} places")
open(p,"w").write(s.replace(a,b)); print(only)
