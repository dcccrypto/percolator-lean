# server-mutants.py NAME : orders-server with one mistake put in, as orders-server-mut. Prints the scenes that have to see it
import shutil,sys
M={
 "done-at-processed":("if (sure) final(id, j, sig, logs); else say(","if (sure || !sure) final(id, j, sig, logs); else say(","sure,dropped"),
 "dead-line-not-asked":("now() - j.seen!.at > SURE_MS","now() - j.seen!.at > 1e9","sure"),
 "old-read-says-nothing-filled":("BigInt(got.context.slot) > o.lastSlot && !!a","!!a","sure"),
 "closed-seat-costs-nothing":("if (shut) return true;","if (shut) return false;","shut-moved,shut-later"),
 "closed-seat-is-kept":(" return forget(ks[i].toBase58(), y);"," y.gone = 1;","closed-costs"),
 "judged-after-one-word":("if (x?.gone) { if (n > 3) return false; await sleep(1100); continue; }","","shut-moved"),
 "a-refusal-is-judged-twice":(" || (err && j.fell.has(sig))","","stale-once"),
 "another-portfolio-is-nothing":("if (!y.portfolio.equals(s.portfolio)) return true;","","shut-again"),
 "one-wrong-word-is-enough":("if (x?.gone) { if (n > 3)","if (x?.gone) return true; if (x?.gone) { if (n > 3)","lost-marks"),
 "early-news-is-kept-five-seconds":(" && !loading.has(id)) recent.delete(id)",") recent.delete(id)","sure"),
 "early-news-is-thrown-away":("recent.set(id, { a, slot: c.slot, t: now() }); return; }","return; }","sure"),
 "last-word-from-the-cache":('{ commitment: "confirmed", dataSlice: { offset: 0, length: ord.SEAT_SIZE + 1 } }','"confirmed"',"fork"),
}
if __name__=="__main__":
    a,b,only=M[sys.argv[1]]; shutil.copytree("orders-server","orders-server-mut"); p="orders-server-mut/server.ts"; s=open(p).read()
    if s.count(a)!=1: sys.exit(f"{sys.argv[1]}: {s.count(a)} places")
    open(p,"w").write(s.replace(a,b)); print(only)
