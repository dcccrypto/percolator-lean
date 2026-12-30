#!/usr/bin/env python3
"""entrance-breaks.py [unit | pays]: the rows of the entrance (orders-entrance.ts, orders-pays.ts, the scenes `entrance`, `free-orders`, `held-closes`, `node-cuts` and `hash-hangs` of orders-servers.ts), green on the source, and each of the breaks below red in the row that is named. `unit`: only what needs no ELF (see run.sh); `pays`: without the scenes."""
import os, shutil, subprocess, sys
C = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); os.chdir(C)
UNIT = [  # name, what it was, what it is, the row that must fail
 ("no-rate", 'this.has("", burst, rate, now)', 'this.has("", burst, 999, now)', "50 openings a second for a minute"),
 ("closes-have-no-part-of-the-rate", "all < 1 + (closes ? 0 : kept)", "all < 1", "openings at once: five"),
 ("no-number", "n >= most - (closes ? 0 : keptMost) || ", "", "nothing ends: 16 openings"),
 ("closes-have-no-places", "n >= most - (closes ? 0 : keptMost)", "n >= most", "nothing ends: 16 openings"),
 ("open-calls-do-not-count", " || air >= this.o.air[c]", "", "150 calls without an answer"),
 ("open-calls-stop-closes-too", "air >= this.o.air[c]", "air >= this.o.air[0]", "a close still"),
 ("no-measure-for-a-wallet", "wallet: [[3, 1], [6, 1]]", "wallet: [[999, 999], [999, 999]]", "a wallet at 20 a second"),
 ("no-measure-for-an-address", "address: [[5, 2], [8, 4]]", "address: [[999, 999], [999, 999]]", "an address with a thousand wallets"),
 ("a-wallet-has-no-number", ".length >= b)) throw FULL", ".length >= 999)) throw FULL", "a wallet has three openings in progress"),
 ("closes-and-openings-of-a-wallet-are-one", "[[`${c} ${wallet}`", "[[`${wallet}`", "the same wallet closes"),
 ("a-passed-one-is-refused", "address === undefined ? all <= -burst", "address === undefined ? all < 1", "what another server passes on comes in"),
 ("passed-ones-have-no-end", "all <= -burst || n >= most + keptMost", "false", "an honest rush of it too"),
 ("passed-ones-do-not-count", 'this.left.set("", { n: all - 1, t: now })', 'this.left.set("", { n: address === undefined ? all : all - 1, t: now })', "an honest rush of it too"),
 ("a-wallet-goes-round-by-another-server", "each.forEach(([k], i)", "if (address !== undefined) each.forEach(([k], i)", "orders of a wallet over the other servers"),
 ("one-order-counts-twice", "if (this.inside.has(id)) return; ", "", "the same order twice"),
 ("a-place-is-kept-when-it-is-over", "x.of.over || x.of.no", "x.of.no", "all over: a place again"),
 ("a-refused-job-keeps-its-place", "x.of.over || x.of.no", "x.of.over", "a refused job gives its place back"),
 ("a-job-that-hangs-keeps-its-place", " || now - x.at > 120_000", "", "a job that never ends"),
 ("a-refused-one-makes-a-job", "const n = this.inside.size, all", "const job_ = of(), n = this.inside.size, all", "a refused one makes no job"),
 ("a-quiet-minute-is-saved-up", "Math.min(most, x.n + (Math.max(0, now - x.t) * rate) / 1000)", "x.n + (Math.max(0, now - x.t) * rate) / 1000", "nothing is saved up"),
 ("wallets-are-never-forgotten", "this.left.size > 5_000", "this.left.size > 5_000_000", "wallets of long ago"),
]
PAYS = [  # held against the real programs by orders-pays.ts
 ("the-fee-is-forgotten", "(opens(o, pos) && dear(o, [px], seat, w) ? ", "(false ? ", "PAYS.as-the-program"),
 ("no-price-is-a-price", "if (!px) return; try", "try", "PAYS.as-the-program"),
 ("a-limit-that-fits-is-refused", "check(o, w.market.markPrice, [px], pos)", "check(o, w.market.markPrice, [o.buys ? px + px / 500n : px - px / 500n], pos)", "PAYS.as-the-program"),
]
FREE = "if (e) throw e; } // (what another server passes on"
CALL = "      entrance.take(job, () => jobOf(job), !more, ord.seatFields(rc, acc.get(seat)!.a).wallet.toBase58(), from ? undefined : who, air, now());\n"
SCENE = [
 ("nobody-is-asked", CALL, "", "SRV.entrance-it-presses"),
 ("a-close-counts-as-an-opening", "jobOf(job), !more,", "jobOf(job), false,", "SRV.entrance-every-close-goes-beside-the-crowd"),
 ("posts-are-not-counted", "air++, fetch(u, { method", "fetch(u, { method", "SRV.entrance-a-node-that-holds-its-calls-ends-openings"),
 ("a-refusal-does-not-hold", "try { await ready(); } catch (e) { const no = e instanceof No ? e : new No(\"busy\", \"try again\"); a.bury(s, no, now()); throw no; }", "await ready();", "SRV.entrance-a-refusal-is-final-and-says-busy"),
 ("an-order-that-can-not-fill-takes-a-place", FREE, FREE.replace("if (e) throw e; ", ""), "SRV.free-orders-an-honest-opening-comes-in"),
 ("posts-have-no-bound", " && air < MOST_AIR) send()", ") send()", "SRV.held-closes-no-more-than-the-bound"),
 ("web3js-asks-again-without-a-pause", "  patient(w); ", "  ", "SRV.node-cuts-the-servers-go-on"),
 ("the-newest-block-is-waited-for", "await Promise.race([conn.getLatestBlockhash(\"processed\"), sleep(3000).then(() => { throw new Error(\"no answer\"); })])", "await conn.getLatestBlockhash(\"processed\")", "SRV.hash-hangs-both-servers-ask-again"),
]
bad = []
def unit(d, row=""):
    src, out = f"e2e/rw/.entrance.{os.getpid()}.ts", f"e2e/rw/.entrance.{os.getpid()}.mjs"
    try:
        open(src, "w").write(open("e2e/rw/orders-entrance.ts").read().replace("../../orders-server/", f"../../{d}/"))
        subprocess.run(["node_modules/.bin/esbuild", src, "--bundle", "--platform=node", "--format=esm", "--packages=external", "--log-level=error", f"--outfile={out}"], check=True)
        r = subprocess.run(["node", out], capture_output=True, text=True, timeout=120); return r.returncode, r.stdout + r.stderr
    finally:
        for f in (src, out):
            if os.path.exists(f): os.remove(f)
SCENES = ("entrance", "free-orders", "held-closes", "node-cuts", "hash-hangs")
def pays(d, row=""):
    name = f".pays-{os.getpid()}"; src = f"e2e/rw/{name}.ts"
    try:
        open(src, "w").write(open("e2e/rw/orders-pays.ts").read().replace("../../orders-server/", f"../../{d}/")); r = subprocess.run(["e2e/rw/run.sh", name], capture_output=True, text=True, timeout=600); return r.returncode, r.stdout + r.stderr
    finally:
        if os.path.exists(src): os.remove(src)
def scene(d, row=""):
    only = next((x for x in SCENES if row.startswith("SRV." + x)), ",".join(SCENES))
    r = subprocess.run(["e2e/rw/run.sh", "orders-servers"], env={**os.environ, "ONLY": only, "SERVER": f"{d}/server.ts"}, capture_output=True, text=True, timeout=600); return r.returncode, r.stdout + r.stderr
def said(o): return [l[:260] for l in o.splitlines() if l.startswith("FAIL") or " ok / " in l or "Error" in l]
def go(kind, run, breaks):
    rc, o = run("orders-server"); print(f"{kind}, the source: rc {rc}", *said(o), sep="\n  ", flush=True)
    if rc: bad.append(f"{kind} is red on the source")
    for name, a, b, row in breaks:
        d = f".x-entrance-{name}"; shutil.rmtree(d, ignore_errors=True); shutil.copytree("orders-server", d)
        try:
            hit = [f for f in ("rules.ts", "server.ts", "pays.ts") if open(f"{d}/{f}").read().count(a) == 1]
            if len(hit) != 1: bad.append(f"{name}: its line is not there once"); print("NO LINE", name); continue
            t = open(f"{d}/{hit[0]}").read(); open(f"{d}/{hit[0]}", "w").write(t.replace(a, b)); rc, o = run(d, row)
            ok = rc != 0 and any(l.startswith("FAIL") and row in l for l in o.splitlines()); print("caught" if ok else "NOT CAUGHT", name, "|", row, flush=True)
            if not ok: bad.append(name); print("  ", *said(o), sep="\n  ")
        finally: shutil.rmtree(d, ignore_errors=True)
go("unit", unit, UNIT)
if sys.argv[1:] != ["unit"]: go("pays", pays, PAYS)
if not sys.argv[1:]: go("scene", scene, SCENE)
print(f"entrance-breaks: {len(bad)} wrong", *bad, sep="\n  "); sys.exit(1 if bad else 0)
