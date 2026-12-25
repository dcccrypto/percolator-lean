#!/usr/bin/env python3
"""Mutation check of resting/book.ts, market.ts and journal.ts: each mutant changes one rule; the suites must fail on it. Usage: python3 resting/mutants.py [suite ...] (default: unit hook crash disagree, then fuzz for survivors).
One tsx process at a time. A mutant that no suite catches is printed as SURVIVED and the exit code is 1."""
import subprocess, sys, shutil, os
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); FILES = {f: os.path.join(HERE, f) for f in ("book.ts", "market.ts", "journal.ts")}; TSX = os.path.join(ROOT, "node_modules/.bin/tsx")
M = [
 ("run-count", "e.run.count >= R.readings &&", "e.run.count > R.readings &&"),
 ("run-length", "e.run.lastAt - e.run.startAt >= R.ms;", "e.run.lastAt - e.run.startAt > R.ms;"),
 ("run-gap", "r.at - e.run.lastAt <= R.maxGap", "r.at - e.run.lastAt < R.maxGap"),
 ("no-gap-rule", "e.run && r.at - e.run.lastAt <= R.maxGap ?", "e.run ?"),
 ("mark-ignored", "!this.cfg.rule.needMark || this.pxOk(o, r.mark)", "true"),
 ("limit-mark-ignored", ": this.pxOk(o, r.mark));", ": true);"),
 ("stop-may-open", '(o.trigger ?? 0n) !== 0n && !o.reduceOnly', 'false'),
 ("one-server-fires", "e.armedBy.size < n.servers ||", "e.armedBy.size < 1 ||"),
 ("cascade-not-longer", "f = long ? R.cascadeFactor : 1;", "f = 1;"),
 ("cascade-two-servers", "servers: c ? this.cfg.servers : 2", "servers: 2"),
 ("cascade-unknown-oi", "(oi <= 0n || sum", "(sum"),
 ("position-gone-stays", "else if (o.reduceOnly && view.position === 0n) why = \"position\";", ""),
 ("side-flip-stays", "else if (o.reduceOnly && !Book.reduces(o, view.position)) why = \"side\";", ""),
 ("key-removed-stays", "else if (!this.mayTradeKey(view, e.s.key)) why = \"key\";", ""),
 ("bit-set-stays", "else if (!ord.restOpen(view, o.seq)) why = e.state === \"sent\" ? \"filled\" : \"burnt\";", ""),
 ("expiry-stays", "else if (o.lastSlot < view.slot) why = \"expired\";", ""),
 ("seat-gone-stays", "if (!view.exists) why = \"seat\";", "if (false) why = \"seat\";"),
 ("cancel-by-anybody", "if (!cancelOk(c) || !view.exists || !this.mayTradeKey(view, c.key)) return [];", "if (!view.exists) return [];"),
 ("cancel-not-kept", 'try { this.cfg.journal.append({ k: "C"', 'try { if (false) this.cfg.journal.append({ k: "C"'),
 ("order-not-kept", 'try { this.cfg.journal.append({ k: "O"', 'try { if (false) this.cfg.journal.append({ k: "O"'),
 ("per-seat-limit", "if (this.count(seat) >= L.perSeat)", "if (this.count(seat) > L.perSeat)"),
 ("per-pool-limit", "if (this.size() >= L.perPool)", "if (this.size() > L.perPool)"),
 ("min-size", "< L.minUsd) return no(\"small\"", "< 0n) return no(\"small\""),
 ("number-reuse", 'if (have) return have.why === "cancelled" ? no("cancelled", "this order was cancelled") : no("number", "this number is taken here");', 'if (have && this.live(have)) return no("number", "taken");'),
 ("forged-signature", 'if (!ed25519.verify(s.sig, msg, s.key.toBytes())) return no("form", "wrong signature");', ""),
 ("wrong-key-accepted", 'if (!this.mayTradeKey(view, s.key)) return no("key"', 'if (false) return no("key"'),
 ("cosign-unarmed", "!e.armedBy.has(this.cfg.me) || !view.exists || view.asked) return false;", "!view.exists || view.asked) return false;"),
 ("asked-seat-fires", "if (!v || !v.exists || v.asked) continue;", "if (!v || !v.exists) continue;"),
 ("fires-every-reading", "(this.last && this.last.at <= e.dropAt)", "false"),
 ("disarm-not-told", "this.disarmed.push(e.id); }\n    }\n    return armed;", "}\n    }\n    return armed;"),
 ("sent-not-journaled", 'e.state = "sent"; e.inflight = true; e.sentAt = this.cfg.now(); try { this.cfg.journal.append({ k: "S"', 'e.state = "sent"; e.inflight = true; e.sentAt = this.cfg.now(); try { if (false) this.cfg.journal.append({ k: "S"'),
 ("gave-does-nothing", 'if (e && this.live(e) && (!e.inflight || this.cfg.now() - (e.sentAt ?? 0) > SENT_MS / 2)) { e.inflight = true;', 'if (false) { e.inflight = true;'),
 ("second-cancel-is-late", 'e.why !== "cancelled" ? "late" : e.outUntil !== undefined && this.cfg.now() < e.outUntil ? "inflight" : "stopped"', '"late"'),
 ("old-number-blocks-the-new-order", 'have = this.by.get(id); if (have && this.live(have)) return;', 'have = this.by.get(id); if (have) return;'),
 ("inflight-says-stopped", 'e.state === "sent" || (e.inflight && this.cfg.now() - (e.sentAt ?? 0) <= SENT_MS) ? "inflight" : "stopped"', '"stopped"'),
 ("peer-armed-unheld", "if (e && this.live(e) && from !== this.cfg.me && from >= 0 && from < this.cfg.servers) e.armedBy.add(from);", "if (e) e.armedBy.add(from);"),
 ("old-readings-count", "if (this.last && r.at <= this.last.at) return [];", ""),
 # council round 1 (25 Dec) and the clerk's survivors
 ("cascade-counts-a-position-per-order", "s[k.endsWith(\"/true\") ? \"buy\" : \"sell\"] += q < p ? q : p;", "s[k.endsWith(\"/true\") ? \"buy\" : \"sell\"] += q;"),
 ("refusal-clears-inflight", "if (RETRY_CODES.has(err)) { e.backoffUntil", "if (RETRY_CODES.has(err)) { e.inflight = false; e.backoffUntil"),
 ("no-backoff", "|| this.cfg.now() < (e.backoffUntil ?? 0)) continue;", ") continue;"),
 ("late-refusal-ends-the-stop", "ord.OERR.expired, ord.OERR.badQuote, ord.OERR.calm, ", "ord.OERR.badQuote, "),
 ("no-code-ends-the-stop", "new Set<number>([NO_CODE, ", "new Set<number>([", "book.ts"),
 ("same-cancel-journaled-again", "if (!(mine.length === 0 && this.knows(c))) try {", "if (true) try {"),
 ("peer-disarmed-noop", "if (from !== this.cfg.me) e.armedBy.delete(from); }\n\n", "if (false) e.armedBy.delete(from); }\n\n"),
 ("cosign-asked-ok", "!view.exists || view.asked) return false;\n    const n", "!view.exists) return false;\n    const n"),
 ("cosign-short-cascade", "return e.armedBy.size >= n.servers && this.longEnough(e, n.long);", "return true;"),
 ("max-life-unbounded", "if (o.lastSlot > view.slot + MOST_REST_SLOTS + 600n)", "if (false)"),
 ("firing-never-times-out", "t - (e.firingAt ?? t) > FIRE_MS", "false"),
 ("rhave-in-one-message", "const IDS_PER_PART = 30,", "const IDS_PER_PART = 1000000,", "market.ts"),
 ("rhave-answered-on-the-first-part", "if (h.parts.size < of) return;", "", "market.ts"),
 ("accounts-never-let-go", "this.env.release?.(pk(seat)); this.env.release?.(pf);", "", "market.ts"),
 ("cosign-without-remembering", "this.book.gave(pub); return true; }", "return true; }", "market.ts"),
 ("fill-always-wanted", 'return st === "firing" || st === "sent"; }', "return true; }", "market.ts"),
 ("early-never-dropped", "if (t - e.at > 60_000) this.early.delete(id);", "", "market.ts"),
 ("list-ended-unbounded", ".slice(0, 50)", "", "market.ts"),
 ("no-fsync", "fs.fsyncSync(this.fd); this.size", "this.size", "journal.ts"),
 ("landed-ends-at-once", "if (err === undefined) { if (this.live(e)) { if (e.state !== \"sent\")", "if (err === undefined) { this.end(e, \"filled\"); return; } if (false) { if (e.state !== \"sent\")"),
]
suites = sys.argv[1:] or ["unit", "hook", "crash", "disagree"]
# Equivalent mutants (the same behaviour by another path): the oi<=0 term is also true by sum*1e6 > share*0; an unarmed run is also too short in longEnough.
EQUIV = {"cascade-unknown-oi", "cosign-unarmed"}
ORIG = {f: open(s).read() for f, s in FILES.items()}; survived = []
def run(s):
    r = subprocess.run([TSX, os.path.join(ROOT, f"e2e/resting-{s}.ts")], capture_output=True, text=True, timeout=300, cwd=ROOT); return r.returncode != 0
try:
    for m in M:
        name, a, b = m[:3]; f = m[3] if len(m) > 3 else "book.ts"; orig = ORIG[f]
        if orig.count(a) != 1: print(f"BAD MUTANT {name}: pattern found {orig.count(a)} times in {f}"); survived.append(name + " (pattern)"); continue
        open(FILES[f], "w").write(orig.replace(a, b)); caught = None
        for s in suites + ["fuzz"]:
            if run(s): caught = s; break
        print(f"{'caught' if caught else 'SURVIVED'} {name}" + (f" by {caught}" if caught else ""), flush=True)
        if not caught and name not in EQUIV: survived.append(name)
finally:
    for f, s in FILES.items(): open(s, "w").write(ORIG[f])
print(f"{len(M) - len(survived)} of {len(M)} mutants caught" + (f"; survived: {', '.join(survived)}" if survived else "")); sys.exit(1 if survived else 0)
