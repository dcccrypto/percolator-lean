#!/usr/bin/env python3
"""adapt.py HARNESS SCENES OUT: the harness of e2e/rw/orders-servers.ts (or a reviewer's script that stands on it), for the program that takes an order first. SCENES: a file whose scenes replace those of HARNESS, or `-`: HARNESS keeps its own.
What changes: the world is LookWorld; an order counts as filled when the chain says so (event 170), not when its number is used, for that happens before the price now; and the feed says the state at the end of every slot."""
import re, sys
src, scenes, out = sys.argv[1:4]; s = open(src).read()
def put(a, b, n=1):
    global s
    if a not in s: sys.exit(f"adapt: not found: {a[:80]}")
    s = s.replace(a, b) if n == 0 else s.replace(a, b, n)
put('import * as ord from "../../client/orders.js";', 'import * as ord from "../../client/orders.js";\nimport { LookWorld } from "./look-kit.js";')
put("new OrderWorld()", "new LookWorld()")
i = s.index("const order = t.message.compiledInstructions.find("); j = s.index("\n", i)
s = s[:i] + """const done_ = bad ? null : ord.fillEvent(meta.logs()); if (done_) { const f = t.message.compiledInstructions.find((x) => x.data[0] === 28 || x.data[0] === 14)!; landed.push({ at: now(), seat: names[f.accountKeyIndexes[7]], seq: done_.seq, first: names[0], buys: true, px: done_.px }); }""" + s[j:]
s = re.sub(r"seqOf\(s\) > (n|from)\b", r"got_(s, \1)", s)
put("const make = (s: Seat,", "const got_ = (s: Seat, n: bigint) => landed.some((l) => l.seat === b58(s.seat) && l.seq === n);\nconst make = (s: Seat,")
# the state at the end of each slot, one for all feeds
put("const real = (slots: bigint) => W.clock(", "const closing = new Map<bigint, bigint>(); const real = (slots: bigint) => { for (let k = 0n; k < slots; k++) closing.set(W.slot + k, px); W.clock(")
put("BigInt(Math.floor(Date.now() / 1000))); real(0n);", "BigInt(Math.floor(Date.now() / 1000))); };")
# slots that a scene lets pass by hand have an end, too
put("// ---- the prices: each server hears them a little apart ----", "{ const wait_ = W.wait.bind(W); W.wait = (n: number | bigint) => { for (let k = 0n; k < BigInt(n); k++) closing.set(W.slot + k, px); wait_(n); }; }\n// ---- the prices: each server hears them a little apart ----")
s = s.replace("&& seqOf(s) === n)", "&& !got_(s, n))")
put("let px = 100n * U, feedOn = true", "var feedOn = true"); put("const closing =", "var px = 100n * U; const closing =")
put("px: `${px}`, capUsd: `${cap_}`,", "px: `${px}`, slots: [...closing].slice(-12).map(([a, b]) => [`${a}`, `${b}`]), capUsd: `${cap_}`,")
if scenes != "-":
    k = s.index('await run("honest"'); s = s[:k] + open(scenes).read()
open(out, "w").write(s)
