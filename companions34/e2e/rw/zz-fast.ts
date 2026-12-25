// zz-fast.ts: a token that runs, and pushers that post one after the other (each sees the price of its own moment). How long does a close wait: the owner's (op 15 + 16) and the keeper's on a thin seat (op 22)?
// SPEEDS = bps a post, GAP = slots between posts. One line a run; compared between two controllers by the caller.
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
import { U } from "@litesvm/world.js";
const f = (x: bigint) => (Number(x) / 1e6).toFixed(4);
for (const gap of (process.env.GAP ?? "3,9,25").split(",").map(Number)) for (const v of (process.env.SPEEDS ?? "20,40,50,60,70,80,100,150").split(",").map(Number)) for (const up of [true, false]) for (const what of ["owner", "thin"]) {
  try {
    const W: any = new OrderWorld(), p: GPool = W.user(50_000n * U, {}, {}, 100n * U, 100_000_000n * U); W.donate(24, p.l.market.publicKey, 5_000n * U);
    let px = 100n * U, turn = 0; const mark = () => W.markOf(p) as bigint, size = (s: any) => W.size(p, s) as bigint;
    let x = (v * 7919 + gap * 104729 + (up ? 1 : 2)) % 4294967296; const rnd = () => { x = (x * 1664525 + 1013904223) % 4294967296; return x / 4294967296; };
    const post = () => { const z = Math.round(v * (rnd() * 3 - 0.5)), by = up ? z : -z; px = (px * BigInt(10_000 + by)) / 10_000n; W.wait(gap); W.posts(p.src.key, [0, 1, 2].map((k) => (k === turn % 3 ? px : null))); turn++; return W.send(W.priceIxs(p.l), []); };
    const money = what === "thin" ? 280n : 5_000n, V: Seat = W.sit(p, money * U); { const r = W.fast(V, { buys: !up, qty: (what === "thin" ? 9n : 10n) * U }, { px: 100n * U }); if (!r.ok) throw new Error("open " + r.code); }
    // the price is quiet first, then it runs against the seat
    let first = -1, tries = 0, no: Record<string, number> = {}, under = -1; const s0 = W.slot; if (what === "owner") for (let i = 0; i < 3; i++) post();
    const s1 = W.slot; if (what === "owner" && !W.ask(V, { qty: MAX }).ok) throw new Error("ask");
    for (let i = 0; i < 400 && size(V) !== 0n && W.slot < s1 + 600n; i++) {
      const c = post(); if (!c.ok) no["crank " + c.code] = (no["crank " + c.code] ?? 0) + 1;
      if (what === "thin") { const left = 270n * U - ((px > 100n * U ? px - 100n * U : 100n * U - px) * 9n); if (under < 0 && left < (px * 10n) / 10n) under = Number(W.slot - s1); if (under < 0) continue; }
      if (i % Number(process.env.EVERY ?? 1)) continue; tries++; const r = what === "owner" ? W.settleAsk(V) : W.under(p, [V]); if (!r.ok) no[r.code] = (no[r.code] ?? 0) + 1; if (size(V) === 0n) first = Number(W.slot - s1);
    }
    void s0; const left = first < 0 ? "never" : f(W.money(V.pfl)); console.log(`${what} ${up ? "up  " : "down"} ${String(v).padStart(3)} bps every ${gap} slots: closed after ${first < 0 ? "NEVER" : first - Math.max(0, under)} slots, ${tries} tries, no: ${JSON.stringify(no)}, mark ${f(mark())} source ${f(px)}, left ${left}`);
  } catch (e: any) { console.log(what, up, v, gap, "threw", String(e.message).slice(0, 120)); }
}
