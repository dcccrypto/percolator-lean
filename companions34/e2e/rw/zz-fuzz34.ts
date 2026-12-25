// zz-fuzz33.ts: random orders of everything that touches a seat's wish on c33 (owner, stranger, keeper, price), with rules that must hold after EVERY op 16. SEEDS=from-to, STEPS.
//  R1 money is conserved.  R2 an own wish closes at most what it asked for, a forced close at most the larger of the pool's other side and the wish, [16,1] at most the pool's other side.
//  R3 the seat pays at most: its own worst price for its own wish; a tenth of the mark for a forced close; and never at a price better than the mark.  R4 a wish taken back or a key taken back closes nothing more than the pool's part.
//  R5 op 21 never moves the time of a live own wish.  R6 at the end, with nobody disturbing, the owner gets out whole: takes the wish back, takes money out, closes, takes everything out.
import { OrderWorld, MAX, type Seat } from "@litesvm/orderworld.js";
import { U } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as core from "../../core2/index.js";
const f = (x: bigint) => (Number(x) / 1e6).toFixed(4), abs = (x: bigint) => (x < 0n ? -x : x);
const [from, to] = (process.env.SEEDS ?? "1-20").split("-").map(Number), STEPS = Number(process.env.STEPS ?? 160);
const seen: Record<string, number> = {}, hit = (k: string) => { seen[k] = (seen[k] ?? 0) + 1; };
let bad = 0;
for (let seed = from; seed <= to; seed++) {
  let x = seed * 2654435761 % 4294967296; const rnd = () => { x = (x * 1664525 + 1013904223) % 4294967296; return x / 4294967296; }, ri = (n: number) => Math.floor(rnd() * n), pick = <T,>(l: T[]) => l[ri(l.length)];
  const trail: string[] = [], fail = (rule: string, what: string) => { bad++; console.log(`seed ${seed} ${rule} BROKEN: ${what}\n   ${trail.slice(-12).join(" | ")}`); };
  try {
    const W: any = new OrderWorld(), E = BigInt(pick([5_000, 10_000, 30_000])), p: any = W.user(E * U, {}, {}, 100n * U, 100_000_000n * U), mk = p.l.market.publicKey; W.donate(24, mk, (E / 10n) * U);
    // R8: what the pool closes beyond the owner's own wish waits for a price made 15 slots or more after the last op 21
    let posted = 0n; const last21 = new Map<any, bigint>(); for (const k of ['all', 'posts']) { const g = W[k].bind(W); W[k] = (...z: any[]) => { const r = g(...z); posted = BigInt(W.slot); return r; }; } { const g = W.closeWinner.bind(W); W.closeWinner = (z: any) => { const r = g(z); if (r.ok) last21.set(z, BigInt(W.slot)); return r; }; }
    const mark = () => W.markOf(p) as bigint, size = (s: any) => W.size(p, s) as bigint, lp = { pfl: p.lp }, a = W.at(p), src = p.src.key;
    // what the seat is worth at the mark: money and the gains that are still owed
    const worth = (k: any) => { W.refreshOf && W.held(k).length && W.must(W.refreshOf(k)); const q = core.parsePortfolio(W.data(k)); return q.capital + q.totalLockedMm + q.legs.reduce((s: bigint, l: any) => s + (l.side !== 0 ? l.posPnl : 0n), 0n) as bigint; };
    const qv = (E * U * 18n) / 10000n, seats: Seat[] = [], open = (buys: boolean, q: bigint, money: bigint) => { const s = W.sit(p, money * U); let z = q; for (let i = 0; i < 12; i++) { if (W.fast(s, { buys, qty: z }, { px: 100n * U }).ok) break; z = (z * 9n) / 10n; } seats.push(s); return s; };
    const flip = rnd() < 0.2, V = open(!flip, (qv * BigInt(4 + ri(6))) / 10n, E * 12n), S = open(flip, (qv * BigInt(4 + ri(6))) / 10n, E * 40n), T = open(!flip, qv / 80n, E * 4n); void T;
    let turn = 0; const life = (px: bigint, n = 9) => { W.wait(n); W.posts(src, [0, 1, 2].map((k) => (k === turn % 3 ? px : null))); turn++; W.send(W.priceIxs(p.l), []); };
    const tick = (px: bigint, n: number) => { W.wait(n); W.all(src, px); W.send(W.priceIxs(p.l), []); }; const goal = flip ? BigInt(Math.round(100 / (1.5 + rnd() * 4) * 1e6)) : BigInt(Math.round(100 * (2 + rnd() * 25) * 1e6));
    for (let i = 0; i < 3000 && (flip ? mark() > goal : mark() < goal); i++) W.step(p, goal, 12);
    // the loser leaves a part, the pool takes his place and loses: usually past its stop
    W.fast(S, { buys: !flip, qty: (abs(size(S)) * BigInt(2 + ri(7))) / 10n, ro: true }, { px: mark() });
    for (let i = 0; i < 300 && !W.book(p).closeWinners; i++) tick((mark() * (flip ? 93n : 108n)) / 100n, 9); hit(W.book(p).closeWinners ? 'start: stop reached' : 'start: no stop'); if (rnd() < 0.3) { const l = seats.find((z) => z === V)!; W.fast(l, { buys: size(l) < 0n, qty: (abs(size(l)) * BigInt(1 + ri(3))) / 10n, ro: true }, { px: mark() }); }
    const settle = (s: Seat, part: boolean) => {
      W.settle(); const o = W.seatOf(s); if (!o.asked) return; const d = W.data(s.seat) as Buffer, q = d.readBigUInt64LE(112), w = d.readBigUInt64LE(120), m = mark(), b = size(s), pool = size(lp), long = b > 0n;
      const ours = b !== 0n && pool !== 0n && pool > 0n !== long ? abs(pool) : 0n, was = worth(s.pfl), ix = ord.settleClose(a, { seat: s.seat, portfolio: s.pfl, relayCfg: p.l.oracleCfg.publicKey, price: src }); if (part) ix.data = Buffer.from([16, 1]);
      const r = W.send([...W.fresh_(p, s), ix], []); if (!r.ok) { hit(`16 ${r.code}`); return; }
      const n = abs(b) - abs(size(s)), paid = was - worth(s.pfl); trail.push(`16${part ? "p" : ""}${o.forced ? "F" : "A"} q${q === MAX ? "all" : f(q)} w${f(w)} ours ${f(ours)} closed ${f(n)} paid ${f(paid)}`); if (b === 0n) { hit('16 on an empty seat'); return; } if (n === 0n) { hit("16 ended without a fill"); return; } hit(o.forced ? (n > ours ? "16 forced with the wish" : "16 forced, the pool's part") : n < (q < abs(b) ? q : abs(b)) ? "16 own wish in part" : "16 own wish");
      if (o.forced && n > q && last21.has(s)) { hit('16 forced beyond the wish'); if (posted < last21.get(s)! + 15n) fail('R8', `closed ${f(n)} with a wish of ${f(q)} at slot ${W.slot}: op 21 at ${last21.get(s)}, last price ${posted}`); }
      const most = o.forced ? (part ? ours : q > ours ? q : ours) : q; if (n > most) fail("R2", `closed ${f(n)}, at most ${f(most)}`);
      if (paid < -5n) fail("R3", `the seat gained ${f(-paid)} by a close away from the mark`);
      const own = w > 1n && (!o.forced || n > ours) ? (long ? m - w : w - m) : null, lim = o.forced ? m / BigInt(process.env.TIGHT ?? 10) : own; // (the rest of a forced close has a worst price too)
      if (lim !== null && paid > (lim > 0n ? (n * lim) / U : 0n) + 5n) fail("R3", `paid ${f(paid)} for ${f(n)} at mark ${f(m)}, at most ${f(lim)} each`);
      if (o.forced && own !== null && paid > (own > 0n ? (n * own) / U : 0n) + 5n) fail("R3", `own worst price ${f(w)} not held: paid ${f(paid)} for ${f(n)} at ${f(m)}`);
      // R7: a wish that stood beside a close by the pool goes only within a tenth of the mark, also when it had no worst price
      if (!o.forced && d[7] !== 0) { hit("16 own wish, near"); if (paid > (n * (m / 10n)) / U + 5n) fail("R7", `near: paid ${f(paid)} for ${f(n)} at mark ${f(m)}`); }
      if (!W.conserved()) fail("R1", "money");
    };
    const send = (k: string, r: any) => { const t = `${k} ${r.ok ? "ok" : r.code}`; hit(t); trail.push(t); return r; };
    for (let i = 0; i < STEPS; i++) {
      const s = rnd() < 0.8 ? V : pick(seats), m = mark(), at = () => (W.data(s.seat) as Buffer).readBigUInt64LE(128);
      switch (ri(17)) {
        case 15: case 16: { if (size(V) === 0n) break; send('15d', W.ask(V, { qty: 1n + BigInt(ri(3)), worst: rnd() < 0.5 ? undefined : size(V) > 0n ? m * 3n : 1n })); W.wait(1 + ri(16)); if (rnd() < 0.5) tick(m, 1 + ri(16)); if (rnd() < 0.6) send('21d', W.closeWinner(V)); if (rnd() < 0.7) send('14Sd', W.fast(S, { buys: !flip, qty: (abs(size(S)) * BigInt(1 + ri(60))) / 100n + 1n, ro: true }, { px: m })); if (rnd() < 0.5) send('21d2', W.closeWinner(V)); if (rnd() < 0.3) tick(m, 1 + ri(14)); settle(V, rnd() < 0.3); break; }
        case 13: case 14: { // the pool's close and the owner's wish together, in both orders, with jumps, a withdrawal or a taken-back wish in between
          if (size(V) === 0n || size(lp) === 0n) break; const ask = () => send("15f", W.ask(V, { qty: rnd() < 0.6 ? MAX : abs(size(V)) * BigInt(1 + ri(90)) / 100n + 1n, worst: rnd() < 0.5 ? undefined : size(V) > 0n ? (m * BigInt(88 + ri(14))) / 100n : (m * BigInt(98 + ri(14))) / 100n }));
          if (rnd() < 0.4) { ask(); send("21f", W.closeWinner(V)); } else { send("21f", W.closeWinner(V)); ask(); }
          if (rnd() < 0.3) { W.wait(9); send("21f again", W.closeWinner(V)); } if (rnd() < 0.2) send("13f", W.takeOut(V, BigInt(1 + ri(300)) * U)); if (rnd() < 0.15) { W.wait(25); send("17f", W.send(ord.dropClose(a, { seat: V.seat, signer: V.key.publicKey }), [V.key])); } if (rnd() < 0.2) ask();
          W.wait(8); tick((m * BigInt(rnd() < 0.4 ? 100 : 86 + ri(29))) / 100n, 8 + ri(12)); settle(V, rnd() < 0.25); if (rnd() < 0.5) { tick(mark(), 9); settle(V, false); } break; }
        case 0: case 1: tick(m, 3 + ri(20)); break;
        case 2: life((m * BigInt(92 + ri(17))) / 100n, 3 + ri(20)); break;
        case 3: W.all(src, (m * BigInt(85 + ri(31))) / 100n); break; // the source jumps, the mark follows later
        case 4: { const q = rnd() < 0.25 ? MAX : (abs(size(s)) * BigInt(1 + ri(rnd() < 0.7 ? 30 : 120))) / 100n + 1n, off = BigInt(ri(1500)) - 200n, w = rnd() < 0.5 ? undefined : size(s) > 0n ? (m * (10000n - off)) / 10000n : (m * (10000n + off)) / 10000n; send(`15${q === MAX ? "all" : ""}${w ? "w" : ""}`, W.ask(s, { qty: q, worst: w })); break; }
        case 5: { const o = W.seatOf(s), t = at(), live = o.asked && !o.forced && W.slot <= t + 150n, r = send("21", W.closeWinner(s)); if (r.ok && live) { const b7 = (W.data(s.seat) as Buffer)[7], x = at(), own = b7 <= 150 ? x + BigInt(b7) : b7 <= 210 ? x - BigInt(b7 - 150) : x - BigInt((b7 - 150) * 2 - 60); if (own > t || own < t - 1n) fail("R5", `op 21 moved the time of the wish ${t} -> ${own} at ${W.slot}`); } break; }
        case 6: case 7: case 8: case 9: { if (W.seatOf(s).asked && rnd() < 0.75) { const to = (m * BigInt(rnd() < 0.5 ? 100 : 86 + ri(29))) / 100n; W.wait(8); tick(to, 8 + ri(12)); } settle(s, rnd() < 0.25); break; }
        case 10: { const r = send("17", W.send(ord.dropClose(a, { seat: s.seat, signer: s.key.publicKey }), [s.key])); if (r.ok && (W.data(s.seat) as Buffer).readBigUInt64LE(112) !== 0n && W.seatOf(s).asked) fail("R4", "a wish is left after it was taken back"); break; }
        case 11: if (rnd() < 0.5) send("13", W.takeOut(s, BigInt(1 + ri(200)) * U)); else send("22", W.under(p, seats)); break;
        case 12: if (rnd() < 0.4) W.wait(20 + ri(170)); else if (rnd() < 0.5) send("14", W.fast(s, { buys: size(s) < 0n, qty: (abs(size(s)) * BigInt(1 + ri(60))) / 100n + 1n, ro: true }, { px: m })); else send("14S", W.fast(S, { buys: flip, qty: (qv * BigInt(1 + ri(20))) / 100n }, { px: m })); break;
      }
      if (!W.conserved()) { fail("R1", "money"); break; }
    }
    // the end: nobody disturbs. 160 slots with a steady price, then the owner alone
    for (let i = 0; i < 18; i++) life(mark());
    for (const s of seats) {
      W.settle(); if (W.seatOf(s).asked) { const r = W.send(ord.dropClose(a, { seat: s.seat, signer: s.key.publicKey }), [s.key]); if (!r.ok) { fail("R6", `the wish cannot be taken back: ${r.code}`); continue; } }
      for (let i = 0; i < 25 && size(s) !== 0n; i++) { const q = abs(size(s)); let z = q; for (let j = 0; j < 14; j++) { if (W.fast(s, { buys: size(s) < 0n, qty: z, ro: true }, { px: mark() }).ok) break; z = z / 2n + 1n; } if (size(s) === (s as any).was) break; (s as any).was = size(s); for (const o of seats) if (o !== s && size(o) !== 0n && size(lp) !== 0n && size(o) > 0n !== size(lp) > 0n && W.closeWinner(o).ok) { for (let k = 0; k < 6; k++) life(mark()); W.settleAsk(o); } life(mark()); }
      if (size(s) !== 0n) { hit("end: seat larger than the pool can take"); continue; }
      W.settle(); const has = W.money(s.pfl) as bigint; if (has > 0n) { const r = W.takeOut(s, has); if (!r.ok) fail("R6", `money cannot be taken out: ${r.code}`); else hit("end: out with everything"); } else hit("end: nothing left");
    }
    if (!W.conserved()) fail("R1", "money at the end");
  } catch (e: any) { hit("run cut: " + (/refused with 107/.test(e.message) ? "somebody is broke" : String(e.message).replace(/\s+/g, " ").slice(0, 40))); if (process.env.LOG) console.log(seed, e.stack?.slice(0, 600)); }
}
console.log(`fuzz34 seeds ${from}-${to}: ${bad} broken; ${JSON.stringify(Object.fromEntries(Object.entries(seen).sort()))}`);
process.exit(bad ? 1 : 0);
