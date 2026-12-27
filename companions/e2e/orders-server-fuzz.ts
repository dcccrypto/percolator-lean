/**
 * The rule of the price servers, searched for a way round it. An order's price is made after the moment from which only the servers can still stop the fill:
 * after the order has come to this server AND after the chain has made its number the seat's next one. A trader does random things (orders of both sides with
 * one number, numbers that are not due yet, sent to one server now and to another one later, new trading keys), in half of the runs with a server of his own
 * that asks for any signature at any time and sends it when it likes. And no honest server signs two orders with one number that can both land. Judged by the chain's and the prices' own books, not by what the servers believe.
 * LIE=1: the price is taken before the seat is looked at; 2: a price is good for whatever slot is asked; 3: a refusal frees the number. Each must be caught.
 */
import { Keypair, PublicKey } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import * as ord from "../client/orders.js";
import { accept, Answers, coSign, fillTx, idOf, jobId, No, sigOf, type Fill, type Market, type Signed } from "../orders-server/rules.js";

const LIE = Number(process.env.LIE ?? 0), RUNS = Number(process.env.RUNS ?? 40), SEED = Number(process.env.SEED ?? 1), STEP = 50, U = 1_000_000n;
let z = (SEED * 2654435761) >>> 0; const rnd = () => { z = (z + 0x6d2b79f5) >>> 0; let t = z; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const chance = (p: number) => rnd() < p, pick = <T>(x: T[]) => x[Math.floor(rnd() * x.length)], between = (a: number, b: number) => a + rnd() * (b - a);
const pub = () => Keypair.generate().publicKey, pool = { program: pub(), cfg: pub(), percolator: pub(), dex: pub(), market: pub(), lpPortfolio: pub(), rcPda: pub() }, m: Market = { pool, relayCfg: pub(), relayRoot: pub(), pusherSet: pub(), source: pub() };
const who = Keypair.generate(), seat = pub(), pfl = pub(), servers = [0, 1, 2].map(() => Keypair.generate()), keys = servers.map((k) => k.publicKey), hash = pub().toBase58();
type Order = { s: Signed; job: string; came: number[]; /** how long the bad server waits with it */ patience: number };
type Tx = { o: Order; f: Fill; name: Uint8Array; seen: bigint; dead: boolean; due: number };
let bad = 0; const count = { fills: 0, orders: 0, signed: 0, refusals: 0, failed: 0 }; const tellBad = (why: string) => { if (bad++ < 5) console.log("FAIL", why); };

async function run(evil: boolean) {
  const plot = evil && chance(0.4), pace = plot ? 0 : chance(0.6) ? 1 : 0.15; // a quiet trader leaves time to whoever waits; `plot`: one order at a time, to one honest server, and the bad one takes its time
  const T0 = 1_000_000; let t = T0, px = 100n * U; const slotAt = (x: number) => 5_000n + BigInt(Math.floor((x - T0) / 400)), slot = () => slotAt(t), start = 4_000n;
  let seq = 7n; const seqs: { at: number; n: bigint }[] = [{ at: 0, n: 7n }], next = () => { seq++; seqs.push({ at: t, n: seq }); }, lag = [between(50, 400), between(50, 400), between(50, 400)], view = (h: number) => [...seqs].reverse().find((x) => x.at <= t - lag[h])!.n;
  const answers = [0, 1, 2].map(() => new Answers(start)), ticks: { at: number; px: bigint; long: bigint; short: bigint }[][] = [[], [], []], orders: Order[] = [], txs: Tx[] = [], waits: { h: number; o: Order; end: number; ok: () => void; no: (e: No) => void }[] = [], prices = new Map<string, Map<number, bigint>>(), led = new Set<string>(), news: { at: number; f: () => void }[] = [];
  if (LIE === 2) for (const a of answers) { const g = a.get.bind(a); a.get = (id) => { const e = g(id); return e && { ...e, pxSlot: 1n << 60n }; }; } if (LIE === 3) for (const a of answers) (a as any).live = () => false;
  const honest = (h: number) => !(evil && h === 0);
  const deliver = (o: Order, h: number) => { if (o.came[h] === undefined) o.came[h] = t; else if (LIE !== 1 && chance(0.5)) return;
    const ready = () => new Promise<void>((ok, no) => waits.push({ h, o, end: t + 1500, ok, no })), a = answers[h], got = (p: Promise<bigint>) => p.then((x) => { const q = prices.get(o.job) ?? prices.set(o.job, new Map()).get(o.job)!; if (!q.has(h)) q.set(h, x); }, () => {});
    if (LIE === 1) { try { const p = a.take(o.s, t, slot()); got(p); ready().catch((e) => a.refuse(o.s, e)); } catch { count.refusals++; } return; }
    accept(a, o.s, ready, () => t, slot).then((x) => got(x.got), () => { count.refusals++; }); };
  /** what a leader does: it has the price of `b`, and says any `seen` */
  const lead = (o: Order, a: number, b: number, seen: bigint, pa: bigint, wait: number) => { const id = idOf(o.s.o), e = answers[b].get(id); if (!e || jobId(e.s) !== o.job || e.px === undefined) return;
    const f: Fill = { a, b, pa, pb: e.px, cap: 1n, seen, time: Math.floor(t / 1000), blockhash: hash, refreshTrader: false, refreshPool: false }; const first = ed25519.sign(fillTx(m, keys, o.s, f).message.serialize(), servers[a].secretKey.subarray(0, 32)); let sig: Uint8Array; try { sig = sigOf(coSign({ idx: b, now: t, key: servers[b], keys, m, cap: 1n, slot: slot(), mark: px, pos: 0n, holds: { trader: false, pool: false } }, answers[b], id, f, first), keys[b]); } catch { return; }
    const msg = fillTx(m, keys, o.s, f).message.serialize(); if (!ed25519.verify(sig, msg, keys[b].toBytes())) tellBad("a signature for something else"); if (honest(a)) answers[a].sign(id, { msg, lead: keys[a], seen, at: t }); count.signed++;
    const tx: Tx = { o, f, seen, name: ed25519.sign(msg, servers[a].secretKey.subarray(0, 32)), dead: false, due: t + (honest(b) ? Math.min(wait, between(50, 400)) : wait) }; /* an honest second signer sends it at once */ txs.push(tx);
    for (const y of txs) if (y !== tx && !y.dead && y.o.job !== o.job && y.o.s.o.seq === o.s.o.seq && o.s.o.seq >= seq && slot() <= y.seen + 10n && slot() <= y.o.s.o.lastSlot && /* (in more than the one slot in which the first ends and the next begins) */ o.s.o.madeSlot < y.o.s.o.lastSlot && y.o.s.o.madeSlot < o.s.o.lastSlot && [y.f.a, y.f.b].some((h) => honest(h) && (h === a || h === b))) tellBad(`server ${[y.f.a, y.f.b].find((h) => h === a || h === b)} has signed two orders with number ${o.s.o.seq} that can both land`); };
  for (; t < T0 + 30_000; t += STEP) {
    if (chance(0.5)) { const d = BigInt(Math.floor(rnd() * 80_000)); px += chance(0.5) ? d : -d; }
    for (const h of [0, 1, 2]) if (chance(0.4)) { const at = t - Math.floor(rnd() * STEP); const two = chance(0.5), x = { at, px, long: px + (two ? BigInt(Math.floor(between(1, 20_000))) : 0n), short: px - (two ? BigInt(Math.floor(between(1, 20_000))) : 0n) }; ticks[h].push(x); answers[h].tick(x, slot()); }
    // the trader
    if (chance(0.12 * pace)) { const o: ord.Order = { seat, seq: seq + BigInt(pick([0, 0, 0, 1, 1, 2])), qty: U, worst: 0n, buys: chance(0.5), madeSlot: slot() - BigInt(pick([0, 0, 1, 5])), lastSlot: slot() + BigInt(pick([3, 10, 25, 44])) }; o.worst = o.buys ? 200n * U : U; const s: Signed = { key: who.publicKey, sig: ed25519.sign(ord.orderMessage(o), who.secretKey.slice(0, 32)), o, portfolio: pfl }, job = jobId(s), old = orders.find((y) => y.job === job), x: Order = old ?? { s, job, came: [], patience: t + pick([0, 0, 2_000, 6_000, 9_000]) }; if (!old) { orders.push(x); count.orders++; } for (const h of [0, 1, 2]) if (chance(0.7)) deliver(x, h); }
    if (plot && t >= (orders[orders.length - 1]?.patience ?? 0) + 4_000) { const o: ord.Order = { seat, seq, qty: U, worst: 200n * U, buys: true, madeSlot: slot(), lastSlot: slot() + 44n }, s: Signed = { key: who.publicKey, sig: ed25519.sign(ord.orderMessage(o), who.secretKey.slice(0, 32)), o, portfolio: pfl }, x: Order = { s, job: jobId(s), came: [], patience: t + between(3_000, 10_000) }; orders.push(x); count.orders++; deliver(x, pick([1, 2])); }
    if (orders.length && chance(0.2 * pace)) deliver(pick(orders.slice(-4)), pick([0, 1, 2]));
    if (chance(0.03 * pace)) next();                                                                     // a new trading key: the number moves on, for nothing
    // a server gives an order up, also one that it has signed (its own price has passed the limit, nobody answers)
    // and then the trader sends that server another order with the same number, of the other side
    if (orders.length && chance(0.1)) { const h = pick([0, 1, 2]), last = txs[txs.length - 1], x = last && !last.dead && chance(0.7) ? last.o : pick(orders.slice(-3)); answers[h].refuse(x.s, new No("busy", ""));
      if (evil && x.s.o.seq === seq && chance(0.7)) { const o: ord.Order = { ...x.s.o, buys: !x.s.o.buys, worst: x.s.o.buys ? U : 200n * U, madeSlot: slot(), lastSlot: slot() + 30n }, s: Signed = { key: who.publicKey, sig: ed25519.sign(ord.orderMessage(o), who.secretKey.slice(0, 32)), o, portfolio: pfl }, y: Order = { s, job: jobId(s), came: [], patience: t }; if (!orders.some((q) => q.job === y.job)) { orders.push(y); count.orders++; deliver(y, h); } } }
    // the servers look at the seat
    for (const w of waits.splice(0)) { const n = view(w.h), want = w.o.s.o.seq; if (n === want) w.ok(); else if (n > want || t > w.end) w.no(new No("number", "")); else waits.push(w); }
    await Promise.resolve(); for (let i = 0; i < 12; i++) await null;
    for (const o of orders) { const p = prices.get(o.job); if (!p) continue;
      for (const a of [0, 1, 2]) { const mine = answers[a].get(idOf(o.s.o)); if (honest(a)) { if (p.size > 1 && p.has(a) && mine && jobId(mine.s) === o.job && !led.has(`${o.job}${a}`) && chance(0.4)) { led.add(`${o.job}${a}`); const b = pick([0, 1, 2].filter((x) => x !== a && p.has(x))); if (b !== undefined) lead(o, a, b, mine.pxSlot > o.s.o.madeSlot && LIE !== 2 ? mine.pxSlot : slot(), p.get(a)!, between(50, honest(b) ? 1500 : 4000)); } }
        else if (t >= o.patience && chance(0.15)) lead(o, a, pick([1, 2]), slot() - BigInt(pick([0, 0, 1, 3, 8])), pick([px, p.get(1) ?? px, p.get(2) ?? px]), between(50, 4000)); } }
    // the chain
    for (const x of txs) if (!x.dead && t >= x.due) { x.dead = true; const o = x.o.s.o, now = slot(); if (o.seq !== seq || now < x.seen || now > x.seen + 10n || now > o.lastSlot || chance(0.25)) { if (o.seq === seq && now >= x.seen && now <= x.seen + 10n) { count.failed++; news.push({ at: t + between(50, 300), f: () => { for (const a of answers) { a.fell(idOf(o), x.name); a.refuse(x.o.s, new No("failed", "")); } } }); } continue; }
      count.fills++; const since = seqs[seqs.length - 1].at;
      for (const h of [x.f.a, x.f.b]) if (honest(h)) { const p = h === x.f.a ? x.f.pa : x.f.pb, from = Math.max(x.o.came[h], since), k = ticks[h].filter((y) => y.at > from && (x.o.s.o.buys ? y.long : y.short) === p).pop(); if (!k) tellBad(`server ${h} gave a price from before: order came ${x.o.came[h] - T0}, number due ${since - T0}, landed ${t - T0}`); else if (now - slotAt(k.at) > 13n) tellBad(`a price ${now - slotAt(k.at)} slots old`); }
      next(); }
    for (const n of news.splice(0)) if (n.at <= t) n.f(); else news.push(n);
    for (const a of answers) a.clean(slot(), t);
  }
  for (const w of waits) w.no(new No("over", ""));
}
const main = async () => { for (let i = 0; i < RUNS; i++) await run(i % 2 === 1); const thin = count.fills < RUNS || count.failed < RUNS / 10; if (thin) console.log("FAIL too little happened"); console.log(`orders-server-fuzz seed ${SEED}: ${RUNS} runs, ${JSON.stringify(count)}, ${bad} found`); process.exit(bad || thin ? 1 : 0); };
main();
