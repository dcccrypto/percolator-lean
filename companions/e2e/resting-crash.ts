/** A server that dies in the middle: the journal cut at every byte, a restart after every step of the life of five orders, a crash between "sent" and "landed".
 *  Assumption (QUESTIONS-tests.md): after a restart a server cannot know whether it had signed a fill before, so for as long as a transaction can live (90 s) it must not
 *  answer `stopped` to a cancel of an order that is older than its start. */
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import * as ord from "../client/orders.js";
import { FileJournal, MemJournal } from "../resting/journal.js";
import { LIMITS, USER_RULE, type Journal, type Rec } from "../resting/types.js";
import { cancelAllOf, cancelOf, ChainModel, Cluster, codeOf, E, held, isLive, newBook, Rng, SEED, signOrder, stopOf, Suite, takeOf, U, usd, type AnyBook } from "./resting-world.js";

const S = new Suite("resting-crash"), ok = S.ok.bind(S), P = usd, dir = fs.mkdtempSync(path.join(os.tmpdir(), "resting-crash-")); let files = 0; process.on("exit", () => fs.rmSync(dir, { recursive: true, force: true }));
const file = () => path.join(dir, `j${files++}`), str = (x: unknown) => JSON.stringify(x), open = (f: string): Rec[] => { const j = new FileJournal(f); try { return j.load(); } finally { j.close(); } };

// ---- review of 25 Dec: a number that is taken again after the old order was forgotten must survive a restart ----
S.part("number taken again", () => {
  const rng = new Rng(SEED + 7), c = new ChainModel(), f = file(), mk = (j: Journal, t = 5) => newBook({ me: 0, servers: 3, pool: "pool", rule: USER_RULE, limits: LIMITS, journal: j, now: () => t }), s = c.add(rng, 10n * U), last = { at: 0, px: P(30), mark: P(30) };
  const j = new FileJournal(f), b = mk(j), old = stopOf(s, 0, P(27), P(25.5)), r = b.accept(old, c.view(s.id), last); if (!held(r)) throw new Error(r.code); b.cancel(cancelOf(s, old), c.view(s.id)); b.forget(1e9);
  const again = stopOf(s, 0, P(26), P(24), ord.ALL, { madeSlot: 1001n }), r2 = b.accept(again, c.view(s.id), last); ok("a number whose old order was forgotten is taken again", held(r2)); j.close();
  const j2 = new FileJournal(f), b2 = mk(j2, 6); b2.recover((x) => c.view(x)); ok("and after a restart the new order is still held, not lost behind the old one's end", held(r2) && isLive(b2.get(r2.id)) && b2.size() === 1, `${b2.size()} held`); j2.close();
});

// ---- (a) and (e): the file ----
S.part("journal", () => {
  const rng = new Rng(SEED), f = file(), j = new FileJournal(f), ends: number[] = [], recs: Rec[] = Array.from({ length: 30 }, (_, i): Rec => { const x = Buffer.from(Array.from({ length: rng.int(3, 24) }, () => rng.int(0, 255))).toString("base64"); return i % 3 === 0 ? { k: "O", pool: "p", order: x, sig: "s", key: "k", portfolio: "f", at: i } : i % 3 === 1 ? { k: "C", pool: "p", cancel: x, sig: "s", key: "k", at: i } : { k: "E", id: `a/${i}`, why: "position", at: i }; });
  for (const r of recs) { j.append(r); ends.push(fs.statSync(f).size); } j.close(); const all = fs.readFileSync(f); ok("30 records", ends[29] === all.length && str(open(f)) === str(recs));
  let whole = true, throws = 0, nextOk = true, cut = true, tried = 0; const g = file();
  for (let n = 0; n <= all.length; n++) { fs.writeFileSync(g, all.subarray(0, n)); const want = ends.filter((e) => e <= n).length;
    try { const near = ends.some((e) => Math.abs(e - n) <= 1) || n % 97 === 0; if (!near) { whole &&= str(open(g)) === str(recs.slice(0, want)); cut &&= fs.statSync(g).size === (ends[want - 1] ?? 0); continue; }
      tried++; const k = new FileJournal(g); whole &&= str(k.load()) === str(recs.slice(0, want)); const more: Rec = { k: "E", id: "next", why: "key", at: n }; k.append(more); k.close(); nextOk &&= str(open(g)) === str([...recs.slice(0, want), more]); } catch { throws++; } }
  ok(`cut at each of ${all.length + 1} places: the whole records and no others`, whole); ok("never throws", throws === 0); ok("the torn rest is gone from the file", cut); ok(`the next record is good (${tried} places)`, nextOk && tried > 60);
  ok("an empty file and none", open(file()).length === 0);
  for (const [n, at] of [["first", 5], ["middle", ends[14] + 30], ["checksum in the middle", ends[14] + 3], ["one before the last", ends[27] + 25]] as const) { const h = file(), b = Buffer.from(all); b[at] ^= 1; fs.writeFileSync(h, b); let e = ""; try { open(h); } catch (x: any) { e = String(x.message); } ok(`bad line, ${n}: a clear error`, /journal/.test(e) && e.includes(h) && /bad/.test(e)); ok(`bad line, ${n}: the file is as it was`, fs.readFileSync(h).equals(b)); }
  { const h = file(), b = Buffer.concat([all.subarray(0, ends[14]), Buffer.from("\n"), all.subarray(ends[14])]); fs.writeFileSync(h, b); let threw = false; try { open(h); } catch { threw = true; } ok("an empty line in the middle", threw); }
});
S.part("acknowledged is durable", () => {
  const rng = new Rng(SEED + 1), c = new ChainModel(), f = file(), mk = (j: Journal) => newBook({ me: 0, servers: 3, pool: "pool", rule: USER_RULE, limits: LIMITS, journal: j, now: () => 5 }), j = new FileJournal(f), b = mk(j), s = c.add(rng, 10n * U), sizes: number[] = [], ids: string[] = [], last = { at: 0, px: P(30), mark: P(30) };
  for (let i = 0; i < 6; i++) { const r = b.accept(stopOf(s, i, P(27), P(25.5)), c.view(s.id), last); if (!held(r)) throw new Error(r.code); ids.push(r.id); sizes.push(fs.statSync(f).size); } j.close(); const all = fs.readFileSync(f);
  let good = true; for (const [i, z] of sizes.entries()) for (const n of [z, z + 1, z + 40]) if (n <= all.length) { const g = file(); fs.writeFileSync(g, all.subarray(0, n)); const k = new FileJournal(g), x = mk(k); x.recover((q) => c.view(q)); good &&= x.size() === i + 1 && ids.slice(0, i + 1).every((id) => isLive(x.get(id))); k.close(); } ok("every order that was answered `held` is there after a crash", good);
  { const k = new FileJournal(f), x = mk(k); x.recover((q) => c.view(q)); ok("what came back is the signed order", ids.every((id, i) => ord.orderMessage(x.get(id)!.s.o).equals(ord.orderMessage(stopOf(s, i, P(27), P(25.5)).o)) && x.get(id)!.s.portfolio.equals(s.portfolio))); ok("the same order again after a restart is held, not doubled", codeOf(x.accept(stopOf(s, 0, P(27), P(25.5)), c.view(s.id), last)) === "held" && x.size() === 6 && fs.statSync(f).size === all.length); k.close(); }
});

// ---- (b) a restart after every step ----
type Life = { c: ChainModel; b: AnyBook; id: Record<string, string>; now: number };
S.part("restart at every step", () => {
  const seats = () => { const g = new Rng(SEED + 2), c = new ChainModel(); c.mark = P(30); return { c, s: [c.add(g, 10n * U), c.add(g, 10n * U), c.add(g, 10n * U)] }; }, fixed = seats(), at = (c: ChainModel, i: number) => c.seats.get(fixed.s[i].id)!;
  const O = { A: stopOf(fixed.s[0], 0, P(27), P(25.5), 4n * U), B: takeOf(fixed.s[0], 1, P(36), P(34)), C: signOrder(fixed.s[1], 0, { buys: true, qty: U, worst: P(26) }), D: stopOf(fixed.s[1], 1, P(24), P(22)), F: stopOf(fixed.s[2], 0, P(27), P(26.5)) }, last = { at: 0, px: P(30), mark: P(30) };
  const put = (k: keyof typeof O) => ({ n: `accept ${k}`, f: (w: Life) => { const r = w.b.accept(O[k], w.c.view(O[k].o.seat.toBase58()), last); if (!held(r)) throw new Error(`${k} refused: ${r.code}`); w.id[k] = r.id; } }), rd = (px: number) => ({ n: `reading ${px}`, f: (w: Life) => { w.now += 2000; w.c.mark = P(px); w.b.reading({ at: w.now, px: P(px), mark: P(px) }); } }), of = (n: string, f: (w: Life) => void) => ({ n, f }), news = of("news", (w) => { for (const s of fixed.s) w.b.chain(s.id, w.c.view(s.id)); });
  const steps = [put("A"), put("B"), put("C"), put("D"), put("F"), rd(30), rd(26.9), rd(26.9), rd(26.9), rd(26.9), of("peer armed", (w) => { for (const k of ["A", "F"]) w.b.peerArmed(w.id[k], 1); }), of("due", (w) => { w.b.due((s) => w.c.view(s)); }), of("sent A", (w) => w.b.sent(w.id.A)), of("sent F", (w) => w.b.sent(w.id.F)), of("the block with A", (w) => { if (!w.c.fill(O.A, P(26.9), P(26.9)).ok) throw new Error("A does not fill"); }), of("landed A", (w) => w.b.landed(w.id.A)), of("F refused: worst price", (w) => w.b.landed(w.id.F, E.worstPrice)), news,
    of("cancel C", (w) => { w.b.cancel(cancelOf(fixed.s[1], O.C), w.c.view(fixed.s[1].id)); }), rd(28), of("key of the second seat removed", (w) => { at(w.c, 1).keys = []; }), news, of("the first seat is closed elsewhere", (w) => { at(w.c, 0).pos = 0n; }), news, of("and opened again", (w) => { at(w.c, 0).pos = 5n * U; }), news, rd(37), rd(37)];
  const snap = (b: AnyBook) => fixed.s.flatMap((s) => b.list(s.id)).map((i) => `${i.id}=${isLive(i) ? "live" : ["filled", "burnt"].includes(i.why ?? "") ? "used" : i.state === "cancelled" ? "cancelled" : i.why}`).sort().join(" "), begin = (j: Journal): Life => { const w: Life = { c: seats().c, b: null as any, id: {}, now: 0 }; w.b = newBook({ me: 0, servers: 3, pool: "pool", rule: USER_RULE, limits: LIMITS, journal: j, now: () => w.now }); return w; };
  const run = (w: Life, from: number, to: number) => { for (let i = from; i < to; i++) steps[i].f(w); return w; }, whole = run(begin(new MemJournal()), 0, steps.length), end = snap(whole.b); ok("the life itself", ["A", "B", "C", "D", "F"].map((k) => { const i = whole.b.get(whole.id[k])!; return isLive(i) ? "live" : i.why; }).join() === "filled,position,cancelled,key,live");
  for (let k = 1; k <= steps.length; k++) {
    const f = file(), j = new FileJournal(f), w = run(begin(j), 0, k); j.close(); const still = run(begin(new MemJournal()), 0, k); news.f(still);                    // the one that did not crash hears the news too, as the restarted one reads the chain
    const j2 = new FileJournal(f); w.b = newBook({ me: 0, servers: 3, pool: "pool", rule: USER_RULE, limits: LIMITS, journal: j2, now: () => w.now }); w.b.recover((s) => w.c.view(s)); ok(`crash after "${steps[k - 1].n}" (${k}): the same orders, ends and cancels`, () => { if (snap(w.b) !== snap(still.b)) throw new Error(`${snap(w.b)} instead of ${snap(still.b)}`); return true; });
    ok(`crash after ${k}: nothing is armed from before`, fixed.s.flatMap((s) => w.b.list(s.id)).every((i) => i.armedBy.length === 0)); run(w, k, steps.length); ok(`crash after ${k}: the end of the story is the same`, () => { if (snap(w.b) !== end) throw new Error(`${snap(w.b)} instead of ${end}`); return true; }); j2.close();
  }
});

// ---- (c) between sent and landed ----
S.part("crash with a fill on its way", () => {
  for (const [q, qty] of [["part", 4n * U], ["all", ord.ALL]] as const) for (const how of ["landed while away", "lands beside the second", "lost", "crash before it was sent"] as const) {
    const rng = new Rng(SEED + 3), w = new Cluster({ rule: USER_RULE, land: 15_000 }), s = w.chain.add(rng, 10n * U), o = stopOf(s, 0, P(27), P(25.5), qty); w.accept(o); w.run(3000, () => P(30)); const n = `${q}, ${how}`;
    for (let i = 0; i < 40 && !(how === "crash before it was sent" ? w.fires.size : w.flights.length); i++) w.run(500, () => P(26.9)); ok(`${n}: a fire`, how === "crash before it was sent" ? w.fires.size === 1 : w.flights.length === 1);
    w.crashAll(); if (how === "landed while away") w.flights[0].lands = w.t + 1000; if (how === "lost") w.flights = []; if (how === "lands beside the second") w.flights[0].lands = w.t + 18_000; w.run(3000, () => P(26.9)); const t0 = w.t, k = w.flights.length; for (const i of [0, 1, 2]) w.restart(i);
    if (how === "landed while away") ok(`${n}: seen as over at the start`, w.books.every((b) => b!.size() === 0)); else ok(`${n}: held again, not armed`, w.books.every((b) => b!.size() === 1 && b!.due(w.views).length === 0));
    w.run(5500, () => P(26.9)); ok(`${n}: no second fire without a new run`, w.flights.length === k && w.fires.size === 0); w.run(60_000, () => P(26.9));
    ok(`${n}: exactly one fill`, w.chain.fills.length === 1 && s.pos === (qty === ord.ALL ? 0n : 6n * U)); ok(`${n}: nothing is left`, w.books.every((b) => b!.size() === 0) && w.flights.length === 0); if (how === "lands beside the second") ok(`${n}: the chain refused the second (${w.refused.map((r) => r.err).join()})`, w.refused.length === 1 && w.refused[0].t > t0 && w.refused[0].err === E.usedUp);
    if (how === "lost") ok(`${n}: it fired again`, w.started.length === 2);
  }
  { const w = new Cluster({ rule: USER_RULE, land: 15_000 }), s = w.chain.add(new Rng(SEED + 4), 10n * U), o = stopOf(s, 0, P(27), P(25.5)); w.accept(o); w.run(3000, () => P(30)); w.run(8000, () => P(26.9)); ok("sent", w.flights.length === 1); w.crashAll(); for (const i of [0, 1, 2]) w.restart(i); const a = w.cancel(cancelOf(s, o)); w.run(20_000, () => P(26.9)); ok("the old fill landed", w.chain.fills.length === 1);
    ok("a server that signed a fill, crashed and came back does not say `stopped` while that fill can land", a.every((x) => x.length === 1 && x[0].state !== "stopped")); }
});

// ---- (d) a cancel in the journal, the answer lost ----
S.part("cancel then crash", () => {
  const rng = new Rng(SEED + 5); for (const kind of ["one", "all", "before the order"] as const) { const w = new Cluster({ rule: USER_RULE }), s = w.chain.add(rng, 10n * U), o = stopOf(s, 0, P(27), P(25.5)), c = kind === "all" ? cancelAllOf(s, 1000n) : cancelOf(s, o); if (kind !== "before the order") w.accept(o); w.run(1000, () => P(30)); w.cancel(c); w.crashAll(); for (const i of [0, 1, 2]) w.restart(i);
    if (kind !== "before the order") ok(`${kind}: still cancelled`, w.books.every((b) => b!.size() === 0 && b!.list(s.id).length === 1 && b!.list(s.id)[0].state === "cancelled")); ok(`${kind}: refused when it comes (again)`, w.books.every((b) => codeOf(b!.accept(o, w.views(s.id), w.lastRead[0])) !== "held")); w.run(30_000, () => P(26.9)); ok(`${kind}: never fires`, w.started.length === 0 && w.chain.fills.length === 0); }
});
// ---- second read of 25 Dec: a journal that cannot be read leaves no open file behind ----
S.part("unreadable journal", () => {
  const f = file(), j = new FileJournal(f); for (let i = 0; i < 3; i++) j.append({ k: "E", id: `a${i}`, why: "key", at: i }); j.close(); const all = fs.readFileSync(f); all[40] ^= 1; fs.writeFileSync(f, all);
  const fds = () => fs.readdirSync("/dev/fd").length, before = fds(); let threw = 0; for (let i = 0; i < 30; i++) try { new FileJournal(f).close(); } catch { threw++; }
  ok("it is refused every time", threw === 30); ok("and no descriptor is left open", fds() <= before + 1);
});

// ---- clerk's mutant: every record is flushed to disk before the call returns (one fsync each) ----
S.part("fsync", () => {
  const f = file(), j = new FileJournal(f), real = fs.fsyncSync; let n = 0; (fs as any).fsyncSync = (fd: number) => { n++; return real(fd); };
  try { for (let i = 0; i < 5; i++) j.append({ k: "E", id: `a${i}`, why: "key", at: i }); } finally { (fs as any).fsyncSync = real; j.close(); }
  ok("five records, at least five fsyncs", n >= 5, `${n}`);
});

S.end();
