/**
 * Random price paths: three servers (resting-world.ts, with the Book under test) against a model that keeps no state about runs. For every order, server and moment the
 * model looks again at all readings since the order came and applies rule 2 word for word; it finds the first moment at which two servers are armed, takes the next
 * readings of the two as the prices and asks the ChainModel. PATHS (default 320) paths of 60 to 90 s, SEED (default 1225).
 *
 * The contract leaves four things open (QUESTIONS-tests.md). The model can answer each both ways; ONE set of answers must explain ALL paths, and it is printed:
 *  mark: a limit order's run also needs the mark at the limit under a rule without needMark; serial: one fire per seat at a time;
 *  wait: after a dropped fire the order is due again only with a newer reading; rerun: after the chain refused a fill (worst price, too far) a whole new run is needed.
 */
import * as ord from "../client/orders.js";
import type { Signed } from "../orders-server/rules.js";
import { PUBLIC_RULE, USER_RULE, type Reading, type Rule } from "../resting/types.js";
import { cancelAllOf, cancelOf, ChainModel, Cluster, codeOf, E, held, opensWith, Rng, SEED, SEEN_BEFORE, signOrder, stopOf, Suite, takeOf, U, usd, WHICH, worseOf, type Seat } from "./resting-world.js";

const S = new Suite("resting-fuzz"), PATHS = Number(process.env.PATHS ?? 320), DT = 100;
type Kind = "stop" | "take" | "limit";
type Ev = { step: number } & ({ k: "accept"; o: number } | { k: "cancel"; o: number; all: boolean } | { k: "pos"; seat: number; how: "half" | "close" | "turn" } | { k: "key"; seat: number });
type Path = { n: number; rule: Rule; reads: (Reading | undefined)[][]; marks: bigint[]; evs: Ev[]; seats: Seat[]; orders: { s: Signed; seat: number; kind: Kind }[]; delay: number; land: number; stuck: boolean; shifted: boolean };
type Fill = { o: number; t: number; price: bigint };
type V = { mark: boolean; serial: boolean; wait: boolean; rerun: boolean };
const VARIANTS: V[] = Array.from({ length: 16 }, (_, i) => ({ mark: !!(i & 1), serial: !!(i & 2), wait: !!(i & 4), rerun: !!(i & 8) }));
const nameOf = (v: V) => Object.entries(v).filter(([, y]) => y).map(([x]) => x).join("+") || "none";

/** what the servers read as the slot at the beginning of a step */
const slotAt = (step: number) => 1000n + BigInt(Math.floor((step * DT) / 400));
/** at or through the level of the order: its trigger, or for a limit its worst price */
const through = (o: ord.Order, p: bigint) => (o.trigger ? (o.above ? p >= o.trigger : p <= o.trigger) : o.buys ? p <= o.worst : p >= o.worst);
/** Rule 2, word for word: is there a run of the newest readings r[from..to) that all satisfy it, with enough readings, long enough, without a hole? */
const complete = (o: ord.Order, rule: Rule, r: Reading[], from: number, to: number, needMark: boolean) => {
  for (let a = to - 1; a >= from; a--) { if (!through(o, r[a].px) || (needMark && !through(o, r[a].mark))) return false; if (a < to - 1 && r[a + 1].at - r[a].at > rule.maxGap) return false; if (to - a >= rule.readings && r[to - 1].at - r[a].at >= rule.ms) return true; }
  return false;
};

function makePath(n: number): Path {
  const g = new Rng(SEED * 1_000_003 + n), steps = g.int(600, 900), rule = g.yes(0.55) ? USER_RULE : PUBLIC_RULE, every = rule === USER_RULE ? g.pick([400, 500, 700]) : g.pick([200, 300, 400]), tau = g.in(500, rule === USER_RULE ? 9000 : 4000);
  let p = 30, m = 30, drift = 0, vol = 0.0006, left = 0; const px: number[] = [], marks: bigint[] = [];
  for (let i = 0; i < steps; i++) {
    if (left-- <= 0) { left = g.int(20, 120); const w = g.f(); if (w < 0.35) { drift = 0; vol = 0.0006; } else if (w < 0.55) { drift = 0; vol = 0; } else { drift = g.pick([-1, 1]) * g.in(0.0002, 0.0012); vol = 0.0004; } if (g.yes(0.3)) p *= 1 + g.pick([-1, 1]) * g.in(0.01, 0.09); }
    p *= 1 + drift + vol * g.gauss(); if (p < 20) drift = Math.abs(drift); if (p > 45) drift = -Math.abs(drift); m += (p - m) * (1 - Math.exp(-DT / tau)); px.push(p); marks.push(usd(m));
  }
  const reads: (Reading | undefined)[][] = Array.from({ length: steps }, () => [undefined, undefined, undefined]), span = (): [number, number] => { const a = g.int(0, steps - 50); return [a, a + g.int(40, 250)]; };
  const stuck = g.yes(0.25) ? { i: g.int(0, 2), w: span(), dead: g.yes(0.5) } : undefined, shifted = g.yes(0.25) ? { i: g.int(0, 2), w: span(), by: 1 + g.pick([-1, 1]) * g.in(0.002, 0.05) } : undefined, hole = g.yes(0.3) ? g.int(50, steps - 60) : -1, holeLen = g.int(8, 45), late = [0, 1, 2].map(() => g.int(0, 90));
  for (const i of [0, 1, 2]) { let next = g.int(0, every / DT), frozen = 0; for (let k = 0; k < steps; k++) { if (k < next) continue; next = k + every / DT + (g.yes(0.1) ? 1 : 0); if (k >= hole && k < hole + holeLen && hole >= 0) continue; let v = px[k];
    if (stuck?.i === i && k >= stuck.w[0] && k < stuck.w[1]) { if (stuck.dead) continue; frozen ||= v; v = frozen; } if (shifted?.i === i && k >= shifted.w[0] && k < shifted.w[1]) v *= shifted.by; if (g.yes(0.012)) v *= 1 + g.pick([-1, 1]) * g.in(0.02, 0.15); reads[k][i] = { at: (k + 1) * DT - late[i], px: usd(v), mark: marks[k] }; } }
  // spikes that all servers see for one reading
  for (let j = g.int(0, 3); j > 0; j--) { const k = g.int(20, steps - 20), f = 1 + g.pick([-1, 1]) * g.in(0.02, 0.15); for (const i of [0, 1, 2]) for (let q = k; q < k + every / DT && q < steps; q++) if (reads[q][i]) { reads[q][i] = { ...reads[q][i]!, px: usd(px[q] * f) }; break; } }
  const chain = new ChainModel(), seats = [0, 1].map(() => chain.add(g, usd(g.pick([-1, 1]) * g.pick([1, 4, 10])), { broke: g.yes(0.12) })), orders: Path["orders"] = [], evs: Ev[] = [];
  seats.forEach((s, si) => { const long = s.pos > 0n, away = long ? -1 : 1; let num = 0;
    const put = (kind: Kind) => { const step = g.yes(0.6) ? 0 : g.int(1, Math.floor(steps * 0.6)), at = px[Math.max(0, step - 1)], d = g.in(0.004, 0.035), w = g.yes(0.35) ? g.in(0.0005, 0.004) : g.in(0.01, 0.08), i = num++, qty = g.yes(0.6) ? ord.ALL : usd(g.pick([0.5, 1, 3, 20])), last = g.yes(0.1) ? { lastSlot: 1000n + BigInt(g.int(Math.floor(step / 4) + 5, 260)) } : {}, made = { madeSlot: slotAt(step), ...last };
      let o: Signed; if (kind === "limit") { const buys = g.yes(0.5); o = signOrder(s, i, { buys, qty: usd(g.pick([0.5, 1, 15])), worst: usd(at * (buys ? 1 - d : 1 + d)), ...made }); }
      else { const level = usd(at * (1 + (kind === "stop" ? 1 : -1) * away * d)), worst = usd(at * (1 + (kind === "stop" ? 1 : -1) * away * d) * (long ? 1 - w : 1 + w)); o = kind === "stop" ? stopOf(s, i, level, worst, qty, made) : takeOf(s, i, level, worst, qty, made); }
      // orders are placed away from the price, so it does not matter whether the readings before them count
      for (const j of [0, 1, 2]) { let k = step - 1; while (k >= 0 && !reads[k][j]) k--; if (k >= 0 && through(o.o, reads[k][j]!.px)) return; }
      orders.push({ s: o, seat: si, kind }); evs.push({ step, k: "accept", o: orders.length - 1 }); if (g.yes(0.22)) evs.push({ step: g.int(step + 1, steps - 1), k: "cancel", o: orders.length - 1, all: g.yes(0.2) }); };
    put("stop"); if (g.yes(0.35)) put("stop"); if (g.yes(0.7)) put("take"); if (g.yes(0.6)) put("limit"); if (g.yes(0.3)) evs.push({ step: g.int(1, steps - 1), k: "pos", seat: si, how: g.pick(["half", "close", "turn"] as const) }); if (g.yes(0.08)) evs.push({ step: g.int(1, steps - 1), k: "key", seat: si }); });
  // numbered as they come
  const rank = evs.filter((e) => e.k === "accept").sort((a, b) => a.step - b.step || (a as any).o - (b as any).o).map((e) => (e as any).o as number); for (const e of evs) if ("o" in e) e.o = rank.indexOf(e.o);
  return { n, rule, reads, marks, evs: evs.map((e, i) => ({ e, i })).sort((a, b) => a.e.step - b.e.step || (a.e.k === "accept" && b.e.k === "accept" ? a.e.o - b.e.o : a.i - b.i)).map((x) => x.e), seats, orders: rank.map((o) => orders[o]), delay: g.pick([0, 100, 200, 500]), land: g.pick([0, 0, 400, 800]), stuck: !!stuck, shifted: !!shifted };
}
/** the seats as they were at the start, so the servers and the model each have their own */
const chainOf = (p: Path) => { const c = new ChainModel(); for (const s of p.seats) c.seats.set(s.id, { ...s, keys: s.keys.map((k) => ({ ...k })) }); return c; };
const apply = (c: ChainModel, p: Path, e: Ev) => { if (e.k !== "pos" && e.k !== "key") return; const s = c.seats.get(p.seats[e.seat].id)!; if (e.k === "key") s.keys = []; else s.pos = e.how === "half" ? s.pos / 2n : e.how === "close" ? 0n : -s.pos; };

/** the servers */
function real(p: Path) {
  const w = new Cluster({ rule: p.rule, step: DT, delay: () => p.delay, land: p.land }); w.chain = chainOf(p); const ids = new Map<string, number>(), held_: boolean[] = [], cancelled = new Map<number, { t: number; stopped: boolean }>();
  p.reads.forEach((r, k) => {
    for (const e of p.evs) if (e.step === k) { apply(w.chain, p, e); if (e.k === "pos" || e.k === "key") w.poll();
      if (e.k === "accept") { const a = w.accept(p.orders[e.o].s); if (new Set(a.map(codeOf)).size !== 1) throw new Error("three servers, two answers"); held_[e.o] = held(a[0]); if (held(a[0])) ids.set(a[0].id, e.o); }
      if (e.k === "cancel") { const o = p.orders[e.o], s = p.seats[o.seat], mine = [...ids].filter(([, i]) => p.orders[i].seat === o.seat && (e.all ? p.orders[i].s.o.madeSlot <= slotAt(k) : i === e.o)), live = mine.filter(([id]) => ["waiting", "armed", "firing", "sent"].includes(w.books[0]!.get(id)!.state)), a = w.cancel(e.all ? cancelAllOf(s, slotAt(k)) : cancelOf(s, o.s));
        for (const [id, i] of live) cancelled.set(i, { t: w.t, stopped: a.every((x) => x.some((y) => y.id === id && y.state === "stopped")) }); } }
    w.step(r, p.marks[k]);
  });
  // what is still on its way lands
  while (w.flights.length) w.step([undefined, undefined, undefined], p.marks[p.marks.length - 1]);
  return { w, ids, held: held_, cancelled, fills: w.filled.map((f): Fill => ({ o: ids.get(f.id)!, t: f.t, price: f.price })) };
}

/** the model */
function model(p: Path, v: V) {
  const c = chainOf(p), N = p.orders.length, R: Reading[][] = [[], [], []], came: (number[] | undefined)[] = [], over: string[] = [], stopAll = new Map<number, bigint>(), fills: Fill[] = [], held_: boolean[] = [], when: number[] = [[], [], []].map(() => -1e9);
  const said: boolean[][][] = [0, 1, 2].map(() => p.orders.map(() => [])), after: number[][] = p.orders.map(() => [0, 0, 0]); let slot = -1n;
  type Go = { o: number; at: number; who: number[]; px: (bigint | undefined)[] }; const going = new Map<number, Go>(); let sky: { o: number; pa: bigint; pb: bigint; t: number }[] = [];
  const needs = (o: ord.Order) => p.rule.needMark || (v.mark && !o.trigger), armed = (i: number, o: number) => !!came[o] && complete(p.orders[o].s.o, p.rule, R[i], came[o]![i], R[i].length, needs(p.orders[o].s.o));
  const seatOf = (o: number) => c.seats.get(p.seats[p.orders[o].seat].id)!, keyLives = (o: number) => seatOf(o).keys.some((k) => k.key.publicKey.equals(p.orders[o].s.key));
  const ends = () => { for (let o = 0; o < N; o++) if (came[o] && !over[o]) { const q = p.orders[o].s.o, s = seatOf(o); if (c.used(s, q.seq)) over[o] = "used"; else if (!keyLives(o)) over[o] = "key"; else if (c.slot > q.lastSlot) over[o] = "expired"; else if (q.reduceOnly && s.pos === 0n) over[o] = "position"; else if (q.reduceOnly && q.buys !== s.pos < 0n) over[o] = "side"; } };
  const lost = (o: number) => { going.delete(o); after[o] = R.map((r) => r.length); };
  const lands = (o: number, pa: bigint, pb: bigint, t: number) => { const a = c.fill(p.orders[o].s, pa, pb); if (a.ok) fills.push({ o, t, price: a.price }); else if (!over[o]) { if (SEEN_BEFORE.has(a.err)) { lost(o); if (v.rerun) came[o] = R.map((r) => r.length); } else over[o] = `refused ${a.err}`; } ends(); };
  const last = p.reads.length;
  for (let k = 0; k < last || sky.length; k++) {
    const t = (k + 1) * DT, r = p.reads[k] ?? [undefined, undefined, undefined];
    for (const e of p.evs) if (e.step === k) { apply(c, p, e); ends();
      if (e.k === "accept") { const q = p.orders[e.o].s.o, s = seatOf(e.o); held_[e.o] = q.madeSlot > (stopAll.get(p.orders[e.o].seat) ?? 0n) && keyLives(e.o) && !c.used(s, q.seq) && (!q.reduceOnly || (s.pos !== 0n && q.buys === s.pos < 0n)); if (held_[e.o]) came[e.o] = R.map((x) => x.length); }
      if (e.k === "cancel") { const seat = p.orders[e.o].seat; if (e.all) stopAll.set(seat, slotAt(k)); for (let o = 0; o < N; o++) if ((e.all ? p.orders[o].seat === seat && p.orders[o].s.o.madeSlot <= slotAt(k) : o === e.o) && came[o] && !over[o]) over[o] = "cancelled"; } }
    c.mark = p.marks[Math.min(k, last - 1)]; c.slot = 1000n + BigInt(Math.floor(t / 400)); if (c.slot !== slot) { slot = c.slot; ends(); }
    const now = sky.filter((x) => x.t <= t); sky = sky.filter((x) => x.t > t); for (const x of now) lands(x.o, x.pa, x.pb, t);
    r.forEach((x, i) => { if (x) { R[i].push(x); when[i] = t; } }); for (const i of [0, 1, 2]) for (let o = 0; o < N; o++) said[i][o][k] = r[i] ? !over[o] && armed(i, o) : (said[i][o][k - 1] ?? false);
    for (const g of [...going.values()].sort((a, b) => a.at - b.at || a.o - b.o)) { g.who.forEach((w, n) => { g.px[n] ??= r[w]?.px; }); const [pa, pb] = g.px; if (over[g.o]) { going.delete(g.o); continue; }
      if (pa === undefined || pb === undefined) { if (t - g.at >= 3000) lost(g.o); continue; } const d = c.dry(p.orders[g.o].s, pa, pb); if ("err" in d && SEEN_BEFORE.has(d.err)) { lost(g.o); continue; }
      going.delete(g.o); if (p.land) sky.push({ o: g.o, pa, pb, t: t + p.land }); else lands(g.o, pa, pb, t); }
    if (k >= last) continue;
    const lag = p.delay / DT, heard = (j: number, o: number) => k - lag >= 0 && !!said[j][o][k - lag];
    for (let o = 0; o < N; o++) { if (!came[o] || over[o] || going.has(o) || sky.some((x) => x.o === o)) continue; if (v.serial && ([...going.keys()].some((x) => p.orders[x].seat === p.orders[o].seat) || sky.some((x) => p.orders[x.o].seat === p.orders[o].seat))) continue;
      for (const i of [0, 1, 2]) { if (!armed(i, o) || (v.wait && R[i].length <= after[o][i])) continue; const all = [0, 1, 2].filter((j) => (j === i ? true : heard(j, o))); if (all.length < 2) continue; const who = all.filter((j) => t - when[j] <= 3000).slice(0, 2); if (who.length < 2) { lost(o); continue; } going.set(o, { o, at: t, who, px: [undefined, undefined] }); break; } }
  }
  return { fills, held: held_, over };
}

const text = (p: Path, f: Fill[]) => f.map((x) => `${p.orders[x.o].kind}${x.o}@${x.t}:${x.price}`).sort().join(" "), agree = (p: Path, r: ReturnType<typeof real>, v: V) => { const m = model(p, v); return text(p, m.fills) === text(p, r.fills) && m.held.join() === r.held.join(); };
const seen: Record<string, number> = {}, note = (k: string, n = 1) => { seen[k] = (seen[k] ?? 0) + n; };
const main = () => {
  const all: { p: Path; r: ReturnType<typeof real> }[] = []; let left = VARIANTS, v = VARIANTS[0], bad = 0;
  for (let n = 0; n < PATHS; n++) {
    const p = makePath(n), who = `path ${n}`; let r: ReturnType<typeof real>; try { r = real(p); } catch (e: any) { S.ok(`${who} runs`, () => { throw e; }); if (e?.message === "todo" || ++bad > 5) return; continue; }
    // the model: the present answers to the open questions, else others that explain this path and all before it
    all.push({ p, r });
    if (!agree(p, r, v)) { const next = left.filter((x) => agree(p, r, x)).filter((x) => all.every((y) => agree(y.p, y.r, x))); if (next.length) { left = next; v = next[0]; } else { S.ok(`${who} (${p.rule === USER_RULE ? "user" : "public"}, delay ${p.delay}, land ${p.land}, ${nameOf(v)}): servers [${text(p, r.fills)}] model [${text(p, model(p, v).fills)}]`, false); all.pop(); if (++bad > 5) { console.log("... and so on"); return; } continue; } }
    S.ok(`${who} agrees`, true);
    // and what must hold whatever the model says (a run of the other server may have ended up to `delay` ago: its word was on the way)
    const once = new Set<string>(), R = [0, 1, 2].map((i) => p.reads.map((x) => x[i]));
    r.w.filled.forEach((f, j) => { const o = r.ids.get(f.id)!, q = p.orders[o].s.o, c = r.w.chain.fills[j], stop = p.orders[o].kind; note(`fill:${stop}`); note(q.buys ? "fill:buy" : "fill:sell"); note(p.rule === USER_RULE ? "fill:user" : "fill:public");
      S.ok(`${who}: the price is the worse of the three`, f.price === worseOf(q.buys, f.pa, f.pb, f.mark) && f.pa === c.pa && f.pb === c.pb); S.ok(`${who}: the worst price is kept`, q.buys ? f.price <= q.worst : f.price >= q.worst); S.ok(`${who}: both prices are through`, [f.pa, f.pb].every((x) => through(q, x)));
      if (q.reduceOnly) S.ok(`${who}: a stop only reduces`, c.before !== 0n && (c.before > 0n ? c.after >= 0n && c.after < c.before : c.after <= 0n && c.after > c.before)); else if (opensWith(q, c.before)) note("fill:opens");
      S.ok(`${who}: once`, !once.has(f.id)); once.add(f.id); const x = r.cancelled.get(o); if (x) { S.ok(`${who}: never after "stopped"`, !(x.stopped && f.t > x.t)); if (!x.stopped && f.t > x.t) note("filled after inflight"); } });
    for (const g of r.w.started) { const o = r.ids.get(g.id)!, q = p.orders[o].s.o, from = p.evs.find((e) => e.k === "accept" && e.o === o)!.step, k = g.t / DT; S.ok(`${who}: no fire without two whole runs`, g.who[0] !== g.who[1] && g.who.every((i) => { for (let b = k; b >= k - p.delay / DT; b--) { const x = R[i].slice(from, b).filter(Boolean) as Reading[]; if (complete(q, p.rule, x, 0, x.length, p.rule.needMark)) return true; } return false; })); }
    // what was exercised
    note("paths"); note("fires", r.w.filled.length); if (p.stuck) note("stuck feeds"); if (p.shifted) note("shifted feeds"); for (const d of r.w.drops) note(({ [E.worstPrice]: "gap past the worst price", [E.notHit]: "false alarm", [E.apart]: "prices apart", [E.far]: "opening too far" } as any)[d.err] ?? "no second price or signature"); for (const d of r.w.refused) note(`chain refused ${d.err}`);
    p.orders.forEach((o, i) => { if (!r.held[i]) { note("refused at the door"); return; } const from = p.evs.find((e) => e.k === "accept" && e.o === i)!.step, id = [...r.ids].find(([, x]) => x === i)![0], x = r.w.books[0]!.get(id)!; if (x.why) note(`ended:${x.why}`);
      for (const j of [0, 1, 2]) { const y = R[j].slice(from).filter(Boolean) as Reading[]; let run = false, whole = false; for (let n = 1; n <= y.length; n++) { if (through(o.s.o, y[n - 1].px)) { run = true; whole ||= complete(o.s.o, p.rule, y, 0, n, false); } else { if (run && !whole) note("spikes ignored"); run = whole = false; } } }
      const cx = r.cancelled.get(i); if (cx && !once.has(id)) { note("cancels"); if ([0, 1, 2].filter((j) => { const y = R[j].slice(from).filter(Boolean) as Reading[], a = R[j].slice(from, cx.t / DT).filter(Boolean).length; for (let n = a + 1; n <= y.length; n++) if (complete(o.s.o, p.rule, y, 0, n, p.rule.needMark)) return true; return false; }).length >= 2) note("cancels that mattered"); } });
  }
  console.log(`${WHICH}: open questions answered by the book: ${nameOf(v)}${left.length > 1 && left !== VARIANTS ? ` (also possible: ${left.slice(1).map(nameOf).join(", ")})` : ""}`);
  console.log(Object.entries(seen).sort(([a], [b]) => (a < b ? -1 : 1)).map(([k, n]) => `${k} ${n}`).join(", "));
  for (const k of ["fires", "fill:stop", "fill:take", "fill:limit", "fill:buy", "fill:sell", "fill:user", "fill:public", "fill:opens", "spikes ignored", "gap past the worst price", "false alarm", "prices apart", "opening too far", "cancels", "cancels that mattered", "stuck feeds", "shifted feeds", "ended:position", "ended:side", "ended:key", "ended:expired", "ended:failed"]) S.ok(`not vacuous: ${k}`, (seen[k] ?? 0) > 0);
};
main(); S.end();
