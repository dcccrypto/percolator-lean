/**
 * Shared harness of the resting-order tests: a model of what the chain does to a fill, and three price servers (three Books) with their own feeds and with
 * messages between them that may be late or lost. Written from DESIGN.md, IFACE.md and docs/pool-orders.md, not from resting/book.ts.
 * No network, no clock, no chain. Everything random comes from SEED (env, default 1225).
 *
 * BOOK=ref runs a test file against `resting-ref.ts` (a slow, literal book) instead of resting/book.ts; MUT=<name> breaks that book on purpose. This is how the tests
 * themselves are tested.
 *
 * Assumptions where the contract is silent (QUESTIONS-tests.md): position and qty have one unit (1e-6 of a token); `armedBy` contains the server's own index while its own
 * run is complete; the caller learns of a broken run by reading `armedBy` after a reading; `sent`/`landed`/`fireDropped` may be called for an order that is not firing.
 */
import { Keypair, PublicKey } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import * as ord from "../client/orders.js";
import type { Signed } from "../orders-server/rules.js";
import { Book, type BookCfg } from "../resting/book.js";
import { MemJournal } from "../resting/journal.js";
import { LIMITS, type Cancel, type CancelAnswer, type Info, type Journal, type Limits, type Reading, type RestNo, type Rule, type SeatView, type State } from "../resting/types.js";
import { orderHash, signCancel } from "../resting/wire.js";
import { RefBook } from "./resting-ref.js";

export const U = 1_000_000n, BIG = 10n ** 15n, SEED = Number(process.env.SEED ?? 1225), usd = (x: number) => BigInt(Math.round(x * 1e6));
export type AnyBook = Pick<Book, "recover" | "accept" | "cancel" | "reading" | "peerArmed" | "peerDisarmed" | "due" | "fireDropped" | "sent" | "landed" | "chain" | "list" | "get" | "size">;
export const WHICH = process.env.BOOK === "ref" ? `ref${process.env.MUT ? ` broken by ${process.env.MUT}` : ""}` : "resting/book.ts";
export const newBook = (cfg: BookCfg): AnyBook => (process.env.BOOK === "ref" ? new RefBook(cfg) : new Book(cfg));

/** mulberry32: the same numbers on every machine */
export class Rng {
  constructor(private a: number) {}
  f() { this.a = (this.a + 0x6d2b79f5) | 0; let t = Math.imul(this.a ^ (this.a >>> 15), 1 | this.a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }
  int(lo: number, hi: number) { return lo + Math.floor(this.f() * (hi - lo + 1)); }
  in(lo: number, hi: number) { return lo + this.f() * (hi - lo); }
  yes(p: number) { return this.f() < p; }
  pick<T>(x: readonly T[]): T { return x[this.int(0, x.length - 1)]; }
  gauss() { return Math.sqrt(-2 * Math.log(1 - this.f())) * Math.cos(2 * Math.PI * this.f()); }
  key() { return Keypair.fromSeed(Uint8Array.from({ length: 32 }, () => this.int(0, 255))); }
}

/** the counter of this repo's unit tests; a check that throws is a failed check and the rest goes on */
export class Suite {
  good = 0; bad = 0; private todo = 0;
  constructor(public name: string) {}
  ok(n: string, x: boolean | (() => boolean)) {
    let r = false, why = ""; try { r = typeof x === "function" ? x() : x; } catch (e: any) { why = String(e?.message ?? e); }
    if (r) { this.good++; return true; } this.bad++;
    if (why === "todo") { if (this.todo++ === 0) console.log(`FAIL ${n} (todo: the book is a stub; further ones are only counted)`); } else console.log(`FAIL ${n}${why ? ` (threw: ${why})` : ""}`);
    return false;
  }
  /** a group of checks; what throws outside of a check is one failure */
  part(n: string, f: () => void) { try { f(); } catch (e: any) { this.ok(`${n}: the scenario itself`, () => { throw e; }); } }
  end(): never { if (this.bad) console.log(`SEED=${SEED}`); console.log(`${this.name} [${WHICH}]: ${this.good} ok / ${this.bad} failed`); process.exit(this.bad ? 1 : 0); }
}

// ---- the chain ----
export type Seat = { addr: PublicKey; id: string; owner: Keypair; exists: boolean; keys: { key: Keypair; end: bigint }[]; restBase: bigint; restUsed: bigint; asked: boolean; pos: bigint; /** no margin for an opening */ broke: boolean; portfolio: PublicKey };
export type ChainFill = { seat: string; seq: bigint; pa: bigint; pb: bigint; mark: bigint; price: bigint; before: bigint; after: bigint; slot: bigint; o: ord.Order };
export type FillAnswer = { ok: true; price: bigint; pos: bigint } | { ok: false; err: number };
const abs = (x: bigint) => (x < 0n ? -x : x), least = (...x: bigint[]) => x.reduce((a, b) => (b < a ? b : a)), most = (...x: bigint[]) => x.reduce((a, b) => (b > a ? b : a));
export const worseOf = (buys: boolean, ...p: bigint[]) => (buys ? most(...p) : least(...p));
/** opens or turns a position (in whole or in part) */
export const opensWith = (o: ord.Order, pos: bigint) => { const against = pos !== 0n && o.buys === pos < 0n; return !(against && (o.reduceOnly || o.qty <= abs(pos))); };
export const E = { ...ord.OERR, noMargin: 1025 } as const;
/** the errors for which an honest server does not sign at all: it sees them before (rules.ts `check`, and both prices) */
export const SEEN_BEFORE = new Set<number>([E.apart, E.far, E.notHit, E.worstPrice]);

export class ChainModel {
  slot = 1000n; mark = 0n; seats = new Map<string, Seat>(); fills: ChainFill[] = [];
  /** open interest of a side as the servers see it; undefined: the sum over the seats */ oi: bigint | undefined = BIG;
  add(rng: Rng, pos: bigint, x: Partial<Seat> = {}): Seat {
    const addr = rng.key().publicKey, s: Seat = { addr, id: addr.toBase58(), owner: rng.key(), exists: true, keys: [{ key: rng.key(), end: 10n ** 9n }], restBase: ord.REST_BIT, restUsed: 0n, asked: false, pos, broke: false, portfolio: rng.key().publicKey, ...x };
    this.seats.set(s.id, s); return s;
  }
  view(id: string): SeatView {
    const s = this.seats.get(id); if (!s) return { exists: false, slot: this.slot, keys: [], wallet: PublicKey.default, restBase: 0n, restUsed: 0n, asked: false, position: 0n, sideOi: 0n };
    let side = 0n; for (const y of this.seats.values()) if (y.exists && y.pos !== 0n && y.pos > 0n === s.pos > 0n) side += abs(y.pos);
    return { exists: s.exists, slot: this.slot, keys: s.keys.map((k) => ({ key: k.key.publicKey, end: k.end })), wallet: s.owner.publicKey, restBase: s.restBase, restUsed: s.restUsed, asked: s.asked, position: s.exists ? s.pos : 0n, sideOi: this.oi ?? side };
  }
  used(s: Seat, n: bigint) { return n < s.restBase || n >= s.restBase + 64n || ((s.restUsed >> (n - s.restBase)) & 1n) === 1n; }
  /** What the program says to a fill of `s` at these two prices. Nothing changes. */
  dry(s: Signed, pa: bigint, pb: bigint, mark = this.mark): { err: number } | { price: bigint; after: bigint } {
    const o = s.o, x = this.seats.get(o.seat.toBase58()); if (!x || !x.exists) return { err: E.badSeat };
    if (!s.key.equals(x.owner.publicKey) && !x.keys.some((k) => k.key.publicKey.equals(s.key) && this.slot <= k.end)) return { err: E.notTrader };
    if (!o.resting) return { err: E.badOrder };
    if (this.used(x, o.seq)) return { err: E.usedUp };
    if (this.slot > o.lastSlot) return { err: E.expired };
    if (x.asked) return { err: E.busy };
    if (abs(pa - pb) * 10_000n > 50n * least(pa, pb)) return { err: E.apart };
    if (o.trigger && ![pa, pb].every((p) => (o.above ? p >= o.trigger! : p <= o.trigger!))) return { err: E.notHit };
    const against = x.pos !== 0n && o.buys === x.pos < 0n; if (o.reduceOnly && !against) return { err: E.badOrder };
    const opens = opensWith(o, x.pos); if (opens && [pa, pb].some((p) => abs(p - mark) * 10_000n > mark * 100n)) return { err: E.far };
    const price = worseOf(o.buys, pa, pb, mark); if (o.buys ? price > o.worst : price < o.worst) return { err: E.worstPrice };
    if (opens && x.broke) return { err: E.noMargin };
    const n = o.reduceOnly ? least(o.qty, abs(x.pos)) : o.qty; return { price, after: x.pos + (o.buys ? n : -n) };
  }
  fill(s: Signed, pa: bigint, pb: bigint, mark = this.mark): FillAnswer {
    const r = this.dry(s, pa, pb, mark); if ("err" in r) return { ok: false, err: r.err };
    const x = this.seats.get(s.o.seat.toBase58())!; this.fills.push({ seat: x.id, seq: s.o.seq, pa, pb, mark, price: r.price, before: x.pos, after: r.after, slot: this.slot, o: s.o });
    x.pos = r.after; x.restUsed |= 1n << (s.o.seq - x.restBase); return { ok: true, price: r.price, pos: x.pos };
  }
  /** op 20 */
  cancelOnChain(s: Seat, which: "all" | bigint[]) { if (which === "all") { s.restBase += 64n; s.restUsed = 0n; } else for (const n of which) s.restUsed |= 1n << (n - s.restBase); }
}

// ---- signing ----
export const signOrder = (s: Seat, i: number, x: Partial<ord.Order> & Pick<ord.Order, "buys" | "qty" | "worst">, key: Keypair = s.keys[0].key): Signed => {
  const o: ord.Order = { seat: s.addr, seq: s.restBase + BigInt(i), madeSlot: 1000n, lastSlot: 1_500_000n, resting: true, ...x };
  return { key: key.publicKey, sig: ed25519.sign(ord.orderMessage(o), key.secretKey.slice(0, 32)), o, portfolio: s.portfolio };
};
/** closes a position of this sign when the price goes against it */
export const stopOf = (s: Seat, i: number, trigger: bigint, worst: bigint, qty: bigint = ord.ALL, x: Partial<ord.Order> = {}) => signOrder(s, i, { buys: s.pos < 0n, reduceOnly: true, trigger, above: s.pos < 0n, worst, qty, ...x });
export const takeOf = (s: Seat, i: number, trigger: bigint, worst: bigint, qty: bigint = ord.ALL, x: Partial<ord.Order> = {}) => stopOf(s, i, trigger, worst, qty, { above: s.pos > 0n, ...x });
export const cancelOf = (s: Seat, o: Signed, slot = 1000n, key: Keypair = s.keys[0].key): Cancel => signCancel({ seat: s.addr, number: o.o.seq, orderHash: orderHash(o.o), slot, all: false }, key);
export const cancelAllOf = (s: Seat, slot: bigint, key: Keypair = s.keys[0].key): Cancel => signCancel({ seat: s.addr, number: 0n, orderHash: Buffer.alloc(16), slot, all: true }, key);

const LIVE = new Set<State>(["waiting", "armed", "firing", "sent"]);
export const isLive = (i: Info | undefined) => !!i && LIVE.has(i.state);
export const held = (r: { held: true; id: string } | RestNo): r is { held: true; id: string } => "held" in r && r.held === true;
export const codeOf = (r: { held: true; id: string } | RestNo) => (held(r) ? "held" : r.code);

// ---- three servers ----
export type Opts = { rule: Rule; limits?: Limits; /** ms of one step */ step?: number; delay?: (from: number, to: number) => number; lose?: (from: number, to: number) => boolean; /** ms from `sent` to the block */ land?: number;
  /** every so many ms each server says again what is armed (heals lost messages) */ resync?: number; /** the price that the servers know at the start, $30 if left out */ first?: bigint; journals?: (i: number) => Journal };
type Fire = { id: string; s: Signed; at: number; idx: number; who: [number, number]; px: (bigint | undefined)[] };
type Flight = { id: string; s: Signed; pa: bigint; pb: bigint; at: number; lands: number; /** false: the servers crashed since and know nothing of it */ known: boolean };
export const FIRE_WAIT = 3000;

export class Cluster {
  t = 0; chain = new ChainModel(); books: (AnyBook | undefined)[]; journals: Journal[]; order: string[] = []; signed = new Map<string, Signed>();
  fires = new Map<string, Fire>(); flights: Flight[] = []; private box: { to: number; from: number; id: string; armed: boolean; at: number }[] = []; private said = [new Set<string>(), new Set<string>(), new Set<string>()];
  lastRead: (Reading | undefined)[]; private readAt = [-1e9, -1e9, -1e9]; private polled = -1n; private synced = 0;
  /** what happened, for the tests */
  drops: { id: string; err: number; t: number }[] = []; started: { id: string; t: number; who: [number, number] }[] = []; refused: { id: string; err: number; t: number }[] = []; filled: { id: string; t: number; price: bigint; pa: bigint; pb: bigint; mark: bigint; who?: [number, number]; startedAt: number }[] = [];
  readonly dt: number;
  constructor(public o: Opts) { const px = o.first ?? usd(30); this.lastRead = [0, 1, 2].map(() => ({ at: 0, px, mark: px })); this.chain.mark = px; this.dt = o.step ?? 100; this.journals = [0, 1, 2].map((i) => o.journals?.(i) ?? new MemJournal()); this.books = [0, 1, 2].map((i) => this.make(i)); }
  private make(i: number) { return newBook({ me: i, servers: 3, pool: "pool", rule: this.o.rule, limits: this.o.limits ?? LIMITS, journal: this.journals[i], now: () => this.t }); }
  views = (seat: string) => this.chain.view(seat);
  each(f: (b: AnyBook, i: number) => void) { this.books.forEach((b, i) => { if (b) f(b, i); }); }
  accept(s: Signed, to: number[] = [0, 1, 2]) {
    const r = to.map((i) => this.books[i]!.accept(s, this.views(s.o.seat.toBase58()), this.lastRead[i])), h = r.find(held);
    if (h && !this.signed.has(h.id)) { this.order.push(h.id); this.signed.set(h.id, s); } return r;
  }
  cancel(c: Cancel, to: number[] = [0, 1, 2]): CancelAnswer[][] { return to.map((i) => this.books[i]!.cancel(c, this.views(c.seat.toBase58()))); }
  /** all servers read all seats */
  poll() { for (const id of this.chain.seats.keys()) this.each((b) => b.chain(id, this.views(id))); }
  crash(i: number) { this.books[i] = undefined; this.said[i].clear(); this.box = this.box.filter((m) => m.to !== i); for (const [id, f] of this.fires) if (f.who.includes(i)) this.drop(id, 0); }
  /** a new process on the old journal; the others say again what is armed, as after a new connection */
  restart(i: number) { this.books[i] = this.make(i); const r = this.books[i]!.recover(this.views); this.say(undefined, i); return r; }
  crashAll() { this.fires.clear(); this.box = []; for (const f of this.flights) f.known = false; for (const i of [0, 1, 2]) { this.books[i] = undefined; this.said[i].clear(); } }
  armedAt(i: number, id: string) { const x = this.books[i]?.get(id); return isLive(x) && x!.armedBy.includes(i); }
  private tell(from: number, to: number, id: string, armed: boolean) { if (from !== to && !this.o.lose?.(from, to)) this.box.push({ from, to, id, armed, at: this.t + (this.o.delay?.(from, to) ?? 0) }); }
  private say(from?: number, to?: number) { for (const i of [0, 1, 2]) if ((from === undefined || i === from) && this.books[i]) for (const id of this.said[i]) for (const j of [0, 1, 2]) if (to === undefined || j === to) this.tell(i, j, id, true); }
  private drop(id: string, err: number) { this.fires.delete(id); this.drops.push({ id, err, t: this.t }); this.each((b) => { if (isLive(b.get(id))) b.fireDropped(id); }); }
  private lands(f: Flight, who?: [number, number], startedAt = f.at) {
    const r = this.chain.fill(f.s, f.pa, f.pb); if (r.ok) this.filled.push({ id: f.id, t: this.t, price: r.price, pa: f.pa, pb: f.pb, mark: this.chain.mark, who, startedAt }); else this.refused.push({ id: f.id, err: r.err, t: this.t });
    if (f.known) this.each((b) => { if (b.get(f.id)) b.landed(f.id, r.ok ? undefined : r.err); }); this.poll();
  }
  /** One step of time. `r[i]`: the reading that server i made in it, if any. `mark`: the market's mark now. The order inside a step: chain news, blocks, readings, messages, prices for running fires, new fires. */
  step(r: (Reading | undefined)[], mark?: bigint) {
    this.t += this.dt; if (mark !== undefined) this.chain.mark = mark; this.chain.slot = 1000n + BigInt(Math.floor(this.t / 400));
    if (this.chain.slot !== this.polled) { this.polled = this.chain.slot; this.poll(); }
    const down = this.flights.filter((f) => f.lands <= this.t); this.flights = this.flights.filter((f) => f.lands > this.t); for (const f of down) this.lands(f);
    r.forEach((x, i) => { const b = this.books[i]; if (!x) return; this.readAt[i] = this.t; this.lastRead[i] = x; if (!b) return; b.reading(x);
      for (const id of this.order) { const now = this.armedAt(i, id), was = this.said[i].has(id); if (now !== was) { now ? this.said[i].add(id) : this.said[i].delete(id); for (const j of [0, 1, 2]) this.tell(i, j, id, now); } } });
    if (this.o.resync && this.t - this.synced >= this.o.resync) { this.synced = this.t; this.say(); }
    const come = this.box.filter((m) => m.at <= this.t); this.box = this.box.filter((m) => m.at > this.t); for (const m of come) { const b = this.books[m.to]; if (b) m.armed ? b.peerArmed(m.id, m.from) : b.peerDisarmed(m.id, m.from); }
    for (const f of [...this.fires.values()].sort((x, y) => x.at - y.at || x.idx - y.idx)) {
      if (this.fires.get(f.id) !== f) continue;
      f.who.forEach((w, n) => { if (f.px[n] === undefined && r[w]) f.px[n] = r[w]!.px; }); const [pa, pb] = f.px;
      if (!f.who.every((w) => isLive(this.books[w]?.get(f.id)))) { this.drop(f.id, 0); continue; }                 // one of the two does not sign it any more
      if (pa === undefined || pb === undefined) { if (this.t - f.at >= FIRE_WAIT) this.drop(f.id, 0); continue; }
      const d = this.chain.dry(f.s, pa, pb); if ("err" in d && SEEN_BEFORE.has(d.err)) { this.drop(f.id, d.err); continue; }
      this.fires.delete(f.id); this.each((b) => { if (isLive(b.get(f.id))) b.sent(f.id); });
      const x: Flight = { id: f.id, s: f.s, pa, pb, at: f.at, lands: this.t + (this.o.land ?? 0), known: true }; if (this.o.land) this.flights.push(x); else this.lands(x, f.who, f.at);
    }
    const want: { i: number; x: Info; idx: number }[] = []; this.each((b, i) => { for (const x of b.due(this.views)) want.push({ i, x, idx: this.order.indexOf(x.id) }); });
    for (const { x, idx } of want.sort((a, b) => a.idx - b.idx || a.i - b.i)) {
      if (this.fires.has(x.id) || this.flights.some((f) => f.known && f.id === x.id)) continue;
      const who = [...new Set(x.armedBy)].sort().filter((j) => this.books[j] && this.t - this.readAt[j] <= FIRE_WAIT).slice(0, 2); if (who.length < 2) { this.drop(x.id, 0); continue; }
      this.fires.set(x.id, { id: x.id, s: x.s, at: this.t, idx, who: who as [number, number], px: [undefined, undefined] }); this.started.push({ id: x.id, t: this.t, who: who as [number, number] });
    }
  }
  /** `ms` of time in which each server reads `px(i, t)` every `every` ms (undefined: it reads nothing). The mark is `mark(t)`, or the price of server 0. */
  run(ms: number, px: (i: number, t: number) => bigint | undefined, x: { every?: number; mark?: (t: number) => bigint } = {}) {
    const every = x.every ?? 500, end = this.t + ms;
    while (this.t < end) { const t = this.t + this.dt, m = x.mark?.(t) ?? px(0, t) ?? this.chain.mark; this.step([0, 1, 2].map((i) => { const p = t % every === 0 ? px(i, t) : undefined; return p === undefined ? undefined : { at: t, px: p, mark: m }; }), m); }
  }
  state(id: string) { return this.books.map((b) => b?.get(id)?.state); }
}
