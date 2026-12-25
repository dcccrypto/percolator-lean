/**
 * The book of one server for one market: every resting order it holds, with its state. Pure: the caller feeds readings, chain views and messages; the book
 * answers and journals. See DESIGN.md rules 1 to 8.
 */
import { PublicKey } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import * as ord from "../client/orders.js";
import { idOf, type Signed } from "../orders-server/rules.js";
import { cancelMessage, cancelOk, orderHash } from "./wire.js";
import type { Cancel, CancelAnswer, EndWhy, Info, Journal, Limits, Reading, Rec, RestNo, Rule, SeatView, State } from "./types.js";

/** what the chain says of a seat, or undefined when it has not been read (then nothing is decided about it) */
export type Views = (seat: string) => SeatView | undefined;
export type BookCfg = { me: number; servers: number; pool: string; rule: Rule; limits: Limits; journal: Journal; now: () => number };
/** a resting order may live at most this many slots (7 days, as a trading key); the servers give 600 slots (4 min) more, because the app and the server read the slot a little differently */
export const MOST_REST_SLOTS = 1_512_000n;
/** a refusal that is not the trader's doing: the order waits for a new run and, the more often it happens, longer (5 s, 10 s ... at most 10 min); it is never ended for it */
export const SENT_MS = 90_000, FIRE_MS = 5_000, TRIES_FORGOTTEN_MS = 3_600_000, BACKOFF_MS = 5_000, BACKOFF_MAX_MS = 600_000, NO_CODE = -1; const MAX_CANCELS_PER_SEAT = 200;
/** program errors after which a fill is tried again from a fresh run (the price moved between the signature and the fill); anything else is the trader's own doing and ends the order */
export const RETRY_CODES = new Set<number>([NO_CODE, ord.OERR.busy, ord.OERR.apart, ord.OERR.worstPrice, ord.OERR.far, ord.OERR.notYet, ord.OERR.notHit, ord.OERR.full, ord.OERR.expired, ord.OERR.badQuote, ord.OERR.calm, 1024, 1034, 122]);

type Run = { startAt: number; lastAt: number; count: number };
type Entry = { id: string; seat: string; s: Signed; hash: string; state: State; why?: EndWhy; armedBy: Set<number>; receivedAt: number; endedAt?: number; run?: Run;
  /** a fill signed here is on its way */ inflight: boolean; sentAt?: number; firingAt?: number; /** cancelled while a fill may have been out: until then a cancel is still `inflight` */ outUntil?: number; /** reading time after which a new try may be made */ dropAt: number; tries: number; triedAt?: number; /** no new try before this time (ms) */ backoffUntil?: number };
const no = (code: string, why: string): RestNo => ({ code, why });
const hex = (b: Buffer) => b.toString("hex");

export class Book {
  private by = new Map<string, Entry>(); /** the ids of each seat: a seat's news must not read every order of the pool */ private ix = new Map<string, Set<string>>(); private nLive = 0; private cancels = new Map<string, Cancel[]>(); private last?: Reading; private disarmed: string[] = [];
  constructor(public cfg: BookCfg) {}

  private info(e: Entry): Info { return { id: e.id, s: e.s, state: e.state, ...(e.why ? { why: e.why } : {}), armedBy: [...e.armedBy].sort((a, b) => a - b), receivedAt: e.receivedAt, ...(e.endedAt !== undefined ? { endedAt: e.endedAt } : {}) }; }
  private put(e: Entry) { this.by.set(e.id, e); if (this.live(e)) this.nLive++; let s = this.ix.get(e.seat); if (!s) this.ix.set(e.seat, (s = new Set())); s.add(e.id); }
  private *of(seat: string): Generator<Entry> { for (const id of this.ix.get(seat) ?? []) { const e = this.by.get(id); if (e) yield e; } }
  private live = (e: Entry) => e.state !== "done" && e.state !== "cancelled" && e.state !== "ended";
  private end(e: Entry, why: EndWhy, journal = true) {
    if (!this.live(e) && e.why === why) return;
    if (this.live(e)) this.nLive--;
    if (why === "cancelled" && (e.inflight || e.state === "sent")) e.outUntil = (e.sentAt ?? this.cfg.now()) + SENT_MS;
    e.state = why === "cancelled" ? "cancelled" : why === "filled" ? "done" : "ended"; e.why = why; e.endedAt = this.cfg.now(); e.armedBy.clear(); e.run = undefined; e.inflight = false;
    if (journal) try { this.cfg.journal.append({ k: "E", id: e.id, why, at: e.endedAt }); } catch { /* recomputed from the chain at the next start */ }
  }
  private mayTradeKey(view: SeatView, key: PublicKey) { return view.wallet.equals(key) || view.keys.some((k) => k.key.equals(key) && view.slot <= k.end); }
  private cancelled(seat: string, number: bigint, hash: string, madeSlot: bigint) { return (this.cancels.get(seat) ?? []).some((c) => (c.all ? madeSlot <= c.slot : c.number === number && hex(c.orderHash) === hash)); }
  /** does the order reduce what the seat holds? */
  private static reduces(o: ord.Order, pos: bigint) { return o.buys ? pos < 0n : pos > 0n; }
  private pxOk(o: ord.Order, p: bigint) { const t = o.trigger ?? 0n; return t ? (o.above ? p >= t : p <= t) : (o.buys ? p <= o.worst : p >= o.worst); }
  private reached(o: ord.Order, r: Reading) { return this.pxOk(o, r.px) && (!!(o.trigger ?? 0n) ? !this.cfg.rule.needMark || this.pxOk(o, r.mark) : this.pxOk(o, r.mark)); }
  private count(seat: string) { let n = 0; for (const e of this.of(seat)) if (this.live(e)) n++; return n; }

  private load(r: Rec) {
    if (r.k === "O") { const s: Signed = { key: new PublicKey(r.key), sig: Buffer.from(r.sig, "base64"), o: ord.parseOrder(Buffer.from(r.order, "base64")), portfolio: new PublicKey(r.portfolio) }, id = idOf(s.o), have = this.by.get(id); if (have && this.live(have)) return;
      this.put({ id, seat: s.o.seat.toBase58(), s, hash: hex(orderHash(s.o)), state: "waiting", armedBy: new Set(), receivedAt: r.at, inflight: false, dropAt: -1, tries: 0 }); }
    else if (r.k === "C") { const msg = Buffer.from(r.cancel, "base64"), c = parseCancelBytes(msg, Buffer.from(r.sig, "base64"), new PublicKey(r.key)); this.addCancel(c); }
    else if (r.k === "S") { const e = this.by.get(r.id); if (e && this.live(e) && this.cfg.now() - r.at < SENT_MS) { e.inflight = true; e.sentAt = r.at; } }   // not `sent`: it watches again at once, but a cancel is still `inflight` until the blockhash of that fill is dead
    else { const e = this.by.get(r.id); if (e) this.end(e, r.why, false); }
  }
  private knows(c: Cancel) { return (this.cancels.get(c.seat.toBase58()) ?? []).some((x) => x.all === c.all && x.number === c.number && x.slot === c.slot && hex(x.orderHash) === hex(c.orderHash)); }
  private addCancel(c: Cancel) {
    const k = c.seat.toBase58(), v = this.cancels.get(k) ?? []; if (v.some((x) => x.all === c.all && x.number === c.number && x.slot === c.slot && hex(x.orderHash) === hex(c.orderHash))) return;
    v.push(c); if (v.length > MAX_CANCELS_PER_SEAT) v.shift(); this.cancels.set(k, v);
    for (const e of this.of(k)) if (this.live(e) && this.cancelled(k, e.s.o.seq, e.hash, e.s.o.madeSlot)) this.end(e, "cancelled", false);
  }

  /** Replay the journal, then `chain` for every seat. Safe to call once at start. Returns what ended while the server was away. */
  recover(views: Views): Info[] { this.replay(); return this.settle(views); }
  /** the journal alone: no chain needed. Afterwards `seats()` names the seats that have live orders */
  replay(): void { for (const r of this.cfg.journal.load()) if (r.k === "E" || r.k === "S" || r.pool === this.cfg.pool) this.load(r); }
  /** the chain's word about every seat that has orders: ends what ended while the server was away */
  settle(views: Views): Info[] {
    const out: Info[] = []; for (const seat of [...this.ix.keys()]) { const v = views(seat); if (v) for (const id of this.chain(seat, v)) out.push(this.info(this.by.get(id)!)); }
    return out;
  }

  /** A new order (rules 1, 7). Journals it before it returns; returns the refusal or `held`. The same order again = `held` again, nothing new. */
  accept(s: Signed, view: SeatView, last: Reading | undefined): { held: true; id: string } | RestNo {
    const o = s.o, id = idOf(o), seat = o.seat.toBase58(), L = this.cfg.limits, hash = hex(orderHash(o));
    if (!o.resting || (o.seq & ord.REST_BIT) === 0n) return no("form", "this is not a resting order");
    let msg: Buffer; try { msg = ord.orderMessage(o); } catch (e: any) { return no("form", e.message); }
    if (!ed25519.verify(s.sig, msg, s.key.toBytes())) return no("form", "wrong signature");
    const have = this.by.get(id); if (have && this.live(have) && Buffer.compare(Buffer.from(have.s.sig), Buffer.from(s.sig)) === 0 && ord.orderMessage(have.s.o).equals(msg) && have.s.key.equals(s.key)) return { held: true, id };
    if (have) return have.why === "cancelled" ? no("cancelled", "this order was cancelled") : no("number", "this number is taken here");
    if ((o.trigger ?? 0n) !== 0n && !o.reduceOnly) return no("form", "an order with a trigger only reduces: a stop loss and a take profit close, they never open");
    if (!view.exists) return no("seat", "no such seat");
    if (!this.mayTradeKey(view, s.key)) return no("key", "this key may not trade for the seat");
    if (o.lastSlot < view.slot) return no("over", "its last slot has passed");
    if (o.lastSlot > view.slot + MOST_REST_SLOTS + 600n) return no("long", "it lives longer than 7 days");
    if (!ord.restOpen(view, o.seq)) return no("number", "this number is used, cancelled or not in the window of the seat");
    if (this.cancelled(seat, o.seq, hash, o.madeSlot)) return no("cancelled", "this order was cancelled before it came");
    if (o.reduceOnly) { if (view.position === 0n) return no("position", "there is no position to reduce"); if (!Book.reduces(o, view.position)) return no("side", "this order would not reduce the position of the seat"); }
    const px = last?.px ?? this.last?.px; const q = o.reduceOnly && (o.qty === ord.ALL || o.qty >= abs(view.position)) ? undefined : o.qty;
    if (q !== undefined) { if (px === undefined) return no("price", "no live price"); if ((q * px) / 1_000_000n < L.minUsd) return no("small", `from ${L.minUsd} (1e-6 USD)`); }
    if (this.count(seat) >= L.perSeat) return no("limit", `at most ${L.perSeat} resting orders for a seat`);
    if (this.size() >= L.perPool) return no("busy", "this pool holds as many resting orders as it can");
    const at = this.cfg.now(); try { this.cfg.journal.append({ k: "O", pool: this.cfg.pool, order: msg.toString("base64"), sig: Buffer.from(s.sig).toString("base64"), key: s.key.toBase58(), portfolio: s.portfolio.toBase58(), at }); } catch { return no("busy", "try again"); }
    this.put({ id, seat, s, hash, state: "waiting", armedBy: new Set(), receivedAt: at, inflight: false, dropAt: -1, tries: 0 }); return { held: true, id };
  }

  /** A cancel (rule 4). Journals it. For an order that is not here yet it is kept, so the order is refused when it comes. */
  cancel(c: Cancel, view: SeatView): CancelAnswer[] {
    if (!cancelOk(c) || !view.exists || !this.mayTradeKey(view, c.key)) return [];
    const seat = c.seat.toBase58(), msg = cancelMessage(c); const mine = [...this.of(seat)].filter((e) => (c.all ? e.s.o.madeSlot <= c.slot : e.s.o.seq === c.number && e.hash === hex(c.orderHash)));
    const out: CancelAnswer[] = [];
    if (!(mine.length === 0 && this.knows(c))) try { this.cfg.journal.append({ k: "C", pool: this.cfg.pool, cancel: msg.toString("base64"), sig: Buffer.from(c.sig).toString("base64"), key: c.key.toBase58(), at: this.cfg.now() }); } catch { return []; }   // the same cancel again, with nothing it can still end, is not written again
    for (const e of mine) {
      if (!this.live(e)) { out.push({ state: e.why !== "cancelled" ? "late" : e.outUntil !== undefined && this.cfg.now() < e.outUntil ? "inflight" : "stopped", id: e.id }); continue; }
      // "inflight": a fill may land until its blockhash dies (it is being built here, or it is out); the chain has the last word
      out.push({ state: e.state === "sent" || (e.inflight && this.cfg.now() - (e.sentAt ?? 0) <= SENT_MS) ? "inflight" : "stopped", id: e.id });
    }
    this.addCancel(c); // ends the live ones (not journaled again: the C record says it)
    if (!mine.length) out.push({ state: "unknown", id: c.all ? "all" : `${seat}/${c.number}` });
    return out;
  }

  /** A new reading of the market (rule 2). Returns the ids that became armed on THIS server with it. */
  reading(r: Reading): string[] {
    if (this.last && r.at <= this.last.at) return []; this.last = r; const R = this.cfg.rule, armed: string[] = [];
    for (const e of this.by.values()) {
      if (!this.live(e)) continue;
      if (this.reached(e.s.o, r)) { e.run = e.run && r.at - e.run.lastAt <= R.maxGap ? { ...e.run, lastAt: r.at, count: e.run.count + 1 } : { startAt: r.at, lastAt: r.at, count: 1 }; } else e.run = undefined;
      const ok = !!e.run && e.run.count >= R.readings && e.run.lastAt - e.run.startAt >= R.ms;
      if (ok && e.state === "waiting") { e.state = "armed"; e.armedBy.add(this.cfg.me); armed.push(e.id); }
      else if (!ok && (e.state === "armed" || e.state === "firing")) { e.state = "waiting"; e.armedBy.delete(this.cfg.me); this.disarmed.push(e.id); }
    }
    return armed;
  }
  /** ids whose run broke since the last call: tell the other servers */
  takeDisarmed(): string[] { const d = this.disarmed; this.disarmed = []; return d; }

  /** The other server `from` says it is armed for `id` (peers are not trusted for anything else: the order must be held here). */
  peerArmed(id: string, from: number): void { const e = this.by.get(id); if (e && this.live(e) && from !== this.cfg.me && from >= 0 && from < this.cfg.servers) e.armedBy.add(from); }
  /** The other server says it is not armed any more (its run broke). */
  peerDisarmed(id: string, from: number): void { const e = this.by.get(id); if (e && from !== this.cfg.me) e.armedBy.delete(from); }
  /** A peer link is down: what it said is no more. */
  peerGone(from: number): void { for (const e of this.by.values()) if (from !== this.cfg.me) e.armedBy.delete(from); }

  /** cascade (DESIGN: push): the orders that are armed and reduce the same side close more than `cascadeShare` of that side's open interest. `sums` is read once per pass, not once per order */
  private sums(views: Views): { buy: bigint; sell: bigint } {
    // what the armed closes of a seat can close is at most its position, however many orders it holds: the sum is taken seat by seat
    const per = new Map<string, bigint>(), s = { buy: 0n, sell: 0n };
    for (const x of this.by.values()) if (this.live(x) && (x.state === "armed" || x.state === "firing" || x.state === "sent") && x.s.o.reduceOnly) { const k = `${x.seat}/${x.s.o.buys}`; per.set(k, (per.get(k) ?? 0n) + x.s.o.qty); }
    for (const [k, q] of per) { const seat = k.slice(0, k.lastIndexOf("/")), p = abs(views(seat)?.position ?? 0n); s[k.endsWith("/true") ? "buy" : "sell"] += q < p ? q : p; }
    return s;
  }
  private cascade(e: Entry, views: Views, sums = this.sums(views)): boolean {
    const R = this.cfg.rule, oi = views(e.seat)?.sideOi ?? 0n, sum = e.s.o.buys ? sums.buy : sums.sell;
    return sum > 0n && (oi <= 0n || sum * 1_000_000n > BigInt(Math.round(R.cascadeShare * 1_000_000)) * oi);   // side unknown: careful
  }
  private need(e: Entry, views: Views, sums?: { buy: bigint; sell: bigint }): { servers: number; long: boolean } { const c = this.cascade(e, views, sums); return { servers: c ? this.cfg.servers : 2, long: c }; }
  private longEnough(e: Entry, long: boolean) { const R = this.cfg.rule, f = long ? R.cascadeFactor : 1; return !!e.run && e.run.count >= R.readings * f && e.run.lastAt - e.run.startAt >= R.ms * f; }

  /** Orders that this server should now build a fill for: armed here, armed on enough others (two, or all three in a cascade), seat free. Each is returned once until `fireDropped`/`landed`. */
  due(views: Views): Info[] {
    const out: Info[] = []; let sums: { buy: bigint; sell: bigint } | undefined;
    for (const e of this.by.values()) {
      if (e.state !== "armed" || !e.armedBy.has(this.cfg.me) || (this.last && this.last.at <= e.dropAt) || this.cfg.now() < (e.backoffUntil ?? 0)) continue;
      if (e.armedBy.size < 2) continue;                                      // two are needed in any case: nothing else is worked out before
      const v = views(e.seat); if (!v || !v.exists || v.asked) continue; const n = this.need(e, views, (sums ??= this.sums(views)));
      if (e.armedBy.size < n.servers || !this.longEnough(e, n.long)) continue;
      e.state = "firing"; e.firingAt = this.cfg.now(); out.push(this.info(e));
    }
    return out;
  }
  /** May this server give its signature to a fill of `id`? Only for an order that is armed on its own feed (rule 2: two servers, each on its own readings). */
  mayCoSign(id: string, view: SeatView, views: Views): boolean {
    const e = this.by.get(id); if (!e || !this.live(e) || !e.armedBy.has(this.cfg.me) || !view.exists || view.asked) return false;
    const n = this.need(e, views); return e.armedBy.size >= n.servers && this.longEnough(e, n.long);
  }
  /** The fill for `id` was dropped before it went out (the next price was back outside, the worst price passed, no second signature): watching goes on. */
  fireDropped(id: string): void { const e = this.by.get(id); if (!e || !this.live(e)) return; e.dropAt = this.last?.at ?? -1; e.state = e.run && e.armedBy.has(this.cfg.me) ? "armed" : "waiting"; }   // `inflight` stays: a signature that was given can still be used by the other server
  /** This server has given a signature of a fill of `id` to another one (or has taken one): from now on the fill can go out without it, so a cancel is `inflight` until the blockhash is dead. */
  gave(id: string): void { const e = this.by.get(id); if (e && this.live(e) && (!e.inflight || this.cfg.now() - (e.sentAt ?? 0) > SENT_MS / 2)) { e.inflight = true; e.sentAt = this.cfg.now(); try { this.cfg.journal.append({ k: "S", id, at: e.sentAt }); } catch { /* the cancel answers `inflight` for a while after a start anyway */ } } }
  /** The fill was signed and sent. */
  sent(id: string): void { const e = this.by.get(id); if (e && this.live(e)) { e.state = "sent"; e.inflight = true; e.sentAt = this.cfg.now(); try { this.cfg.journal.append({ k: "S", id, at: e.sentAt }); } catch { /* the cancel answers `inflight` for a while after a start anyway */ } } }
  /** A fill that was sent and has not landed after `ms` (its blockhash is dead) is over: watching starts again from a fresh run. */
  expire(ms = SENT_MS): string[] { const t = this.cfg.now(), out: string[] = [];
    // a fill that was started here and never went out (the other server dropped it and this one was not told): watching goes on
    for (const e of this.by.values()) if (e.state === "firing" && t - (e.firingAt ?? t) > FIRE_MS) { e.state = e.run && e.armedBy.has(this.cfg.me) ? "armed" : "waiting"; e.dropAt = this.last?.at ?? -1; out.push(e.id); }
    for (const e of this.by.values()) if (e.state === "sent" && t - (e.sentAt ?? t) > ms) { e.state = "waiting"; e.inflight = false; e.run = undefined; e.armedBy.delete(this.cfg.me); e.dropAt = this.last?.at ?? -1; this.disarmed.push(e.id); out.push(e.id); } return out; }
  /** The chain's word about a fill of ours: ok, or the program's error code (own doing: no margin, used up...). */
  landed(id: string, err?: number): void {
    const e = this.by.get(id); if (!e) return;
    // The fill landed, as far as this server has read the chain: that is `processed`, and the cluster may drop that block (the fill is then sent on, but it may not land again).
    // So the order is not over yet: it is `sent`, and the seat that shows its number used (`chain`) ends it; if that never comes, `expire` watches again after the blockhash is dead.
    if (err === undefined) { if (this.live(e)) { if (e.state !== "sent") { e.state = "sent"; e.sentAt = this.cfg.now(); try { this.cfg.journal.append({ k: "S", id, at: e.sentAt }); } catch { /* see `sent` */ } } e.inflight = true; } return; }
    if (!this.live(e)) return;
    if (!Number.isFinite(err)) err = NO_CODE;
    const t = this.cfg.now(); if (e.triedAt !== undefined && t - e.triedAt > TRIES_FORGOTTEN_MS) e.tries = 0; e.tries++; e.triedAt = t;
    // `inflight` stays: the refusal is of one fill, and another that was signed may still land (it is cleared by time, or by the chain)
    if (RETRY_CODES.has(err)) { e.backoffUntil = t + Math.min(BACKOFF_MAX_MS, BACKOFF_MS * 2 ** Math.min(e.tries - 1, 10)); e.dropAt = this.last?.at ?? -1; e.run = undefined; e.armedBy.delete(this.cfg.me); e.state = "waiting"; this.disarmed.push(e.id); return; }
    if (err === ord.OERR.usedUp) { this.end(e, "burnt"); return; }
    this.end(e, "failed");
  }

  /** New news of a seat (rule 6): ends what must end. Returns the ids ended. */
  chain(seat: string, view: SeatView): string[] {
    const out: string[] = [];
    for (const e of this.of(seat)) {
      if (!this.live(e)) continue; const o = e.s.o; let why: EndWhy | undefined;
      if (!view.exists) why = "seat";
      else if (!this.mayTradeKey(view, e.s.key)) why = "key";
      else if (!ord.restOpen(view, o.seq)) why = e.state === "sent" ? "filled" : "burnt";
      else if (o.lastSlot < view.slot) why = "expired";
      else if (o.reduceOnly && view.position === 0n) why = "position";
      else if (o.reduceOnly && !Book.reduces(o, view.position)) why = "side";
      if (why) { this.end(e, why); out.push(e.id); }
    }
    return out;
  }
  /** Rule 8: all that is known of a seat, ended ones included. */
  list(seat: string): Info[] { return [...this.of(seat)].sort((a, b) => (a.s.o.seq < b.s.o.seq ? -1 : a.s.o.seq > b.s.o.seq ? 1 : 0)).map((e) => this.info(e)); }
  get(id: string): Info | undefined { const e = this.by.get(id); return e && this.info(e); }
  /** how many live orders */
  size(): number { return this.nLive; }
  /** ids that this server has armed (for a peer that has just connected) */
  armed(): string[] { return [...this.by.values()].filter((e) => this.live(e) && e.armedBy.has(this.cfg.me)).map((e) => e.id); }
  /** the live orders and every cancel, for a server that has missed them */
  held(): Signed[] { return [...this.by.values()].filter((e) => this.live(e)).map((e) => e.s); }
  cancelList(): Cancel[] { return [...this.cancels.values()].flat(); }
  /** the seats that have live orders (for the server: which accounts to watch) */
  seats(): string[] { return [...new Set([...this.by.values()].filter((e) => this.live(e)).map((e) => e.seat))]; }
  /** forget what ended long ago (memory only; the journal keeps it) */
  forget(before: number) { for (const [id, e] of this.by) if (!this.live(e) && (e.endedAt ?? 0) < before) { this.by.delete(id); const s = this.ix.get(e.seat); s?.delete(id); if (s && !s.size) this.ix.delete(e.seat); } }
}
const abs = (x: bigint) => (x < 0n ? -x : x);
function parseCancelBytes(msg: Buffer, sig: Uint8Array, key: PublicKey): Cancel { const number = msg.readBigUInt64LE(40), all = number === (1n << 64n) - 1n; return { seat: new PublicKey(msg.subarray(8, 40)), number, orderHash: Buffer.from(msg.subarray(48, 64)), slot: msg.readBigUInt64LE(64), all, key, sig }; }
export const triggerReached = (o: ord.Order, p: bigint) => { const t = o.trigger ?? 0n; return t ? (o.above ? p >= t : p <= t) : (o.buys ? p <= o.worst : p >= o.worst); };
export type { EndWhy };
