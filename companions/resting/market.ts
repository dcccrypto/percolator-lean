/**
 * The resting orders of ONE market on one price server: the messages (order, cancel, list; between servers: armed, orders and cancels that one has missed), recovery after a start, the
 * twice-a-second look at the chain. Everything it needs from the server comes in through `Env`, so the same code runs in tests with three servers in one process
 * (e2e/resting-hook.ts) and in orders-server/server.ts. The fill itself (two prices, two signatures) is the server's: `env.fire`.
 */
import { PublicKey } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import * as ord from "../client/orders.js";
import { idOf, jobId, type Signed } from "../orders-server/rules.js";
import { Book } from "./book.js";
import { cancelMessage, listOk, parseCancel } from "./wire.js";
import type { Info, Reading, SeatView } from "./types.js";

export interface Env {
  me: number; now(): number; slot(): bigint;
  tell(to: number, x: unknown): void; tellAll(x: unknown): void;
  /** reads the account and keeps it up to date; rejects (with a `code`) when there is none. `isSeat`: it must be a seat of the program (else one read and no subscription) */
  watch(k: PublicKey, isSeat?: boolean): Promise<void>; isWatched(k: PublicKey): boolean;
  /** an account that holds a resting order stays loaded (the watch alone may be dropped when the table is full) */
  keep?(k: PublicKey): void;
  /** the account has no live order of this market any more: it may be dropped when the table is full */
  release?(k: PublicKey): void;
  /** what the chain says of a seat, or undefined while it has not been read */
  view(seat: string): SeatView | undefined;
  /** the portfolio that the seat owns, when the seat is read */
  portfolioOf(seat: string): PublicKey | undefined;
  /** the last reading of the market (price, mark) */
  last(): Reading | undefined;
  /** the servers that are linked now (a start announces itself to them once it is ready: what they said while it was not is lost) */
  linked?(): number[];
  /** the server's own limits for junk: a reason to refuse this seat's order now (own broken fills, refused fills of the last hour), or nothing */
  refuse?(seat: string, reduceOnly: boolean): string | undefined;
  /** the feed reads a market that nobody has open only rarely: say that orders wait here */
  hot(): void;
  /** the server builds the fill of a due order: two prices, two signatures */
  fire(i: Info): void;
  /** the fill of `id` is over, whichever way: the server forgets what it held for it */
  reset(id: string): void;
  log(...a: unknown[]): void;
}
type Back = (x: unknown) => void;
/** a message to a peer is at most 4,096 bytes: an id is about 70 bytes, so a part holds 30 (about 2.2 KB); 700 parts = 21,000 orders, more than a pool may hold */
const IDS_PER_PART = 30, MOST_PARTS = 700;
const pk = (s: unknown) => new PublicKey(String(s));

export class RestMarket {
  ready = false; private forgot = 0; private sent = 0;
  /** seat -> its portfolio, for every account that is kept loaded for a live order */
  private kept = new Map<string, PublicKey>();
  private hold(s: PublicKey, p: PublicKey) { this.kept.set(s.toBase58(), p); this.env.keep?.(s); this.env.keep?.(p); }
  /** who said `armed` for an order that is not held here yet (its message is still being checked): applied when it is held, dropped after a minute */
  private early = new Map<string, { from: Set<number>; at: number }>();
  constructor(public pool: string, public book: Book, private env: Env) {}

  /** after a start: the journal first (nothing needs the chain), then the seats that still have live orders, a few at a time (a free node is slow), then take orders. Ended orders cost nothing. */
  async recover() {
    this.book.replay(); const seats = this.book.seats(), pf = new Set<string>();
    for (let i = 0; i < seats.length; i += 40) await Promise.all(seats.slice(i, i + 40).map(async (k) => {
      try { await this.env.watch(pk(k), true); const p = this.env.portfolioOf(k); if (p) { pf.add(p.toBase58()); await this.env.watch(p); } } catch (e: any) { this.env.log("rest: seat", k, e?.message); }
    }));
    for (const s of this.book.held()) this.hold(s.o.seat, s.portfolio);
    const ended = this.book.settle((s) => this.env.view(s)); this.ready = true; for (const i of this.env.linked?.() ?? []) this.open(i); this.env.log("rest:", this.pool, `${this.book.size()} orders held, ${ended.length} ended while away`);
  }

  /** `back`: where the answer goes (the app's socket); none for what a server tells another. `gossip`: pass it on to the other servers */
  async take(x: any, back: Back | undefined, gossip: boolean) {
    const say = (y: unknown) => back?.(y); let s: Signed;
    try { s = { key: pk(x.key), sig: Buffer.from(String(x.sig), "base64"), o: ord.parseOrder(Buffer.from(String(x.order), "base64")), portfolio: pk(x.portfolio) }; } catch { return say({ t: "no", id: "", code: "form", why: "not an order" }); }
    const id = idOf(s.o), job = jobId(s), seat = s.o.seat.toBase58(), me = this.env.me;
    if (!this.ready) return say({ t: "no", id, job, code: "busy", why: "this server is starting", by: me });
    // nothing is watched for a signature that is wrong; an account that is no seat costs one read and no subscription; the portfolio only when it is the seat's own
    let msg: Buffer; try { msg = ord.orderMessage(s.o); } catch (e: any) { return say({ t: "no", id, job, code: "form", why: e.message, by: me }); }
    if (!ed25519.verify(s.sig, msg, s.key.toBytes())) return say({ t: "no", id, job, code: "form", why: "wrong signature", by: me });
    try { await this.env.watch(s.o.seat, true); const own = this.env.portfolioOf(seat); if (own && !own.equals(s.portfolio)) return say({ t: "no", id, job, code: "seat", why: "not the portfolio of this seat", by: me }); await this.env.watch(s.portfolio); } catch (e: any) { return say({ t: "no", id, job, code: e?.code ?? "busy", why: e?.message ?? "try again", by: me }); }
    const view = this.env.view(seat); if (!view) return say({ t: "no", id, job, code: "busy", why: "try again", by: me });
    const why = this.env.refuse?.(seat, !!s.o.reduceOnly); if (why) return say({ t: "no", id, job, code: "spoil", why, by: me });
    const r = this.book.accept(s, view, this.env.last());
    if ("held" in r) { const e = this.early.get(id); if (e) { this.early.delete(id); for (const f of e.from) this.book.peerArmed(id, f); this.due(); } this.hold(s.o.seat, s.portfolio); say({ t: "held", id, job, by: me, state: this.book.get(id)?.state }); if (gossip) this.env.tellAll({ t: "rorder", pool: this.pool, order: x.order, sig: x.sig, key: x.key, portfolio: x.portfolio }); }
    else say({ t: "no", id, job, code: r.code, why: r.why, by: me });
  }
  async cancel(x: any, back: Back | undefined, gossip: boolean) {
    let c; try { c = parseCancel(Buffer.from(String(x.cancel), "base64"), Buffer.from(String(x.sig), "base64"), pk(x.key)); } catch { return back?.({ t: "no", id: "", code: "form", why: "not a cancel" }); }
    const me = this.env.me; if (!this.ready) return back?.({ t: "no", id: "", code: "busy", why: "this server is starting", by: me });
    try { await this.env.watch(c.seat, true); } catch (e: any) { return back?.({ t: "no", id: "", code: e?.code ?? "busy", why: e?.message ?? "try again", by: me }); }
    const view = this.env.view(c.seat.toBase58()); if (!view) return back?.({ t: "no", id: "", code: "busy", why: "try again", by: me });
    const answers = this.book.cancel(c, view); if (!answers.length) return back?.({ t: "no", id: "", code: "key", why: "this cancel is not signed by a key of the seat", by: me });
    back?.({ t: "cancelled", pool: this.pool, answers, by: me }); if (gossip) this.env.tellAll({ t: "rcancel", pool: this.pool, cancel: x.cancel, sig: x.sig, key: x.key });
  }
  /** the trader's own list, from any device: asked with a message that a key of the seat has signed (the trigger levels are not for everybody) */
  async list(x: any, back: Back) {
    let seat: PublicKey, key: PublicKey, sig: Buffer, at: bigint; const me = this.env.me;
    try { seat = pk(x.seat); key = pk(x.key); sig = Buffer.from(String(x.sig), "base64"); at = BigInt(x.slot); } catch { return back({ t: "no", id: "", code: "form", why: "not a list request" }); }
    try { await this.env.watch(seat, true); } catch (e: any) { return back({ t: "no", id: "", code: e?.code ?? "busy", why: e?.message ?? "try again", by: me }); }
    const v = this.env.view(seat.toBase58()), slot = this.env.slot(); if (!v || !v.exists) return back({ t: "no", id: "", code: "seat", why: "no such seat", by: me });
    if (!listOk(seat, at, sig, key, slot) || !(v.wallet.equals(key) || v.keys.some((k) => k.key.equals(key) && slot <= k.end))) return back({ t: "no", id: "", code: "key", why: "not signed by a key of the seat, or too old", by: me });
    back({ t: "orders", pool: this.pool, seat: x.seat, slot: `${slot}`, by: me, orders: this.rows(seat.toBase58()).map((i) => ({ id: i.id, number: `${i.s.o.seq}`, order: ord.orderMessage(i.s.o).toString("base64"), sig: Buffer.from(i.s.sig).toString("base64"), key: i.s.key.toBase58(), portfolio: i.s.portfolio.toBase58(), state: i.state, why: i.why, armedBy: i.armedBy, at: i.receivedAt, endedAt: i.endedAt })) });
  }
  /** every live order and the 50 that ended last */
  private rows(seat: string): Info[] { const all = this.book.list(seat), live = (i: Info) => i.state === "waiting" || i.state === "armed" || i.state === "firing" || i.state === "sent"; return [...all.filter(live), ...all.filter((i) => !live(i)).sort((a, b) => (b.endedAt ?? 0) - (a.endedAt ?? 0)).slice(0, 50)].sort((a, b) => (a.s.o.seq < b.s.o.seq ? -1 : 1)); }
  /** news between the servers: who is armed; orders and cancels that a server has missed (they check themselves: a signature and the chain) */
  hear(x: any) {
    if (!this.ready) return;
    if (x.t === "rarmed") { const id = String(x.id), from = Number(x.from); if (this.book.get(id)) { this.book.peerArmed(id, from); this.due(); } else if (this.early.size < 5000 || this.early.has(id)) { const e = this.early.get(id) ?? { from: new Set<number>(), at: this.env.now() }; e.from.add(from); this.early.set(id, e); } } else if (x.t === "rdis") this.book.peerDisarmed(String(x.id), Number(x.from));
    else if (x.t === "rorder") this.take(x, undefined, false).catch((e) => this.env.log("rorder:", e.message)); else if (x.t === "rcancel") this.cancel(x, undefined, false).catch((e) => this.env.log("rcancel:", e.message));
    else if (x.t === "rhave") this.haveFrom(x);
  }
  /** `rhave` comes in parts (a peer accepts 4,096 bytes a message): the ids of all parts together are what the sender holds; the answer is given when the last part is here */
  private haves = new Map<number, { sid: string; parts: Map<number, string[]>; of: number; at: number }>();
  private haveFrom(x: any) {
    const from = Number(x.from), of = Number.isInteger(x.of) && x.of >= 1 && x.of <= MOST_PARTS ? Number(x.of) : 1, part = Number.isInteger(x.part) ? Number(x.part) : 0, sid = String(x.sid ?? "");
    if (!Array.isArray(x.ids) || part < 0 || part >= of || !Number.isFinite(from)) return;
    let h = this.haves.get(from); if (!h || h.sid !== sid || h.of !== of) { h = { sid, parts: new Map(), of, at: this.env.now() }; this.haves.set(from, h); }
    h.parts.set(part, (x.ids as unknown[]).map(String)); if (h.parts.size < of) return;
    this.haves.delete(from); const have = new Set<string>([...h.parts.values()].flat());
    for (const s of this.book.held()) if (!have.has(idOf(s.o))) this.env.tell(from, { t: "rorder", pool: this.pool, order: ord.orderMessage(s.o).toString("base64"), sig: Buffer.from(s.sig).toString("base64"), key: s.key.toBase58(), portfolio: s.portfolio.toBase58() });
    for (const c of this.book.cancelList()) this.env.tell(from, { t: "rcancel", pool: this.pool, cancel: cancelMessage(c).toString("base64"), sig: Buffer.from(c.sig).toString("base64"), key: c.key.toBase58() });
    for (const id of this.book.armed()) this.env.tell(from, { t: "rarmed", pool: this.pool, id, from: this.env.me });   // a server that has just started missed what we said before
  }
  /** a peer link is up: say what is held and armed here */
  open(i: number) {
    if (!this.ready) return; const ids = this.book.held().map((s) => idOf(s.o)), of = Math.max(1, Math.ceil(ids.length / IDS_PER_PART)), sid = `${this.env.now()}-${++this.sent}`;
    for (let p = 0; p < of && p < MOST_PARTS; p++) this.env.tell(i, { t: "rhave", pool: this.pool, from: this.env.me, sid, part: p, of: Math.min(of, MOST_PARTS), ids: ids.slice(p * IDS_PER_PART, (p + 1) * IDS_PER_PART) });
    for (const id of this.book.armed()) this.env.tell(i, { t: "rarmed", pool: this.pool, id, from: this.env.me });
  }
  /** May this server give its signature to a fill of `pub` (seat `seat`)? Only for an order that is armed here, on its own feed (rule 2). If it may, the cancel is `inflight` from now on. */
  cosign(pub: string, seat: string): boolean { const v = this.env.view(seat); if (!v || !this.book.mayCoSign(pub, v, (q) => this.env.view(q))) return false; this.book.gave(pub); return true; }
  /** Does the book still want a fill of `pub`? Not after a cancel or an end that came meanwhile. */
  wanted(pub: string): boolean { const st = this.book.get(pub)?.state; return st === "firing" || st === "sent"; }
  gone(i: number) { this.book.peerGone(i); }
  /** a reading of this server's own feed */
  tick(r: Reading) {
    if (!this.ready) return;
    for (const id of this.book.reading(r)) this.env.tellAll({ t: "rarmed", pool: this.pool, id, from: this.env.me });
    for (const id of this.book.takeDisarmed()) this.env.tellAll({ t: "rdis", pool: this.pool, id, from: this.env.me });
    this.due();
  }
  due() { if (this.ready) for (const i of this.book.due((s) => this.env.view(s))) this.env.fire(i); }
  /** twice a second: what the chain says of the seats (rule 6), fills that never landed, orders that are due */
  sweep() {
    if (!this.ready) return;
    for (const s of this.book.held()) for (const k of [s.o.seat, s.portfolio]) if (!this.env.isWatched(k)) this.env.watch(k).then(() => this.env.keep?.(k), () => {});
    for (const seat of this.book.seats()) { const v = this.env.view(seat); if (v) this.book.chain(seat, v); }
    for (const id of this.book.expire()) this.env.reset(id);
    { const live = new Set(this.book.seats()); for (const [seat, pf] of this.kept) if (!live.has(seat)) { this.kept.delete(seat); this.env.release?.(pk(seat)); this.env.release?.(pf); } }
    if (this.book.size() > 0) this.env.hot();
    const t = this.env.now(); for (const [id, e] of this.early) if (t - e.at > 60_000) this.early.delete(id); for (const [f, h] of this.haves) if (t - h.at > 60_000) this.haves.delete(f);
    if (t - this.forgot > 600_000) { this.forgot = t; this.book.forget(t - 7 * 86_400_000); }
    this.due();
  }
}
