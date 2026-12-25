/**
 * A second Book, only for testing the tests (BOOK=ref): slow and literal, every question is answered by looking at all readings since the order came. It is not the
 * product and nobody saw resting/book.ts to write it. MUT=<name> breaks one rule, see MUTANTS; every one of them must make at least one test file fail.
 */
import { ed25519 } from "@noble/curves/ed25519";
import * as ord from "../client/orders.js";
import { idOf, OWN_DOING, type Signed } from "../orders-server/rules.js";
import type { BookCfg } from "../resting/book.js";
import type { Cancel, CancelAnswer, EndWhy, Info, Reading, RestNo, SeatView } from "../resting/types.js";
import { cancelMessage, cancelOk, orderHash, parseCancel } from "../resting/wire.js";
import { PublicKey } from "@solana/web3.js";

export const MUTANTS = ["ms", "count", "gap", "mark", "alone", "selfpeer", "opens", "wake", "forgetcancel", "earlycancel", "stuckdrop", "dropclears", "cascade", "lastslot", "alwaysstopped", "worstends", "keyend", "twice", "onebad", "double", "cancelall", "anykey", "side", "smallall", "disarm", "cascade3", "strict", "unsynced", "small"] as const;
const M = (m: (typeof MUTANTS)[number]) => process.env.MUT === m;
if (process.env.MUT && !(MUTANTS as readonly string[]).includes(process.env.MUT)) throw new Error("no such mutant");
type E = { s: Signed; id: string; got: Reading[]; peers: Set<number>; out: boolean; sent: boolean; gave: boolean; end?: EndWhy; endedAt?: number; at: number };
const b64 = (x: Uint8Array) => Buffer.from(x).toString("base64"), un = (x: string) => Buffer.from(x, "base64"), abs = (x: bigint) => (x < 0n ? -x : x);

export class RefBook {
  private m = new Map<string, E>(); private dead = new Set<string>(); private all = new Map<string, bigint>(); private lastAt = -1; private born = -1e15;
  constructor(public cfg: BookCfg) {}
  private log(r: Parameters<BookCfg["journal"]["append"]>[0]) { this.cfg.journal.append(r); }
  private live(e: E | undefined): e is E { return !!e && !e.end; }
  private name(o: ord.Order) { return `${idOf(o)}/${orderHash(o).toString("hex")}`; }
  private isCancelled(o: ord.Order) { return this.dead.has(this.name(o)) || o.madeSlot <= (this.all.get(o.seat.toBase58()) ?? -1n); }
  private finish(e: E, why: EndWhy, log = true) { e.end = why; e.endedAt = this.cfg.now(); if (log && !(M("wake") && (why === "position" || why === "side"))) this.log({ k: "E", id: e.id, why, at: e.endedAt }); }
  private info(e: E): Info { const mine = this.armed(e, 1), by = [...new Set([...(mine ? [this.cfg.me] : []), ...e.peers])].sort();
    return { id: e.id, s: e.s, state: e.end === "cancelled" ? "cancelled" : e.end === "filled" ? "done" : e.end ? "ended" : e.sent ? "sent" : e.out ? "firing" : mine ? "armed" : "waiting", why: e.end, armedBy: by, receivedAt: e.at, endedAt: e.endedAt }; }
  private reached(o: ord.Order, p: bigint) { const l = o.trigger ?? o.worst, up = o.trigger ? !!o.above : !o.buys; return M("strict") ? (up ? p > l : p < l) : up ? p >= l : p <= l; }
  private armed(e: E, k: number) {
    const r = this.cfg.rule, run: Reading[] = [];
    for (const x of [...e.got].reverse()) { if (!this.reached(e.s.o, x.px) || (r.needMark && !M("mark") && !this.reached(e.s.o, x.mark))) { if (M("onebad") && run.length) continue; break; } if (!M("gap") && run.length && run[run.length - 1].at - x.at > r.maxGap) break; run.push(x); }
    return run.length > 0 && (M("count") || run.length >= r.readings * k) && (M("ms") || run[0].at - run[run.length - 1].at >= r.ms * k);
  }
  recover(views: (seat: string) => SeatView): Info[] {
    this.born = this.cfg.now();
    for (const r of this.cfg.journal.load()) {
      if (r.k === "O") { const o = ord.parseOrder(un(r.order)), id = idOf(o); this.m.set(id, { s: { o, key: new PublicKey(r.key), portfolio: new PublicKey(r.portfolio), sig: un(r.sig) }, id, got: [], peers: new Set(), out: false, sent: false, gave: false, at: r.at }); }
      else if (r.k === "C") this.apply(parseCancel(un(r.cancel), un(r.sig), new PublicKey(r.key)));
      else { const e = this.m.get(r.id); if (e) { e.end = r.why; e.endedAt = r.at; } }
    }
    const was = [...this.m.values()].filter((e) => !e.end); for (const s of new Set(was.map((e) => e.s.o.seat.toBase58()))) this.chain(s, views(s));
    return was.filter((e) => e.end).map((e) => this.info(e));
  }
  private keyOk(v: SeatView, k: PublicKey) { return k.equals(v.wallet) || v.keys.some((x) => x.key.equals(k) && (v.slot <= x.end || M("keyend"))); }
  accept(s: Signed, v: SeatView, last: Reading | undefined): { held: true; id: string } | RestNo {
    const o = s.o, no = (code: string, why = code) => ({ code, why }), id = idOf(o), seat = o.seat.toBase58(), e = this.m.get(id);
    if (!ed25519.verify(s.sig, ord.orderMessage(o), s.key.toBytes()) || !o.resting) return no("form");
    if (o.trigger && !o.reduceOnly && !M("opens")) return no("form");
    if (this.isCancelled(o) && !M("earlycancel")) return no("cancelled");
    if (e && ord.orderMessage(e.s.o).equals(ord.orderMessage(o)) && !e.end) { if (M("double")) this.log({ k: "O", pool: this.cfg.pool, order: b64(ord.orderMessage(o)), sig: b64(s.sig), key: s.key.toBase58(), portfolio: s.portfolio.toBase58(), at: 0 }); return { held: true, id }; }
    if (!v.exists) return no("seat"); if (!this.keyOk(v, s.key)) return no("key");
    if (e) return no(e.end === "cancelled" ? "cancelled" : "number"); if (!ord.restOpen(v, o.seq)) return no("number"); if (o.lastSlot < v.slot) return no("over");
    if (o.reduceOnly) { if (v.position === 0n) return no("position"); if (o.buys !== v.position < 0n && !M("side")) return no("side"); }
    const all = o.reduceOnly && o.qty === ord.ALL, px = last?.px ?? o.trigger ?? o.worst; if ((all ? M("smallall") && (abs(v.position) * px) / 1_000_000n < this.cfg.limits.minUsd : !M("small") && (o.qty * px) / 1_000_000n < this.cfg.limits.minUsd)) return no("small");
    if ([...this.m.values()].filter((x) => !x.end && x.s.o.seat.toBase58() === seat).length >= this.cfg.limits.perSeat) return no("busy"); if (this.size() >= this.cfg.limits.perPool) return no("busy");
    const at = this.cfg.now(); this.log({ k: "O", pool: this.cfg.pool, order: b64(ord.orderMessage(o)), sig: b64(s.sig), key: s.key.toBase58(), portfolio: s.portfolio.toBase58(), at });
    this.m.set(id, { s, id, got: [], peers: new Set(), out: false, sent: false, gave: false, at }); return { held: true, id };
  }
  private apply(c: Cancel): CancelAnswer[] {
    const seat = c.seat.toBase58(), of = (e: E): CancelAnswer => { if (e.end) return { state: e.end === "cancelled" ? "stopped" : "late", id: e.id }; e.end = "cancelled"; e.endedAt = this.cfg.now(); return { state: !M("alwaysstopped") && (e.gave || (this.cfg.now() - this.born < 90_000)) ? "inflight" : "stopped", id: e.id }; };
    if (c.all) { if ((this.all.get(seat) ?? -1n) < c.slot) this.all.set(seat, c.slot); return [...this.m.values()].filter((e) => !e.end && e.s.o.seat.toBase58() === seat && (M("cancelall") || e.s.o.madeSlot <= c.slot)).map(of); }
    const id = `${seat}/${c.number}`, e = this.m.get(id); this.dead.add(`${id}/${c.orderHash.toString("hex")}`); if (!e || !orderHash(e.s.o).equals(c.orderHash)) return [{ state: "unknown", id }]; return [of(e)];
  }
  cancel(c: Cancel, v: SeatView): CancelAnswer[] {
    if (!cancelOk(c) || !v.exists || (!this.keyOk(v, c.key) && !M("anykey"))) return [];
    if (!M("forgetcancel")) this.log({ k: "C", pool: this.cfg.pool, cancel: b64(cancelMessage(c)), sig: b64(c.sig), key: c.key.toBase58(), at: this.cfg.now() }); return this.apply(c);
  }
  reading(r: Reading): string[] { if (r.at <= this.lastAt) return []; this.lastAt = r.at; const out: string[] = []; for (const e of this.m.values()) if (!e.end) { const was = this.armed(e, 1); e.got.push(r); if (e.got.length > 200) e.got.shift(); if (!was && this.armed(e, 1)) out.push(e.id); } return out; }
  peerArmed(id: string, from: number) { const e = this.m.get(id); if (this.live(e) && Number.isInteger(from) && from >= 0 && from < this.cfg.servers && (from !== this.cfg.me || M("selfpeer"))) { if (M("selfpeer") && from === this.cfg.me) e.peers.add(2); else if (!M("unsynced")) e.peers.add(from); } }
  peerDisarmed(id: string, from: number) { if (!M("disarm")) this.m.get(id)?.peers.delete(from); }
  due(views: (seat: string) => SeatView): Info[] {
    const ready = [...this.m.values()].filter((e) => !e.end && this.armed(e, 1)), sum = { true: 0n, false: 0n };
    for (const e of ready) if (e.s.o.reduceOnly) { const p = abs(views(e.s.o.seat.toBase58()).position); sum[`${e.s.o.buys}`] += e.s.o.qty < p ? e.s.o.qty : p; }
    return ready.filter((e) => { const v = views(e.s.o.seat.toBase58()); if ((e.out && !M("twice")) || e.sent || !v.exists || v.asked) return false;
      const c = !M("cascade") && e.s.o.reduceOnly && v.sideOi > 0n && sum[`${e.s.o.buys}`] * 10_000n > v.sideOi * BigInt(Math.round(this.cfg.rule.cascadeShare * 10_000));
      return c ? this.armed(e, this.cfg.rule.cascadeFactor) && (e.peers.size >= 2 || M("cascade3")) : e.peers.size >= 1 || M("alone"); }).map((e) => { e.out = true; return this.info(e); });
  }
  fireDropped(id: string) { const e = this.m.get(id); if (this.live(e)) { if (!M("stuckdrop")) e.out = false; e.sent = false; if (M("dropclears")) e.peers.clear(); } }
  sent(id: string) { const e = this.m.get(id); if (this.live(e)) e.sent = e.gave = true; }
  landed(id: string, err?: number) { const e = this.m.get(id); if (!e) return; if (err === undefined) { if (e.end !== "filled") this.finish(e, "filled"); return; } if (e.end) return; e.sent = e.out = false; if (err === ord.OERR.usedUp) this.finish(e, "burnt"); else if ((OWN_DOING.has(err) && err !== ord.OERR.busy) || M("worstends")) this.finish(e, "failed"); }
  chain(seat: string, v: SeatView): string[] {
    const out: string[] = []; for (const e of this.m.values()) if (!e.end && e.s.o.seat.toBase58() === seat) { const o = e.s.o;
      const why: EndWhy | undefined = !v.exists ? "seat" : !ord.restOpen(v, o.seq) ? (e.sent ? "filled" : "burnt") : !this.keyOk(v, e.s.key) ? "key" : (M("lastslot") ? v.slot >= o.lastSlot : v.slot > o.lastSlot) ? "expired" : o.reduceOnly && v.position === 0n ? "position" : o.reduceOnly && o.buys !== v.position < 0n && !M("side") ? "side" : undefined;
      if (why) { this.finish(e, why); out.push(e.id); } } return out;
  }
  list(seat: string) { return [...this.m.values()].filter((e) => e.s.o.seat.toBase58() === seat).map((e) => this.info(e)); }
  get(id: string) { const e = this.m.get(id); return e && this.info(e); }
  size() { return [...this.m.values()].filter((e) => !e.end).length; }
}
