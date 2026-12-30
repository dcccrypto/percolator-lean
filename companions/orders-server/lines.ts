/**
 * The news of the chain (accounts, logs, slots) over several lines to the node. A paid node takes 1,000 subscriptions on a line (Helius, measured on 30 Dec 2026) and refuses the next one, and web3.js asks a refused one
 * again at once, for ever. Here each line stays under the limit and the next line is opened when it is needed. A refusal is counted and said; what was refused waits, and is asked again a few at a time. What has no news
 * is `blind`: the server reads it before it decides anything by it.
 */
import { Connection, type PublicKey } from "@solana/web3.js";
import { RETRY_MS } from "./patient.js";

export type News = { kind: "account" | "logs"; key: PublicKey; f: (x: any, c: any) => void; /** of a market: it finds a place before any seat */ keep: boolean; line?: Line; id: number; /** asked at; taken by the node (first at, last at; 0: not) */ asked: number; first: number; on: number };
export type Line = { conn: Connection; w: any; nr: number; at: number; /** since when it is open; 0: it is not */ up: number; downAt: number; /** when its socket was last asked for */ tried: number; /** the last slot that it told, on this connection */ heard: number; /** what is asked here, with the slots */ subs: Map<string, News>; /** no more than this goes on it, since a refusal */ most: number; again: number };
type Options = { rpc: string; /** the first is asked first */ addr: string[]; /** subscriptions on a line; of these for markets alone; lines for all; lines more for markets alone */ most?: number; spare?: number; lines?: number; more?: number; /** ms: a line that tells no slot for so long tells nothing else either; then it is made anew; a full line is tried again */ quiet?: number; dead?: number; again?: number; slot: (n: number) => void; log: (...a: any[]) => void; now?: () => number };

const /** an answer to a subscription is late */ ASKED_MS = 1_500, /** a full line is tried again with so many more */ FEW = 50, /** asked in one go by `tend` */ GO = 100;
const nameOf = (method: string, args: any[]) => (method.startsWith("account") ? `account ${args[0]}` : method.startsWith("logs") ? `logs ${args[0]?.mentions?.[0]}` : "slot"), name = (n: News) => `${n.kind} ${n.key.toBase58()}`;

export class Lines {
  readonly all: Line[] = []; readonly waiting = new Set<News>(); refused = 0; drops = 0; private said = { at: 0, n: 0 }; private never = 0; private o: Required<Options>;
  constructor(o: Options) { this.o = { most: 950, spare: 50, lines: 8, more: 2, quiet: 5_000, dead: 10_000, again: 30_000, now: Date.now, ...o }; }
  /** one more line. web3.js connects again to its first address for ever, so the address is put in where the socket is made: a connection that told no slot, or lived less than 10 s, sends us to the next one; after a good one we start at the first again */
  open(): Line {
    const { rpc, addr, log, now } = this.o, conn = new Connection(rpc, { wsEndpoint: addr[0], commitment: "processed" }), w = (conn as any)._rpcWebSocket, make = w.webSocketFactory, call = w.call.bind(w), l: Line = { conn, w, nr: this.all.length, at: 0, up: 0, downAt: now(), tried: now(), heard: 0, subs: new Map(), most: this.o.most, again: 0 }; if (typeof make !== "function") throw new Error("this web3.js makes its sockets in another way"); let told = 0;
    const next = (good: boolean) => { l.at = good ? 0 : (l.at + 1) % addr.length; l.up = 0; l.downAt = now(); l.heard = 0; for (const n of l.subs.values()) n.on = 0; this.drops++; if (now() - told > 10_000) { told = now(); log("websocket closed, next:", this.name(l), `line ${l.nr}`); } };
    w.webSocketFactory = (_: string, x: any) => { l.tried = now(); return make(addr[l.at], x); }; w.on("open", () => { l.up = now(); l.heard = 0; l.most = this.o.most; for (const n of l.subs.values()) n.asked = now(); log("websocket open:", this.name(l), `line ${l.nr}`); });
    w.on("close", () => next(l.heard > 0 && now() - l.up > 10_000)); w.on("error", () => { if (!l.up) next(false); }); // one that never opened says only this
    // web3.js hears of no refusal: it gets a number that no node gives (below 0), and lets go of the subscription when we do
    w.call = async (method: string, args: any[], ...rest: any[]) => {
      if (/Unsubscribe$/.test(method)) { if (args[0] >= 0) try { await call(method, args, ...rest); } catch { /* the socket is closing and it ends with it, or the node knows nothing of it: web3.js would ask again at once, for ever, and no timer would run */ } return true; } if (!/Subscribe$/.test(method)) return call(method, args, ...rest); const id = nameOf(method, args);
      try { const y = await call(method, args, ...rest), n = l.subs.get(id); if (n) { n.on = now(); n.first ||= n.on; } return y; }
      catch (e: any) { if (e instanceof Error) { await new Promise((ok) => setTimeout(ok, RETRY_MS)); throw e; } /* the socket is closing: web3.js would ask again without a pause until it is told so */ this.no(l, id, String(e?.message ?? e)); return --this.never; }
    };
    conn.onSlotChange((s) => { l.heard = now(); if (this.first() === l) this.o.slot(s.slot); }); this.all.push(l); return l;
  }
  name(l: Line) { return l.at === this.o.addr.length - 1 ? "free" : "paid"; }
  /** the slots come from one line, the first that tells them */
  private first() { const t = this.o.now(); return this.all.find((l) => l.heard && t - l.heard < 2_000) ?? this.all[0]; }
  private no(l: Line, id: string, why: string) {
    const t = this.o.now(), n = l.subs.get(id); this.refused++; l.most = Math.max(1, 1 + [...l.subs.values()].filter((x) => x.on).length); l.again = t + this.o.again;
    if (n) setImmediate(() => { if (l.subs.get(id) !== n) return; this.off(n); this.wait(n); });
    if (t - this.said.at > 10_000) { this.o.log(`the node refuses subscriptions: ${why}; ${this.refused - this.said.n} since the last line, on lines with ${this.count()}`); this.said = { at: t, n: this.refused }; }
  }
  /** a line with room, or a new one */
  private place(keep: boolean): Line | undefined {
    const { spare, lines, more, now } = this.o, t = now(), room = (l: Line) => l.subs.size + 1 < l.most - (keep ? 0 : spare), fits = this.all.filter(room), dead = (l: Line) => !l.up && t - l.downAt > 10_000;
    return fits.find((l) => l.up) ?? fits.find((l) => !dead(l)) ?? (this.all.length < lines + (keep ? more : 0) ? this.open() : undefined) ?? (this.all.some((l) => l.up) ? undefined : fits[0]);
  }
  /** is there room for one more seat? (asks nothing) */
  room() { const { spare, lines, now } = this.o, t = now(), up = this.all.some((l) => l.up); return this.all.length < lines || this.all.some((l) => l.subs.size + 1 < l.most - spare && (l.up || !up || t - l.downAt <= 10_000)); }
  private on(n: News): boolean {
    const l = this.place(n.keep); if (!l) return false; n.line = l; n.asked = this.o.now(); n.on = 0; l.subs.set(name(n), n);
    n.id = n.kind === "account" ? l.conn.onAccountChange(n.key, n.f, "processed") : l.conn.onLogs(n.key, n.f, "processed"); return true;
  }
  private off(n: News) { const l = n.line; if (!l) return; l.subs.delete(name(n)); n.line = undefined; n.on = 0; (n.kind === "account" ? l.conn.removeAccountChangeListener(n.id) : l.conn.removeOnLogsListener(n.id)).catch(() => {}); }
  add(kind: News["kind"], key: PublicKey, f: News["f"], keep: boolean): News { const n: News = { kind, key, f, keep, id: -1, asked: 0, first: 0, on: 0 }; if (!this.on(n)) this.wait(n); return n; }
  /** (what was read of it before it finds a place counts no more then) */
  private wait(n: News) { n.first ||= 1; this.waiting.add(n); }
  drop(n: News) { this.waiting.delete(n); this.off(n); }
  /** no news comes of this for sure. `seen`: when it was read or heard of last; what was read before its line came back may be from before the break */
  blind(n: News, seen: number) { const t = this.o.now(), l = n.line; return !l || !l.up || (l.heard ? t - l.heard : t - l.up) > this.o.quiet || (!n.on && (n.first > 0 || t - n.asked > ASKED_MS)) || (n.on > n.first && seen < n.on); }
  /** it was read before its news began, so something may have been missed: read it soon */
  early(n: News, seen: number) { return n.on > 0 && seen < n.on; }
  /** once a second: what waits is asked again where there is room, markets first; a line that says nothing is made anew */
  tend() {
    const t = this.o.now(); for (const l of this.all) { if (l.again && t > l.again) { l.most = Math.min(this.o.most, l.most + FEW); l.again = l.most < this.o.most ? t + this.o.again : 0; } if (t - Math.max(l.up, l.heard, l.tried) > this.o.dead) { this.o.log(`line ${l.nr} says nothing: made anew`); l.tried = t; /* (once; so is one that hangs while it is made) */ if (l.up) l.up = t; l.heard = 0; l.w.socket?.terminate?.(); } }
    let left = GO; for (const keep of [true, false]) for (const n of [...this.waiting]) { if (n.keep !== keep) continue; if (left-- <= 0 || !this.on(n)) break; this.waiting.delete(n); }
  }
  count() { return this.all.map((l) => l.subs.size + 1); }
  /** lines that are not open now */
  broken() { return this.all.filter((l) => !l.up).length; }
  /** for the page: "down" is said when no line is open (whoever watches may start the server again for that) */
  state() { const up = this.all.filter((l) => l.up); return !up.length ? "down" : up.some((l) => this.name(l) === "free") ? "free" : "paid"; }
}
