/** A pool of a user's market whose keeper is gone, and the price servers that do its work (orders-server/undone.ts), as they run: for orders-silent.ts and orders-silent-traps.ts. */
import { PublicKey, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { OrderWorld, type GPool, type Seat } from "./orderworld.js";
import { U } from "./world.js";
import * as core from "../../core2/index.js";
import { parseFeed } from "../../client/pushfeed.js";
import { parseRelayCfg } from "../../client/feedrelay.js";
import { due, type Sight } from "../../orders-server/silent.js";
import { Turns, Undone, type Look } from "../../orders-server/undone.js";

/** what a server sees of a pool; `price`: another one than the feed says */
export function sight(W: OrderWorld, p: GPool, seats: Seat[], price?: bigint): Sight {
  const mk = p.l.market.publicKey, f = parseFeed(W.data(p.src.key));
  return { cfg: W.data(p.rcfg), id: mk.toBase58(), m: core.parseMarket(W.data(mk)), lp: core.parsePortfolio(W.data(p.lp)), slot: W.slot, unix: W.ts, feed: price === undefined ? f : { ...f, price }, relay: parseRelayCfg(W.data(p.l.oracleCfg.publicKey)),
    seats: seats.map((s, i) => { const y = W.seatOf(s); return { id: `${i}`, asked: y.asked, forced: y.forced, askSlot: y.askSlot, portfolio: core.parsePortfolio(W.data(s.pfl)) }; }) };
}
export const names = (W: OrderWorld, p: GPool, seats: Seat[], price?: bigint) => due(sight(W, p, seats, price));
export const lookOf = (W: OrderWorld, p: GPool): Look => ({ id: W.at(p).cfg.toBase58(), pool: W.at(p), relayCfg: p.l.oracleCfg.publicKey, relayRoot: W.root, source: p.src.key });
/** a node; `seats` are all of the program */
export const nodeOf = (W: OrderWorld, seats: Seat[], o: { slot?: () => number; read?: (n: number) => void } = {}): any => ({
  getProgramAccounts: async () => seats.map((x) => ({ pubkey: x.seat, account: W.get(x.seat) })),
  getMultipleAccountsInfoAndContext: async (ks: any[]) => { o.read?.(ks.length); return { context: { slot: o.slot?.() ?? Number(W.slot) }, value: ks.map((k) => W.get(k)) }; },
});
/** the clock of a server: 0.4 s a slot */ export const clock = (W: OrderWorld) => Number(W.slot) * 400;
export const running = (W: OrderWorld, p: GPool) => core.parseMarket(W.data(p.l.market.publicKey)).status === 0;
export const strong = (r: any, what: string) => { if (!r.ok) throw new Error(`${what}: ${r.code}`); return r; };
/** what the pool has at the end, when everybody has left at the mark, against `start`: % lost */
export function lost(W: OrderWorld, p: GPool, seats: Seat[], start: bigint): number {
  const end = W.markOf(p); if (running(W, p)) { W.all(p.src.key, end); for (const s of seats) if (W.size(p, s) !== 0n) W.exit(s, end); } let left = 0; try { left = Number(W.money(p.lp)); } catch {} /* it owes more than it has */ return 100 - (100 * left) / Number(start);
}
/** a transaction as a server sends it */ const bytes = (W: OrderWorld, instructions: any[]) => new VersionedTransaction(new TransactionMessage({ payerKey: W.payer.publicKey, recentBlockhash: PublicKey.default.toBase58(), instructions }).compileToLegacyMessage()).serialize().length;
/** One price server: it looks every 12 slots or so and sends what waits for more than `after` slots */
export class Server {
  readonly u: Undone; private turns = new Turns(20); did: Record<string, number> = {}; /** bytes */ largest = 0;
  constructor(private W: OrderWorld, private pools: GPool[], seats: Seat[], private after = 40n, node = nodeOf(W, seats)) { this.u = new Undone(node, 60n, () => {}); }
  async round(skip = "") {
    const W = this.W, all = this.pools.map((p) => lookOf(W, p)); await this.u.look(all, clock(W)); this.pools.forEach((p, i) => { if (running(W, p) && this.u.blind(all[i].id)) throw new Error("a pool whose seats are all known is not seen"); });
    for (const x of this.turns.pick(all.filter((l) => this.u.seen(l.id)).map((l) => ({ id: l.id, work: this.u.work(l, this.after) })), clock(W))) { if (skip.split("+").includes(x.what)) continue; const size = bytes(W, x.ixs); if (size > 1232) throw new Error(`${x.what}: ${size} bytes`); this.largest = Math.max(this.largest, size); const q = W.send(x.ixs), k = `${all.findIndex((l) => l.id === x.id)}:${x.what}${q.ok ? "" : ` ${q.code}`}`; this.did[k] = (this.did[k] ?? 0) + 1; }
  }
}
/** a pool of $1,000 with six longs that fill its side, as an attacker opens them */
export function crowd(W: OrderWorld, n = 6): { p: GPool; seats: Seat[] } {
  const p = W.user(1_000n * U, {}, { spreadBps: 100n, lLaunch: 200n, lev: [300n, 500n, 500n] }, 100n * U); W.donate(24, p.l.market.publicKey, 200n * U);
  const seats = Array.from({ length: n }, () => { const s = W.sit(p, 3_000n * U); strong(W.fast(s, { buys: true, qty: 1_860_000n / BigInt(n) }, { px: 100n * U }), "open"); return s; }); return { p, seats };
}
