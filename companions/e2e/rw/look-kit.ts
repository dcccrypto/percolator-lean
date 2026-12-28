/** One order, two programs: `OLD=1` the program of #104 (two servers sign the priced order, one transaction), else Companions/PoolTaken.lean (the chain takes the order, then its price). */
import { Keypair, PublicKey } from "@solana/web3.js";
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, MAX, type Ask, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U, type Sent } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
import * as tk from "../../client/taken.js";

export const OLD = !!process.env.OLD;
export type Order = { s: Seat; ask: Ask; px: bigint; before: bigint; order: ord.Order; at: bigint; /** the program of before: the finished transaction, as everybody has it once the price is known */ ready?: { ixs: any[]; keys: Keypair[] } };

export class LookWorld extends OrderWorld {
  where(s: Seat) { return { seat: s.seat, portfolio: s.pfl, relayCfg: s.pool.l.oracleCfg.publicKey, relayRoot: this.root, source: s.pool.src.key }; }
  waits(s: Seat) { return tk.takenOf(this.data(s.seat)); }
  /** contracts that are kept free, long and short */ held_(p: GPool): [bigint, bigint] { const b = this.data(p.rcfg); return [b.readBigUInt64LE(tk.HELD_LONG), b.readBigUInt64LE(tk.HELD_SHORT)]; }
  take(s: Seat, a: Ask): Sent { return this.by(this.pushers[0], [this.signed(s, a), ...this.fresh_(s.pool, s), tk.take(this.at(s.pool), this.where(s))], [this.pushers[0]]); }
  fillTaken(s: Seat, px: bigint | bigint[], o: { slot?: bigint; seen?: bigint; idx?: number[]; time?: number; keys?: Keypair[] } = {}): Sent {
    const idx = o.idx ?? [0, 1], keys = o.keys ?? idx.map((i) => this.pushers[i]), v = Array.isArray(px) ? px : idx.map(() => px);
    return this.by(keys[0], [...this.fresh_(s.pool, s), tk.fillTaken(this.at(s.pool), { ...this.where(s), pusherSet: this.set_, quotes: idx.map((k, i) => ({ keyIdx: k, key: keys[i].publicKey, price: v[i] })), slot: o.slot ?? this.waits(s)?.slot ?? 0n, seen: o.seen, time: o.time ?? Number(this.ts) })], keys);
  }
  endTaken(s: Seat): Sent { return this.send(tk.endTaken(this.at(s.pool), s.seat)); }
  /** an order from the first word to the fill, for whoever only needs a position */
  override fast(s: Seat, a: Ask, q: any): Sent { if (OLD) return super.fast(s, a, q); const t = this.take(s, a); if (!t.ok) return t; this.wait(1); const r = this.fillTaken(s, q.px, { idx: q.idx }); if (r.ok && this.waits(s)) throw new Error("it still waits"); return r; }
  /** The moment in which the price is public: with the program of before two servers have signed, with the new one the order is on chain. Null: refused before any price. */
  priced(s: Seat, a: Ask, px: bigint, cap?: bigint): Order | { refused: number | string | null } {
    const o = this.order(s, a), before = this.size(s.pool, s); if (OLD) { const keys = [this.pushers[0], this.pushers[1]], sign = this.signed(s, a); this.wait(1); return { s, ask: a, px, before, order: o, at: this.slot, ready: { ixs: [sign, this.fillIx(s, { px, cap, seen: this.slot })], keys } }; }
    const r = this.take(s, a); if (!r.ok) return { refused: r.code as any }; const at = this.slot; this.wait(1); return { s, ask: a, px, before, order: o, at };
  }
  /** a seat that is gone has nothing to refresh */ override fresh_(p: GPool, s: Seat) { return this.get(s.pfl) ? super.fresh_(p, s) : [this.refreshOf(p.lp)]; }
  /** the fill lands; whoever sends it puts the Refresh of today before it */
  land(k: Order): Sent { const s = k.s; if (k.ready) return this.by(k.ready.keys[0], [k.ready.ixs[0], ...this.fresh_(s.pool, s), k.ready.ixs[1]], k.ready.keys); return this.fillTaken(s, k.px); }
  filled(k: Order) { return this.get(k.s.pfl) !== null && this.size(k.s.pool, k.s) !== k.before; }
  /** the pushers agree on a price and anybody cranks, as often as it takes */
  crankTo(p: GPool, px: bigint, times = 1, slots = 1): Sent { let r!: Sent; for (let i = 0; i < times; i++) { this.wait(slots); this.all(p.src.key, px); r = this.send(this.priceIxs(p.l)); } return r; }
}
/** the price of the fill in the log, whichever program */
export const fillPx = (r: Sent) => ord.fillEvent(r.logs)?.px ?? null;
export { MAX, U, ord, tk, Keypair, PublicKey };
export type { Ask, GPool, Seat, Sent };
