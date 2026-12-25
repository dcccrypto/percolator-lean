/**
 * The rules of a price server, without any network. Three servers hold one key each of the pinned pusher set; two of them must sign a fill
 * (RiskController op 14). An honest server
 *   1. gives an order ONE price: the first that the exchange (or the DEX) made after the order had arrived here. Never a second one, also not for another
 *      order with the same number, unless it refused the first one and never signed it;
 *   2. gives nobody but the other servers that price before the fill is on its way;
 *   3. signs only a transaction that it has built itself from the order it holds, its own price and its own limit.
 */
import { ComputeBudgetProgram, Keypair, PublicKey, TransactionInstruction, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import * as ord from "../client/orders.js";

export type Tick = { at: number; px: bigint };
/** why this server will never sign an order (docs/pool-orders.md); the text is for people */
export type Code = "form" | "old" | "over" | "long" | "number" | "seat" | "key" | "asked" | "pool" | "small" | "price" | "spoil" | "busy" | "far" | "worst" | "failed";
export class No extends Error { constructor(public code: Code, why: string) { super(why); } }
export type Signed = { key: PublicKey; sig: Uint8Array; o: ord.Order; portfolio: PublicKey };
export type Market = { pool: ord.Pool; relayCfg: PublicKey; relayRoot: PublicKey; pusherSet: PublicKey; /** what the relay reads (`relayCfg` byte 72) */ source: PublicKey };
/** all that is not in the order; `a` leads and pays, `b` is the other signer */
export type Fill = { a: number; b: number; pa: bigint; pb: bigint; cap: bigint; seen: bigint; blockhash: string; refreshTrader: boolean; refreshPool: boolean };
export const idOf = (o: ord.Order) => `${o.seat.toBase58()}/${o.seq}`;
/** one signed order, between the servers; the same number may come again in another order after a refusal */
export const jobId = (s: Signed) => `${idOf(s.o)}/${Buffer.from(s.sig.subarray(0, 8)).toString("hex")}`;
/** the whole order: what is signed, by whom, for which portfolio */
const nameOf = (s: Signed) => `${ord.orderMessage(s.o).toString("base64")}/${s.key.toBase58()}/${s.portfolio.toBase58()}`, same = (x: Signed, y: Signed) => nameOf(x) === nameOf(y);

/** Rule 1, for one market. Times are this machine's clock, in ms; `at` of a tick is the exchange's own time. */
export class Answers {
  /** by seat and number: the order that waits here, or that this server has signed (`dead`: and refused since) */
  private open = new Map<string, { s: Signed; arrived: number; px?: bigint; dead?: boolean; signed?: boolean; told: { ok: (px: bigint) => void; no: (e: No) => void }[] }>();
  /** by the whole order: a no stays a no until the order's last slot, whatever other order takes its number. `gave`: a signature of it had left this server */
  private noes = new Map<string, { why: No; last: bigint; gave: boolean }>();
  /** `startSlot`: orders that were signed before this server started may have been answered already, so it refuses them. */
  constructor(private startSlot: bigint) {}
  take(s: Signed, arrived: number, slot: bigint): Promise<bigint> {
    if (s.o.resting || s.o.trigger) throw new No("form", "these servers do not take resting orders yet");
    if (s.o.madeSlot <= this.startSlot) throw new No("old", "signed before this server started: sign again");
    if (s.o.lastSlot < slot) throw new No("over", "its last slot has passed");
    if (s.o.lastSlot > slot + 50n) throw new No("long", "it lives longer than 50 slots");
    if (!ed25519.verify(s.sig, ord.orderMessage(s.o), s.key.toBytes())) throw new No("form", "wrong signature");
    const was = this.noes.get(nameOf(s)); if (was) throw was.why;
    const id = idOf(s.o); let e = this.open.get(id);
    if (e && !same(e.s, s)) throw new No("number", "another order has this number");
    if (!e) this.open.set(id, (e = { s, arrived, told: [] }));
    return e.px !== undefined ? Promise.resolve(e.px) : new Promise((ok, no) => e!.told.push({ ok, no }));
  }
  /** a new price of the market; every order that arrived before it was made and has none yet gets it */
  tick(t: Tick) { for (const e of this.open.values()) if (e.px === undefined && !e.dead && t.at > e.arrived) { e.px = t.px; e.told.forEach((f) => f.ok(t.px)); e.told = []; } }
  /** from now on this order gets no signature here; its number is free, if it has none yet */
  refuse(s: Signed, why: No) {
    const id = idOf(s.o), x = this.open.get(id), e = x && same(x.s, s) ? x : undefined, name = nameOf(s);
    if (!this.noes.has(name)) this.noes.set(name, { why, last: s.o.lastSlot, gave: !!e?.signed });
    if (!e) return; e.dead = true; e.told.forEach((f) => f.no(why)); e.told = []; if (!e.signed) this.open.delete(id);
  }
  /** this server signs it: from now on no other order may have its number here. Any two pairs of three servers share one, so two orders with one number
   *  are never both signed twice */
  sign(id: string) { const e = this.open.get(id); if (e) e.signed = true; }
  /** the chain took the signed fill and refused it: the same signatures can never come again, so the number is free */
  failed(id: string) { const e = this.open.get(id); if (e) { this.refuse(e.s, new No("failed", "the program refused the fill")); this.open.delete(id); } }
  /** refused, and this server has never signed it in any transaction: with three of these an order can not fill any more, and the trader may sign a new one at
   *  once. After a signature a no is not that: the other signer can keep the transaction and send it until the order's last slot */
  never(s: Signed) { const n = this.noes.get(nameOf(s)); return !!n && !n.gave; }
  get(id: string) { const e = this.open.get(id); return e && !e.dead ? { s: e.s, px: e.px } : undefined; }
  /** what is over can never land, so its number is free again */
  clean(slot: bigint) {
    for (const [id, e] of this.open) if (e.s.o.lastSlot < slot) { this.refuse(e.s, new No("over", "no price came in time")); if (e.s.o.lastSlot + 8n < slot) this.open.delete(id); }
    for (const [name, n] of this.noes) if (n.last + 8n < slot) this.noes.delete(name);
  }
}

/** A trader who lets his own fills fail after seeing where the price went (a new number, no money) has an option for nothing. Three in a day, and the
 *  seat opens nothing until the oldest is a day old; closing always works. */
export class Spoilt {
  private at = new Map<string, number[]>();
  constructor(private most = 3, private span = 86_400_000) {}
  note(seat: string, now: number) { this.at.set(seat, [...(this.at.get(seat) ?? []).filter((x) => now - x < this.span), now]); }
  mayOpen(seat: string, now: number) { const v = (this.at.get(seat) ?? []).filter((x) => now - x < this.span); if (v.length) this.at.set(seat, v); else this.at.delete(seat); return v.length < this.most; }
}
/** A fill that the chain would refuse for certain is not signed: then the order's number is free at once. `pos`: what the seat holds now (long > 0). */
export function check(o: ord.Order, mark: bigint, prices: bigint[], pos: bigint): No | undefined {
  const all = [mark, ...prices], base = all.reduce((x, y) => ((o.buys ? y > x : y < x) ? y : x)), opens = !o.reduceOnly && (pos === 0n || pos > 0n === o.buys), d = (mark * ord.ORDER_GAP) / 10_000n;
  if (opens && prices.some((p) => p > mark + d || mark > p + d)) return new No("far", "the price has moved more than the market has followed yet: openings wait, closing works");
  if (o.buys ? base > o.worst : base < o.worst) return new No("worst", "the price has passed the worst price of the order");
}
/** errors of a fill that the trader's own doing brings about between the signature and the fill */
export const OWN_DOING = new Set<number>([ord.OERR.badSeat, ord.OERR.busy, ord.OERR.notTrader, ord.OERR.usedUp, 1023, 1025, 107, 108]);

/** The transaction. Both signers build it for themselves, so nothing but numbers travels between them. */
export function fillTx(m: Market, keys: PublicKey[], s: Signed, f: Fill): VersionedTransaction {
  const qs = [{ keyIdx: f.a, key: keys[f.a], price: f.pa }, { keyIdx: f.b, key: keys[f.b], price: f.pb }].sort((x, y) => x.keyIdx - y.keyIdx), p = m.pool;
  const fresh = (portfolio: PublicKey) => ord.fresh(p, portfolio);
  const ixs: TransactionInstruction[] = [ord.orderIx(s.key, s.sig, s.o), ComputeBudgetProgram.setComputeUnitLimit({ units: 60_000 }), ...(f.refreshTrader ? [fresh(s.portfolio)] : []), ...(f.refreshPool ? [fresh(p.lpPortfolio)] : []),
    ord.fastFill(p, { seat: s.o.seat, portfolio: s.portfolio, relayCfg: m.relayCfg, relayRoot: m.relayRoot, pusherSet: m.pusherSet, source: m.source, quotes: qs, capUsd: f.cap, seenSlot: f.seen })];
  return new VersionedTransaction(new TransactionMessage({ payerKey: keys[f.a], recentBlockhash: f.blockhash, instructions: ixs }).compileToLegacyMessage());
}

/** Rule 3: the second signer's signature, or an error. */
export function coSign(me: { idx: number; key: Keypair; keys: PublicKey[]; m: Market; cap: bigint; slot: bigint }, a: Answers, id: string, f: Fill): Uint8Array {
  const e = a.get(id); if (!e || e.px === undefined) throw new Error("sign: no price for this order here");
  if (f.b !== me.idx || f.a === f.b || !me.keys[f.a]) throw new Error("sign: not for this server");
  if (f.pb !== e.px) throw new Error("sign: not the price given here");
  if (f.cap > me.cap) throw new Error("sign: over the limit seen here");
  if (f.seen > me.slot + 2n || f.seen + 5n < me.slot) throw new Error("sign: slot");
  a.sign(id); const tx = fillTx(me.m, me.keys, e.s, f); tx.sign([me.key]);
  return tx.signatures[tx.message.staticAccountKeys.findIndex((k) => k.equals(me.key.publicKey))];
}
