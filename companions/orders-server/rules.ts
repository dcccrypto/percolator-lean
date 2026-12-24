/**
 * The rules of a price server, without any network. Three servers hold one key each of the pinned pusher set; two of them must sign a fill
 * (RiskController op 14). An honest server
 *   1. gives an order ONE price: the first that the exchange (or the DEX) made after the order had arrived here. Never a second one, also not for another
 *      order with the same number;
 *   2. gives nobody but the other servers that price before the fill is on its way;
 *   3. signs only a transaction that it has built itself from the order it holds, its own price and its own limit.
 */
import { ComputeBudgetProgram, Keypair, PublicKey, TransactionInstruction, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import * as ord from "../client/orders.js";
import * as core from "../core2/index.js";

export type Tick = { at: number; px: bigint };
export type Signed = { key: PublicKey; sig: Uint8Array; o: ord.Order; portfolio: PublicKey };
export type Market = { pool: ord.Pool; relayCfg: PublicKey; relayRoot: PublicKey; pusherSet: PublicKey };
/** all that is not in the order; `a` leads and pays, `b` is the other signer */
export type Fill = { a: number; b: number; pa: bigint; pb: bigint; cap: bigint; seen: bigint; blockhash: string; refreshTrader: boolean; refreshPool: boolean };
export const idOf = (o: ord.Order) => `${o.seat.toBase58()}/${o.seq}`;
const same = (x: Signed, y: Signed) => ord.orderMessage(x.o).equals(ord.orderMessage(y.o)) && x.key.equals(y.key) && x.portfolio.equals(y.portfolio);

/** Rule 1. Times are this machine's clock, in ms; `at` of a tick is the exchange's own time. */
export class Answers {
  private open = new Map<string, { s: Signed; arrived: number; px?: bigint; told: ((px: bigint) => void)[] }>();
  /** `startSlot`: orders that were signed before this server started may have been answered already, so it refuses them. */
  constructor(private startSlot: bigint) {}
  take(s: Signed, arrived: number, slot: bigint): Promise<bigint> {
    if (s.o.madeSlot <= this.startSlot) throw new Error("order: older than this server");
    if (s.o.lastSlot < slot) throw new Error("order: over");
    if (s.o.lastSlot > slot + 50n) throw new Error("order: lives too long");
    if (!ed25519.verify(s.sig, ord.orderMessage(s.o), s.key.toBytes())) throw new Error("order: signature");
    const id = idOf(s.o); let e = this.open.get(id);
    if (e && !same(e.s, s)) throw new Error("order: another order has this number");
    if (!e) this.open.set(id, (e = { s, arrived, told: [] }));
    return e.px !== undefined ? Promise.resolve(e.px) : new Promise((r) => e!.told.push(r));
  }
  /** a new price of the market; every order that arrived before it was made and has none yet gets it */
  tick(t: Tick) { for (const e of this.open.values()) if (e.px === undefined && t.at > e.arrived) { e.px = t.px; e.told.forEach((f) => f(t.px)); e.told = []; } }
  get(id: string) { const e = this.open.get(id); return e && { s: e.s, px: e.px }; }
  /** what is over can never land, so its number is free again */
  clean(slot: bigint) { for (const [id, e] of this.open) if (e.s.o.lastSlot + 32n < slot) this.open.delete(id); }
}

/** The transaction. Both signers build it for themselves, so nothing but numbers travels between them. */
export function fillTx(m: Market, keys: PublicKey[], s: Signed, f: Fill): VersionedTransaction {
  const qs = [{ keyIdx: f.a, key: keys[f.a], price: f.pa }, { keyIdx: f.b, key: keys[f.b], price: f.pb }].sort((x, y) => x.keyIdx - y.keyIdx), p = m.pool;
  const fresh = (portfolio: PublicKey) => core.refreshPortfolio(p.percolator, { dex: p.dex, portfolio, markets: [p.market] });
  const ixs: TransactionInstruction[] = [ord.orderIx(s.key, s.sig, s.o), ComputeBudgetProgram.setComputeUnitLimit({ units: 60_000 }), ...(f.refreshTrader ? [fresh(s.portfolio)] : []), ...(f.refreshPool ? [fresh(p.lpPortfolio)] : []),
    ord.fastFill(p, { seat: s.o.seat, portfolio: s.portfolio, relayCfg: m.relayCfg, relayRoot: m.relayRoot, pusherSet: m.pusherSet, quotes: qs, capUsd: f.cap, seenSlot: f.seen })];
  return new VersionedTransaction(new TransactionMessage({ payerKey: keys[f.a], recentBlockhash: f.blockhash, instructions: ixs }).compileToLegacyMessage());
}

/** Rule 3: the second signer's signature, or an error. */
export function coSign(me: { idx: number; key: Keypair; keys: PublicKey[]; m: Market; cap: bigint; slot: bigint }, a: Answers, id: string, f: Fill): Uint8Array {
  const e = a.get(id); if (!e || e.px === undefined) throw new Error("sign: no price for this order here");
  if (f.b !== me.idx || f.a === f.b || !me.keys[f.a]) throw new Error("sign: not for this server");
  if (f.pb !== e.px) throw new Error("sign: not the price given here");
  if (f.cap > me.cap) throw new Error("sign: over the limit seen here");
  if (f.seen > me.slot + 2n || f.seen + 5n < me.slot) throw new Error("sign: slot");
  const tx = fillTx(me.m, me.keys, e.s, f); tx.sign([me.key]);
  return tx.signatures[tx.message.staticAccountKeys.findIndex((k) => k.equals(me.key.publicKey))];
}
