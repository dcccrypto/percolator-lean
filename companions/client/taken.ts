/**
 * Prototype (Companions/PoolTaken.lean, look/DESIGN.md): the chain takes a signed order first, and its price is that of the next slot. Ops 27 to 29 of the RiskController.
 */
import { PublicKey, SYSVAR_INSTRUCTIONS_PUBKEY, TransactionInstruction } from "@solana/web3.js";
import { SEAT_SIZE, fastFill, type Pool, type Quote } from "./orders.js";
import { deriveTakerRec } from "./risk.js";

const w = (pubkey: PublicKey) => ({ pubkey, isSigner: false, isWritable: true }), r = (pubkey: PublicKey) => ({ pubkey, isSigner: false, isWritable: false });

/** The price is the state of the source at the end of slot `take + TAKE_PRICE`; it can be filled until `take + TAKE_LIFE`. */
export const TAKE_PRICE = 1n, TAKE_LIFE = 60n, /** bps of the position that an opening leaves over beside its margin */ TAKE_ROOM = 600n;
/** contracts that taken orders keep free, in the pool's account */
export const HELD_LONG = 200, HELD_SHORT = 208;

type Where = { seat: PublicKey; portfolio: PublicKey; relayCfg: PublicKey; relayRoot: PublicKey; source: PublicKey };
/** Anybody. The signed order (`orderIx`) is the first instruction of the transaction; a Refresh of the portfolio and of the pool, where they hold a position, stands between. */
export const take = (p: Pool, a: Where) => new TransactionInstruction({ programId: p.program, data: Buffer.from([27]),
  keys: [w(p.cfg), r(p.market), r(a.portfolio), r(p.lpPortfolio), w(a.seat), w(deriveTakerRec(p.program, p.cfg, a.portfolio)[0]), r(a.relayCfg), r(a.relayRoot), r(a.source), r(SYSVAR_INSTRUCTIONS_PUBKEY)] });
/** Anybody, with the signatures of the price servers. `slot`: that of the take; `seen`: that of the price. */
export function fillTaken(p: Pool, a: Where & { pusherSet: PublicKey; quotes: Quote[]; slot: bigint; seen?: bigint; time: number }) {
  const ix = fastFill(p, { ...a, capUsd: a.slot, seenSlot: a.seen ?? a.slot + TAKE_PRICE }); ix.data[0] = 28; return ix;
}
/** Anybody, once nobody can fill it any more: the room that was kept for it is free. */
export const endTaken = (p: Pool, seat: PublicKey) => new TransactionInstruction({ programId: p.program, data: Buffer.from([29]), keys: [w(p.cfg), w(seat)] });

export type Taken = { slot: bigint; qty: bigint; worst: bigint; /** the mark at the take */ mark: bigint; buys: boolean; reduceOnly: boolean; opens: boolean; feeBps: bigint; held: bigint; seq: bigint };
/** The order that waits in a seat; null: none. */
export function takenOf(seat: Uint8Array): Taken | null {
  const b = Buffer.from(seat), u = (i: number) => b.readBigUInt64LE(i); if (b.length !== SEAT_SIZE) throw new Error("not a seat of this program"); if (u(320) === 0n) return null; const f = u(352);
  return { slot: u(320), qty: u(328), worst: u(336), mark: u(344), buys: (f & 1n) !== 0n, reduceOnly: (f & 2n) !== 0n, opens: (f & 4n) !== 0n, feeBps: u(360), held: u(368), seq: u(376) };
}
/** What the servers' prices do with it, as the program says: the price of the fill, or null when the order ends without one. Nothing else has a part in it. */
export function takenPrice(t: Taken, prices: readonly bigint[]): bigint | null {
  const lo = prices.reduce((a, b) => (a < b ? a : b)), hi = prices.reduce((a, b) => (a < b ? b : a)), d = t.mark / 100n; if (t.opens && (hi > t.mark + d || t.mark > lo + d)) return null;
  const px = t.buys ? ((hi > t.mark ? hi : t.mark) * (10_000n + t.feeBps) + 9_999n) / 10_000n : ((lo < t.mark ? lo : t.mark) * (10_000n - t.feeBps)) / 10_000n;
  return (t.buys ? px <= t.worst : t.worst <= px) ? px : null;
}
