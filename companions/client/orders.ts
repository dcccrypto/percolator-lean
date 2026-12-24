/**
 * Priced orders against a pool (RiskController ops 10 to 19, Companions/PoolOrders.lean, docs/pool-orders.md).
 * A trader's app signs an order; the price servers put their prices and signatures next to it and send one transaction.
 */
import { Ed25519Program, Keypair, PublicKey, SYSVAR_INSTRUCTIONS_PUBKEY, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { deriveTakerRec, initRec } from "./risk.js";

const w = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
const words = (...x: bigint[]) => { const b = Buffer.alloc(8 * x.length); x.forEach((v, i) => b.writeBigUInt64LE(v, 8 * i)); return b; };
const head = (op: number, rest: Buffer = Buffer.alloc(0)) => { const b = Buffer.alloc(8); b[0] = op; return Buffer.concat([b, rest]); };

export const SEAT_SIZE = 320, KEYS = 4, SEAT_SEED = Buffer.from("seat"), ORDER_SIZE = 88, ORDER_TAG = Buffer.from("PLORDER1");
export const FRESH_SLOTS = 10n, ASK_DELAY = 3n, ASK_LIFE = 10n, PUSH_DELAY = 25n, PUSH_AGE = 10n;
export const OERR = { ordersOnly: 1040, badSeat: 1041, busy: 1042, badOrder: 1043, notTrader: 1044, usedUp: 1045, expired: 1046, badQuote: 1047, apart: 1048, worstPrice: 1049, far: 1050, full: 1051, notYet: 1052, notOrders: 1053 } as const;

export const deriveSeat = (program: PublicKey, rcfg: PublicKey, wallet: PublicKey) => PublicKey.findProgramAddressSync([SEAT_SEED, rcfg.toBuffer(), wallet.toBuffer()], program);

export type Pool = { program: PublicKey; rcfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; rcPda: PublicKey };
export type Order = { seat: PublicKey; seq: bigint; qty: bigint; worst: bigint; buys: boolean; reduceOnly?: boolean; madeSlot: bigint; lastSlot: bigint };

/** the 88 bytes that the trader's key signs */
export function orderMessage(o: Order): Buffer {
  if (o.worst <= 0n) throw new RangeError("order: say the worst price");
  return Buffer.concat([ORDER_TAG, o.seat.toBuffer(), words(o.seq, o.qty, o.worst, (o.buys ? 1n : 0n) | (o.reduceOnly ? 2n : 0n), o.madeSlot, o.lastSlot)]);
}
export function parseOrder(b: Buffer): Order {
  if (b.length !== ORDER_SIZE || !b.subarray(0, 8).equals(ORDER_TAG)) throw new Error("order: not one of ours");
  const u = (i: number) => b.readBigUInt64LE(i), f = u(64); if (f > 3n) throw new Error("order: flags");
  return { seat: new PublicKey(b.subarray(8, 40)), seq: u(40), qty: u(48), worst: u(56), buys: (f & 1n) === 1n, reduceOnly: (f & 2n) === 2n, madeSlot: u(72), lastSlot: u(80) };
}
/** the Ed25519 instruction; it must be the first of the transaction */
export const orderIx = (key: PublicKey, signature: Uint8Array, o: Order) => Ed25519Program.createInstructionWithPublicKey({ publicKey: key.toBytes(), message: orderMessage(o), signature });
export const signOrderIx = (key: Keypair, o: Order) => Ed25519Program.createInstructionWithPrivateKey({ privateKey: key.secretKey, message: orderMessage(o) });

/** Three instructions that make the empty account of a seat; `payer` pays its rent. */
export function prepareSeatIxs(p: Pool, a: { wallet: PublicKey; payer: PublicKey; lamports: number }) {
  const [seat] = deriveSeat(p.program, p.rcfg, a.wallet);
  const step = () => new TransactionInstruction({ programId: p.program, data: Buffer.from([10]), keys: [w(seat), r(p.rcfg), r(a.wallet), r(SystemProgram.programId)] });
  return [SystemProgram.transfer({ fromPubkey: a.payer, toPubkey: seat, lamports: a.lamports }), step(), step()];
}
/** `portfolio`: a new Core account, it signs. `key`: may trade until slot `keyEnd`, never withdraw. */
export const openSeat = (p: Pool, a: { wallet: PublicKey; portfolio: PublicKey; key?: PublicKey; keyEnd?: bigint }) => new TransactionInstruction({ programId: p.program,
  data: head(11, Buffer.concat([words(a.keyEnd ?? 0n), (a.key ?? PublicKey.default).toBuffer()])),
  keys: [w(deriveSeat(p.program, p.rcfg, a.wallet)[0]), r(p.rcfg), r(a.wallet, true), r(p.percolator), r(p.dex), w(a.portfolio, true)] });
export const seatRecord = (p: Pool, a: { payer: PublicKey; portfolio: PublicKey }) => initRec(p.program, { cfg: p.rcfg, payer: a.payer, takerPortfolio: a.portfolio });
/** `place` 0 to 3, one for each device; without `key` the place is empty again and that device can no longer trade */
export const setKey = (p: Pool, a: { wallet: PublicKey; place: number; key?: PublicKey; keyEnd?: bigint }) => { const data = head(12, Buffer.concat([words(a.keyEnd ?? 0n), (a.key ?? PublicKey.default).toBuffer()])); if (!(a.place >= 0 && a.place < KEYS)) throw new RangeError("setKey: place"); data[1] = a.place;
  return new TransactionInstruction({ programId: p.program, data, keys: [w(deriveSeat(p.program, p.rcfg, a.wallet)[0]), r(p.rcfg), r(a.wallet, true)] }); };
/** with a position: Core Refresh of the portfolio before it */
export const seatWithdraw = (p: Pool, a: { wallet: PublicKey; portfolio: PublicKey; dest: PublicKey; mint: PublicKey; vault: PublicKey; tokenProgram: PublicKey; amount: bigint }) => new TransactionInstruction({ programId: p.program,
  data: head(13, words(a.amount)), keys: [r(p.rcfg), w(deriveSeat(p.program, p.rcfg, a.wallet)[0]), r(a.wallet, true), r(p.percolator), r(p.dex), w(a.portfolio), w(a.dest), r(a.mint), w(a.vault), r(a.tokenProgram), r(p.market)] });

const fillKeys = (p: Pool, seat: PublicKey, portfolio: PublicKey) => [w(p.rcfg), r(p.percolator), r(p.dex), w(p.market), w(p.lpPortfolio), r(p.rcPda), w(portfolio), w(seat), w(deriveTakerRec(p.program, p.rcfg, portfolio)[0])];
export type Quote = { keyIdx: number; key: PublicKey; price: bigint };
/** `quotes` in rising order of `keyIdx`; every key signs the transaction. `capUsd`: the most open interest a side may have after an opening. */
export function fastFill(p: Pool, a: { seat: PublicKey; portfolio: PublicKey; relayCfg: PublicKey; relayRoot: PublicKey; pusherSet: PublicKey; quotes: Quote[]; capUsd: bigint; seenSlot: bigint }) {
  const d = Buffer.alloc(48); d[0] = 14; a.quotes.slice(0, 3).forEach((q, i) => { d[1 + i] = q.keyIdx; d.writeBigUInt64LE(q.price, 8 + 8 * i); }); d.writeBigUInt64LE(a.capUsd, 32); d.writeBigUInt64LE(a.seenSlot, 40);
  return new TransactionInstruction({ programId: p.program, data: d, keys: [...fillKeys(p, a.seat, a.portfolio), r(a.relayCfg), r(a.relayRoot), r(a.pusherSet), r(SYSVAR_INSTRUCTIONS_PUBKEY), ...a.quotes.map((q) => r(q.key, true))] });
}
export const askClose = (p: Pool, a: { seat: PublicKey; signer: PublicKey; qty: bigint; worst?: bigint }) => new TransactionInstruction({ programId: p.program, data: head(15, words(a.qty, a.worst ?? 0n)), keys: [w(a.seat), r(p.rcfg), r(a.signer, true)] });
/** `price`: a Pyth price account with the first update of the right second, or the market's PushFeed feed */
export const settleClose = (p: Pool, a: { seat: PublicKey; portfolio: PublicKey; relayCfg: PublicKey; price: PublicKey }) => new TransactionInstruction({ programId: p.program, data: Buffer.from([16]), keys: [...fillKeys(p, a.seat, a.portfolio), r(a.relayCfg), r(a.price)] });
export const dropClose = (p: Pool, a: { seat: PublicKey; signer: PublicKey }) => new TransactionInstruction({ programId: p.program, data: Buffer.from([17]), keys: [w(a.seat), r(p.rcfg), r(a.signer, true)] });
/** A seat takes over (a part of) a position whose margin is too small. Before it: Core Refresh of both portfolios. */
export const seatTakeover = (p: Pool, a: { seat: PublicKey; portfolio: PublicKey; signer: PublicKey; loser: PublicKey; qty: bigint }) => new TransactionInstruction({ programId: p.program, data: head(18, words(a.qty)),
  keys: [w(p.rcfg), r(p.percolator), r(p.dex), w(p.market), w(a.loser), w(deriveTakerRec(p.program, p.rcfg, a.loser)[0]), w(a.portfolio), w(a.seat), w(deriveTakerRec(p.program, p.rcfg, a.portfolio)[0]), r(a.signer, true)] });
/** the empty seat and its portfolio go, their lamports come back to the wallet */
export const closeSeat = (p: Pool, a: { wallet: PublicKey; portfolio: PublicKey }) => new TransactionInstruction({ programId: p.program, data: Buffer.from([19]), keys: [w(deriveSeat(p.program, p.rcfg, a.wallet)[0]), r(p.rcfg), w(a.wallet, true), r(p.percolator), w(a.portfolio)] });

export type Seat = { bump: number; asked: boolean; seq: bigint; wallet: PublicKey; rcfg: PublicKey; portfolio: PublicKey; askQty: bigint; askWorst: bigint; askSlot: bigint; askTime: bigint; keys: { place: number; key: PublicKey; end: bigint }[] };
export function parseSeat(b: Buffer): Seat {
  if (b.length !== SEAT_SIZE || b.readUInt32LE(0) !== 0x54534c50 || b[5] !== 1) throw new Error("not a seat");
  const k = (i: number) => new PublicKey(b.subarray(i, i + 32)), u = (i: number) => b.readBigUInt64LE(i);
  return { bump: b[4], asked: b[6] === 1, seq: u(8), wallet: k(16), rcfg: k(48), portfolio: k(80), askQty: u(112), askWorst: u(120), askSlot: u(128), askTime: u(136),
    keys: [0, 1, 2, 3].map((i) => ({ place: i, key: k(144 + 40 * i), end: u(176 + 40 * i) })).filter((x) => !x.key.equals(PublicKey.default)) };
}
/** may this key trade for the seat now? */
export const mayTrade = (s: Seat, key: PublicKey, slot: bigint) => s.wallet.equals(key) || s.keys.some((x) => x.key.equals(key) && slot <= x.end);
