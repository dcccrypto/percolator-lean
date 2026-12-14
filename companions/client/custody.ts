/**
 * Client for Companions.PositionCustody (position_custody.so): instruction builders + record parser.
 * Account orders and data layouts mirror Companions/PositionCustody.lean (RecOff, op table in the file header).
 * Core instructions are NOT rebuilt here: `twm` wraps an instruction produced by Toly's `tradeWithMatcher` /
 * `oracleAmmTradeFresh` builders, so the market list and extra accounts stay his.
 */
import { PublicKey, TransactionInstruction, AccountMeta } from "@solana/web3.js";

const w = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: false });

export const CUSTODY_REC_SIZE = 144;
export const CUSTODY_SEED = Buffer.from("pcus");
/** the Lean trailing-account loop is bounded to 8 accounts (TraceSpillSafe) */
export const MAX_TRAILING = 8;
export const CERR = {
  progMismatch: 980, dexMismatch: 981, notHolder: 982, badMint: 983, badPda: 984, pflMismatch: 985, badTokenAcct: 986,
  badParams: 987, badSide: 988, birthMismatch: 989, mintMismatch: 990,
} as const;
export const SIDE = { CUSTODY_LONG: 0, CUSTODY_SHORT: 1 } as const;

export function deriveCustodyPda(program: PublicKey, rec: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([CUSTODY_SEED, rec.toBuffer()], program);
}

export interface CustodyRec { percolator: PublicKey; dex: PublicKey; portfolio: PublicKey; nftMint: PublicKey; bump: number; createdSlot: bigint }
export function parseCustodyRec(b: Buffer): CustodyRec {
  if (b.length !== CUSTODY_REC_SIZE || b.readUInt32LE(0) !== 0x53554350) throw new Error("not a CustodyRec");
  const pk = (o: number) => new PublicKey(b.subarray(o, o + 32));
  return { bump: b.readUInt8(4), percolator: pk(8), dex: pk(40), portfolio: pk(72), nftMint: pk(104), createdSlot: b.readBigUInt64LE(136) };
}

/** Accounts shared by every op except Open: the record, the signing holder and the holder's NFT token account. */
export interface Holder { rec: PublicKey; holder: PublicKey; holderTok: PublicKey; percolator: PublicKey; custodyPda: PublicKey }
const prefix = (h: Holder, o: { recWritable?: boolean; holderWritable?: boolean; tokWritable?: boolean } = {}): AccountMeta[] => [
  o.recWritable ? w(h.rec) : r(h.rec),
  o.holderWritable ? w(h.holder, true) : r(h.holder, true),
  o.tokWritable ? w(h.holderTok) : r(h.holderTok),
  r(h.percolator), r(h.custodyPda),
];
const u64 = (v: bigint) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; };

export function open(program: PublicKey, a: {
  rec: PublicKey; opener: PublicKey; percolator: PublicKey; custodyPda: PublicKey; dex: PublicKey; portfolio: PublicKey;
  nftMint: PublicKey; openerTok: PublicKey; tokenProgram: PublicKey; bump: number;
  /** test hooks: mark the opener as a non-signer / the custody PDA slot as a signer (the program must refuse both) */
  openerSigns?: boolean; custodyPdaSigns?: boolean;
}) {
  return new TransactionInstruction({
    programId: program, data: Buffer.from([0, a.bump]),
    keys: [w(a.rec, true), r(a.opener, a.openerSigns ?? true), r(a.percolator), r(a.custodyPda, a.custodyPdaSigns ?? false), w(a.dex), w(a.portfolio), w(a.nftMint), w(a.openerTok), r(a.tokenProgram)],
  });
}

export function withdraw(program: PublicKey, h: Holder, a: {
  dex: PublicKey; portfolio: PublicKey; destTok: PublicKey; mint: PublicKey; vault: PublicKey; tokenProgram: PublicKey; amount: bigint; markets?: PublicKey[];
}) {
  const m = a.markets ?? [];
  if (m.length > MAX_TRAILING) throw new Error(`withdraw: at most ${MAX_TRAILING} trailing markets`);
  return new TransactionInstruction({
    programId: program, data: Buffer.concat([Buffer.from([1]), u64(a.amount)]),
    keys: [...prefix(h), w(a.dex), w(a.portfolio), w(a.destTok), r(a.mint), w(a.vault), r(a.tokenProgram), ...m.map((k) => r(k))],
  });
}

export function trade(program: PublicKey, h: Holder, a: {
  dex: PublicKey; market: PublicKey; custodyPortfolio: PublicKey; otherPortfolio: PublicKey; otherOwner: PublicKey;
  side: 0 | 1; mode: number; qty: bigint; execPrice?: bigint; markets?: PublicKey[];
}) {
  const m = a.markets ?? [];
  if (m.length > MAX_TRAILING) throw new Error(`trade: at most ${MAX_TRAILING} trailing markets`);
  return new TransactionInstruction({
    programId: program, data: Buffer.concat([Buffer.from([2, a.side, a.mode]), u64(a.qty), u64(a.execPrice ?? 0n)]),
    keys: [...prefix(h), w(a.dex), w(a.market), w(a.custodyPortfolio), w(a.otherPortfolio), r(a.otherOwner, true), ...m.map((k) => r(k))],
  });
}

/** Wrap a Core `TradeWithMatcher` instruction (built by Toly's `tradeWithMatcher`) so that the custody portfolio is the taker:
 *  Core keys `[dex, takerPfl, taker(S), lpPfl, matcherProg, matcherCtx, ...rest]` -> `[prefix, dex, takerPfl, lpPfl, matcherProg, matcherCtx, ...rest]`. */
export function twm(program: PublicKey, h: Holder, core: TransactionInstruction) {
  const k = core.keys;
  if (core.data[0] !== 23 || k.length < 6) throw new Error("twm: expected a Core TradeWithMatcher instruction");
  const rest = k.slice(6);
  if (rest.length > MAX_TRAILING) throw new Error(`twm: at most ${MAX_TRAILING} trailing accounts`);
  return new TransactionInstruction({
    programId: program, data: Buffer.concat([Buffer.from([3]), core.data.subarray(1)]),
    keys: [...prefix(h), k[0], k[1], k[3], k[4], k[5], ...rest],
  });
}

export function setMatcher(program: PublicKey, h: Holder, a: { portfolio: PublicKey; matcherCtx?: PublicKey }) {
  return new TransactionInstruction({
    programId: program, data: Buffer.from([4]),
    keys: [...prefix(h), w(a.portfolio), ...(a.matcherCtx ? [r(a.matcherCtx)] : [])],
  });
}

export function close(program: PublicKey, h: Holder, a: { portfolio: PublicKey; nftMint: PublicKey; tokenProgram: PublicKey }) {
  return new TransactionInstruction({
    programId: program, data: Buffer.from([5]),
    keys: [...prefix(h, { recWritable: true, holderWritable: true, tokWritable: true }), w(a.portfolio), w(a.nftMint), r(a.tokenProgram)],
  });
}
