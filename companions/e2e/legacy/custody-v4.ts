/**
 * Client for Companions.PositionCustody (position_custody.so): instruction builders + record parser.
 * Account orders and data layouts mirror Companions/PositionCustody.lean (RecOff, op table in the file header).
 * Core instructions are NOT rebuilt here: `twm` wraps an instruction produced by Toly's `tradeWithMatcher` /
 * `oracleAmmTradeFresh` builders, so the market list and extra accounts stay his.
 */
import { Connection, PublicKey, TransactionInstruction, AccountMeta, SystemProgram, Transaction, SYSVAR_INSTRUCTIONS_PUBKEY, ComputeBudgetProgram } from "@solana/web3.js";
import { createHash } from "node:crypto";

const w = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: false });

export const CUSTODY_REC_SIZE = 144;
export const CUSTODY_SEED = Buffer.from("pcus");
/** v2: the singleton config PDA `["pccf"]` (80 B) pinning the Core program id and the canonical Dex */
export const CUSTODY_CFG_SIZE = 80;
export const CFG_SEED = Buffer.from("pccf");
export const BPF_LOADER_UPGRADEABLE = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
const TOKEN_PROGRAM = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
/** the Lean trailing-account loop is bounded to 8 accounts (TraceSpillSafe) */
export const MAX_TRAILING = 8;
export const CERR = {
  progMismatch: 980, dexMismatch: 981, notHolder: 982, badMint: 983, badPda: 984, pflMismatch: 985, badTokenAcct: 986,
  badParams: 987, badSide: 988, birthMismatch: 989, mintMismatch: 990, badCfg: 991, notUpgradeAuth: 992,
  snapshotMismatch: 993, saleExpired: 994, notLastIx: 995,
} as const;
export const SIDE = { CUSTODY_LONG: 0, CUSTODY_SHORT: 1 } as const;

export function deriveCustodyPda(program: PublicKey, rec: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([CUSTODY_SEED, rec.toBuffer()], program);
}
export function deriveCfgPda(program: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([CFG_SEED], program);
}
export function deriveProgramData(program: PublicKey): PublicKey {
  return PublicKey.findProgramAddressSync([program.toBuffer()], BPF_LOADER_UPGRADEABLE)[0];
}
export interface CustodyCfg { bump: number; percolator: PublicKey; dex: PublicKey; createdSlot: bigint }
export function parseCustodyCfg(b: Buffer): CustodyCfg {
  if (b.length !== CUSTODY_CFG_SIZE || b.readUInt32LE(0) !== 0x46434350) throw new Error("not a CustodyCfg");
  return { bump: b.readUInt8(4), percolator: new PublicKey(b.subarray(8, 40)), dex: new PublicKey(b.subarray(40, 72)), createdSlot: b.readBigUInt64LE(72) };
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
  /** v2: the config PDA (`deriveCfgPda`). Omit ONLY to talk to the v1 ELF (a9e12c23, 9 accounts) in RED runs. */
  cfg?: PublicKey;
  /** test hooks: mark the opener as a non-signer / the custody PDA slot as a signer (the program must refuse both) */
  openerSigns?: boolean; custodyPdaSigns?: boolean;
}) {
  return new TransactionInstruction({
    programId: program, data: Buffer.from([0, a.bump]),
    keys: [w(a.rec, true), r(a.opener, a.openerSigns ?? true), r(a.percolator), r(a.custodyPda, a.custodyPdaSigns ?? false), w(a.dex), w(a.portfolio), w(a.nftMint), w(a.openerTok), r(a.tokenProgram),
      ...(a.cfg ? [r(a.cfg)] : [])],
  });
}

/** v2 Op 6 InitConfig: only the custody program's upgrade authority can pin (Core, Dex), once. */
export function initConfig(program: PublicKey, a: { authority: PublicKey; percolator: PublicKey; dex: PublicKey; cfg?: PublicKey; bump?: number; programData?: PublicKey }) {
  const [cfg, bump] = a.cfg && a.bump !== undefined ? [a.cfg, a.bump] : deriveCfgPda(program);
  return new TransactionInstruction({
    programId: program, data: Buffer.from([6, bump]),
    keys: [w(cfg), w(a.authority, true), r(program), r(a.programData ?? deriveProgramData(program)), r(a.percolator), r(a.dex), r(SystemProgram.programId)],
  });
}

/** v4 Op 7 sale commitment (council lean-custody-r3; replaces the v3 field guard, which a seller could route around by closing
 *  a leg and withdrawing the freed margin). Op 7 data is `[7, snapshot:32, deadlineSlot:u64]` (41 B, REQUIRED): on chain the
 *  Transfer fails unless `sha256(portfolio key || all 976 portfolio bytes)` == `snapshot` (993), `slot <= deadlineSlot` (994), and
 *  Op 7 is the last top-level instruction of its transaction (995). So the buyer receives exactly the bytes they checked. */
export interface SaleCommit { snapshot: Buffer; deadlineSlot: bigint }
export const TRANSFER_DATA_LEN = 41;
export const PORTFOLIO_BYTES = 976;
/** The commitment hash of a portfolio state: sha256(portfolio pubkey || its account data). Same bytes as the on-chain check. */
export function portfolioSnapshot(portfolio: PublicKey, data: Buffer): Buffer {
  if (data.length !== PORTFOLIO_BYTES) throw new Error(`portfolio data must be ${PORTFOLIO_BYTES} bytes, got ${data.length}`);
  return createHash("sha256").update(portfolio.toBuffer()).update(data).digest();
}
export function encodeTransfer(c: SaleCommit): Buffer {
  if (c.snapshot.length !== 32) throw new Error("snapshot must be 32 bytes");
  return Buffer.concat([Buffer.from([7]), c.snapshot, u64(c.deadlineSlot)]);
}
export function parseTransfer(data: Buffer): SaleCommit {
  if (data[0] !== 7) throw new Error("not a custody Transfer instruction");
  if (data.length !== TRANSFER_DATA_LEN) throw new Error(`Transfer data must be ${TRANSFER_DATA_LEN} bytes, got ${data.length} (the program refuses it with 987)`);
  return { snapshot: Buffer.from(data.subarray(1, 33)), deadlineSlot: data.readBigUInt64LE(33) };
}

/** v2-v4 Op 7 Transfer: the only way the NFT changes hands (its token account is frozen). Clears the portfolio's Core
 *  matcher binding, moves the NFT to `destTok` (a fresh token account of the NFT mint: amount 0, not frozen, no delegate,
 *  no close authority) and freezes it there. `destOwner` is `destTok`'s token owner and MUST SIGN (v3). `commit` is the
 *  required sale commitment (v4): use `snapshotPosition` for the bytes the buyer checked, or `transferNow` for a gift /
 *  a move to one's own other key. Op 7 must be the LAST instruction of its transaction (put the payment before it). */
export function transfer(program: PublicKey, h: Holder, a: { portfolio: PublicKey; nftMint: PublicKey; destTok: PublicKey; destOwner: PublicKey;
    commit: SaleCommit; destOwnerSigns?: boolean; tokenProgram?: PublicKey; ixSysvar?: PublicKey }) {
  return new TransactionInstruction({
    programId: program, data: encodeTransfer(a.commit),
    keys: [...prefix(h, { tokWritable: true }), w(a.portfolio), r(a.nftMint), w(a.destTok), r(a.tokenProgram ?? TOKEN_PROGRAM), r(a.destOwner, a.destOwnerSigns ?? true),
      r(a.ixSysvar ?? SYSVAR_INSTRUCTIONS_PUBKEY)],
  });
}

/** The position state right now, at `confirmed`: the raw 976 portfolio bytes (decode them with Toly's `parsePortfolio`), the
 *  commitment hash of exactly those bytes, the context slot, and the header totals a buyer usually prices
 *  (book collateral = free capital + totalLockedMm; posPnl and unrealised PnL come from the legs and the markets). */
export async function snapshotPosition(conn: Connection, program: PublicKey, rec: PublicKey) {
  const ri = await conn.getAccountInfo(rec, "confirmed");
  if (!ri || !ri.owner.equals(program)) throw new Error("record is not owned by the custody program");
  const cr = parseCustodyRec(ri.data as Buffer);
  const pi = await conn.getAccountInfoAndContext(cr.portfolio, "confirmed");
  if (!pi.value || pi.value.data.length !== PORTFOLIO_BYTES) throw new Error("portfolio account missing");
  const data = Buffer.from(pi.value.data as Buffer);
  const capital = data.readBigUInt64LE(88), totalLockedMm = data.readBigUInt64LE(16);
  return { rec: cr, portfolio: cr.portfolio, data, snapshot: portfolioSnapshot(cr.portfolio, data), slot: BigInt(pi.context.slot),
    capital, totalLockedMm, bookCollateral: capital + totalLockedMm, totalMm: data.readBigUInt64LE(96), totalIm: data.readBigUInt64LE(104), activeLegs: activeLegs(data) };
}
/** Default sale window: ~60 s of slots. Long enough to co-sign and land, short enough that the seller holds no long free option. */
export const SALE_WINDOW_SLOTS = 150n;
/** Op 7 committed to the portfolio bytes as they are now (gift, escrow release, move to one's own other key). */
export async function transferNow(conn: Connection, program: PublicKey, h: Holder, a: { portfolio: PublicKey; nftMint: PublicKey; destTok: PublicKey; destOwner: PublicKey;
    destOwnerSigns?: boolean; tokenProgram?: PublicKey; window?: bigint }) {
  const snap = await snapshotPosition(conn, program, h.rec);
  return transfer(program, h, { ...a, commit: { snapshot: snap.snapshot, deadlineSlot: snap.slot + (a.window ?? SALE_WINDOW_SLOTS) } });
}

const ATA_PROGRAM = new PublicKey("ATokenGPvbdGVxr1b2hvZbsiqW5xAW5vHtWJ6UPNZcoN");
const TOKEN_2022 = new PublicKey("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
/** Buyer side (council lean-custody-r3 finding 2): is this WHOLE seller-built sale transaction safe to co-sign? Returns the
 *  problems (empty = safe). Checks: no durable nonce (the seller could otherwise land it much later); exactly one custody
 *  instruction, it is the LAST one, a 41 B Op 7 for `rec`, to `destTok`, with `buyer` as the signing destOwner, the Instructions
 *  sysvar, the snapshot the buyer computed from the bytes they checked, and a deadline <= `maxDeadlineSlot`; every other
 *  instruction is ComputeBudget, the agreed `payment` (SPL Transfer / TransferChecked or a System transfer from the buyer), or an
 *  idempotent ATA create paid by the buyer. Anything else that the buyer signs, any unknown program, and any second custody
 *  instruction is flagged. (Op 7 being last is also enforced on chain, 995.) */
export function checkSaleTransaction(tx: Transaction, expect: { program: PublicKey; rec: PublicKey; buyer: PublicKey; destTok: PublicKey; snapshot: Buffer;
    maxDeadlineSlot?: bigint; payment?: { kind: "spl"; source: PublicKey; dest: PublicKey; amount: bigint } | { kind: "sol"; to: PublicKey; lamports: bigint } }): string[] {
  const bad: string[] = [];
  const ixs = tx.instructions;
  if (tx.nonceInfo) bad.push("transaction uses a durable nonce: the seller could hold it and land it much later");
  if (ixs.length && ixs[0].programId.equals(SystemProgram.programId) && ixs[0].data.length >= 4 && ixs[0].data.readUInt32LE(0) === 4)
    bad.push("transaction starts with AdvanceNonceAccount (durable nonce)");
  const cust = ixs.map((ix, i) => ({ ix, i })).filter((x) => x.ix.programId.equals(expect.program));
  if (cust.length !== 1) bad.push(`expected exactly one custody instruction, found ${cust.length}`);
  const op7 = cust.find((x) => x.ix.data[0] === 7);
  if (!op7) { bad.push("no custody Transfer (Op 7) in the transaction"); return bad; }
  if (op7.i !== ixs.length - 1) bad.push(`custody Transfer is instruction ${op7.i} of ${ixs.length}: it must be the last one`);
  const k = op7.ix.keys;
  let c: SaleCommit | null = null; try { c = parseTransfer(op7.ix.data); } catch (e: any) { bad.push(String(e.message ?? e)); }
  if (k.length !== 11) bad.push(`custody Transfer has ${k.length} accounts, want 11`);
  else {
    if (!k[0].pubkey.equals(expect.rec)) bad.push("custody Transfer is for another position record");
    if (!k[7].pubkey.equals(expect.destTok)) bad.push("custody Transfer sends the NFT to another token account");
    if (!k[9].pubkey.equals(expect.buyer) || !k[9].isSigner) bad.push("custody Transfer destOwner is not the buyer (signing)");
    if (!k[10].pubkey.equals(SYSVAR_INSTRUCTIONS_PUBKEY)) bad.push("custody Transfer account 10 is not the Instructions sysvar");
  }
  if (c) {
    if (!c.snapshot.equals(expect.snapshot)) bad.push("custody Transfer commits to a different portfolio state than the one the buyer checked");
    if (expect.maxDeadlineSlot !== undefined && c.deadlineSlot > expect.maxDeadlineSlot) bad.push(`deadline slot ${c.deadlineSlot} > agreed ${expect.maxDeadlineSlot}`);
  }
  let paid = false;
  ixs.forEach((ix, i) => {
    if (i === op7.i) return;
    const p = ix.programId;
    const buyerSigns = ix.keys.some((m) => m.isSigner && m.pubkey.equals(expect.buyer));
    if (p.equals(ComputeBudgetProgram.programId)) return;
    const pay = expect.payment;
    if (pay?.kind === "spl" && (p.equals(TOKEN_PROGRAM) || p.equals(TOKEN_2022)) && !paid) {
      const op = ix.data[0];
      const [src, dst, auth] = op === 3 ? [ix.keys[0], ix.keys[1], ix.keys[2]] : op === 12 ? [ix.keys[0], ix.keys[2], ix.keys[3]] : [];
      if (src && dst && auth && src.pubkey.equals(pay.source) && dst.pubkey.equals(pay.dest) && auth.pubkey.equals(expect.buyer) &&
          ix.data.length >= 9 && ix.data.readBigUInt64LE(1) === pay.amount && ix.keys.length === (op === 3 ? 3 : 4)) { paid = true; return; }
    }
    if (pay?.kind === "sol" && p.equals(SystemProgram.programId) && !paid && ix.data.length === 12 && ix.data.readUInt32LE(0) === 2 &&
        ix.keys[0]?.pubkey.equals(expect.buyer) && ix.keys[1]?.pubkey.equals(pay.to) && ix.data.readBigUInt64LE(4) === pay.lamports) { paid = true; return; }
    if (p.equals(ATA_PROGRAM) && ix.data.length === 1 && ix.data[0] === 1) return; // CreateIdempotent: only creates an account
    if (p.equals(expect.program)) { bad.push(`instruction ${i} is a second custody instruction (op ${ix.data[0]})`); return; }
    if (buyerSigns) { bad.push(`instruction ${i} (${p.toBase58()}) uses the buyer's signature and is not the agreed payment`); return; }
    if (!p.equals(SystemProgram.programId) && !p.equals(TOKEN_PROGRAM) && !p.equals(TOKEN_2022)) bad.push(`instruction ${i} calls an unknown program ${p.toBase58()}`);
  });
  if (expect.payment && !paid) bad.push("the agreed payment is not in the transaction");
  return bad;
}

/** active leg slots of a Core portfolio account (976 B: 144 B header + 8 x 104 B legs, `active` is the first byte of a leg) */
export const activeLegs = (d: Buffer): number => { let n = 0; for (let i = 0; i < 8; i++) if (d.length >= 144 + 104 * (i + 1) && d[144 + 104 * i] !== 0) n++; return n; };
/** Header totals of the position (informational; the sale itself is protected by the byte-exact snapshot, not by these fields). */
export async function readPositionState(conn: Connection, program: PublicKey, rec: PublicKey): Promise<{ capital: bigint; totalLockedMm: bigint; totalIm: bigint; legCount: number }> {
  const s = await snapshotPosition(conn, program, rec);
  return { capital: s.capital, totalLockedMm: s.totalLockedMm, totalIm: s.totalIm, legCount: s.activeLegs };
}

/** Buyer-side check before paying for a position NFT (council lean-custody-r1 finding 2). Returns the problems found
 *  (empty = the position is genuine): record owned by this custody program; its Core program id and Dex equal the
 *  custody config pins AND the caller's own expected values; the portfolio is that Core's, owned by the custody PDA,
 *  with NO matcher binding; the NFT mint is supply 1, no mint authority, freeze authority = custody PDA; the
 *  seller's token account (if given) holds it frozen; and (v4) if `snapshot` is given, the portfolio bytes still hash to it.
 *  The VALUE of the position is the buyer's own reading of the snapshot bytes (`snapshotPosition` + Toly's `parsePortfolio`);
 *  the on-chain commitment then guarantees that exactly those bytes are what the sale delivers. */
export async function verifyPosition(conn: Connection, program: PublicKey, rec: PublicKey,
    expect: { percolator: PublicKey; dex: PublicKey; sellerTok?: PublicKey; snapshot?: Buffer }): Promise<string[]> {
  const bad: string[] = [];
  const ri = await conn.getAccountInfo(rec, "confirmed");
  if (!ri || !ri.owner.equals(program)) return ["record is not owned by the custody program"];
  let cr: CustodyRec; try { cr = parseCustodyRec(ri.data as Buffer); } catch { return ["not a live custody record"]; }
  const ci = await conn.getAccountInfo(deriveCfgPda(program)[0], "confirmed");
  if (!ci || !ci.owner.equals(program)) bad.push("custody config is not initialised");
  else { const cfg = parseCustodyCfg(ci.data as Buffer);
    if (!cfg.percolator.equals(cr.percolator) || !cfg.dex.equals(cr.dex)) bad.push("record Core/Dex differ from the custody config pins"); }
  if (!cr.percolator.equals(expect.percolator)) bad.push(`record Core ${cr.percolator.toBase58()} is not the expected Core`);
  if (!cr.dex.equals(expect.dex)) bad.push(`record Dex ${cr.dex.toBase58()} is not the expected Dex`);
  const [pda] = deriveCustodyPda(program, rec);
  const pi = await conn.getAccountInfo(cr.portfolio, "confirmed");
  if (!pi || !pi.owner.equals(cr.percolator)) bad.push("portfolio is not owned by the record's Core");
  else { const d = pi.data as Buffer;
    if (!new PublicKey(d.subarray(24, 56)).equals(cr.dex)) bad.push("portfolio Dex differs");
    if (!new PublicKey(d.subarray(56, 88)).equals(pda)) bad.push("portfolio owner is not the custody PDA");
    if (!d.subarray(112, 144).every((x) => x === 0)) bad.push("portfolio has a matcher binding (an LP matcher can trade it)");
    if (expect.snapshot && (d.length !== PORTFOLIO_BYTES || !portfolioSnapshot(cr.portfolio, d).equals(expect.snapshot))) bad.push("portfolio bytes changed since the snapshot"); }
  const mi = await conn.getAccountInfo(cr.nftMint, "confirmed");
  if (!mi || !mi.owner.equals(TOKEN_PROGRAM) || mi.data.length !== 82) bad.push("NFT mint is not a classic SPL mint");
  else { const m = mi.data as Buffer;
    if (m.readUInt32LE(0) !== 0) bad.push("NFT mint still has a mint authority");
    if (m.readBigUInt64LE(36) !== 1n) bad.push(`NFT supply ${m.readBigUInt64LE(36)} != 1`);
    if (m.readUInt32LE(46) !== 1 || !new PublicKey(m.subarray(50, 82)).equals(pda)) bad.push("NFT freeze authority is not the custody PDA"); }
  if (expect.sellerTok) { const ti = await conn.getAccountInfo(expect.sellerTok, "confirmed"); const t = ti?.data as Buffer | undefined;
    if (!t || t.length !== 165 || !new PublicKey(t.subarray(0, 32)).equals(cr.nftMint) || t.readBigUInt64LE(64) !== 1n || t[108] !== 2) bad.push("seller's token account does not hold the NFT frozen"); }
  return bad;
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
