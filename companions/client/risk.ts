/**
 * Client for Companions.RiskController (risk_controller.so): instruction builders, cfg parser and the pure model
 * (same formulas as the Lean `*N` model functions in Companions/RiskController.lean) used by the e2e to predict outcomes.
 * Account orders / data layouts mirror the op table in the Lean file header and `CfgOff`.
 */
import { PublicKey, TransactionInstruction, AccountMeta, SystemProgram } from "@solana/web3.js";

const w = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: false });
const u64 = (b: Buffer, o: number, v: bigint) => b.writeBigUInt64LE(v, o);

export const RC_CFG_SIZE = 504; // v7 (two books)
export const RC_CFG_SIZE_V6 = 464; // v6 cfg, only for RED runs on the reviewed v6 ELF (454f6902)
export const RC_SEED = Buffer.from("plrc");
export const REC_SEED = Buffer.from("plrt");
export const REC_SIZE = 80;
export const EVT_PLAN = 158; // v4-v6 ELFs only: [158, plan kind, q1, last order, taker raw burn]
export const EVT_ROUTE = 161; // v7: [161, route (0 own-side book, 1 opposite book mode 1), qty, book (1 LP_L, 2 LP_S), taker raw burn]
export const EVT_NET = 162; // v7 Net: [162, landed 0/1, qty, LP_L cap after, LP_S cap after]
export const EVT_REBAL = 164; // v7b Rebalance: [164, amount, source settled equity, destination settled equity, source 1 LP_L / 2 LP_S]
/** v7 min leg (Lean RAW_MIN): an RC fill leaves the taker's raw leg 0 or >= 1000; stress pad PAD_MIN (v7b) ..= PAD_MAX. */
export const RAW_MIN = 1000n, PAD_MAX = 5000n, PAD_MIN = 100n;
/** v6 reserve constants (RED runs on the v6 ELF only). */
export const SINK_MAX = 4n, RES_MIN = 3n, RES_FLOOR = 256n, RES_SEED_MAX = 1000n;
export const RERR = {
  progMismatch: 1020, bindMismatch: 1021, badPda: 1022, badParams: 1023, capacityFull: 1024, leverage: 1025,
  tooYoung: 1026, limitPrice: 1027, unauthorized: 1028, oiLock: 1029, birthMismatch: 1030, lpCapacity: 1031, recMismatch: 1032,
  resMismatch: 1033, bookMismatch: 1033, legMin: 1034, bookIm: 1035, rebalance: 1036,
} as const;

export function deriveRcPda(program: PublicKey, cfg: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([RC_SEED, cfg.toBuffer()], program);
}

/** v2 coverage record of a taker portfolio: canonical PDA ["plrt", rcfg, takerPfl]. */
export function deriveTakerRec(program: PublicKey, cfg: PublicKey, takerPortfolio: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([REC_SEED, cfg.toBuffer(), takerPortfolio.toBuffer()], program);
}

export interface Dials {
  lambdaBps: bigint; kinkBps: bigint; utilMaxBps: bigint; spreadBps: bigint; lLaunch: bigint;
  thr: [bigint, bigint, bigint]; lev: [bigint, bigint, bigint]; epochSlots: bigint; minAgeSlots: bigint;
  reportTtl: bigint; nFloorAtoms: bigint; venueMode: number; attMaxTier: number;
  riskAuth: PublicKey; lpAuth: PublicKey; riskKey: PublicKey;
  /** v7 stress pad of the per-book rule (bps of notional, <= PAD_MAX); default 500 */
  padBps?: bigint;
}

export function initRisk(program: PublicKey, a: {
  cfg: PublicKey; payer: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; rcPda: PublicKey;
  bump: number; dials: Dials; cfgSigns?: boolean; v6?: boolean;
}) {
  const d = Buffer.alloc(a.v6 ? 224 : 232); const x = a.dials;
  d.writeUInt8(0, 0); d.writeUInt8(a.bump, 1); d.writeUInt8(x.venueMode, 2); d.writeUInt8(x.attMaxTier, 3);
  u64(d, 8, x.lambdaBps); u64(d, 16, x.kinkBps); u64(d, 24, x.utilMaxBps); u64(d, 32, x.spreadBps); u64(d, 40, x.lLaunch);
  u64(d, 48, x.thr[0]); u64(d, 56, x.thr[1]); u64(d, 64, x.thr[2]); u64(d, 72, x.lev[0]); u64(d, 80, x.lev[1]); u64(d, 88, x.lev[2]);
  u64(d, 96, x.epochSlots); u64(d, 104, x.minAgeSlots); u64(d, 112, x.reportTtl); u64(d, 120, x.nFloorAtoms);
  x.riskAuth.toBuffer().copy(d, 128); x.lpAuth.toBuffer().copy(d, 160); x.riskKey.toBuffer().copy(d, 192);
  if (!a.v6) u64(d, 224, x.padBps ?? 500n);
  return new TransactionInstruction({ programId: program, data: d,
    keys: [w(a.cfg, a.cfgSigns ?? true), r(a.payer, true), r(a.percolator), w(a.dex), r(a.market), w(a.lpPortfolio), r(a.rcPda)] });
}

/**
 * Op 1 Trade. Data `[1, takerBuys, 0, flags, pad4, qty @8, limitPx @16]`; flags bit 0 = reduce-only: the program clamps qty to
 * Core's close cap of the taker's leg (send `qty = 2n**64n - 1n` to close all) and refuses (1023) an order that does not reduce.
 * A reducing order of a leg the taker's record covers trades at exactly mark (no spread). v7 layout: `[cfg, percolator, dex,
 * market, lpL (LP_L = lpPortfolio), lpS (LP_S = lpShort), rcPda, takerPfl, takerOwner(S,W), takerRec(W), systemProgram, +markets]`;
 * the program picks the book (taker sells -> LP_L, taker buys -> LP_S; a reduction may go to the other book as a pure mode 1).
 * `v6: true` (no `lpShort`) builds the v6 layout for RED runs on the v6 ELF; `legacy: true` the v1 layout; `lift` flags 2.
 */
export function trade(program: PublicKey, a: {
  cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; lpShort?: PublicKey; rcPda: PublicKey;
  takerPortfolio: PublicKey; takerOwner: PublicKey; takerBuys: boolean; qty: bigint; limitPx?: bigint; markets?: PublicKey[];
  takerRec?: PublicKey; legacy?: boolean; reduceOnly?: boolean; splitHint?: bigint; lift?: boolean;
  /** v7 flags bit 2: own-side book only (never the opposite book mode 1) */
  ownOnly?: boolean;
}) {
  const d = Buffer.alloc(a.splitHint ? 32 : 24); d.writeUInt8(1, 0); d.writeUInt8(a.takerBuys ? 1 : 0, 1); d.writeUInt8(a.lift ? 2 : (a.reduceOnly ? 1 : 0) | (a.ownOnly ? 4 : 0), 3);
  u64(d, 8, a.qty); u64(d, 16, a.limitPx ?? 0n); if (a.splitHint) u64(d, 24, a.splitHint);
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction({ programId: program, data: d, keys: [
    w(a.cfg), r(a.percolator), w(a.dex), w(a.market), w(a.lpPortfolio), ...(a.lpShort ? [w(a.lpShort)] : []), r(a.rcPda), w(a.takerPortfolio),
    ...(a.legacy ? [r(a.takerOwner, true)] : [w(a.takerOwner, true), w(rec), r(SystemProgram.programId)]),
    ...(a.markets ?? []).map((m) => w(m)),
  ] });
}

// ---------------- v7 books (decision PROD-010) ----------------
/** Op 12 InitBook `[cfg(W), percolator, dex(W), lpShort(W, fresh Core portfolio account), rcPda]` (anyone, once; create the account
 *  first: SystemProgram.createAccount(space = PORTFOLIO_SIZE, owner = Core)). Core Op 5 makes rcPda its owner; the cfg records LP_S. */
export function initBook(program: PublicKey, a: { cfg: PublicKey; percolator: PublicKey; dex: PublicKey; lpShort: PublicKey; rcPda: PublicKey }) {
  return new TransactionInstruction({ programId: program, data: Buffer.from([12]), keys: [w(a.cfg), r(a.percolator), w(a.dex), w(a.lpShort), r(a.rcPda)] });
}
/** Op 13 Net (permissionless): LP_S buys back up to `qty` (0 = as much as lands) of its short from LP_L's long, a pure Core mode 1. */
export function net(program: PublicKey, a: { cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; lpShort: PublicKey; rcPda: PublicKey; qty?: bigint }) {
  const d = Buffer.alloc(16); d.writeUInt8(13, 0); u64(d, 8, a.qty ?? 0n);
  return new TransactionInstruction({ programId: program, data: d, keys: [r(a.cfg), r(a.percolator), w(a.dex), w(a.market), w(a.lpPortfolio), w(a.lpShort), r(a.rcPda)] });
}

/** v7b Op 14 Rebalance `[cfg, percolator, dex(W), market, src(W), dst(W), rcPda, escrow(W), mint, vault(W), tokenProgram, caller]`
 *  (permissionless; `caller` = the LP authority as signer lifts the deficit cap): RC-signed Core Op 7 from `src` into `escrow` (an SPL
 *  token account whose authority is rcPda) and Core Op 6 from `escrow` into `dst`, in one instruction. Core needs `src`'s leg
 *  refreshed this slot: put a Core RefreshLeg of `src` (if it holds a leg) before it in the same tx. */
export function rebalance(program: PublicKey, a: { cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; src: PublicKey; dst: PublicKey;
  rcPda: PublicKey; escrow: PublicKey; mint: PublicKey; vault: PublicKey; tokenProgram: PublicKey; caller: PublicKey; callerSigns?: boolean; amount: bigint }) {
  const d = Buffer.alloc(16); d.writeUInt8(14, 0); u64(d, 8, a.amount);
  return new TransactionInstruction({ programId: program, data: d, keys: [r(a.cfg), r(a.percolator), w(a.dex), r(a.market), w(a.src), w(a.dst), r(a.rcPda),
    w(a.escrow), r(a.mint), w(a.vault), r(a.tokenProgram), r(a.caller, !!a.callerSigns)] });
}

// ---------------- v7b model of the per-book rule on SETTLED equity (Lean `bookReq`, `settledEq`, `freshEquity`, `rebalAmt`, `rebalOk`)
const cdivN = (a: bigint, b: bigint) => (a + b - 1n) / b;
/** Core computeMarginReq (K:273): ⌈⌈eff·mark/1e6⌉·bps/1e4⌉. */
export const marginReq = (eff: bigint, mark: bigint, bps: bigint) => (eff === 0n ? 0n : cdivN(cdivN(eff * mark, 1_000_000n) * bps, 10_000n));
/** Core adlDustMargin (K:269). */
export const adlDust = (eff: bigint, oi: bigint, raw: bigint) => (raw === 0n || oi >= raw || eff === 0n ? 0n : (eff - 1n) / 2_000_000n + 1n);
type MktLike = { markPrice: bigint; imBps: bigint; minMm: bigint; tradeFeeBps: bigint; oiLong: bigint; oiShort: bigint; rawBasisLong: bigint; rawBasisShort: bigint; kLong: bigint; kShort: bigint };
/** Lean `bookReq`: IM (ADL dust margin, minMm floor) + buyer fee + pad on `w` effective units of side `long`. */
export function bookReq(m: MktLike, long: boolean, w: bigint, pad: bigint) {
  if (w === 0n) return 0n;
  const oi = long ? m.oiLong : m.oiShort, raw = long ? m.rawBasisLong : m.rawBasisShort;
  let im0 = marginReq(w, m.markPrice, m.imBps) + adlDust(w, oi, raw); if (im0 < m.minMm) im0 = m.minMm;
  return im0 + marginReq(w, m.markPrice, m.tradeFeeBps) + marginReq(w, m.markPrice, pad);
}
/** Lean `settledEq`. */
export const settledEq = (eq: bigint, loss: bigint, posPnl: bigint) => { const net = loss > posPnl ? loss - posPnl : 0n; return net >= eq ? 0n : eq - net; };
/** Lean `freshEquity`: a book's capital + totalLockedMm after Core would settle its leg on `market` (pending gains not counted). */
export function freshState(m: MktLike, f: { capital: bigint; totalLockedMm: bigint; legs: { market: PublicKey; sideName: string; rawBasis: bigint; entryK: bigint; posPnl: bigint }[] }, market: PublicKey) {
  const eq = f.capital + f.totalLockedMm; const l = f.legs.find((x) => x.market.equals(market) && x.sideName !== "flat" && x.rawBasis > 0n);
  if (!l) return { eq, debt: 0n }; const k = l.sideName === "long" ? m.kLong : m.kShort; if (l.entryK <= k) return { eq, debt: 0n };
  const loss = cdivN(l.rawBasis * (l.entryK - k), 1_000_000n * 10_000n); const net = loss > l.posPnl ? loss - l.posPnl : 0n;
  return { eq: settledEq(eq, loss, l.posPnl), debt: net > eq ? net - eq : 0n };
}
export const freshEq = (m: MktLike, f: Parameters<typeof freshState>[1], market: PublicKey) => freshState(m, f, market).eq;
export const rebalAmt = (isLp: boolean, amount: bigint, free: bigint, eqDst: bigint, debtDst: bigint, reqDst: bigint) => {
  const defi = eqDst < reqDst ? reqDst - eqDst + debtDst : 0n; const a1 = isLp ? amount : amount < defi ? amount : defi; return a1 < free ? a1 : free; };
export const rebalOk = (a: bigint, eqSrc: bigint, reqSrc: bigint, reqSrc0: bigint, eqDst: bigint, reqDst0: bigint) =>
  a !== 0n && a <= eqSrc && (eqSrc - a >= reqSrc || (eqDst < reqDst0 && eqSrc - a >= reqSrc0));
/** The permissionless amount that cures `dst` the most while the RC admits it (Lean `rebalOk`), or 0. */
export function cureAmount(eqSrc: bigint, free: bigint, reqSrc: bigint, reqSrc0: bigint, eqDst: bigint, reqDst: bigint, reqDst0: bigint, debtDst = 0n) {
  const a1 = rebalAmt(false, (1n << 64n) - 1n, free, eqDst, debtDst, reqDst); if (a1 === 0n) return 0n;
  if (rebalOk(a1, eqSrc, reqSrc, reqSrc0, eqDst, reqDst0)) return a1;
  const room = eqDst < reqDst0 ? (eqSrc > reqSrc0 ? eqSrc - reqSrc0 : 0n) : (eqSrc > reqSrc ? eqSrc - reqSrc : 0n);
  const a = a1 < room ? a1 : room; return rebalOk(a, eqSrc, reqSrc, reqSrc0, eqDst, reqDst0) ? a : 0n;
}

type PflLike = Parameters<typeof freshEq>[1];
/** Both books under the v7b rule, as the RC computes it (records at the live (oi, raw), settled equity). */
export function booksModel(m: MktLike, c: { rcLong: bigint; rcShort: bigint; padBps: bigint }, lpL: PflLike, lpS: PflLike, market: PublicKey) {
  const leg = (f: PflLike, side: string) => f.legs.find((x) => x.market.equals(market) && x.sideName === side && x.rawBasis > 0n);
  const lL = leg(lpL, "long"), sS = leg(lpS, "short");
  const effL = lL ? effCeil(lL.rawBasis, m.oiLong, m.rawBasisLong) : 0n, effS = sS ? effCeil(sS.rawBasis, m.oiShort, m.rawBasisShort) : 0n;
  const wL = effL + effCeil(c.rcLong, m.oiLong, m.rawBasisLong), wS = effS + effCeil(c.rcShort, m.oiShort, m.rawBasisShort);
  const fl = freshState(m, lpL, market), fs = freshState(m, lpS, market);
  const L = { w: wL, eq: fl.eq, debt: fl.debt, req: bookReq(m, true, wL, c.padBps), req0: bookReq(m, true, wL, 0n), free: lpL.capital };
  const S = { w: wS, eq: fs.eq, debt: fs.debt, req: bookReq(m, false, wS, c.padBps), req0: bookReq(m, false, wS, 0n), free: lpS.capital };
  return { L, S, ok: L.eq >= L.req && S.eq >= S.req };
}

// ---------------- v6 reserves (council lean-risk-r6 veto): RC-owned inventory for OI-neutral exit steps ----------------
/** Op 8 InitReserve `[cfg, percolator, dex(W), reserve(W, fresh Core portfolio account), rcPda]` (anyone; create the account
 *  first: SystemProgram.createAccount(space = PORTFOLIO_SIZE, owner = Core)). Core Op 5 makes rcPda its owner. */
export function initReserve(program: PublicKey, a: { cfg: PublicKey; percolator: PublicKey; dex: PublicKey; reserve: PublicKey; rcPda: PublicKey }) {
  return new TransactionInstruction({ programId: program, data: Buffer.from([8]), keys: [r(a.cfg), r(a.percolator), w(a.dex), w(a.reserve), r(a.rcPda)] });
}
/** Op 9 Seed (anyone): `resLong` buys `qty` (≤ RES_SEED_MAX) from `resShort` at mark (Core mode 0 between two RC portfolios). */
export function seed(program: PublicKey, a: { cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; rcPda: PublicKey; resLong: PublicKey; resShort: PublicKey; qty: bigint }) {
  const d = Buffer.alloc(16); d.writeUInt8(9, 0); u64(d, 8, a.qty);
  return new TransactionInstruction({ programId: program, data: d, keys: [r(a.cfg), r(a.percolator), w(a.dex), w(a.market), r(a.rcPda), w(a.resLong), w(a.resShort)] });
}
/** Op 10 Cure (permissionless, ACTIVE): a reserve on the side of the LP's Core-dust leg hands ONE atom into it (Core mode 2/3). */
export function cure(program: PublicKey, a: { cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; rcPda: PublicKey; reserve: PublicKey }) {
  return new TransactionInstruction({ programId: program, data: Buffer.from([10]), keys: [r(a.cfg), r(a.percolator), w(a.dex), w(a.market), w(a.lpPortfolio), r(a.rcPda), w(a.reserve)] });
}
/** Op 11 ResTaker (the holder signs; her record must exist). `kind: "sink"` hands `min(qty, close cap)` ≤ SINK_MAX of her leg
 *  into a reserve on her side or flat (`qty = 2n**64n - 1n` = all); `kind: "give"` takes ONE atom from a same-side reserve into
 *  her own Core-dust leg (pass `markets` = her other legs' markets, each refreshed this slot: Core checks her IM). */
export function resTaker(program: PublicKey, a: { cfg: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; rcPda: PublicKey; reserve: PublicKey;
  takerPortfolio: PublicKey; takerOwner: PublicKey; kind: "sink" | "give"; qty?: bigint; markets?: PublicKey[]; takerRec?: PublicKey }) {
  const d = Buffer.alloc(16); d.writeUInt8(11, 0); d.writeUInt8(a.kind === "give" ? 1 : 0, 1); u64(d, 8, a.qty ?? (a.kind === "give" ? 1n : (1n << 64n) - 1n));
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction({ programId: program, data: d, keys: [w(a.cfg), r(a.percolator), w(a.dex), w(a.market), r(a.rcPda), w(a.reserve),
    w(a.takerPortfolio), r(a.takerOwner, true), w(rec), ...(a.markets ?? []).map((m) => w(m))] });
}

/** Op 6 SyncRec (permissionless): clamp a record to its portfolio's live position. */
export function syncRec(program: PublicKey, a: { cfg: PublicKey; takerPortfolio: PublicKey; market: PublicKey; takerRec?: PublicKey }) {
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction({ programId: program, data: Buffer.from([6]), keys: [w(a.cfg), w(rec), r(a.takerPortfolio), r(a.market)] });
}

/** Op 7 InitRec: create a record ahead of the first fill (fresh address: one call). For an address someone pre-funded,
 *  top it up to the rent minimum and call twice (Allocate, then Assign). */
export function initRec(program: PublicKey, a: { cfg: PublicKey; payer: PublicKey; takerPortfolio: PublicKey; takerRec?: PublicKey }) {
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction({ programId: program, data: Buffer.from([7]), keys: [r(a.cfg), w(a.payer, true), r(a.takerPortfolio), w(rec), r(SystemProgram.programId)] });
}
export const REC_RENT = 1_447_680n;

/** `mag` is in Core raw-basis units on v3 records (`version` 2; Leg.rawBasis), effective units on v2 records (`version` 1). */
export interface TakerRec { bump: number; isLong: boolean; version: number; mag: bigint; cfg: PublicKey; portfolio: PublicKey }
export function parseTakerRec(b: Buffer): TakerRec {
  if (b.length !== REC_SIZE || b.readUInt32LE(0) !== 0x54524c50) throw new Error("not a TakerRec");
  return { bump: b.readUInt8(4), isLong: b.readUInt8(5) === 1, version: b.readUInt8(6), mag: b.readBigUInt64LE(8), cfg: new PublicKey(b.subarray(16, 48)), portfolio: new PublicKey(b.subarray(48, 80)) };
}

export function crank(program: PublicKey, a: { cfg: PublicKey; market: PublicKey; lpPortfolio: PublicKey; lpShort?: PublicKey }) {
  return new TransactionInstruction({ programId: program, data: Buffer.from([2]), keys: [w(a.cfg), r(a.market), r(a.lpPortfolio), ...(a.lpShort ? [r(a.lpShort)] : [])] });
}

export function report(program: PublicKey, a: { cfg: PublicKey; riskKey: PublicKey; lCapX100: bigint; nMultBps: bigint; attestedDepth: bigint }) {
  const d = Buffer.alloc(32); d.writeUInt8(3, 0); u64(d, 8, a.lCapX100); u64(d, 16, a.nMultBps); u64(d, 24, a.attestedDepth);
  return new TransactionInstruction({ programId: program, data: d, keys: [w(a.cfg), r(a.riskKey, true)] });
}

export function setDials(program: PublicKey, a: { cfg: PublicKey; riskAuth: PublicKey; market: PublicKey; lambdaBps: bigint; kinkBps: bigint; utilMaxBps: bigint;
  thr: [bigint, bigint, bigint]; lev: [bigint, bigint, bigint]; padBps?: bigint }) {
  const d = Buffer.alloc(a.padBps !== undefined ? 88 : 80); d.writeUInt8(4, 0); if (a.padBps !== undefined) u64(d, 80, a.padBps);
  u64(d, 8, a.lambdaBps); u64(d, 16, a.kinkBps); u64(d, 24, a.utilMaxBps);
  u64(d, 32, a.thr[0]); u64(d, 40, a.thr[1]); u64(d, 48, a.thr[2]); u64(d, 56, a.lev[0]); u64(d, 64, a.lev[1]); u64(d, 72, a.lev[2]);
  return new TransactionInstruction({ programId: program, data: d, keys: [w(a.cfg), r(a.riskAuth, true), r(a.market)] });
}

/** Op 5 LpWithdraw: Core Op 7 from `lpPortfolio` (the book to withdraw from: LP_L or LP_S); v7 also needs `otherBook` (the other
 *  book, read for the W/N lock and both books' `bookCovers`). Without `otherBook` = the v6 layout (RED runs only). */
export function lpWithdraw(program: PublicKey, a: { cfg: PublicKey; percolator: PublicKey; dex: PublicKey; lpPortfolio: PublicKey; rcPda: PublicKey;
  lpAuth: PublicKey; destTok: PublicKey; mint: PublicKey; vault: PublicKey; tokenProgram: PublicKey; market: PublicKey; amount: bigint; otherBook?: PublicKey }) {
  const d = Buffer.alloc(16); d.writeUInt8(5, 0); u64(d, 8, a.amount);
  return new TransactionInstruction({ programId: program, data: d, keys: [
    r(a.cfg), r(a.percolator), w(a.dex), w(a.lpPortfolio), r(a.rcPda), r(a.lpAuth, true), w(a.destTok), r(a.mint), w(a.vault), r(a.tokenProgram), r(a.market),
    ...(a.otherBook ? [r(a.otherBook)] : []),
  ] });
}

export interface RiskCfg {
  bump: number; venueMode: number; attMaxTier: number; version: number;
  percolator: PublicKey; dex: PublicKey; market: PublicKey; lpPortfolio: PublicKey; riskAuth: PublicKey; lpAuth: PublicKey; riskKey: PublicKey;
  marketId: bigint; lambdaBps: bigint; kinkBps: bigint; utilMaxBps: bigint; spreadBps: bigint; lLaunch: bigint; lTier: bigint;
  thr: bigint[]; lev: bigint[]; epochSlots: bigint; minAgeSlots: bigint; t0Slot: bigint; ceilX100: bigint; ceilSlot: bigint;
  badDebtSeen: bigint; badDebtSlot: bigint; repLCap: bigint; repNMult: bigint; repDepth: bigint; repSlot: bigint; reportTtl: bigint;
  nFloorAtoms: bigint; rcLong: bigint; rcShort: bigint; lastTarget: bigint;
  /** v7: LP_S (zero key until InitBook; v6 cfgs: zero) and the per-book stress pad */
  lpShort: PublicKey; padBps: bigint;
}
export function parseRiskCfg(b: Buffer): RiskCfg {
  if ((b.length !== RC_CFG_SIZE && b.length !== RC_CFG_SIZE_V6) || b.readUInt32LE(0) !== 0x43524c50) throw new Error("not a RiskCfg");
  const v7 = b.length === RC_CFG_SIZE;
  const pk = (o: number) => new PublicKey(b.subarray(o, o + 32)); const q = (o: number) => b.readBigUInt64LE(o);
  return {
    bump: b.readUInt8(4), venueMode: b.readUInt8(5), attMaxTier: b.readUInt8(6), version: b.readUInt8(7),
    percolator: pk(8), dex: pk(40), market: pk(72), lpPortfolio: pk(104), riskAuth: pk(136), lpAuth: pk(168), riskKey: pk(200),
    marketId: q(232), lambdaBps: q(240), kinkBps: q(248), utilMaxBps: q(256), spreadBps: q(264), lLaunch: q(272), lTier: q(280),
    thr: [q(288), q(296), q(304)], lev: [q(312), q(320), q(328)], epochSlots: q(336), minAgeSlots: q(344), t0Slot: q(352),
    ceilX100: q(360), ceilSlot: q(368), badDebtSeen: q(376), badDebtSlot: q(384), repLCap: q(392), repNMult: q(400), repDepth: q(408),
    repSlot: q(416), reportTtl: q(424), nFloorAtoms: q(432), rcLong: q(440), rcShort: q(448), lastTarget: q(456),
    lpShort: v7 ? pk(464) : PublicKey.default, padBps: v7 ? q(496) : 0n,
  };
}

// ---------------- pure model (mirrors the Lean runtime; used to PREDICT, the chain decides) ----------------
const BPS = 10_000n;
const cdiv = (a: bigint, b: bigint) => (a + b - 1n) / b;
export const NCAP_MAX = 1_000_000_000_000_000_000n, NSCALE = 1_000_000_000_000_000n;
/** N = min(floor(C·λ·100/P), 1e18) (v2: one floor, total over u64; Lean `nCapN`). */
export const nCap = (c: bigint, lam: bigint, price: bigint) => { if (price === 0n || lam === 0n) return 0n; const l = lam < 100_000n ? lam : 100_000n; const v = (c * l * 100n) / price; return v < NCAP_MAX ? v : NCAP_MAX; };
/** (min(users, n), n), both divided by s = n/1e15 + 1 when n > 1e15 (Lean `scaleU`). */
export function scaleU(users: bigint, n: bigint): [bigint, bigint] {
  const u = users < n ? users : n; if (n <= NSCALE) return [u, n]; const s = n / NSCALE + 1n; return [u / s, n / s];
}
/** Core `effQtyCeil` (K:238): effective quantity of `rawB` raw basis on a side with `(oi, raw)`. */
export const effCeil = (rawB: bigint, oi: bigint, raw: bigint) => (raw === 0n ? 0n : oi >= raw ? rawB : (rawB * oi + raw - 1n) / raw);
/** Core `legCloseCapU64` (K:1128): the floor close cap of a leg (what a full close sends). */
export const closeCap = (rawB: bigint, oi: bigint, raw: bigint) => { if (raw === 0n || oi === 0n) return 0n; if (oi >= raw) return rawB < oi ? rawB : oi; const q = (rawB * oi) / raw; return q < oi ? q : oi; };
/** v3 live W (Lean `wLive`): LP effective leg; raw record aggregates converted with each side's live (oi, raw).
 *  `rawRecords = false` for v2 cfgs (aggregates already effective). */
export const wLive = (m: { oiLong: bigint; oiShort: bigint; rawBasisLong: bigint; rawBasisShort: bigint }, lpLong: boolean, lpEff: bigint, rcL: bigint, rcS: bigint, rawRecords = true) =>
  wOf(lpLong, lpEff, rawRecords ? effCeil(rcL, m.oiLong, m.rawBasisLong) : rcL, rawRecords ? effCeil(rcS, m.oiShort, m.rawBasisShort) : rcS);
/** v3 λ tie (Lean `tieOk`): λ·(imBps + tradeFeeBps) ≤ 1e8. */
export const tieOk = (lam: bigint, im: bigint, fee: bigint) => lam <= 100_000n && im <= BPS && fee <= BPS && lam * (im + fee) <= 100_000_000n;
/** LP worst-case exposure W = max(s + rcL, rcS - s), s = signed LP (Lean `wOf`). */
export const wOf = (lpLong: boolean, m: bigint, rcL: bigint, rcS: bigint) => {
  const s = lpLong ? m : -m; const x = s + rcL, y = rcS - s; return x > y ? x : y;
};
/** The RC's LP-side decision on every fill that is not a pure covered exit (Lean `wGateOk`): a hand-off may not grow W. */
export const wGateOk = (wb: bigint, wa: bigint, n: bigint, active: boolean, handoff: boolean) => wa <= wb || (!handoff && active && wa <= n);
/** A cfg is only as trustworthy as the Core it is bound to: callers MUST check it against their Core / market. */
export function assertCfgBound(c: RiskCfg, want: { percolator: PublicKey; dex?: PublicKey; market?: PublicKey }) {
  if (!c.percolator.equals(want.percolator)) throw new Error(`RiskCfg bound to Core ${c.percolator.toBase58()}, expected ${want.percolator.toBase58()}`);
  if (want.dex && !c.dex.equals(want.dex)) throw new Error(`RiskCfg bound to dex ${c.dex.toBase58()}`);
  if (want.market && !c.market.equals(want.market)) throw new Error(`RiskCfg bound to market ${c.market.toBase58()}`);
}
export const baseImr = (engineImr: bigint, l: bigint) => { const x = cdiv(1_000_000n, l); return x < engineImr ? engineImr : x; };
export function dynImr(users0: bigint, n0: bigint, base: bigint, kink: bigint) {
  const [users, n] = scaleU(users0, n0); const lhs = users * BPS, rhs = kink * n; if (lhs <= rhs) return base;
  const v = base + cdiv((BPS - base) * (lhs - rhs), n * (BPS - kink)); return v < BPS ? v : BPS;
}
export function utilFee(users0: bigint, n0: bigint, kink: bigint, max: bigint) {
  if (n0 === 0n || max === 0n) return 0n; const [users, n] = scaleU(users0, n0); const lhs = users * BPS, rhs = kink * n; if (lhs <= rhs) return 0n;
  const f = cdiv(max * (lhs - rhs), n * (BPS - kink)); return f < max ? f : max;
}
export const tierOf = (d: bigint, t: bigint[]) => (d === 0n ? 0 : d >= t[2] ? 3 : d >= t[1] ? 2 : d >= t[0] ? 1 : 0);
