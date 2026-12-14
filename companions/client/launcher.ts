/**
 * Client for Companions.Launcher v6 (percolator_launcher.so): instruction builders + account parsers.
 * v6 (council lean-launcher-r2 + FeedRelay r1 #3): Activate checks the whole oracle price path (quote leg owner, Pyth feed-id pins,
 * canonical age/conf/EWMA/relay terms; a smoothing OracleAdapter must be activated before its first crank, e.g. InitAdapter +
 * Activate in one tx), InitLauncher data 232 B (lpDripSlots), Distribute takes the bound vault (14 accounts), BindVault needs live
 * LP shares, record 272 B (lastLpSlot), cfg version 6. Builders stay usable against a v5 ELF (it ignores the extra data/account).
 * Account orders and data layouts mirror Companions/Launcher.lean (CfgOff, RecOff, LaunchIx).
 * v5 (council lean-launcher-r1 fixes): InitLauncher signed by the program's upgrade authority, LaunchMarket pins the oracle cfg,
 * BindVault signed by protocolOwner, record 264 B (heldLp), cfg.minLpLockup. Use `isOurMarket` before labelling a market ours.
 */
import { PublicKey, TransactionInstruction, AccountMeta } from "@solana/web3.js";

const w = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: false });

export const LAUNCHER_CFG_SIZE = 480;
export const MARKET_RECORD_SIZE = 272;
export const MARKET_RECORD_SIZE_V5 = 264;
export const MARKET_RECORD_SIZE_V3 = 256;
export const LAUNCHER_VERSION = 6;
export const LP_LOCKUP_FLOOR = 150n;
/** v6 default LP drip window (slots, ~1 h); the cfg value must be in [minLpLockup, 216000]. */
export const LP_DRIP_DEFAULT = 9000n;
/** v6 canonical oracle terms of a verified market (Launcher.lean CANON_*). */
export const CANON = { maxAgeSecs: 60n, maxAgeSlots: 150n, maxConfBps: 200n, minAlphaBps: 100n, minDevBps: 10n,
  minMultBps: 5000n, maxMultBps: 20000n, minFundDt: 1n, maxFundDt: 600n } as const;
export const BPF_UPGRADEABLE_LOADER = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
export const ORACLE_CLASS = { oracleAdapter: 0, feedRelay: 1 } as const;
export const SPLIT_SEED = Buffer.from("lspl");
export const LERR = {
  progMismatch: 900, dexMismatch: 901, mintMismatch: 902, mktMismatch: 903, cfgMismatch: 904, badSplitPda: 905,
  feeTooLow: 906, badParams: 907, badDestination: 908, nothingAccrued: 909, birthMismatch: 910,
  badBufferAuth: 911, badInsuranceAuth: 912, badAdapter: 913, feedNotAllowed: 914, alreadyActive: 915,
  vaultAlreadyBound: 916, badVault: 917, gateMismatch: 918, notAuthorized: 919, badRelay: 913,
  oracleTerms: 1090, feedNotPinned: 1091, badVersion: 1092, vaultEmpty: 1093,
} as const;

export function deriveSplitPda(launcher: PublicKey, record: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([SPLIT_SEED, record.toBuffer()], launcher);
}

/** The launcher program's BPF-upgradeable ProgramData address (holds its upgrade authority). */
export function deriveProgramData(lp: PublicKey): PublicKey {
  return PublicKey.findProgramAddressSync([lp.toBuffer()], BPF_UPGRADEABLE_LOADER)[0];
}

export function initLauncher(lp: PublicKey, a: {
  cfg: PublicKey; percolator: PublicKey; dex: PublicKey; protocolOwner: PublicKey; insuranceModule: PublicKey; oracleAdapter: PublicKey; percolatorVault: PublicKey;
  protocolBps: bigint; bufferBps: bigint; lpBps: bigint; minTradeFeeBps: bigint; bufCooldown: bigint; bufDelay: bigint; feedOwners: PublicKey[];
  /** v5: must sign; must be the launcher program's upgrade authority (refused 919 otherwise). */
  authority: PublicKey;
  /** optional: the FeedRelay program; with it LaunchMarket accepts oracle class 1 and `activate` a FeedRelay mode-1 cfg (record.verified = 2). */
  feedRelay?: PublicKey;
  /** optional BetaGate GateCfg pin (zero = no gate). */
  gateCfg?: PublicKey;
  /** v5: minimum lockupSlots of a bound PercolatorVault, in [150, 216000]; default 150. */
  minLpLockup?: bigint;
  /** v6: LP bucket drip window in slots, in [minLpLockup, 216000]; default 9000. */
  lpDripSlots?: bigint;
}) {
  const d = Buffer.alloc(232); // 144..176: BetaGate pin slot (zero = no gate); 184..216 FeedRelay program; 216 minLpLockup; 224 lpDripSlots
  if (a.feedRelay) a.feedRelay.toBuffer().copy(d, 184);
  if (a.gateCfg) a.gateCfg.toBuffer().copy(d, 144);
  d.writeBigUInt64LE(a.minLpLockup ?? LP_LOCKUP_FLOOR, 216);
  d.writeBigUInt64LE(a.lpDripSlots ?? LP_DRIP_DEFAULT, 224);
  d.writeBigUInt64LE(a.lpBps, 176);
  d.writeUInt8(0, 0);
  [a.protocolBps, a.bufferBps, a.minTradeFeeBps, a.bufCooldown, a.bufDelay].forEach((v, i) => d.writeBigUInt64LE(v, 8 + 8 * i));
  if (a.feedOwners.length > 3) throw new Error("initLauncher: at most 3 feed owners");
  a.feedOwners.forEach((k, i) => k.toBuffer().copy(d, 48 + 32 * i));
  return new TransactionInstruction({ programId: lp,
    keys: [w(a.cfg, true), r(a.percolator), r(a.dex), r(a.protocolOwner), r(a.insuranceModule), r(a.oracleAdapter), r(a.percolatorVault),
      r(lp), r(deriveProgramData(lp)), r(a.authority, true)], data: d });
}

export interface LaunchParams {
  initPrice: bigint; imBps: bigint; mmBps: bigint; liqFeeBps: bigint; tradeFeeBps: bigint; maxMoveBps: bigint;
  maxOi: bigint; maxStaleness: bigint; minMm: bigint; fundingCfg?: bigint; insuranceAuth?: PublicKey; bufferAuth?: PublicKey;
}

export function launchMarket(lp: PublicKey, a: {
  cfg: PublicKey; record: PublicKey; creator: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey;
  mint: PublicKey; oracleAuth: PublicKey; splitPda: PublicKey; bump: number; bufBump: number; params: LaunchParams;
  /** v5: the oracle cfg whose PDA is `oracleAuth` (Toly OracleAdapter cfg for class 0, FeedRelay cfg for class 1) and its bump. */
  oracleCfg: PublicKey; oracleBump: number; oracleClass?: 0 | 1;
  /** BetaGate accounts, required when the cfg pins a gate. */
  gate?: { gateProg: PublicKey; gateCfg: PublicKey; permit: PublicKey };
}) {
  const p = a.params, d = Buffer.alloc(184);
  d.writeUInt8(1, 0);
  d.writeUInt8(a.bump, 1);
  d.writeUInt8(a.bufBump, 2);
  d.writeUInt8(a.oracleClass ?? 0, 3);
  d.writeUInt8(a.oracleBump, 4);
  a.oracleCfg.toBuffer().copy(d, 152);
  [p.initPrice, p.imBps, p.mmBps, p.liqFeeBps, p.tradeFeeBps, p.maxMoveBps, p.maxOi, p.maxStaleness, p.minMm, p.fundingCfg ?? 0n]
    .forEach((v, i) => d.writeBigUInt64LE(v, 8 + 8 * i));
  (p.insuranceAuth ?? PublicKey.default).toBuffer().copy(d, 88);
  (p.bufferAuth ?? PublicKey.default).toBuffer().copy(d, 120);
  return new TransactionInstruction({
    programId: lp,
    keys: [w(a.cfg), w(a.record, true), r(a.creator, true), r(a.percolator), w(a.dex), w(a.market), r(a.mint), r(a.oracleAuth), r(a.splitPda),
      ...(a.gate ? [r(a.gate.gateProg), r(a.gate.gateCfg), w(a.gate.permit)] : [])],
    data: d,
  });
}

export function distribute(lp: PublicKey, a: {
  cfg: PublicKey; record: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; splitPda: PublicKey;
  mint: PublicKey; dexVault: PublicKey; protocolTok: PublicKey; creatorTok: PublicKey; tokenProgram: PublicKey; bufTok: PublicKey;
  /** the bound vault portfolio (record.lpPortfolio); any distinct account while no vault is bound */ lpPortfolio: PublicKey;
  /** v6: the bound PercolatorVault (its vaultPortfolio == lpPortfolio); any other distinct account while no vault is bound */ lpVault: PublicKey;
}) {
  return new TransactionInstruction({
    programId: lp,
    keys: [r(a.cfg), w(a.record), r(a.percolator), w(a.dex), w(a.market), r(a.splitPda), r(a.mint), w(a.dexVault),
      w(a.protocolTok), w(a.creatorTok), r(a.tokenProgram), w(a.bufTok), w(a.lpPortfolio), r(a.lpVault)],
    data: Buffer.from([2]),
  });
}

export function activate(lp: PublicKey, a: { cfg: PublicKey; record: PublicKey; market: PublicKey; adapterCfg: PublicKey; bufPool: PublicKey }) {
  return new TransactionInstruction({ programId: lp,
    keys: [r(a.cfg), w(a.record), r(a.market), r(a.adapterCfg), r(a.bufPool)], data: Buffer.from([3]) });
}

/** v5: `protocolOwner` (cfg.protocolOwner) must sign; the vault must be public with lockupSlots >= cfg.minLpLockup. */
export function bindVault(lp: PublicKey, a: { cfg: PublicKey; record: PublicKey; market: PublicKey; vault: PublicKey; vaultPortfolio: PublicKey; protocolOwner: PublicKey }) {
  return new TransactionInstruction({ programId: lp,
    keys: [r(a.cfg), w(a.record), r(a.market), r(a.vault), r(a.vaultPortfolio), r(a.protocolOwner, true)], data: Buffer.from([4]) });
}

const u64 = (b: Buffer, o: number) => b.readBigUInt64LE(o);
const pk = (b: Buffer, o: number) => new PublicKey(b.subarray(o, o + 32));
export function parseLauncherCfg(b: Buffer) {
  if (b.length !== LAUNCHER_CFG_SIZE || b.readUInt32LE(0) !== 0x46434c50) throw new Error("not a LauncherCfg");
  const minLpLockup = u64(b, 456), lpDripSlots = u64(b, 464);
  return { version: b[4], lpDripSlots, percolator: pk(b, 8), dex: pk(b, 40), quoteMint: pk(b, 72), protocolOwner: pk(b, 104),
    insuranceModule: pk(b, 136), oracleAdapter: pk(b, 168), protocolBps: u64(b, 200), bufferBps: u64(b, 208),
    minTradeFeeBps: u64(b, 216), bufCooldown: u64(b, 224), bufDelay: u64(b, 232), marketCount: u64(b, 240),
    feedOwners: [pk(b, 248), pk(b, 280), pk(b, 312)], betaGate: pk(b, 344), feedRelay: pk(b, 376), percolatorVault: pk(b, 416), lpBps: u64(b, 448), minLpLockup };
}
export function parseMarketRecord(b: Buffer) {
  if ((b.length !== MARKET_RECORD_SIZE && b.length !== MARKET_RECORD_SIZE_V5 && b.length !== MARKET_RECORD_SIZE_V3) || b.readUInt32LE(0) !== 0x524d4c50) throw new Error("not a MarketRecord");
  return { splitBump: b[4], verified: b[5], oracleClass: b[6], heldLp: b.length >= 264 ? u64(b, 256) : 0n, lastLpSlot: b.length >= 272 ? u64(b, 264) : 0n, cfg: pk(b, 8), market: pk(b, 40), creator: pk(b, 72), marketId: u64(b, 104),
    protocolBps: u64(b, 112), cumProtocol: u64(b, 120), cumCreator: u64(b, 128), distributions: u64(b, 136),
    launchSlot: u64(b, 144), tradeFeeBps: u64(b, 152), bufferBps: u64(b, 160), cumBuffer: u64(b, 168), adapterCfg: pk(b, 176), lpPortfolio: pk(b, 208), lpBps: u64(b, 240), cumLp: u64(b, 248) };
}

/**
 * F2: a market is OURS only if its record is owned by OUR launcher program id, is a v6 record, its cfg is one of OUR canonical cfgs
 * (all cfgs under the program id are created by its upgrade authority since v5), and the record points at this market.
 * `listable` (r2, attacker #F5): only an ours AND verified market may be listed, labelled or routed by the indexer / app; an
 * unverified record trades on Core at a price nobody vouched for. Indexer / app must use this (or the same checks).
 */
export function isOurMarket(a: {
  recordOwner: PublicKey; recordData: Buffer; market: PublicKey; launcherId: PublicKey; canonicalCfgs: PublicKey[];
}): { ours: boolean; verified: boolean; listable: boolean; why?: string } {
  const no = (why: string) => ({ ours: false, verified: false, listable: false, why });
  if (!a.recordOwner.equals(a.launcherId)) return no("record not owned by our launcher program");
  if (a.recordData.length !== MARKET_RECORD_SIZE) return no("not a v6 record");
  let rec; try { rec = parseMarketRecord(a.recordData); } catch { return no("not a MarketRecord"); }
  if (!a.canonicalCfgs.some((c) => c.equals(rec.cfg))) return no("cfg is not a canonical launcher cfg");
  if (!rec.market.equals(a.market)) return no("record is for another market");
  const verified = rec.verified === 1 || rec.verified === 2;
  return { ours: true, verified, listable: verified, ...(verified ? {} : { why: "not verified: do not list or route" }) };
}
