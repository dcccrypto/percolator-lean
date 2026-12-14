/**
 * Client for Companions.Launcher v3 (percolator_launcher.so): instruction builders + account parsers.
 * Account orders and data layouts mirror Companions/Launcher.lean (CfgOff, RecOff, LaunchIx).
 */
import { PublicKey, TransactionInstruction, AccountMeta } from "@solana/web3.js";

const w = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: true });
const r = (pubkey: PublicKey, isSigner = false): AccountMeta => ({ pubkey, isSigner, isWritable: false });

export const LAUNCHER_CFG_SIZE = 480;
export const MARKET_RECORD_SIZE = 256;
export const SPLIT_SEED = Buffer.from("lspl");
export const LERR = {
  progMismatch: 900, dexMismatch: 901, mintMismatch: 902, mktMismatch: 903, cfgMismatch: 904, badSplitPda: 905,
  feeTooLow: 906, badParams: 907, badDestination: 908, nothingAccrued: 909, birthMismatch: 910,
  badBufferAuth: 911, badInsuranceAuth: 912, badAdapter: 913, feedNotAllowed: 914, alreadyActive: 915,
  vaultAlreadyBound: 916, badVault: 917, badRelay: 918,
} as const;

export function deriveSplitPda(launcher: PublicKey, record: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([SPLIT_SEED, record.toBuffer()], launcher);
}

export function initLauncher(lp: PublicKey, a: {
  cfg: PublicKey; percolator: PublicKey; dex: PublicKey; protocolOwner: PublicKey; insuranceModule: PublicKey; oracleAdapter: PublicKey; percolatorVault: PublicKey;
  protocolBps: bigint; bufferBps: bigint; lpBps: bigint; minTradeFeeBps: bigint; bufCooldown: bigint; bufDelay: bigint; feedOwners: PublicKey[];
  /** v4 (optional): the FeedRelay program; with it `activate` accepts a FeedRelay mode-1 cfg as the market's oracle (record.verified = 2). */
  feedRelay?: PublicKey;
}) {
  const d = Buffer.alloc(a.feedRelay ? 216 : 184); // bytes 144..176: BetaGate pin slot (zero = no gate)
  if (a.feedRelay) a.feedRelay.toBuffer().copy(d, 184);
  d.writeBigUInt64LE(a.lpBps, 176);
  d.writeUInt8(0, 0);
  [a.protocolBps, a.bufferBps, a.minTradeFeeBps, a.bufCooldown, a.bufDelay].forEach((v, i) => d.writeBigUInt64LE(v, 8 + 8 * i));
  if (a.feedOwners.length > 3) throw new Error("initLauncher: at most 3 feed owners");
  a.feedOwners.forEach((k, i) => k.toBuffer().copy(d, 48 + 32 * i));
  return new TransactionInstruction({ programId: lp,
    keys: [w(a.cfg, true), r(a.percolator), r(a.dex), r(a.protocolOwner), r(a.insuranceModule), r(a.oracleAdapter), r(a.percolatorVault)], data: d });
}

export interface LaunchParams {
  initPrice: bigint; imBps: bigint; mmBps: bigint; liqFeeBps: bigint; tradeFeeBps: bigint; maxMoveBps: bigint;
  maxOi: bigint; maxStaleness: bigint; minMm: bigint; fundingCfg?: bigint; insuranceAuth?: PublicKey; bufferAuth?: PublicKey;
}

export function launchMarket(lp: PublicKey, a: {
  cfg: PublicKey; record: PublicKey; creator: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey;
  mint: PublicKey; oracleAuth: PublicKey; splitPda: PublicKey; bump: number; bufBump: number; params: LaunchParams;
}) {
  const p = a.params, d = Buffer.alloc(152);
  d.writeUInt8(1, 0);
  d.writeUInt8(a.bump, 1);
  d.writeUInt8(a.bufBump, 2);
  [p.initPrice, p.imBps, p.mmBps, p.liqFeeBps, p.tradeFeeBps, p.maxMoveBps, p.maxOi, p.maxStaleness, p.minMm, p.fundingCfg ?? 0n]
    .forEach((v, i) => d.writeBigUInt64LE(v, 8 + 8 * i));
  (p.insuranceAuth ?? PublicKey.default).toBuffer().copy(d, 88);
  (p.bufferAuth ?? PublicKey.default).toBuffer().copy(d, 120);
  return new TransactionInstruction({
    programId: lp,
    keys: [w(a.cfg), w(a.record, true), r(a.creator, true), r(a.percolator), w(a.dex), w(a.market), r(a.mint), r(a.oracleAuth), r(a.splitPda)],
    data: d,
  });
}

export function distribute(lp: PublicKey, a: {
  cfg: PublicKey; record: PublicKey; percolator: PublicKey; dex: PublicKey; market: PublicKey; splitPda: PublicKey;
  mint: PublicKey; dexVault: PublicKey; protocolTok: PublicKey; creatorTok: PublicKey; tokenProgram: PublicKey; bufTok: PublicKey;
  /** the bound vault portfolio (record.lpPortfolio); any distinct account while no vault is bound */ lpPortfolio: PublicKey;
}) {
  return new TransactionInstruction({
    programId: lp,
    keys: [r(a.cfg), w(a.record), r(a.percolator), w(a.dex), w(a.market), r(a.splitPda), r(a.mint), w(a.dexVault),
      w(a.protocolTok), w(a.creatorTok), r(a.tokenProgram), w(a.bufTok), w(a.lpPortfolio)],
    data: Buffer.from([2]),
  });
}

export function activate(lp: PublicKey, a: { cfg: PublicKey; record: PublicKey; market: PublicKey; adapterCfg: PublicKey; bufPool: PublicKey }) {
  return new TransactionInstruction({ programId: lp,
    keys: [r(a.cfg), w(a.record), r(a.market), r(a.adapterCfg), r(a.bufPool)], data: Buffer.from([3]) });
}

export function bindVault(lp: PublicKey, a: { cfg: PublicKey; record: PublicKey; market: PublicKey; vault: PublicKey; vaultPortfolio: PublicKey }) {
  return new TransactionInstruction({ programId: lp,
    keys: [r(a.cfg), w(a.record), r(a.market), r(a.vault), r(a.vaultPortfolio)], data: Buffer.from([4]) });
}

const u64 = (b: Buffer, o: number) => b.readBigUInt64LE(o);
const pk = (b: Buffer, o: number) => new PublicKey(b.subarray(o, o + 32));
export function parseLauncherCfg(b: Buffer) {
  if (b.length !== LAUNCHER_CFG_SIZE || b.readUInt32LE(0) !== 0x46434c50) throw new Error("not a LauncherCfg");
  return { version: b[4], percolator: pk(b, 8), dex: pk(b, 40), quoteMint: pk(b, 72), protocolOwner: pk(b, 104),
    insuranceModule: pk(b, 136), oracleAdapter: pk(b, 168), protocolBps: u64(b, 200), bufferBps: u64(b, 208),
    minTradeFeeBps: u64(b, 216), bufCooldown: u64(b, 224), bufDelay: u64(b, 232), marketCount: u64(b, 240),
    feedOwners: [pk(b, 248), pk(b, 280), pk(b, 312)], betaGate: pk(b, 344), feedRelay: pk(b, 376), percolatorVault: pk(b, 416), lpBps: u64(b, 448) };
}
export function parseMarketRecord(b: Buffer) {
  if (b.length !== MARKET_RECORD_SIZE || b.readUInt32LE(0) !== 0x524d4c50) throw new Error("not a MarketRecord");
  return { splitBump: b[4], verified: b[5], cfg: pk(b, 8), market: pk(b, 40), creator: pk(b, 72), marketId: u64(b, 104),
    protocolBps: u64(b, 112), cumProtocol: u64(b, 120), cumCreator: u64(b, 128), distributions: u64(b, 136),
    launchSlot: u64(b, 144), tradeFeeBps: u64(b, 152), bufferBps: u64(b, 160), cumBuffer: u64(b, 168), adapterCfg: pk(b, 176), lpPortfolio: pk(b, 208), lpBps: u64(b, 240), cumLp: u64(b, 248) };
}
