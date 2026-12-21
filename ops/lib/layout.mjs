// Account layouts and parsers used by the monitor. Zero dependencies, BigInt for every u64.
//
// Core offsets (Dex 136 B, Market 464 B, Portfolio 976 B) are transcribed from the Lean layout
// (Percolator/Layout.lean at the pinned Core) and cross-checked against aeyakovenko/percolator-cli
// src/lean/constants.ts + parsers.ts (Apache-2.0, vendored in keeper-lean). The FeedRelay cfg
// layout is companions/client/feedrelay.ts parseRelayCfg (RELAY_CFG_SIZE 352). Nothing here is
// guessed: every parser checks magic and exact size and throws otherwise.
import { b58encode } from "./base58.mjs";

export const MAGIC = { DEX: 0x58454450, MARKET: 0x50544b4d, PORTFOLIO: 0x4f4c4650, RELAY_CFG: 0x594c5246 };
export const DEX_SIZE = 136, MARKET_SIZE = 464, PORTFOLIO_SIZE = 976, RELAY_CFG_SIZE = 352;
export const STATUS = { ACTIVE: 0, WINDDOWN: 1, RESOLVED: 2, TOMBSTONED: 3 };
export const STATUS_NAMES = ["Active", "WindDown", "Resolved", "Tombstoned"];
/** Core pins the classic SPL Token program for its vault (Percolator/Layout.lean, 'Pinned Canonical SPL Token Program ID'). */
export const TOKEN_PROGRAM = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
export const SEED_DEX_VAULT = "dvlt", SEED_RELAY_PDA = "frly";
export const ADL_ONE = 1_000_000_000n;
export const MAX_LEGS = 8;
export const DexOff = { magic: 0, quoteMint: 8, vaultPda: 40, nextMarketId: 72, vaultBalance: 88, totalCapital: 96, totalInsurance: 104, totalResidual: 112, totalRewards: 120, totalBuffer: 128 };
export const MktOff = {
  magic: 0, status: 4, marketId: 8, dex: 16, oracleAuth: 48, markPrice: 80, lastOracleSlot: 88, maxStaleness: 112, maxOi: 168,
  realizedPool: 176, insurance: 184, oiLong: 208, oiShort: 216, rawBasisLong: 224, rawBasisShort: 232, adlLong: 240, adlShort: 248,
  rewardAccrued: 304, insFronted: 360, buffer: 400, cumFronted: 440, cumRepaid: 448,
};
export const PflOff = { magic: 0, totalLockedMm: 16, dex: 24, owner: 56, capital: 88, totalMm: 96, totalIm: 104, headerSize: 144, legStride: 104 };
export const LegOff = { active: 0, side: 1, cachedMm: 72, cachedIm: 80, lockedMm: 96 };
// FeedRelay cfg (352 B)
export const RelayOff = {
  magic: 0, version: 4, sourceType: 5, mode: 6, halt: 7, percolator: 8, feed: 40, sourceAccount: 72, sourceOwner: 104, sourceFeedId: 136, guardian: 168,
  maxSourceAge: 200, maxConfBps: 208, lastPushSlot: 216, pushCount: 224, market: 232, marketId: 264, pdaBump: 272, crankCount: 320,
};
// Pyth PriceUpdateV2 (as the on-chain feed parser reads it)
export const PythOff = { minSize: 133, verLevel: 40, feedId: 41, price: 73, conf: 81, expo: 89, publishTime: 93, postedSlot: 125 };
export const PYTH_DISC = 0xcdf47e9d6323f122n;
// Custom FEED (32 B): magic "FEED"@0 price@8 conf@16 publishSlot@24
export const FEED_MAGIC = 0x44454546, FEED_SIZE = 32;

const u8 = (b, o) => b.readUInt8(o);
const u32 = (b, o) => b.readUInt32LE(o);
const u64 = (b, o) => b.readBigUInt64LE(o);
const pk = (b, o) => b58encode(b.subarray(o, o + 32));
const MASK64 = (1n << 64n) - 1n;
export const wrapAdd64 = (a, b) => (a + b) & MASK64;

function expect(b, magic, size, what) {
  if (b.length !== size) throw new Error(`${what}: bad size (${b.length} !== ${size})`);
  const m = u32(b, 0);
  if (m !== magic) throw new Error(`${what}: bad magic 0x${m.toString(16)}`);
}

export function parseDex(b) {
  expect(b, MAGIC.DEX, DEX_SIZE, "Dex");
  const O = DexOff;
  return {
    quoteMint: pk(b, O.quoteMint), vault: pk(b, O.vaultPda), nextMarketId: u64(b, O.nextMarketId),
    vaultBalance: u64(b, O.vaultBalance), totalCapital: u64(b, O.totalCapital), totalInsurance: u64(b, O.totalInsurance),
    totalResidual: u64(b, O.totalResidual), totalRewards: u64(b, O.totalRewards), totalBuffer: u64(b, O.totalBuffer),
  };
}

export function parseMarket(b) {
  expect(b, MAGIC.MARKET, MARKET_SIZE, "Market");
  const O = MktOff, status = u8(b, O.status);
  return {
    status, statusName: STATUS_NAMES[status] ?? `?${status}`, marketId: u64(b, O.marketId), dex: pk(b, O.dex), oracleAuth: pk(b, O.oracleAuth),
    markPrice: u64(b, O.markPrice), lastOracleSlot: u64(b, O.lastOracleSlot), maxStaleness: u64(b, O.maxStaleness), maxOi: u64(b, O.maxOi),
    realizedPool: u64(b, O.realizedPool), insurance: u64(b, O.insurance), insFronted: u64(b, O.insFronted),
    oiLong: u64(b, O.oiLong), oiShort: u64(b, O.oiShort), rawBasisLong: u64(b, O.rawBasisLong), rawBasisShort: u64(b, O.rawBasisShort),
    adlLong: u64(b, O.adlLong), adlShort: u64(b, O.adlShort), rewardAccrued: u64(b, O.rewardAccrued), buffer: u64(b, O.buffer),
    cumFronted: u64(b, O.cumFronted), cumRepaid: u64(b, O.cumRepaid),
  };
}

export function parsePortfolio(b) {
  expect(b, MAGIC.PORTFOLIO, PORTFOLIO_SIZE, "Portfolio");
  const O = PflOff;
  let mm = 0n, im = 0n, lck = 0n;
  for (let i = 0; i < MAX_LEGS; i++) {
    const base = O.headerSize + i * O.legStride;
    if (u8(b, base + LegOff.active) === 0) continue;
    mm += u64(b, base + LegOff.cachedMm); im += u64(b, base + LegOff.cachedIm); lck += u64(b, base + LegOff.lockedMm);
  }
  return { dex: pk(b, O.dex), owner: pk(b, O.owner), capital: u64(b, O.capital), totalLockedMm: u64(b, O.totalLockedMm), totalMm: u64(b, O.totalMm), totalIm: u64(b, O.totalIm), legSumMm: mm, legSumIm: im, legSumLockedMm: lck };
}

export function parseRelayCfg(b) {
  expect(b, MAGIC.RELAY_CFG, RELAY_CFG_SIZE, "RelayCfg");
  const O = RelayOff;
  return {
    version: u8(b, O.version), sourceType: u8(b, O.sourceType), mode: u8(b, O.mode), halt: u8(b, O.halt), percolator: pk(b, O.percolator),
    sourceAccount: pk(b, O.sourceAccount), guardian: pk(b, O.guardian), maxSourceAge: u64(b, O.maxSourceAge), maxConfBps: u64(b, O.maxConfBps),
    lastPushSlot: u64(b, O.lastPushSlot), market: pk(b, O.market), marketId: u64(b, O.marketId), pdaBump: u8(b, O.pdaBump), crankCount: u64(b, O.crankCount),
  };
}

/** Pyth PriceUpdateV2 publish time (unix s) and posted slot; null if the account is not a verified PriceUpdateV2. */
export function parsePythPrice(b) {
  if (b.length < PythOff.minSize || b.readBigUInt64LE(0) !== PYTH_DISC) return null;
  return { verLevel: u8(b, PythOff.verLevel), price: b.readBigInt64LE(PythOff.price), publishTime: b.readBigInt64LE(PythOff.publishTime), postedSlot: u64(b, PythOff.postedSlot) };
}
export function parseCustomFeed(b) {
  if (b.length !== FEED_SIZE || u32(b, 0) !== FEED_MAGIC) return null;
  return { price: u64(b, 8), conf: u64(b, 16), publishSlot: u64(b, 24) };
}

/** SPL token account (165 B): mint@0 owner@32 amount@64 state@108. */
export function parseTokenAccount(b) {
  if (b.length < 165) throw new Error(`token account: bad size ${b.length}`);
  return { mint: pk(b, 0), owner: pk(b, 32), amount: u64(b, 64), state: u8(b, 108) };
}

/** Clock sysvar: slot@0 epochStartTs@8 epoch@16 leaderScheduleEpoch@24 unixTimestamp@32. */
export function parseClock(b) { return { slot: u64(b, 0), unixTimestamp: b.readBigInt64LE(32) }; }

/** Upgradeable-loader Program account -> ProgramData address; ProgramData header: variant(4) slot(8) option(1) authority(32) then the ELF at 45. */
export function parseProgramAccount(b) {
  if (b.length < 36 || u32(b, 0) !== 2) return null;
  return { programData: pk(b, 4) };
}
export const PROGRAMDATA_HEADER = 45;
export function parseProgramDataHeader(b) {
  if (b.length < PROGRAMDATA_HEADER || u32(b, 0) !== 3) return null;
  return { slot: u64(b, 4), authority: u8(b, 12) === 1 ? pk(b, 13) : null };
}
