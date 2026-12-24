var __defProp = Object.defineProperty;
var __export = (target, all) => {
  for (var name in all)
    __defProp(target, name, { get: all[name], enumerable: true });
};

// e2e/rw/world.ts
import fs from "node:fs";
import crypto from "node:crypto";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { ComputeBudgetProgram, Keypair, PublicKey as PublicKey7, Transaction, TransactionInstruction as TransactionInstruction5 } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID as TOKEN_PROGRAM_ID3 } from "@solana/spl-token";
import { FeatureSet, LiteSVM } from "litesvm";

// core2/index.ts
var core2_exports = {};
__export(core2_exports, {
  ADAPTER_CFG_SIZE: () => ADAPTER_CFG_SIZE,
  ADAPTER_ERRORS: () => ADAPTER_ERRORS,
  ADAPTER_IX: () => ADAPTER_IX,
  ADAPTER_MAX_FEED_AGE: () => ADAPTER_MAX_FEED_AGE,
  ADL_MIN: () => ADL_MIN,
  ADL_ONE: () => ADL_ONE,
  AdapterOff: () => AdapterOff,
  BID_RECEIPT_SIZE: () => BID_RECEIPT_SIZE,
  BPS_DEN: () => BPS_DEN,
  CORE_RULES: () => CORE_RULES,
  DEAD_INS_SHARES: () => DEAD_INS_SHARES,
  DEX_SIZE: () => DEX_SIZE,
  DexOff: () => DexOff,
  EPOCH_STATE_SIZE: () => EPOCH_STATE_SIZE,
  FEED_SIZE: () => FEED_SIZE,
  FEED_TYPE: () => FEED_TYPE,
  FUND_DEN_K: () => FUND_DEN_K,
  INS_MAX_COOLDOWN_SLOTS: () => INS_MAX_COOLDOWN_SLOTS,
  INS_MODULE_ERRORS: () => INS_MODULE_ERRORS,
  INS_MODULE_IX: () => INS_MODULE_IX,
  INS_POOL_SIZE: () => INS_POOL_SIZE,
  IX: () => IX,
  K_SCALE: () => K_SCALE,
  K_ZERO: () => K_ZERO,
  LEAN_ERRORS: () => LEAN_ERRORS,
  LEG_SIZE: () => LEG_SIZE,
  LegOff: () => LegOff,
  MAGIC: () => MAGIC,
  MARKET_SIZE: () => MARKET_SIZE,
  MAX_FUND_8H_BPS: () => MAX_FUND_8H_BPS,
  MAX_LEGS: () => MAX_LEGS,
  MAX_MKT_NOTIONAL: () => MAX_MKT_NOTIONAL,
  MAX_OI: () => MAX_OI,
  MAX_PASSED_MARKETS: () => MAX_PASSED_MARKETS,
  MAX_PREM_WEIGHT_E6: () => MAX_PREM_WEIGHT_E6,
  MAX_PRICE: () => MAX_PRICE,
  MAX_RAW: () => MAX_RAW,
  MAX_STALENESS: () => MAX_STALENESS,
  MINT_SIZE: () => MINT_SIZE,
  MODULE_INS_RECEIPT_SIZE: () => MODULE_INS_RECEIPT_SIZE,
  MktOff: () => MktOff,
  PORTFOLIO_HEADER_SIZE: () => PORTFOLIO_HEADER_SIZE,
  PORTFOLIO_SIZE: () => PORTFOLIO_SIZE,
  POS_SCALE: () => POS_SCALE,
  PREM_ZERO: () => PREM_ZERO,
  PROPAMM_CTX_SIZE: () => PROPAMM_CTX_SIZE,
  PROPAMM_IX: () => PROPAMM_IX,
  PflOff: () => PflOff,
  REWARD_CFG_SIZE: () => REWARD_CFG_SIZE,
  REWARD_ERRORS: () => REWARD_ERRORS,
  REWARD_IX: () => REWARD_IX,
  Refused: () => Refused,
  SIDE: () => SIDE,
  SIDE_NAMES: () => SIDE_NAMES,
  SLOTS_PER_8H: () => SLOTS_PER_8H,
  STATUS: () => STATUS,
  STATUS_NAMES: () => STATUS_NAMES,
  U64_MAX: () => U64_MAX,
  adapterCrankRecorded: () => adapterCrankRecorded,
  adapterInit: () => adapterInit,
  adapterRecord: () => adapterRecord,
  adapterRecordAndCrank: () => adapterRecordAndCrank,
  applyPrice: () => applyPrice,
  attempt: () => attempt,
  canClearPosition: () => canClearPosition,
  checkUpToDate: () => checkUpToDate,
  claimResolved: () => claimResolved,
  claimReward: () => claimReward,
  claimable: () => claimable,
  clampPrice: () => clampPrice,
  clearDeadLeg: () => clearDeadLeg,
  closeAccount: () => closeAccount,
  closeMarket: () => closeMarket,
  createAdapterAccount: () => createAdapterAccount,
  createDexIxs: () => createDexIxs,
  createInsReceiptAccount: () => createInsReceiptAccount,
  createMarket: () => createMarket,
  createMarketIxs: () => createMarketIxs,
  createPortfolioIxs: () => createPortfolioIxs,
  createProgramAccount: () => createProgramAccount,
  createPropAmmAccount: () => createPropAmmAccount,
  customErrorCode: () => customErrorCode,
  decodeAccount: () => decodeAccount,
  decodeMatcherOrders: () => decodeMatcherOrders,
  depositBuffer: () => depositBuffer,
  depositCollateral: () => depositCollateral,
  depositInsurance: () => depositInsurance,
  deriveDexVault: () => deriveDexVault,
  deriveInsPool: () => deriveInsPool,
  deriveOracleAuth: () => deriveOracleAuth,
  deriveRewardAuthority: () => deriveRewardAuthority,
  discoverMarkets: () => discoverMarkets,
  discoverModuleInsReceipts: () => discoverModuleInsReceipts,
  discoverPortfolios: () => discoverPortfolios,
  explainLeanError: () => explainLeanError,
  fundingCfg: () => fundingCfg,
  fundingIndexUnits: () => fundingIndexUnits,
  indexToPriceUnits: () => indexToPriceUnits,
  initDex: () => initDex,
  initPortfolio: () => initPortfolio,
  insCancelWithdraw: () => insCancelWithdraw,
  insCloseReceipt: () => insCloseReceipt,
  insDeposit: () => insDeposit,
  insForfeit: () => insForfeit,
  insInitPool: () => insInitPool,
  insRequestWithdraw: () => insRequestWithdraw,
  insWithdraw: () => insWithdraw,
  leanErrorName: () => leanErrorName,
  legCloseCapU64: () => legCloseCapU64,
  legEffQty: () => legEffQty,
  legNotional: () => legNotional,
  liquidatePortfolio: () => liquidatePortfolio,
  liquidationPrice: () => liquidationPrice,
  loadMarkets: () => loadMarkets,
  marketActions: () => marketActions,
  marketsOf: () => marketsOf,
  math: () => math_exports,
  moveCounters: () => moveCounters,
  openLegs: () => openLegs,
  openMarketsOf: () => openMarketsOf,
  parseAdapterConfig: () => parseAdapterConfig,
  parseBidReceipt: () => parseBidReceipt,
  parseCoreRules: () => parseCoreRules,
  parseDex: () => parseDex,
  parseEpochState: () => parseEpochState,
  parseFeed: () => parseFeed,
  parseInsPool: () => parseInsPool,
  parseLeg: () => parseLeg,
  parseMarket: () => parseMarket,
  parseModuleInsReceipt: () => parseModuleInsReceipt,
  parsePortfolio: () => parsePortfolio,
  parsePropAmmCtx: () => parsePropAmmCtx,
  parseRewardCfg: () => parseRewardCfg,
  passedMarkets: () => passedMarkets,
  portfolioHealth: () => portfolioHealth,
  priceBounds: () => priceBounds,
  propAmmInit: () => propAmmInit,
  propAmmQuote: () => propAmmQuote,
  propAmmUpdate: () => propAmmUpdate,
  refreshPortfolio: () => refreshPortfolio,
  rentExempt: () => rentExempt,
  resolveMarket: () => resolveMarket,
  rewardClaimQuote: () => rewardClaimQuote,
  rewardInit: () => rewardInit,
  rewardSettleEpoch: () => rewardSettleEpoch,
  rewardStartEpoch: () => rewardStartEpoch,
  rewardSubmitBid: () => rewardSubmitBid,
  setPortfolioMatcher: () => setPortfolioMatcher,
  sideOfMarket: () => sideOfMarket,
  simulateLiquidate: () => simulateLiquidate,
  simulateRefresh: () => simulateRefresh,
  simulateTakeover: () => simulateTakeover,
  simulateTrade: () => simulateTrade,
  simulateTradeWithPropAmm: () => simulateTradeWithPropAmm,
  sortMarkets: () => sortMarkets,
  startWindDown: () => startWindDown,
  takeover: () => takeover,
  termsOf: () => termsOf,
  trade: () => trade,
  tradeWithMatcher: () => tradeWithMatcher,
  unsettledPnl: () => unsettledPnl,
  updateOracle: () => updateOracle,
  withdrawBuffer: () => withdrawBuffer,
  withdrawCollateral: () => withdrawCollateral,
  withdrawInsurance: () => withdrawInsurance,
  withdrawable: () => withdrawable
});

// core2/constants.ts
var POS_SCALE = 1000000n;
var ADL_ONE = 1000000000n;
var ADL_MIN = 1000000n;
var K_SCALE = 10000n;
var BPS_DEN = 10000n;
var K_ZERO = 1n << 62n;
var PREM_ZERO = 1n << 62n;
var MAX_PRICE = 1000000000000n;
var MAX_OI = 10000000000000n;
var MAX_MKT_NOTIONAL = 100000000000000000n;
var MAX_RAW = 10000000000000000n;
var MAX_STALENESS = 1512000n;
var MAX_LEGS = 8;
var MAX_PASSED_MARKETS = 2 * MAX_LEGS;
var SLOTS_PER_8H = 72000n;
var FUND_DEN_K = 7200000n;
var MAX_FUND_8H_BPS = 1000n;
var MAX_PREM_WEIGHT_E6 = 250000n;
var U64_MAX = (1n << 64n) - 1n;
var STATUS = { ACTIVE: 0, WINDDOWN: 1, RESOLVED: 2, TOMBSTONED: 3 };
var STATUS_NAMES = ["Active", "WindDown", "Resolved", "Tombstoned"];
var SIDE = { FLAT: 0, LONG: 1, SHORT: 2 };
var SIDE_NAMES = ["flat", "long", "short"];
var MAGIC = {
  DEX: 1480934480,
  MARKET: 1347701581,
  PORTFOLIO: 1330398800,
  CLOSED: 1145389380,
  MRET: 1413829197,
  ADAPTER: 1346650447,
  FEED: 1145390406,
  INS_POOL: 1347636809,
  INS_RECEIPT: 1381191241,
  REWARD: 1297565010,
  EPOCH: 1212371013,
  BID: 1380206914
};
var IX = {
  InitDex: 0,
  CreateMarket: 2,
  UpdateOracle: 4,
  InitPortfolio: 5,
  DepositCollateral: 6,
  WithdrawCollateral: 7,
  DepositInsurance: 8,
  WithdrawInsurance: 9,
  RefreshPortfolio: 10,
  Trade: 11,
  Liquidate: 12,
  ClearDeadLeg: 13,
  StartWindDown: 14,
  Takeover: 15,
  ResolveMarket: 16,
  ClaimResolved: 17,
  CloseAccount: 19,
  ClaimReward: 21,
  SetPortfolioMatcher: 22,
  TradeWithMatcher: 23,
  DepositBuffer: 24,
  WithdrawBuffer: 25,
  CloseMarket: 26
};
var DEX_SIZE = 80;
var MARKET_SIZE = 424;
var PORTFOLIO_HEADER_SIZE = 136;
var LEG_SIZE = 96;
var PORTFOLIO_SIZE = PORTFOLIO_HEADER_SIZE + MAX_LEGS * LEG_SIZE;
var ADAPTER_CFG_SIZE = 472;
var FEED_SIZE = 32;
var INS_POOL_SIZE = 168;
var MODULE_INS_RECEIPT_SIZE = 128;
var REWARD_CFG_SIZE = 368;
var EPOCH_STATE_SIZE = 96;
var BID_RECEIPT_SIZE = 120;
var PROPAMM_CTX_SIZE = 272;
var MINT_SIZE = 82;
var DexOff = { vaultBump: 4, decimals: 5, allowFreeze: 6, quoteMint: 8, vaultPda: 40, nextMarketId: 72 };
var MktOff = {
  magic: 0,
  status: 4,
  maxFrontBps: 6,
  marketId: 8,
  dex: 16,
  oracleAuth: 48,
  rewardRecipient: 80,
  insuranceAuth: 112,
  bufferAuth: 144,
  rentTo: 176,
  imBps: 208,
  mmBps: 216,
  liqFeeBps: 224,
  tradeFeeBps: 232,
  maxMoveBps: 240,
  maxOi: 248,
  minMm: 256,
  maxStaleness: 264,
  fundingCfg: 272,
  markPrice: 280,
  lastOracleSlot: 288,
  premiumEwma: 296,
  kLong: 304,
  kShort: 312,
  oiLong: 320,
  oiShort: 328,
  rawBasisLong: 336,
  rawBasisShort: 344,
  activeLegs: 352,
  realizedPool: 360,
  insurance: 368,
  totalPosPnl: 376,
  insFronted: 384,
  buffer: 392,
  rewardAccrued: 400,
  resolvedNum: 408,
  resolvedDen: 416
};
var PflOff = {
  magic: 0,
  dex: 8,
  owner: 40,
  matcherCtx: 72,
  capital: 104,
  totalLockedMm: 112,
  totalMm: 120,
  totalIm: 128,
  headerSize: PORTFOLIO_HEADER_SIZE,
  legStride: LEG_SIZE
};
var LegOff = {
  active: 0,
  side: 1,
  marketId: 8,
  market: 16,
  rawBasis: 48,
  entryK: 56,
  posPnl: 64,
  cachedMm: 72,
  cachedIm: 80,
  lockedMm: 88
};
var AdapterOff = {
  pdaBump: 4,
  feedType: 5,
  quoteFeedType: 6,
  flags: 7,
  percProg: 8,
  market: 40,
  feedAccount: 72,
  maxFeedAge: 104,
  maxConfBps: 112,
  fundingBps: 120,
  feedOwner: 128,
  feedId: 160,
  quoteFeed: 192,
  quoteFeedOwner: 224,
  quoteFeedId: 256,
  ewmaAlphaBps: 288,
  average: 296,
  ewmaMaxDevBps: 304,
  movedAt: 312,
  baseSeen: 320,
  baseLive: 328,
  baseId: 336,
  basePrice: 344,
  baseConf: 352,
  baseTime: 360,
  baseLookedAt: 368,
  quoteSeen: 376,
  quoteLive: 384,
  quoteId: 392,
  quotePrice: 400,
  quoteConf: 408,
  quoteTime: 416,
  quoteLookedAt: 424,
  dex: 432,
  marketId: 464
};
var FEED_TYPE = { CUSTOM: 0, PYTH_V2: 1, CHAINLINK: 2, SWITCHBOARD: 3 };
var CORE_RULES = ["rewrite-v1"];
function parseCoreRules(v, where = "coreRules") {
  if (v === "rewrite-v1") return v;
  throw new Error(`${where}: this SDK speaks only "rewrite-v1", got "${String(v ?? "(missing)")}"`);
}

// core2/errors.ts
var LEAN_ERRORS = {
  100: "invalidMagic",
  101: "invalidStatus",
  102: "unauthorized",
  103: "invalidParams",
  104: "oracleClamp",
  105: "oracleNotStale",
  106: "oracleStale",
  107: "insufficientMargin",
  108: "insufficientFunds",
  109: "aliasedAccounts",
  110: "marketMismatch",
  111: "ownerMismatch",
  112: "mintMismatch",
  113: "vaultMismatch",
  114: "oiLimitExceeded",
  116: "positionHealthy",
  118: "nonzeroOi",
  119: "nonzeroState",
  120: "invalidTokenProg",
  121: "invalidSide",
  122: "stalePortfolioLeg",
  123: "invalidInstruction",
  125: "legNotFound",
  126: "oracleSameSlot",
  127: "dexMismatch",
  130: "execPriceClamp",
  200: "propAmmPaused",
  201: "propAmmMarketNotAllowed"
};
var INS_MODULE_ERRORS = {
  500: "progMismatch",
  501: "dexMismatch",
  502: "mktMismatch",
  503: "mintMismatch",
  504: "poolMismatch",
  505: "cooldownActive",
  506: "authMismatch",
  507: "pdaMismatch",
  508: "poolWipedOut",
  509: "sharesNonzero",
  510: "minSharesNotMet",
  511: "withdrawNotRequested",
  512: "withdrawExceedsRequest",
  513: "withdrawTimerActive",
  514: "withdrawAlreadyPending",
  515: "minPayoutNotMet",
  516: "sharesWorthSomething"
};
var REWARD_ERRORS = {
  400: "progMismatch",
  401: "dexMismatch",
  402: "mktMismatch",
  403: "mintMismatch",
  404: "sinkMismatch",
  405: "epochActive",
  407: "recipientBad",
  408: "belowMinBatch",
  409: "epochClosed",
  410: "epochNotEnded",
  411: "epochMismatch",
  413: "vaultMismatch"
};
var ADAPTER_ERRORS = {
  300: "feedStale",
  301: "feedWideConf",
  302: "feedMismatch",
  303: "progMismatch",
  304: "badFeedFormat",
  305: "badFeedId"
};
var ALL = { ...LEAN_ERRORS, ...ADAPTER_ERRORS, ...REWARD_ERRORS, ...INS_MODULE_ERRORS };
var leanErrorName = (code) => ALL[code] ?? `custom:${code}`;
var HELP = {
  104: "the price moved further than one update may move it",
  106: "the market has no young price: crank the oracle and retry",
  107: "not enough margin",
  108: "not enough money",
  116: "the position is healthy: nothing to take over or close",
  122: "a position is not settled at the newest price (or a market of the account was not passed): refresh the portfolio and retry",
  126: "the price was already updated in this slot: retry",
  130: "the price is too far from the mark for a trade that opens or hands over"
};
function customErrorCode(e) {
  const parts = [];
  if (e && typeof e === "object") {
    const o = e;
    if (typeof o.message === "string") parts.push(o.message);
    if (Array.isArray(o.logs)) parts.push(...o.logs.map(String));
    if (!parts.length) parts.push(JSON.stringify(e, (_, v) => typeof v === "bigint" ? v.toString() : v));
  } else if (e !== void 0 && e !== null) parts.push(String(e));
  const text = parts.join("\n");
  const hex = /custom program error: 0x([0-9a-f]+)/i.exec(text);
  if (hex) return parseInt(hex[1], 16);
  const json = /"Custom"\s*:\s*(\d+)/.exec(text);
  return json ? Number(json[1]) : null;
}
var WELL_KNOWN = {
  TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA: "token",
  ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL: "ata",
  "11111111111111111111111111111111": "system"
};
function explainLeanError(programs, logs, err) {
  const kinds = { ...WELL_KNOWN, ...programs };
  let program = null, code = null, raw = "";
  for (const l of logs ?? []) {
    const m = /^Program (\w+) failed: (.*)$/.exec(l);
    if (m) {
      program = m[1];
      raw = m[2];
      const c = /custom program error: 0x([0-9a-fA-F]+)/.exec(m[2]);
      code = c ? parseInt(c[1], 16) : null;
      break;
    }
  }
  if (code === null && !raw && err !== void 0) {
    code = customErrorCode(err);
    raw = typeof err === "string" ? err : err?.message ?? "";
  }
  const kind = program ? kinds[program] ?? null : null;
  let name = code === null ? raw.replace(/\s+/g, " ").slice(0, 120) : `custom ${code}`;
  if (code !== null && kind !== "token" && kind !== "ata" && kind !== "system") name = ALL[code] ?? name;
  const help = code !== null ? HELP[code] ?? "" : "";
  const who = kind ?? (program ? `${program.slice(0, 8)}\u2026` : "transaction");
  return { program, kind, code, name, help, line: `${who} refused: ${name}${code !== null ? ` (${code})` : ""}${help ? `: ${help}` : ""}` };
}

// core2/bytes.ts
import { PublicKey } from "@solana/web3.js";
var view = (b) => new DataView(b.buffer, b.byteOffset, b.byteLength);
var u8 = (b, o) => view(b).getUint8(o);
var u16 = (b, o) => view(b).getUint16(o, true);
var u32 = (b, o) => view(b).getUint32(o, true);
var u64 = (b, o) => view(b).getBigUint64(o, true);
var pk = (b, o) => new PublicKey(b.slice(o, o + 32));
var isZero = (b, o, n = 32) => b.subarray(o, o + n).every((x) => x === 0);
function expectAccount(b, magic, size, what) {
  if (b.length !== size) throw new Error(`${what}: account has ${b.length} bytes, expected ${size}`);
  if (u32(b, 0) !== magic) throw new Error(`${what}: wrong account marker 0x${u32(b, 0).toString(16)}`);
}
function pack(...fields) {
  const parts = fields.map((f) => {
    if ("u8" in f) {
      if (!Number.isInteger(f.u8) || f.u8 < 0 || f.u8 > 255) throw new RangeError(`not a byte: ${f.u8}`);
      return Uint8Array.of(f.u8);
    }
    if ("u16" in f) {
      const a = new Uint8Array(2);
      view(a).setUint16(0, f.u16, true);
      return a;
    }
    if ("u64" in f) {
      if (typeof f.u64 !== "bigint" || f.u64 < 0n || f.u64 >= 1n << 64n) throw new RangeError(`not a u64: ${String(f.u64)}`);
      const a = new Uint8Array(8);
      view(a).setBigUint64(0, f.u64, true);
      return a;
    }
    if ("key" in f) return f.key ? f.key.toBytes() : new Uint8Array(32);
    if ("bytes" in f) return f.bytes;
    return new Uint8Array(f.zero);
  });
  const out = Buffer.alloc(parts.reduce((n, p) => n + p.length, 0));
  let at2 = 0;
  for (const p of parts) {
    out.set(p, at2);
    at2 += p.length;
  }
  return out;
}

// core2/accounts.ts
function parseDex(b) {
  expectAccount(b, MAGIC.DEX, DEX_SIZE, "Dex");
  return {
    vaultBump: u8(b, DexOff.vaultBump),
    decimals: u8(b, DexOff.decimals),
    allowFreeze: u8(b, DexOff.allowFreeze),
    quoteMint: pk(b, DexOff.quoteMint),
    vault: pk(b, DexOff.vaultPda),
    nextMarketId: u64(b, DexOff.nextMarketId)
  };
}
function parseMarket(b) {
  expectAccount(b, MAGIC.MARKET, MARKET_SIZE, "Market");
  const O = MktOff, status = u8(b, O.status), fundingCfg2 = u64(b, O.fundingCfg);
  const w4 = (o) => u64(b, o);
  return {
    status,
    statusName: STATUS_NAMES[status] ?? `?${status}`,
    reserved: u8(b, 5),
    maxFrontBps: BigInt(u16(b, O.maxFrontBps)),
    marketId: w4(O.marketId),
    dex: pk(b, O.dex),
    oracleAuth: pk(b, O.oracleAuth),
    rewardRecipient: pk(b, O.rewardRecipient),
    insuranceAuth: isZero(b, O.insuranceAuth) ? null : pk(b, O.insuranceAuth),
    bufferAuth: isZero(b, O.bufferAuth) ? null : pk(b, O.bufferAuth),
    rentTo: pk(b, O.rentTo),
    imBps: w4(O.imBps),
    mmBps: w4(O.mmBps),
    liqFeeBps: w4(O.liqFeeBps),
    tradeFeeBps: w4(O.tradeFeeBps),
    maxMoveBps: w4(O.maxMoveBps),
    maxOi: w4(O.maxOi),
    minMm: w4(O.minMm),
    maxStaleness: w4(O.maxStaleness),
    fundingCfg: fundingCfg2,
    maxFund8hBps: Number(fundingCfg2 >> 32n & 0xffffn),
    premiumDecaySlots: fundingCfg2 >> 48n & 0xffffn,
    markPrice: w4(O.markPrice),
    lastOracleSlot: w4(O.lastOracleSlot),
    premiumEwma: w4(O.premiumEwma),
    kLong: w4(O.kLong),
    kShort: w4(O.kShort),
    oiLong: w4(O.oiLong),
    oiShort: w4(O.oiShort),
    rawBasisLong: w4(O.rawBasisLong),
    rawBasisShort: w4(O.rawBasisShort),
    activeLegs: w4(O.activeLegs),
    realizedPool: w4(O.realizedPool),
    insurance: w4(O.insurance),
    totalPosPnl: w4(O.totalPosPnl),
    insFronted: w4(O.insFronted),
    buffer: w4(O.buffer),
    rewardAccrued: w4(O.rewardAccrued),
    resolvedNum: w4(O.resolvedNum),
    resolvedDen: w4(O.resolvedDen)
  };
}
function parseLeg(b, index) {
  const at2 = PORTFOLIO_HEADER_SIZE + index * LEG_SIZE, side = u8(b, at2 + LegOff.side);
  return {
    index,
    side,
    sideName: SIDE_NAMES[side] ?? "flat",
    marketId: u64(b, at2 + LegOff.marketId),
    market: pk(b, at2 + LegOff.market),
    rawBasis: u64(b, at2 + LegOff.rawBasis),
    entryK: u64(b, at2 + LegOff.entryK),
    posPnl: u64(b, at2 + LegOff.posPnl),
    cachedMm: u64(b, at2 + LegOff.cachedMm),
    cachedIm: u64(b, at2 + LegOff.cachedIm),
    lockedMm: u64(b, at2 + LegOff.lockedMm)
  };
}
function parsePortfolio(b) {
  expectAccount(b, MAGIC.PORTFOLIO, PORTFOLIO_SIZE, "Portfolio");
  const legs = [];
  for (let i = 0; i < MAX_LEGS; i++) if (u8(b, PORTFOLIO_HEADER_SIZE + i * LEG_SIZE + LegOff.active) !== 0) legs.push(parseLeg(b, i));
  return {
    dex: pk(b, PflOff.dex),
    owner: pk(b, PflOff.owner),
    matcherCtx: pk(b, PflOff.matcherCtx),
    capital: u64(b, PflOff.capital),
    totalLockedMm: u64(b, PflOff.totalLockedMm),
    totalMm: u64(b, PflOff.totalMm),
    totalIm: u64(b, PflOff.totalIm),
    legs
  };
}
var openLegs = (p) => p.legs.filter((l) => l.side !== 0);
function parseAdapterConfig(b) {
  expectAccount(b, MAGIC.ADAPTER, ADAPTER_CFG_SIZE, "AdapterConfig");
  const O = AdapterOff, flags = u8(b, O.flags), hasQuote = (flags & 1) !== 0;
  const side = (at2) => ({
    seen: u64(b, at2),
    live: u64(b, at2 + 8) !== 0n,
    id: u64(b, at2 + 16),
    price: u64(b, at2 + 24),
    conf: u64(b, at2 + 32),
    time: u64(b, at2 + 40),
    lookedAt: u64(b, at2 + 48)
  });
  return {
    pdaBump: u8(b, O.pdaBump),
    feedType: u8(b, O.feedType),
    quoteFeedType: u8(b, O.quoteFeedType),
    flags,
    percolator: pk(b, O.percProg),
    market: pk(b, O.market),
    feed: pk(b, O.feedAccount),
    feedOwner: pk(b, O.feedOwner),
    feedId: b.slice(O.feedId, O.feedId + 32),
    maxFeedAge: u64(b, O.maxFeedAge),
    maxConfBps: u64(b, O.maxConfBps),
    fundingBps: u64(b, O.fundingBps),
    hasQuote,
    quoteFeed: hasQuote ? pk(b, O.quoteFeed) : null,
    quoteFeedOwner: hasQuote ? pk(b, O.quoteFeedOwner) : null,
    quoteFeedId: hasQuote ? b.slice(O.quoteFeedId, O.quoteFeedId + 32) : null,
    hybridAfterHours: (flags & 8) !== 0,
    ewmaAlphaBps: u64(b, O.ewmaAlphaBps),
    ewmaMaxDevBps: u64(b, O.ewmaMaxDevBps),
    average: u64(b, O.average),
    movedAt: u64(b, O.movedAt),
    base: side(O.baseSeen),
    quote: side(O.quoteSeen),
    dex: pk(b, O.dex),
    marketId: u64(b, O.marketId)
  };
}
function parseFeed(b) {
  if (b.length < FEED_SIZE || u32(b, 0) !== MAGIC.FEED) throw new Error("Feed: not a custom feed account");
  return { price: u64(b, 8), conf: u64(b, 16), publishSlot: u64(b, 24) };
}
function parseInsPool(b) {
  expectAccount(b, MAGIC.INS_POOL, INS_POOL_SIZE, "InsPool");
  return {
    bump: u8(b, 4),
    poolKind: u8(b, 5),
    cooldownSlots: u64(b, 8),
    totalShares: u64(b, 16),
    percolator: pk(b, 24),
    dex: pk(b, 56),
    market: pk(b, 88),
    quoteMint: pk(b, 120),
    withdrawDelaySlots: u64(b, 152),
    marketId: u64(b, 160)
  };
}
function parseModuleInsReceipt(b) {
  expectAccount(b, MAGIC.INS_RECEIPT, MODULE_INS_RECEIPT_SIZE, "InsReceipt");
  return {
    shares: u64(b, 8),
    pool: pk(b, 16),
    owner: pk(b, 48),
    lastDepositSlot: u64(b, 80),
    pendingWithdrawShares: u64(b, 88),
    withdrawUnlockSlot: u64(b, 96),
    startSlot: u64(b, 104),
    exitCapPayout: u64(b, 112),
    minShares: u64(b, 120)
  };
}
function parseRewardCfg(b) {
  expectAccount(b, MAGIC.REWARD, REWARD_CFG_SIZE, "RewardCfg");
  return {
    pdaBump: u8(b, 4),
    quoteDecimals: u8(b, 6),
    targetDecimals: u8(b, 7),
    percolator: pk(b, 8),
    dex: pk(b, 40),
    market: pk(b, 72),
    quoteMint: pk(b, 104),
    quoteVault: pk(b, 136),
    targetMint: pk(b, 168),
    targetEscrow: pk(b, 200),
    targetTokProg: pk(b, 232),
    activeEpochAcc: pk(b, 264),
    epochSlots: u64(b, 296),
    minBatch: u64(b, 304),
    rate: u64(b, 312),
    activeEpochId: u64(b, 320),
    activeQuote: u64(b, 328),
    rollover: u64(b, 336),
    pendingClaims: u64(b, 344),
    marketId: u64(b, 352),
    minRate: u64(b, 360)
  };
}
function parseEpochState(b) {
  expectAccount(b, MAGIC.EPOCH, EPOCH_STATE_SIZE, "EpochState");
  return {
    settled: u8(b, 4) !== 0,
    cfg: pk(b, 8),
    epochId: u64(b, 40),
    pot: u64(b, 48),
    virtBids: u64(b, 56),
    totalBids: u64(b, 64),
    quotePaid: u64(b, 72),
    startSlot: u64(b, 80),
    endSlot: u64(b, 88)
  };
}
function parseBidReceipt(b) {
  expectAccount(b, MAGIC.BID, BID_RECEIPT_SIZE, "BidReceipt");
  return { cfg: pk(b, 8), epochAcc: pk(b, 40), bidder: pk(b, 72), epochId: u64(b, 104), amount: u64(b, 112) };
}
function parsePropAmmCtx(b) {
  expectAccount(b, MAGIC.MRET, PROPAMM_CTX_SIZE, "PropAmm context");
  return {
    seq: u64(b, 8),
    owner: pk(b, 144),
    halfSpreadBps: u64(b, 176),
    impactBps: u64(b, 184),
    maxFillQty: u64(b, 192),
    paused: u8(b, 200) !== 0,
    markets: Array.from({ length: Math.min(u8(b, 201), 8) }, (_, i) => u64(b, 208 + 8 * i))
  };
}
function decodeAccount(b) {
  if (b.length < 8) return null;
  const is = (magic, size) => b.length === size && u32(b, 0) === magic;
  if (is(MAGIC.DEX, DEX_SIZE)) return { kind: "dex", data: parseDex(b) };
  if (is(MAGIC.MARKET, MARKET_SIZE)) return { kind: "market", data: parseMarket(b) };
  if (is(MAGIC.PORTFOLIO, PORTFOLIO_SIZE)) return { kind: "portfolio", data: parsePortfolio(b) };
  if (is(MAGIC.ADAPTER, ADAPTER_CFG_SIZE)) return { kind: "adapterCfg", data: parseAdapterConfig(b) };
  if (is(MAGIC.FEED, FEED_SIZE)) return { kind: "feed", data: parseFeed(b) };
  if (is(MAGIC.INS_POOL, INS_POOL_SIZE)) return { kind: "insPool", data: parseInsPool(b) };
  if (is(MAGIC.INS_RECEIPT, MODULE_INS_RECEIPT_SIZE)) return { kind: "insReceipt", data: parseModuleInsReceipt(b) };
  if (is(MAGIC.REWARD, REWARD_CFG_SIZE)) return { kind: "rewardCfg", data: parseRewardCfg(b) };
  if (is(MAGIC.EPOCH, EPOCH_STATE_SIZE)) return { kind: "epochState", data: parseEpochState(b) };
  if (is(MAGIC.BID, BID_RECEIPT_SIZE)) return { kind: "bidReceipt", data: parseBidReceipt(b) };
  if (is(MAGIC.MRET, PROPAMM_CTX_SIZE)) return { kind: "propAmmCtx", data: parsePropAmmCtx(b) };
  return null;
}

// core2/pda.ts
import { PublicKey as PublicKey2 } from "@solana/web3.js";
var tag = (s3) => new TextEncoder().encode(s3);
var deriveDexVault = (core, dex) => PublicKey2.findProgramAddressSync([tag("dvlt"), dex.toBytes()], core);
var deriveOracleAuth = (adapterProgram, adapterCfg) => PublicKey2.findProgramAddressSync([tag("orac"), adapterCfg.toBytes()], adapterProgram);
function deriveInsPool(module, market, cooldownSlots, withdrawDelaySlots = 0n, poolKind = 0) {
  return PublicKey2.findProgramAddressSync(
    [tag(poolKind === 1 ? "bufp" : "insp"), market.toBytes(), pack({ u64: cooldownSlots }), pack({ u64: withdrawDelaySlots })],
    module
  );
}
var deriveRewardAuthority = (rewardProgram, cfg) => PublicKey2.findProgramAddressSync([tag("rewm"), cfg.toBytes()], rewardProgram);

// core2/markets.ts
var marketsOf = (p) => sortMarkets(p.legs);
var openMarketsOf = (p) => sortMarkets(p.legs.filter((l) => l.side !== 0));
function sortMarkets(list) {
  const seen2 = /* @__PURE__ */ new Map();
  for (const x of list) {
    const k = x.market.toBase58(), had = seen2.get(k);
    if (had && had.marketId !== x.marketId) throw new Error(`market ${k}: two different market numbers (${had.marketId}, ${x.marketId}); read the accounts again`);
    seen2.set(k, { market: x.market, marketId: x.marketId });
  }
  const out = [...seen2.values()].sort((a, b) => a.marketId < b.marketId ? -1 : a.marketId > b.marketId ? 1 : 0);
  for (let i = 1; i < out.length; i++) if (out[i].marketId === out[i - 1].marketId) throw new Error(`two markets with number ${out[i].marketId}: they are not of one Dex`);
  return out;
}
function passedMarkets(portfolios, extra = []) {
  const all = sortMarkets([...portfolios.flatMap((p) => p.legs), ...extra]);
  if (all.length > MAX_PASSED_MARKETS) throw new Error(`${all.length} markets: one call takes at most ${MAX_PASSED_MARKETS}`);
  return all;
}

// core2/ix.ts
import { SystemProgram, TransactionInstruction, SYSVAR_INSTRUCTIONS_PUBKEY } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
var r = (pubkey) => ({ pubkey, isSigner: false, isWritable: false });
var w = (pubkey) => ({ pubkey, isSigner: false, isWritable: true });
var s = (pubkey) => ({ pubkey, isSigner: true, isWritable: false });
var sw = (pubkey) => ({ pubkey, isSigner: true, isWritable: true });
var make = (programId, keys, ...data) => new TransactionInstruction({ programId, keys, data: pack(...data) });
var initDex = (core, a) => make(
  core,
  [sw(a.dex), sw(a.payer), r(a.mint), w(deriveDexVault(core, a.dex)[0]), r(TOKEN_PROGRAM_ID), r(SystemProgram.programId)],
  { u8: IX.InitDex },
  { u8: a.allowFreeze ? 1 : 0 }
);
var fundingCfg = (capBpsPer8h, premiumDecaySlots = 0n) => capBpsPer8h === 0n ? 0n : premiumDecaySlots << 48n | capBpsPer8h << 32n;
var createMarket = (core, a) => {
  const t = a.terms;
  return make(
    core,
    [w(a.dex), sw(a.market), r(a.mint), r(a.oracleAuth)],
    { u8: IX.CreateMarket },
    { u64: t.imBps },
    { u64: t.mmBps },
    { u64: t.liqFeeBps },
    { u64: t.tradeFeeBps },
    { u64: t.maxMoveBps },
    { u64: t.maxOi },
    { u64: t.maxStaleness },
    { u64: t.minMm },
    { u64: t.fundingCfg },
    { u64: t.maxFrontBps },
    { key: t.rewardRecipient },
    { key: t.insuranceAuth },
    { key: t.bufferAuth },
    { key: t.rentTo }
  );
};
var updateOracle = (core, a) => make(core, [w(a.market), s(a.oracle)], { u8: IX.UpdateOracle }, { u64: a.price }, { u8: a.side ?? 0 }, { u64: a.funding ?? 0n });
var initPortfolio = (core, a) => make(core, [r(a.dex), sw(a.portfolio), s(a.owner)], { u8: IX.InitPortfolio });
var payIn = (op) => (core, a) => make(core, [r(a.dex), w(a.goal), s(a.payer), w(a.source), r(a.mint), w(a.vault), r(TOKEN_PROGRAM_ID)], { u8: op }, { u64: a.amount });
var depositCollateral = (core, a) => payIn(IX.DepositCollateral)(core, { ...a, goal: a.portfolio, payer: a.depositor, source: a.sourceToken });
var depositInsurance = (core, a) => payIn(IX.DepositInsurance)(core, { ...a, goal: a.market, payer: a.depositor, source: a.sourceToken });
var depositBuffer = (core, a) => payIn(IX.DepositBuffer)(core, { ...a, goal: a.market, payer: a.depositor, source: a.sourceToken });
var withdrawCollateral = (core, a) => make(
  core,
  [r(a.dex), w(a.portfolio), s(a.owner), w(a.destToken), r(a.mint), w(a.vault), r(TOKEN_PROGRAM_ID), ...(a.markets ?? []).map(r)],
  { u8: IX.WithdrawCollateral },
  { u64: a.amount }
);
var potOut = (op) => (core, a) => make(core, [r(a.dex), w(a.market), s(a.auth), w(a.destToken), r(a.mint), w(a.vault), r(TOKEN_PROGRAM_ID)], { u8: op }, { u64: a.amount });
var withdrawInsurance = potOut(IX.WithdrawInsurance);
var withdrawBuffer = potOut(IX.WithdrawBuffer);
var whole = (op) => (core, a) => make(core, [r(a.dex), w(a.portfolio), ...a.markets.map(w)], { u8: op });
var refreshPortfolio = whole(IX.RefreshPortfolio);
var liquidatePortfolio = whole(IX.Liquidate);
var trade = (core, a) => make(
  core,
  [r(a.dex), w(a.buyerPortfolio), w(a.sellerPortfolio), s(a.buyer), s(a.seller), ...a.orders.map((o) => w(o.market))],
  { u8: IX.Trade },
  ...a.orders.flatMap((o) => [
    { u8: o.buyerOnlyReduces ? 1 : 0 },
    { u8: o.sellerOnlyReduces ? 1 : 0 },
    { u64: o.qty },
    { u64: o.price ?? 0n }
  ])
);
var tradeWithMatcher = (core, a) => make(
  core,
  [r(a.dex), w(a.takerPortfolio), s(a.taker), w(a.makerPortfolio), r(a.matcherProgram), w(a.matcherCtx), r(SYSVAR_INSTRUCTIONS_PUBKEY), ...a.orders.map((o) => w(o.market))],
  { u8: IX.TradeWithMatcher },
  ...a.orders.flatMap((o) => {
    if (o.qty > 0n && !(o.limit && o.limit > 0n)) throw new RangeError("tradeWithMatcher: a traded market needs a limit price above 0");
    return [{ u8: o.onlyReduce ? 1 : 0 }, { u8: o.buy ? 1 : 0 }, { u64: o.qty }, { u64: o.limit ?? 0n }];
  })
);
function decodeMatcherOrders(ix) {
  const d = ix.data;
  if (!d.length || d[0] !== IX.TradeWithMatcher || (d.length - 1) % 18 !== 0 || ix.keys.length !== 7 + (d.length - 1) / 18) return null;
  const v = new DataView(d.buffer, d.byteOffset, d.byteLength);
  return ix.keys.slice(7).map((k, i) => ({
    market: k.pubkey,
    onlyReduce: d[1 + 18 * i] !== 0,
    buy: d[2 + 18 * i] !== 0,
    qty: v.getBigUint64(3 + 18 * i, true),
    limit: v.getBigUint64(11 + 18 * i, true)
  }));
}
var takeover = (core, a) => {
  if (a.contracts <= 0n) throw new RangeError("takeover: contracts must be above 0");
  if (!a.markets.some((m) => m.equals(a.market))) throw new Error("takeover: the market asked for is not in the list");
  return make(
    core,
    [r(a.dex), w(a.loserPortfolio), w(a.takerPortfolio), s(a.taker), ...a.markets.map(w)],
    { u8: IX.Takeover },
    ...a.markets.map((m) => ({ u64: m.equals(a.market) ? a.contracts : 0n }))
  );
};
var clearDeadLeg = (core, a) => make(core, [w(a.market), w(a.portfolio)], { u8: IX.ClearDeadLeg });
var startWindDown = (core, a) => make(core, [w(a.market)], { u8: IX.StartWindDown });
var resolveMarket = (core, a) => make(core, [w(a.market)], { u8: IX.ResolveMarket });
var claimResolved = (core, a) => {
  if (!(a.place >= 0 && a.place < MAX_LEGS)) throw new RangeError(`claimResolved: place ${a.place}`);
  return make(core, [w(a.market), w(a.portfolio)], { u8: IX.ClaimResolved }, { u8: a.place });
};
var closeAccount = (core, a) => make(core, [w(a.portfolio), sw(a.owner)], { u8: IX.CloseAccount });
var closeMarket = (core, a) => make(core, [w(a.market), w(a.rentTo)], { u8: IX.CloseMarket });
var claimReward = (core, a) => make(core, [r(a.dex), w(a.market), s(a.auth), r(a.mint), w(a.vault), w(a.destToken), r(TOKEN_PROGRAM_ID)], { u8: IX.ClaimReward }, { u64: a.amount ?? 0n });
var setPortfolioMatcher = (core, a) => make(core, [w(a.portfolio), s(a.owner), r(a.matcherCtx ?? SystemProgram.programId)], { u8: IX.SetPortfolioMatcher });

// core2/programs.ts
import { SystemProgram as SystemProgram2, TransactionInstruction as TransactionInstruction2 } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID as TOKEN_PROGRAM_ID2 } from "@solana/spl-token";
var r2 = (pubkey) => ({ pubkey, isSigner: false, isWritable: false });
var w2 = (pubkey) => ({ pubkey, isSigner: false, isWritable: true });
var s2 = (pubkey) => ({ pubkey, isSigner: true, isWritable: false });
var sw2 = (pubkey) => ({ pubkey, isSigner: true, isWritable: true });
var make2 = (programId, keys, ...data) => new TransactionInstruction2({ programId, keys, data: pack(...data) });
var INS_MODULE_IX = { InitPool: 0, Deposit: 1, Withdraw: 2, CloseReceipt: 3, RequestWithdraw: 4, CancelWithdraw: 5, Forfeit: 6, InitBufferPool: 7, WithdrawBuffer: 8 };
var DEAD_INS_SHARES = 1000n;
var INS_MAX_COOLDOWN_SLOTS = 1512000n;
function insInitPool(module, a) {
  const kind = a.poolKind ?? 0, delay = a.withdrawDelaySlots ?? 0n;
  const [pool] = deriveInsPool(module, a.market, a.cooldownSlots, delay, kind);
  return make2(
    module,
    [w2(pool), sw2(a.payer), r2(a.market), r2(a.dex), r2(a.quoteMint), r2(a.percolatorProgram), r2(SystemProgram2.programId)],
    { u8: kind === 1 ? INS_MODULE_IX.InitBufferPool : INS_MODULE_IX.InitPool },
    { u64: a.cooldownSlots },
    { u64: delay }
  );
}
var insDeposit = (module, a) => make2(
  module,
  [w2(a.pool), a.freshReceipt ? sw2(a.receipt) : w2(a.receipt), s2(a.owner), w2(a.dex), w2(a.market), w2(a.sourceToken), r2(a.mint), w2(a.vault), r2(TOKEN_PROGRAM_ID2), r2(a.percolatorProgram)],
  { u8: INS_MODULE_IX.Deposit },
  { u64: a.amount },
  { u64: a.minShares ?? 0n }
);
var insWithdraw = (module, a) => make2(
  module,
  [w2(a.pool), w2(a.receipt), s2(a.owner), r2(a.dex), w2(a.market), w2(a.destToken), r2(a.mint), w2(a.vault), r2(TOKEN_PROGRAM_ID2), r2(a.percolatorProgram)],
  { u8: a.poolKind === 1 ? INS_MODULE_IX.WithdrawBuffer : INS_MODULE_IX.Withdraw },
  { u64: a.shares },
  { u64: a.minPayout }
);
var insCloseReceipt = (module, a) => make2(module, [w2(a.receipt), sw2(a.owner)], { u8: INS_MODULE_IX.CloseReceipt });
var insRequestWithdraw = (module, a) => make2(module, [r2(a.pool), w2(a.receipt), s2(a.owner), r2(a.market)], { u8: INS_MODULE_IX.RequestWithdraw }, { u64: a.shares });
var insCancelWithdraw = (module, a) => make2(module, [w2(a.receipt), s2(a.owner)], { u8: INS_MODULE_IX.CancelWithdraw });
var insForfeit = (module, a) => make2(module, [w2(a.pool), w2(a.receipt), s2(a.owner), r2(a.market)], { u8: INS_MODULE_IX.Forfeit });
var REWARD_IX = { InitReward: 0, StartEpoch: 1, SubmitBid: 2, SettleEpoch: 3, ClaimQuote: 4 };
var rewardInit = (reward, a) => make2(
  reward,
  [sw2(a.config), r2(a.percolatorProgram), r2(a.dex), r2(a.market), r2(deriveRewardAuthority(reward, a.config)[0]), r2(a.quoteMint), r2(a.quoteVault), r2(a.targetMint), r2(a.targetEscrow), r2(TOKEN_PROGRAM_ID2)],
  { u8: REWARD_IX.InitReward },
  { u64: a.epochSlots },
  { u64: a.minBatch },
  { u64: a.rate },
  { u64: a.minRate }
);
var rewardStartEpoch = (reward, a) => make2(
  reward,
  [w2(a.config), sw2(a.epoch), w2(a.dex), w2(a.market), r2(deriveRewardAuthority(reward, a.config)[0]), r2(a.quoteMint), w2(a.dexVault), w2(a.quoteVault), r2(TOKEN_PROGRAM_ID2), r2(a.percolatorProgram)],
  { u8: REWARD_IX.StartEpoch }
);
var rewardSubmitBid = (reward, a) => make2(
  reward,
  [r2(a.config), w2(a.epoch), a.freshReceipt ? sw2(a.receipt) : w2(a.receipt), s2(a.bidder), w2(a.source), w2(a.escrow), r2(a.mint), r2(TOKEN_PROGRAM_ID2)],
  { u8: REWARD_IX.SubmitBid },
  { u64: a.amount }
);
var rewardSettleEpoch = (reward, a) => make2(
  reward,
  [w2(a.config), w2(a.epoch), r2(deriveRewardAuthority(reward, a.config)[0]), w2(a.escrow), w2(a.targetMint), r2(TOKEN_PROGRAM_ID2)],
  { u8: REWARD_IX.SettleEpoch }
);
var rewardClaimQuote = (reward, a) => make2(
  reward,
  [w2(a.config), r2(a.epoch), w2(a.receipt), sw2(a.bidder), r2(deriveRewardAuthority(reward, a.config)[0]), w2(a.quoteVault), w2(a.bidderToken), r2(a.quoteMint), r2(TOKEN_PROGRAM_ID2)],
  { u8: REWARD_IX.ClaimQuote }
);
var ADAPTER_IX = { Init: 0, Crank: 1, Record: 2 };
var ADAPTER_MAX_FEED_AGE = 9000n;
function adapterInit(adapter, a) {
  if (a.maxFeedAge > ADAPTER_MAX_FEED_AGE) throw new RangeError(`adapterInit: maxFeedAge ${a.maxFeedAge} > ${ADAPTER_MAX_FEED_AGE}`);
  for (const id of [a.feedId, a.quoteFeedId]) if (id && id.length !== 32) throw new Error("a feed id is 32 bytes");
  if (a.quoteFeedId && !a.quoteFeed) throw new Error("adapterInit: quoteFeedId requires quoteFeed");
  const keys = [sw2(a.cfg), r2(deriveOracleAuth(adapter, a.cfg)[0]), r2(a.percolator), r2(a.market), r2(a.feed)];
  if (a.quoteFeed) keys.push(r2(a.quoteFeed));
  return make2(
    adapter,
    keys,
    { u8: ADAPTER_IX.Init },
    { u8: a.quoteFeed ? 1 : 0 },
    { u8: a.feedType },
    { u8: a.quoteFeedType ?? 0 },
    { u64: a.maxFeedAge },
    { u64: a.maxConfBps },
    { u64: a.fundingBpsPerStep },
    { bytes: a.feedId ?? new Uint8Array(32) },
    { bytes: a.quoteFeedId ?? new Uint8Array(32) },
    { u8: a.hybridAfterHours ? 1 : 0 },
    { u64: a.ewmaAlphaBps ?? 0n },
    { u64: a.ewmaMaxDevBps ?? 0n }
  );
}
var adapterRecord = (adapter, a) => make2(adapter, [w2(a.cfg), r2(a.feed)], { u8: ADAPTER_IX.Record }, { u8: a.feedType + (a.quote ? 4 : 0) });
var adapterCrankRecorded = (adapter, a) => make2(adapter, [r2(a.cfg), w2(a.market), r2(deriveOracleAuth(adapter, a.cfg)[0]), r2(a.percolator)], { u8: ADAPTER_IX.Crank });
function adapterRecordAndCrank(adapter, a) {
  const out = [adapterRecord(adapter, a)];
  if (a.quoteFeed) out.push(adapterRecord(adapter, { cfg: a.cfg, feed: a.quoteFeed, feedType: a.quoteFeedType ?? 0, quote: true }));
  out.push(adapterCrankRecorded(adapter, a));
  return out;
}
var PROPAMM_IX = { Init: 0, Update: 1, Quote: 2 };
function propAmmInit(propAmm, a) {
  if (a.marketIds.length < 1 || a.marketIds.length > 8 || a.marketIds.some((m) => m <= 0n)) throw new RangeError("propAmmInit: 1 to 8 market numbers above 0");
  return make2(
    propAmm,
    [sw2(a.ctx), s2(a.owner)],
    { u8: PROPAMM_IX.Init },
    { u8: a.paused ? 1 : 0 },
    { u8: a.marketIds.length },
    { u8: 0 },
    { u64: a.halfSpreadBps },
    { u64: a.impactBps },
    { u64: a.maxFillQty },
    ...Array.from({ length: 8 }, (_, i) => ({ u64: a.marketIds[i] ?? 0n }))
  );
}
var propAmmUpdate = (propAmm, a) => make2(
  propAmm,
  [w2(a.ctx), s2(a.owner)],
  { u8: PROPAMM_IX.Update },
  { u8: a.paused ? 1 : 0 },
  { u8: 0 },
  { u8: 0 },
  { u64: a.halfSpreadBps },
  { u64: a.impactBps },
  { u64: a.maxFillQty }
);

// core2/create.ts
import { SystemProgram as SystemProgram3 } from "@solana/web3.js";
var rentExempt = (size) => (128 + size) * 6960;
var createProgramAccount = (a) => SystemProgram3.createAccount({ fromPubkey: a.payer, newAccountPubkey: a.account, lamports: a.lamports ?? rentExempt(a.space), space: a.space, programId: a.programId });
var createDexIxs = (core, a) => [createProgramAccount({ payer: a.payer, account: a.dex, programId: core, space: DEX_SIZE, lamports: a.lamports }), initDex(core, a)];
var createMarketIxs = (core, a) => [createProgramAccount({ payer: a.payer, account: a.market, programId: core, space: MARKET_SIZE, lamports: a.lamports }), createMarket(core, a)];
var createPortfolioIxs = (core, a) => [createProgramAccount({ payer: a.payer ?? a.owner, account: a.portfolio, programId: core, space: PORTFOLIO_SIZE, lamports: a.lamports }), initPortfolio(core, a)];
var createAdapterAccount = (adapter, a) => createProgramAccount({ payer: a.payer, account: a.cfg, programId: adapter, space: ADAPTER_CFG_SIZE, lamports: a.lamports });
var createInsReceiptAccount = (module, a) => createProgramAccount({ payer: a.payer, account: a.receipt, programId: module, space: MODULE_INS_RECEIPT_SIZE, lamports: a.lamports });
var createPropAmmAccount = (propAmm, a) => createProgramAccount({ payer: a.payer, account: a.ctx, programId: propAmm, space: PROPAMM_CTX_SIZE, lamports: a.lamports });

// core2/reads.ts
var B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
var magicFilter = (magic) => {
  let n = BigInt(((magic & 255) << 24 | (magic & 65280) << 8 | magic >>> 8 & 65280 | magic >>> 24) >>> 0), bytes = "";
  for (; n > 0n; n /= 58n) bytes = B58[Number(n % 58n)] + bytes;
  return { memcmp: { offset: 0, bytes } };
};
var at = (offset, key2) => ({ memcmp: { offset, bytes: key2.toBase58() } });
async function scan(conn, program, size, magic, extra, parse) {
  const rows = await conn.getProgramAccounts(program, { commitment: "confirmed", filters: [{ dataSize: size }, magicFilter(magic), ...extra] });
  return rows.map((r4) => ({ address: r4.pubkey, data: parse(r4.account.data) }));
}
var discoverPortfolios = (conn, core, o = {}) => scan(conn, core, PORTFOLIO_SIZE, MAGIC.PORTFOLIO, [...o.dex ? [at(8, o.dex)] : [], ...o.owner ? [at(40, o.owner)] : []], parsePortfolio);
var discoverMarkets = (conn, core, o = {}) => scan(conn, core, MARKET_SIZE, MAGIC.MARKET, o.dex ? [at(16, o.dex)] : [], parseMarket);
var discoverModuleInsReceipts = (conn, module, o = {}) => scan(conn, module, MODULE_INS_RECEIPT_SIZE, MAGIC.INS_RECEIPT, [...o.pool ? [at(16, o.pool)] : [], ...o.owner ? [at(48, o.owner)] : []], parseModuleInsReceipt);
async function loadMarkets(conn, core, addresses) {
  const list = [...new Map(addresses.map((a) => [a.toBase58(), a])).values()];
  const out = /* @__PURE__ */ new Map();
  for (let i = 0; i < list.length; i += 100) {
    const part = list.slice(i, i + 100);
    const infos = await conn.getMultipleAccountsInfo(part, "confirmed");
    infos.forEach((info, j) => {
      const k = part[j].toBase58();
      if (!info) throw new Error(`market ${k}: account not found`);
      if (!info.owner.equals(core)) throw new Error(`market ${k}: not an account of the Core ${core.toBase58()}`);
      out.set(k, parseMarket(info.data));
    });
  }
  return out;
}

// core2/u64.ts
var Refused = class extends Error {
  constructor(code, reason = code === null ? "refused" : leanErrorName(code)) {
    super(`the program would refuse: ${reason}${code === null ? "" : ` (${code})`}`);
    this.code = code;
    this.reason = reason;
    this.name = "Refused";
  }
};
function need(ok, code, reason) {
  if (!ok) throw new Refused(code, reason);
}
var MOST = U64_MAX;
var fits = (x) => {
  need(x >= 0n && x <= U64_MAX, null, "arithmeticOverflow");
  return x;
};
var add = (a, b) => fits(a + b);
var sub = (a, b, code = null) => {
  need(a >= b, code, code === null ? "arithmeticOverflow" : void 0);
  return a - b;
};
var mul = (a, b) => fits(a * b);
var min = (a, b) => a <= b ? a : b;
var max = (a, b) => a <= b ? b : a;
var excess = (a, b) => b <= a ? a - b : 0n;
var plus = (a, b) => a + min(b, MOST - a);
var mulDivFloor = (a, b, d) => {
  need(d > 0n, null, "divideByZero");
  return fits(a * b / d);
};
var mulDivCeil = (a, b, d) => {
  need(d > 0n, null, "divideByZero");
  return fits((a * b + d - 1n) / d);
};
var shareDown = (a, b, d) => d === 0n ? MOST : min(a * b / d, MOST);
var shareUp = (a, b, d) => {
  const q = shareDown(a, b, d);
  return q === MOST || q * d === a * b ? q : q + 1n;
};

// core2/oracle.ts
var nobody = (m) => m.oiLong === 0n && m.oiShort === 0n && m.rawBasisLong === 0n && m.rawBasisShort === 0n;
function priceBounds(m, price, slot) {
  if (nobody(m)) return { minPrice: 1n, maxPrice: MAX_PRICE, maxFunding: 0n };
  const step = slot === m.lastOracleSlot + 1n && m.maxMoveBps > 1n ? m.maxMoveBps >> 1n : m.maxMoveBps;
  const budget = mulDivFloor(m.markPrice, step, BPS_DEN);
  const diff = price >= m.markPrice ? price - m.markPrice : m.markPrice - price;
  let maxFunding = 0n;
  if (m.fundingCfg !== 0n && diff <= budget && slot > m.lastOracleSlot) {
    const left = (budget - diff) * K_SCALE, dt = slot - m.lastOracleSlot;
    const counted = min(dt, SLOTS_PER_8H * 10n);
    const cap = mulDivFloor(m.markPrice, (m.fundingCfg >> 32n & 0xffffn) * 100n * counted, FUND_DEN_K);
    maxFunding = min(cap, left);
  }
  return {
    minPrice: m.markPrice > budget ? m.markPrice - budget : 1n,
    maxPrice: min(m.markPrice + budget, MAX_PRICE),
    maxFunding
  };
}
function clampPrice(m, target, slot) {
  const b = priceBounds(m, m.markPrice, slot);
  return target < b.minPrice ? b.minPrice : target > b.maxPrice ? b.maxPrice : target;
}
var fundingIndexUnits = (price, bpsPer8h, dt) => price * bpsPer8h * 100n * dt / FUND_DEN_K;
var indexToPriceUnits = (funding) => funding / K_SCALE;
function premium(empty, cfg, dt, stored) {
  const slots = cfg >> 48n & 0xffffn;
  if (empty) return PREM_ZERO;
  if (slots === 0n || dt === 0n) return stored;
  if (dt >= slots || stored === 0n) return PREM_ZERO;
  return stored >= PREM_ZERO ? PREM_ZERO + (stored - PREM_ZERO) * (slots - dt) / slots : PREM_ZERO - (PREM_ZERO - stored) * (slots - dt) / slots;
}
function moveCounters(m, price, shortsPay, funding) {
  const rises = price >= m.markPrice;
  const change = mul(rises ? price - m.markPrice : m.markPrice - price, K_SCALE);
  const longsWin = rises === shortsPay ? rises : rises ? change >= funding : funding > change;
  const step = rises === shortsPay ? change + funding : change >= funding ? change - funding : funding - change;
  const up = (oi, raw) => raw === 0n || oi >= raw ? step : mulDivFloor(oi, step, raw);
  const down = (oi, raw) => raw === 0n ? step : mulDivCeil(oi, step, raw);
  return longsWin ? { kLong: add(m.kLong, up(m.oiLong, m.rawBasisLong)), kShort: sub(m.kShort, down(m.oiShort, m.rawBasisShort)) } : { kLong: sub(m.kLong, down(m.oiLong, m.rawBasisLong)), kShort: add(m.kShort, up(m.oiShort, m.rawBasisShort)) };
}
function applyPrice(m, a, slot) {
  const price = a.price, side = a.side ?? 0, funding = a.funding ?? 0n;
  need(m.status === STATUS.ACTIVE, 101);
  need(slot > m.lastOracleSlot, 126);
  need(price > 0n && price <= MAX_PRICE, 103);
  const diff = price >= m.markPrice ? price - m.markPrice : m.markPrice - price;
  if (nobody(m)) need(side === 0 && funding === 0n, 104);
  else {
    const b = priceBounds(m, price, slot);
    const step = slot === m.lastOracleSlot + 1n && m.maxMoveBps > 1n ? m.maxMoveBps >> 1n : m.maxMoveBps;
    need(diff <= mulDivFloor(m.markPrice, step, BPS_DEN), 104);
    if (m.fundingCfg === 0n) need(side === 0 && funding === 0n, 104);
    else need(funding <= b.maxFunding, 104);
  }
  need(mulDivCeil(m.oiLong > m.oiShort ? m.oiLong : m.oiShort, price, POS_SCALE) <= MAX_MKT_NOTIONAL, 114);
  const k = moveCounters(m, price, side !== 0, funding);
  return { ...m, ...k, premiumEwma: premium(nobody(m), m.fundingCfg, slot - m.lastOracleSlot, m.premiumEwma), markPrice: price, lastOracleSlot: slot };
}

// core2/math.ts
var math_exports = {};
__export(math_exports, {
  MOST: () => MOST,
  collect: () => collect,
  contractsFor: () => contractsFor,
  contractsOf: () => contractsOf,
  credit: () => credit,
  enoughFor: () => enoughFor,
  feeFor: () => feeFor,
  fill: () => fill,
  fillTaker: () => fillTaker,
  floorOf: () => floorOf,
  marginFor: () => marginFor,
  movePremium: () => movePremium,
  needed: () => needed,
  noTally: () => noTally,
  payGains: () => payGains,
  plus: () => plus,
  poolFunds: () => poolFunds,
  purseAdd: () => purseAdd,
  purseCheck: () => purseCheck,
  purseSettled: () => purseSettled,
  refreshOne: () => refreshOne,
  setMargins: () => setMargins,
  settle: () => settle,
  shareOfValue: () => shareOfValue,
  smallestPiece: () => smallestPiece,
  split: () => split,
  taken: () => taken,
  takeoverAllowed: () => takeoverAllowed,
  topUp: () => topUp,
  worth: () => worth,
  young: () => young
});
var PNL_DEN = POS_SCALE * K_SCALE;
function collect(p, money) {
  const repaid = min(money, p.lent);
  return { ...p, insurance: add(p.insurance, repaid), cash: add(p.cash, money - repaid), lent: p.lent - repaid };
}
function settle(k, p, x) {
  const won0 = shareDown(x.units, excess(k, x.entryK), PNL_DEN);
  const lost = shareUp(x.units, excess(x.entryK, k), PNL_DEN);
  const won = min(won0, MOST - max(p.owed, x.unpaid));
  const gains = x.unpaid + won;
  const fromGains = min(lost, gains);
  const fromCash = min(lost - fromGains, x.cash);
  const owed = sub(p.owed + won, fromGains);
  const pool = collect({ ...p, owed }, fromCash);
  return { pool, trader: { ...x, cash: x.cash - fromCash, entryK: k, unpaid: gains - fromGains }, unpayable: lost - fromGains - fromCash };
}
function poolFunds(t, p) {
  const all = p.insurance + min(p.lent, MOST - p.insurance);
  const limit = mulDivFloor(all, t.lendBps, BPS_DEN);
  return add(p.cash, min(p.insurance, excess(limit, p.lent)));
}
var credit = (_unpaid) => 0n;
function payGains(t, p, x) {
  const money = poolFunds(t, p);
  const paid = t.active && p.owed <= money ? x.unpaid : 0n;
  const fromPool = min(paid, p.cash);
  const lent = paid - fromPool;
  const insurance = sub(p.insurance, lent);
  const owed = sub(p.owed, paid);
  return { pool: { owed, cash: p.cash - fromPool, insurance, lent: p.lent + lent }, trader: { ...x, cash: add(x.cash, paid), unpaid: x.unpaid - paid } };
}
var shareOfValue = (mark, contracts, bps) => mulDivCeil(mulDivCeil(contracts, mark, POS_SCALE), bps, BPS_DEN);
var contractsOf = (s3, units) => s3.units <= s3.contracts ? units : mulDivCeil(units, s3.contracts, s3.units);
var worth = (s3, units) => s3.units <= s3.contracts ? units : mulDivFloor(units, s3.contracts, s3.units);
function marginFor(t, s3, units, contracts, bps) {
  const share = shareOfValue(t.mark, contracts, bps);
  const extra = s3.units <= s3.contracts || contracts === 0n ? 0n : (contracts - 1n) / 2000000n + 1n;
  const margin = add(share, extra);
  return units === 0n ? 0n : max(margin, t.minMargin);
}
function setMargins(t, s3, x) {
  const contracts = contractsOf(s3, x.units);
  const mm = marginFor(t, s3, x.units, contracts, t.mmBps);
  const im = marginFor(t, s3, x.units, contracts, t.imBps);
  return { ...x, mm, im };
}
function refreshOne(t, s3, p, x) {
  const a = settle(s3.k, p, x);
  const b = payGains(t, a.pool, a.trader);
  return { pool: b.pool, trader: setMargins(t, s3, b.trader), unpayable: a.unpayable };
}
var young = (mark, slot, last, maxAge) => mark !== 0n && excess(slot, last) <= maxAge;
var noTally = () => ({ debt: 0n, freed: 0n, gets: 0n, pays: 0n, needsInitial: false });
var PREM_ZERO2 = 1n << 62n;
var MAX_PREM_WEIGHT = 250000n;
function movePremium(t, qty, contracts, price, old) {
  const gap = excess(price, t.mark) + excess(t.mark, price);
  const distance = min(gap * POS_SCALE / t.mark, t.maxMoveBps * 100n);
  const target = t.mark <= price ? PREM_ZERO2 + distance : PREM_ZERO2 - distance;
  const weight = min(qty * POS_SCALE / contracts, MAX_PREM_WEIGHT);
  if (t.feeBps === 0n || !t.premium) return old;
  return old <= target ? old + (target - old) * weight / POS_SCALE : old - (old - target) * weight / POS_SCALE;
}
function split(qty, buyerShort, sellerLong) {
  const closes = min(qty, min(buyerShort, sellerLong));
  const over = min(qty - closes, max(buyerShort, sellerLong) - closes);
  return { closes, over, opens: qty - closes - over, buyerTakes: closes < sellerLong };
}
var charged = (s3, buyer) => s3.opens + (buyer === s3.buyerTakes ? s3.over : 0n);
var takenOff = (s3, buyer) => s3.closes + (buyer === s3.buyerTakes ? 0n : s3.over);
function moveSide(s3, had, held, removes, adds) {
  const added = adds === 0n || s3.units === s3.contracts ? adds : mulDivFloor(adds, s3.units, s3.contracts);
  const taken2 = removes === held ? had : mulDivCeil(removes, s3.units, s3.contracts);
  const contracts = add(s3.contracts - removes, adds);
  const units = add(s3.units - taken2, added);
  need(units <= 10000000000000000n, 114);
  return { side: { ...s3, contracts, units }, taken: taken2, added };
}
function bookOne(k, p, x) {
  const a = settle(k, p, x);
  return { pool: collect(a.pool, a.unpayable), trader: a.trader, debt: a.unpayable };
}
function bookBoth(t, kA, kB, p, a, b) {
  const x = bookOne(kA, p, a);
  const y = bookOne(kB, x.pool, b);
  const gains = add(x.trader.unpaid, y.trader.unpaid);
  const paid = payGains(t, y.pool, { cash: 0n, units: 0n, entryK: 0n, unpaid: gains, im: 0n, mm: 0n });
  const toA = min(x.trader.unpaid, paid.trader.cash), toB = paid.trader.cash - toA;
  return {
    pool: paid.pool,
    debtA: x.debt,
    debtB: y.debt,
    a: { ...x.trader, cash: add(x.trader.cash, toA), unpaid: x.trader.unpaid - toA },
    b: { ...y.trader, cash: add(y.trader.cash, toB), unpaid: y.trader.unpaid - toB }
  };
}
function place(t, b, lock, money, unpaid, long, short) {
  const side = long !== 0n ? b.long : { k: short !== 0n ? b.short.k : 0n, contracts: b.short.contracts, units: b.short.units };
  const y = setMargins(t, side, { cash: 0n, units: long + short, entryK: 0n, unpaid: 0n, im: 0n, mm: 0n });
  const locked = min(min(lock, money), y.mm);
  return { pos: { long, short, entryK: side.k, unpaid, mm: y.mm, im: y.im, lock: locked }, freed: money - locked };
}
function fill(t, order2, m, a, b) {
  const price = order2.price !== 0n ? order2.price : t.mark;
  const heldShort = worth(m.short, a.short), heldLong = worth(m.long, b.long);
  need(order2.qty > 0n, 103);
  const s3 = split(order2.qty, heldShort, heldLong);
  const maxGap = mulDivFloor(t.mark, sub(t.imBps, t.mmBps), BPS_DEN);
  const near = excess(price, t.mark) + excess(t.mark, price) <= maxGap;
  need(s3.closes === order2.qty || near, 130);
  need(s3.opens === 0n || t.active, 101);
  const booked = bookBoth(
    t,
    a.long !== 0n ? m.long.k : m.short.k,
    b.long !== 0n ? m.long.k : m.short.k,
    m.pool,
    { cash: a.lock, units: a.long + a.short, entryK: a.entryK, unpaid: a.unpaid, im: 0n, mm: 0n },
    { cash: b.lock, units: b.long + b.short, entryK: b.entryK, unpaid: b.unpaid, im: 0n, mm: 0n }
  );
  const L = moveSide(m.long, b.long, heldLong, takenOff(s3, false), charged(s3, true));
  const S = moveSide(m.short, a.short, heldShort, takenOff(s3, true), charged(s3, false));
  const contracts = max(L.side.contracts, S.side.contracts);
  const value = mulDivCeil(contracts, t.mark, POS_SCALE);
  need(s3.opens === 0n || contracts <= t.maxContracts && contracts <= 10000000000000n && value <= 100000000000000000n, 114);
  const diff = mulDivCeil(order2.qty, excess(price, t.mark) + excess(t.mark, price), POS_SCALE);
  const buyerPaysDiff = t.mark <= price ? diff : 0n, sellerPaysDiff = diff - buyerPaysDiff;
  const buyerFee = shareOfValue(t.mark, charged(s3, true), t.feeBps), sellerFee = shareOfValue(t.mark, charged(s3, false), t.feeBps);
  const buyerAll = add(buyerPaysDiff, buyerFee), sellerAll = add(sellerPaysDiff, sellerFee);
  const fees = add(m.fees, add(buyerFee, sellerFee));
  const moved = s3.over + s3.opens;
  const premium2 = moved === 0n ? m.premium : movePremium(t, moved, contracts, price, m.premium);
  const count = (n) => n === 0n ? 0n : 1n;
  const sold = L.taken, bought = L.added, covered = S.taken, shorted = S.added;
  const fewer = sub(m.openLegs, count(a.long + a.short) + count(b.long + b.short));
  const openLegs2 = add(fewer, count(a.long + bought + (a.short - covered)) + count(b.long - sold + (b.short + shorted)));
  const book = { long: L.side, short: S.side, pool: booked.pool, openLegs: openLegs2, fees, premium: premium2 };
  const A = place(t, book, a.lock, booked.a.cash, booked.a.unpaid, a.long + bought, a.short - covered);
  const B = place(t, book, b.lock, booked.b.cash, booked.b.unpaid, b.long - sold, b.short + shorted);
  const needsA = charged(s3, true) !== 0n || !(near || buyerAll <= sellerPaysDiff);
  const needsB = charged(s3, false) !== 0n || !(near || sellerAll <= buyerPaysDiff);
  return {
    book,
    a: A.pos,
    aTally: { debt: booked.debtA, freed: A.freed, gets: sellerPaysDiff, pays: buyerAll, needsInitial: needsA },
    b: B.pos,
    bTally: { debt: booked.debtB, freed: B.freed, gets: buyerPaysDiff, pays: sellerAll, needsInitial: needsB }
  };
}
function fillTaker(buys, t, order2, m, x, y) {
  if (buys) return fill(t, order2, m, x, y);
  const f = fill(t, order2, m, y, x);
  return { book: f.book, a: f.b, aTally: f.bTally, b: f.a, bTally: f.aTally };
}
function purseAdd(p, x, y, n) {
  return {
    free: p.free,
    locked: add(p.locked - x.lock, y.lock),
    allMm: add(p.allMm - x.mm, y.mm),
    allIm: add(p.allIm - x.im, y.im),
    sum: {
      debt: add(p.sum.debt, n.debt),
      freed: add(p.sum.freed, n.freed),
      gets: add(p.sum.gets, n.gets),
      pays: add(p.sum.pays, n.pays),
      needsInitial: p.sum.needsInitial || n.needsInitial
    }
  };
}
function purseSettled(free, sum) {
  let f = sub(free, sum.debt, 107);
  f = add(add(f, sum.freed), sum.gets);
  return sub(f, sum.pays, 108);
}
function topUp(p, x) {
  const more = min(sub(x.mm, x.lock), p.free);
  return { purse: { ...p, free: p.free - more, locked: p.locked + more }, pos: { ...x, lock: x.lock + more } };
}
function purseCheck(p, youngAll, creditSum) {
  const free = !(p.sum.needsInitial || p.sum.gets < p.sum.pays);
  const money = add(p.free, p.locked);
  need(free || youngAll, 106);
  need(free || p.locked === p.allMm, 107);
  need(!p.sum.needsInitial || excess(p.allIm, money) <= creditSum, 107);
}
var contractsFor = (mark, money) => shareUp(money, POS_SCALE, mark);
var rounding = (mark, s3) => s3.units <= s3.contracts ? 6n : 6n + 2n * (mark / POS_SCALE);
function enoughFor(t, feeBps, s3, short) {
  const money = add(short, rounding(t.mark, s3));
  return contractsFor(t.mark, shareUp(money, BPS_DEN, excess(t.mmBps, feeBps)));
}
function smallestPiece(t, feeBps, s3) {
  const priced = contractsFor(t.mark, shareUp(t.minMargin, BPS_DEN, t.mmBps));
  const helps = enoughFor(t, feeBps, s3, 0n);
  return t.mmBps <= feeBps ? MOST : max(1n, max(priced, helps));
}
function needed(t, feeBps, s3, held, short, smallest) {
  const enough = max(smallest, enoughFor(t, feeBps, s3, short));
  return excess(held, enough) <= smallest ? held : enough;
}
function taken(held, asks, want, smallest) {
  const qty = min(asks, want);
  need(qty === want || smallest <= qty && smallest <= (held - qty) / 2n, 103);
  return qty;
}
function feeFor(t, feeBps, s3, had, held, lock, qty) {
  const fee = mulDivFloor(mulDivFloor(qty, t.mark, POS_SCALE), feeBps, BPS_DEN);
  const units = qty === held ? had : mulDivCeil(qty, s3.units, s3.contracts);
  return min(fee, mulDivFloor(lock, units, had));
}
var floorOf = (mm) => mulDivFloor(mm, 3n, 5n);
function takeoverAllowed(free, locked, allMm, x, gains) {
  const all = add(free, locked), reach = add(free, x.lock);
  const own = reach + min(x.unpaid, MOST - reach);
  return x.lock < x.mm && (all + min(gains, MOST - all) < allMm || own < floorOf(x.mm));
}

// core2/simulate.ts
function attempt(f, at2) {
  try {
    return { ok: true, ...f() };
  } catch (e) {
    if (e instanceof Refused) return { ok: false, code: e.code, reason: e.reason, market: at2?.() };
    throw e;
  }
}
var key = (k) => k.toBase58();
var get = (markets, k) => {
  const m = markets.get(key(k));
  if (!m) throw new Error(`market ${key(k)} was not given`);
  return m;
};
var termsOf = (m) => ({
  mark: m.markPrice,
  imBps: m.imBps,
  mmBps: m.mmBps,
  minMargin: m.minMm,
  lendBps: m.maxFrontBps,
  active: m.status === STATUS.ACTIVE,
  feeBps: m.tradeFeeBps,
  maxContracts: m.maxOi,
  maxMoveBps: m.maxMoveBps,
  premium: m.tradeFeeBps !== 0n
});
var poolOf = (m) => ({ cash: m.realizedPool, insurance: m.insurance, owed: m.totalPosPnl, lent: m.insFronted });
var bookOf = (m) => ({
  long: { k: m.kLong, contracts: m.oiLong, units: m.rawBasisLong },
  short: { k: m.kShort, contracts: m.oiShort, units: m.rawBasisShort },
  pool: poolOf(m),
  openLegs: m.activeLegs,
  fees: m.rewardAccrued,
  premium: m.premiumEwma
});
var withPool = (m, p) => ({ ...m, realizedPool: p.cash, insurance: p.insurance, totalPosPnl: p.owed, insFronted: p.lent });
var withBook = (m, b) => ({
  ...withPool(m, b.pool),
  oiLong: b.long.contracts,
  rawBasisLong: b.long.units,
  oiShort: b.short.contracts,
  rawBasisShort: b.short.units,
  activeLegs: b.openLegs,
  rewardAccrued: b.fees,
  premiumEwma: b.premium
});
var sideOfMarket = (m, side) => side === SIDE.LONG ? { k: m.kLong, contracts: m.oiLong, units: m.rawBasisLong } : { k: m.kShort, contracts: m.oiShort, units: m.rawBasisShort };
var youngAt = (m, slot) => young(m.markPrice, slot, m.lastOracleSlot, m.maxStaleness);
var sortedLegs = (p) => [...p.legs].sort((a, b) => a.marketId < b.marketId ? -1 : 1);
var header = (p, capital, legs) => {
  const sum = (f) => legs.reduce((s3, l) => add(s3, f(l)), 0n);
  return { ...p, capital, legs: [...legs].sort((a, b) => a.index - b.index), totalLockedMm: sum((l) => l.lockedMm), totalMm: sum((l) => l.cachedMm), totalIm: sum((l) => l.cachedIm) };
};
var seen = (l, m) => {
  const s3 = sideOfMarket(m, l.side);
  return {
    terms: termsOf(m),
    side: l.side === SIDE.FLAT ? { ...s3, k: l.entryK } : s3,
    pool: poolOf(m),
    trader: { cash: l.lockedMm, units: l.rawBasis, entryK: l.entryK, unpaid: l.posPnl, im: 0n, mm: 0n },
    debt: 0n
  };
};
function settleOne(free, debtSum, q) {
  const a = settle(q.side.k, q.pool, q.trader);
  const x = setMargins(q.terms, q.side, a.trader);
  const lock = min(x.cash, x.mm);
  const paid = payGains(q.terms, a.pool, { ...x, cash: 0n });
  return {
    free: add(add(free, x.cash - lock), paid.trader.cash),
    debtSum: plus(debtSum, a.unpayable),
    q: { ...q, pool: paid.pool, trader: { ...paid.trader, cash: lock }, debt: a.unpayable }
  };
}
var cutTooFar = (contracts, units) => contracts === 0n ? units !== 0n : contracts * 1000n < units;
function walk(p, markets, slot, closing) {
  const legs = sortedLegs(p);
  let free = p.capital, debt = 0n;
  for (const l of legs) ({ free, debtSum: debt } = settleOne(free, debt, seen(l, get(markets, l.market))));
  let spare = excess(free, debt);
  if (closing) need(free < debt, 116);
  else need(debt <= free && debt !== MOST, 107);
  const out = new Map(markets), after = [], closed = [], found = free, owedBeyond = debt;
  for (const l of legs) {
    const m = get(markets, l.market);
    let { q } = settleOne(0n, 0n, seen(l, m));
    const pay = min(free, q.debt);
    q = { ...q, pool: collect(q.pool, pay), debt: q.debt - pay };
    free -= pay;
    const more = min(spare, excess(q.trader.mm, q.trader.cash));
    spare -= more;
    q = { ...q, trader: { ...q.trader, cash: q.trader.cash + more } };
    if (closing && q.debt !== 0n) {
      const active0 = m.status === STATUS.ACTIVE;
      need(m.status === STATUS.WINDDOWN || active0 && youngAt(m, slot), 106);
      const long = l.side === SIDE.LONG;
      const otherContracts = long ? m.oiShort : m.oiLong, otherUnits = long ? m.rawBasisShort : m.rawBasisLong;
      const fromBuffer = min(q.debt, m.buffer), buffer = m.buffer - fromBuffer;
      const pool = collect(q.pool, fromBuffer);
      const gone = q.side.units <= q.side.contracts ? q.trader.units : mulDivFloor(q.trader.units, q.side.contracts, q.side.units);
      const contracts = sub(q.side.contracts, gone), units = sub(q.side.units, q.trader.units), open = sub(m.activeLegs, 1n);
      const active = active0 && buffer !== 0n && (q.side.contracts === 0n || !cutTooFar(contracts, units) && (contracts === 0n || !cutTooFar(contracts, otherUnits)));
      const others = sub(otherContracts, active ? gone : 0n);
      const next = {
        ...withPool(m, pool),
        buffer,
        activeLegs: open,
        status: active ? STATUS.ACTIVE : STATUS.WINDDOWN,
        statusName: active ? "Active" : "WindDown",
        ...long ? { oiLong: contracts, rawBasisLong: units, oiShort: others } : { oiShort: contracts, rawBasisShort: units, oiLong: others }
      };
      out.set(key(l.market), next);
      closed.push(l.market);
      continue;
    }
    out.set(key(l.market), withPool(m, q.pool));
    if (l.side === SIDE.FLAT && l.rawBasis === 0n && q.trader.unpaid === 0n && q.trader.cash === 0n) continue;
    after.push({ ...l, entryK: q.trader.entryK, posPnl: q.trader.unpaid, cachedMm: q.trader.mm, cachedIm: q.trader.im, lockedMm: q.trader.cash });
  }
  return { portfolio: header(p, spare, after), markets: out, found, debt: owedBeyond, closed };
}
var simulateRefresh = (p, markets, slot) => attempt(() => walk(p, markets, slot, false));
var simulateLiquidate = (p, markets, slot) => attempt(() => walk(p, markets, slot, true));
var tableOf = (p) => {
  const t = Array.from({ length: MAX_LEGS }, () => void 0);
  for (const l of p.legs) t[l.index] = l;
  return t;
};
var find = (t, market) => t.findIndex((l) => l !== void 0 && l.market.equals(market));
var positionOf = (l) => ({
  long: l?.side === SIDE.LONG ? l.rawBasis : 0n,
  short: l?.side === SIDE.SHORT ? l.rawBasis : 0n,
  entryK: l?.entryK ?? 0n,
  unpaid: l?.posPnl ?? 0n,
  mm: l?.cachedMm ?? 0n,
  im: l?.cachedIm ?? 0n,
  lock: l?.lockedMm ?? 0n
});
function put(t, m, x) {
  let j = find(t, m.market);
  if (j < 0) j = t.findIndex((l) => l === void 0);
  need(j >= 0, null, "noFreePlace");
  const side = x.long !== 0n ? SIDE.LONG : x.short !== 0n ? SIDE.SHORT : SIDE.FLAT;
  t[j] = {
    index: j,
    side,
    sideName: SIDE_NAMES[side],
    marketId: m.marketId,
    market: m.market,
    rawBasis: x.long + x.short,
    entryK: x.entryK,
    posPnl: x.unpaid,
    cachedMm: x.mm,
    cachedIm: x.im,
    lockedMm: x.lock
  };
}
var eraseIfEmpty = (t, market) => {
  const j = find(t, market), l = j < 0 ? void 0 : t[j];
  if (l && l.lockedMm === 0n && l.rawBasis === 0n && l.posPnl === 0n) t[j] = void 0;
};
function checkUpToDate(m, l, capital) {
  const p = positionOf(l);
  const side = p.long !== 0n ? sideOfMarket(m, SIDE.LONG) : p.short !== 0n ? sideOfMarket(m, SIDE.SHORT) : { k: 0n, contracts: 0n, units: 0n };
  const units = add(p.long, p.short), contracts = contractsOf(side, units);
  const mm = marginFor(termsOf(m), side, units, contracts, m.mmBps), im = marginFor(termsOf(m), side, units, contracts, m.imBps);
  need((units === 0n || p.entryK === side.k) && p.mm === mm && p.im === im && p.lock <= p.mm && (capital === 0n || p.lock === p.mm), null, "stalePosition");
}
var staleMarket = (m, slot) => m.status === STATUS.ACTIVE && !youngAt(m, slot);
function propAmmQuote(ctx, rows) {
  need(!ctx.paused, 200);
  need(rows.length >= 1 && rows.length <= 8, null, "badRequest");
  return rows.map((r4) => {
    need(!r4.oldPrice, 106);
    need(r4.qty > 0n && r4.mark > 0n && r4.mark <= MAX_PRICE && r4.bandBps <= 10000n, 103);
    need(ctx.markets.includes(r4.marketId), 201);
    let mine = 0n, other = 0n;
    for (const x of rows) {
      const v = min(x.qty, ctx.maxFillQty) * x.mark;
      if (x.takerBuys === r4.takerBuys) mine += v;
      else other += v;
    }
    const h = ctx.halfSpreadBps;
    const half = mine === 0n || other === 0n ? h : h - (mine <= other ? h / 2n : h / 2n * other / mine);
    const qty = min(r4.qty, ctx.maxFillQty);
    const distance = min(add(half, mulDivFloor(qty, ctx.impactBps, POS_SCALE)), r4.bandBps);
    const delta = mulDivFloor(r4.mark, distance, 10000n);
    const price = r4.takerBuys ? add(r4.mark, delta) : max(1n, r4.mark - delta);
    need(price <= MAX_PRICE, 103);
    return { price, qty };
  });
}
function tradeRun(pa, pb, markets, slot, orders, matcher, at2) {
  const extra = orders.map((o) => ({ market: o.market, marketId: get(markets, o.market).marketId }));
  const passed = passedMarkets([pa, pb], extra);
  const orderOf = (k) => orders.find((o) => o.market.equals(k));
  const A = tableOf(pa), B = tableOf(pb);
  const traded = passed.filter((x) => (orderOf(x.market)?.qty ?? 0n) > 0n);
  need(matcher === null || traded.length <= 8, null, "moreThanEightTradedMarkets");
  let staleA = false, staleB = false;
  for (const x of passed) {
    const m = get(markets, x.market), qty = orderOf(x.market)?.qty ?? 0n;
    at2.m = x.market;
    const la = find(A, x.market) < 0 ? void 0 : A[find(A, x.market)], lb = find(B, x.market) < 0 ? void 0 : B[find(B, x.market)];
    if (matcher) checkUpToDate(m, lb, pb.capital);
    if (staleMarket(m, slot)) {
      if (qty > 0n || la && la.side !== SIDE.FLAT) staleA = true;
      if (qty > 0n || lb && lb.side !== SIDE.FLAT) staleB = true;
    }
    if (qty === 0n) {
      checkUpToDate(m, la, pa.capital);
      if (!matcher) checkUpToDate(m, lb, pb.capital);
    }
  }
  let quotes = [];
  if (matcher && traded.length) {
    const rows = traded.map((x) => {
      const m = get(markets, x.market), o = orderOf(x.market);
      at2.m = x.market;
      need((o.limit ?? 0n) !== 0n, null, "limitPriceMissing");
      return { marketId: m.marketId, takerBuys: !!o.buy, qty: o.qty, mark: m.markPrice, bandBps: sub(m.imBps, m.mmBps), oldPrice: !(m.status === STATUS.ACTIVE && youngAt(m, slot)) };
    });
    quotes = propAmmQuote(matcher, rows);
  }
  const out = new Map(markets), fills = [];
  let sa = noTally(), sb = noTally();
  const addTally = (s3, n) => ({
    debt: add(s3.debt, n.debt),
    freed: add(s3.freed, n.freed),
    gets: add(s3.gets, n.gets),
    pays: add(s3.pays, n.pays),
    needsInitial: s3.needsInitial || n.needsInitial
  });
  traded.forEach((x, i) => {
    const m = get(markets, x.market), o = orderOf(x.market), t = termsOf(m), book = bookOf(m);
    at2.m = x.market;
    need(t.mark !== 0n && m.status <= 1, null, "noPrice");
    const xa = positionOf(A[find(A, x.market)]), xb = positionOf(B[find(B, x.market)]);
    let f;
    if (matcher) {
      const q = quotes[i], buy = !!o.buy;
      const had = worth(buy ? book.short : book.long, buy ? xa.short : xa.long);
      need(q.qty > 0n && q.qty <= o.qty && q.price > 0n && q.price <= MAX_PRICE, null, "badQuote");
      need(buy ? q.price <= o.limit : o.limit <= q.price, null, "limitPrice");
      need(!o.onlyReduce || q.qty <= had, null, "onlyReduce");
      f = fillTaker(buy, t, { qty: q.qty, price: q.price }, book, xa, xb);
      fills.push({ market: x.market, price: q.price, qty: q.qty });
    } else {
      const price = o.price ?? 0n;
      need(price <= MAX_PRICE, null, "badPrice");
      need(!o.buyerOnlyReduces || o.qty <= worth(book.short, xa.short), null, "onlyReduce");
      need(!o.sellerOnlyReduces || o.qty <= worth(book.long, xb.long), null, "onlyReduce");
      f = fill(t, { qty: o.qty, price }, book, xa, xb);
      fills.push({ market: x.market, price: price || t.mark, qty: o.qty });
    }
    put(A, x, f.a);
    put(B, x, f.b);
    out.set(key(x.market), withBook(m, f.book));
    sa = addTally(sa, f.aTally);
    sb = addTally(sb, f.bTally);
  });
  at2.m = void 0;
  let fa = purseSettled(pa.capital, sa), fb = purseSettled(pb.capital, sb);
  const top = (t, free, k) => {
    const j = find(t, k);
    if (j < 0) return free;
    const l = t[j], more = min(sub(l.cachedMm, l.lockedMm), free);
    t[j] = { ...l, lockedMm: l.lockedMm + more };
    eraseIfEmpty(t, k);
    return free - more;
  };
  for (const x of traded) {
    fa = top(A, fa, x.market);
    fb = top(B, fb, x.market);
  }
  const done = (p, t, free) => header(p, free, t.filter((l) => l !== void 0));
  const a = done(pa, A, fa), b = done(pb, B, fb);
  purseCheck({ free: fa, locked: a.totalLockedMm, allMm: a.totalMm, allIm: a.totalIm, sum: sa }, !staleA, 0n);
  purseCheck({ free: fb, locked: b.totalLockedMm, allMm: b.totalMm, allIm: b.totalIm, sum: sb }, !staleB, 0n);
  return { a, b, markets: out, fills };
}
function simulateTrade(a) {
  const at2 = {};
  return attempt(() => tradeRun(a.buyer, a.seller, a.markets, a.slot, a.orders, null, at2), () => at2.m);
}
function simulateTradeWithPropAmm(a) {
  const at2 = {};
  return attempt(() => tradeRun(a.taker, a.maker, a.markets, a.slot, a.orders, a.ctx, at2), () => at2.m);
}
function takeoverRun(loser, taker, markets, slot, market, asks) {
  need(asks > 0n, null, "nothingAsked");
  const m = get(markets, market);
  const passed = passedMarkets([loser, taker]);
  need(passed.some((x2) => x2.market.equals(market)), null, "noSuchPosition");
  const X = tableOf(loser), Y = tableOf(taker);
  const rec = (t2, k) => find(t2, k) < 0 ? void 0 : t2[find(t2, k)];
  let gains = 0n, staleTaker = false;
  for (const x2 of passed) {
    const mx = get(markets, x2.market), lx = rec(X, x2.market), ly = rec(Y, x2.market);
    checkUpToDate(mx, ly, taker.capital);
    checkUpToDate(mx, lx, loser.capital);
    const unpaid = (lx?.posPnl ?? 0n) | (ly?.posPnl ?? 0n);
    const active = mx.status === STATUS.ACTIVE;
    need(!(active && mx.totalPosPnl <= poolFunds({ lendBps: mx.maxFrontBps }, poolOf(mx)) && unpaid !== 0n), null, "refreshFirst");
    if (active && youngAt(mx, slot)) gains = plus(gains, lx?.posPnl ?? 0n);
    if (active && !youngAt(mx, slot) && ly && ly.side !== SIDE.FLAT) staleTaker = true;
  }
  need(m.status === STATUS.ACTIVE, null, "marketNotActive");
  need(!staleTaker && youngAt(m, slot), 106);
  const t = termsOf(m), book = bookOf(m), x = positionOf(rec(X, market)), y = positionOf(rec(Y, market));
  const purse = (p2) => ({ free: p2.capital, locked: p2.totalLockedMm, allMm: p2.totalMm, allIm: p2.totalIm, sum: noTally() });
  let p = purse(loser), q = purse(taker);
  need(takeoverAllowed(p.free, p.locked, p.allMm, x, gains), 116);
  need((x.long === 0n || y.short === 0n) && (x.short === 0n || y.long === 0n), 103);
  const long = x.long !== 0n;
  const side = long ? { ...book.long, k: 0n } : { ...book.short, k: 0n };
  const units = x.long + x.short, held = worth(side, units);
  need(held > 0n, 103);
  const smallest = smallestPiece(t, m.liqFeeBps, side);
  const qty = taken(held, asks, needed(t, m.liqFeeBps, side, held, sub(x.mm, x.lock), smallest), smallest);
  const fee = feeFor(t, m.liqFeeBps, side, units, held, x.lock, qty);
  const paid = { ...x, lock: x.lock - fee };
  const f = fillTaker(long, { ...t, feeBps: 0n }, { qty, price: 0n }, book, y, paid);
  p = purseAdd(p, x, f.b, f.bTally);
  p = { ...p, free: purseSettled(p.free, p.sum) };
  const takerTally = { ...f.aTally, gets: add(f.aTally.gets, fee) };
  q = purseAdd(q, y, f.a, takerTally);
  q = { ...q, free: purseSettled(q.free, q.sum) };
  const tl = topUp(p, f.b), tt = topUp(q, f.a);
  p = tl.purse;
  q = tt.purse;
  need(q.locked === q.allMm, 107);
  need(excess(q.allIm, add(q.free, q.locked)) <= 0n, 107);
  const key_ = { market, marketId: m.marketId };
  put(X, key_, tl.pos);
  put(Y, key_, tt.pos);
  eraseIfEmpty(X, market);
  eraseIfEmpty(Y, market);
  const done = (pf, table, free) => header(pf, free, table.filter((l) => l !== void 0));
  return { loser: done(loser, X, p.free), taker: done(taker, Y, q.free), markets: new Map(markets).set(key(market), withBook(m, f.book)), contracts: qty, fee };
}
function simulateTakeover(a) {
  return attempt(() => takeoverRun(a.loser, a.taker, a.markets, a.slot, a.market, a.contracts), () => a.market);
}

// core2/health.ts
var PNL_DEN2 = POS_SCALE * K_SCALE;
function unsettledPnl(market, leg) {
  if (leg.side === SIDE.FLAT || leg.rawBasis === 0n) return 0n;
  const k = leg.side === SIDE.LONG ? market.kLong : market.kShort;
  return k >= leg.entryK ? leg.rawBasis * (k - leg.entryK) / PNL_DEN2 : -((leg.rawBasis * (leg.entryK - k) + PNL_DEN2 - 1n) / PNL_DEN2);
}
var totals = (m, side) => side === SIDE.LONG ? { contracts: m.oiLong, units: m.rawBasisLong } : { contracts: m.oiShort, units: m.rawBasisShort };
function legEffQty(market, leg) {
  if (leg.side === SIDE.FLAT) return 0n;
  return contractsOf({ k: 0n, ...totals(market, leg.side) }, leg.rawBasis);
}
var legNotional = (market, leg) => mulDivCeil(legEffQty(market, leg), market.markPrice, POS_SCALE);
function legCloseCapU64(rawBasis, oiSide, rawBasisSide) {
  if (rawBasis === 0n || oiSide === 0n || rawBasisSide === 0n) return 0n;
  return rawBasisSide <= oiSide ? min(rawBasis, oiSide) : min(mulDivFloor(rawBasis, oiSide, rawBasisSide), oiSide);
}
var marketOf = (markets, k) => {
  const m = markets.get(k.toBase58());
  if (!m) throw new Error(`market ${k.toBase58()} was not given`);
  return m;
};
var isYoung = (m, slot) => young(m.markPrice, slot, m.lastOracleSlot, m.maxStaleness);
function portfolioHealth(p, markets, slot) {
  const r4 = simulateRefresh(p, markets, slot);
  const broke = !r4.ok && r4.code === 107;
  if (!r4.ok && !broke) throw new Error(`refresh cannot be simulated: ${r4.reason}`);
  const after = r4.ok ? r4.portfolio : p, mk = r4.ok ? r4.markets : markets;
  const gains = after.legs.reduce((s3, l) => {
    const m = marketOf(mk, l.market);
    return m.status === STATUS.ACTIVE && isYoung(m, slot) ? plus(s3, l.posPnl) : s3;
  }, 0n);
  let equity = p.capital + p.totalLockedMm, mmAll = 0n, imAll = 0n;
  const legs = p.legs.map((l) => {
    const m = marketOf(markets, l.market), side = sideOfMarket(m, l.side);
    const size = legEffQty(m, l);
    const set = setMargins(termsOf(m), side, { cash: 0n, units: l.side === SIDE.FLAT ? 0n : l.rawBasis, entryK: 0n, unpaid: 0n, im: 0n, mm: 0n });
    const pnl = unsettledPnl(m, l);
    equity += pnl + l.posPnl;
    mmAll += set.mm;
    imAll += set.im;
    const now = after.legs.find((x) => x.market.equals(l.market));
    const active = m.status === STATUS.ACTIVE, young2 = isYoung(m, slot);
    const eligible = broke ? false : !!now && now.side !== SIDE.FLAT && active && young2 && takeoverAllowed(after.capital, after.totalLockedMm, after.totalMm, { lock: now.lockedMm, mm: now.cachedMm, unpaid: now.posPnl }, gains);
    return {
      market: l.market,
      marketId: l.marketId,
      side: l.side === SIDE.LONG ? "long" : l.side === SIDE.SHORT ? "short" : "flat",
      size,
      closeSize: l.side === SIDE.FLAT ? 0n : legCloseCapU64(l.rawBasis, totals(m, l.side).contracts, totals(m, l.side).units),
      notional: legNotional(m, l),
      unsettledPnl: pnl,
      unpaid: l.posPnl,
      pnl: pnl + l.posPnl,
      maintenanceMargin: set.mm,
      initialMargin: set.im,
      locked: l.lockedMm,
      status: m.status,
      priceIsYoung: young2,
      takeoverAllowed: eligible
    };
  });
  const state2 = broke ? "broke" : legs.some((l) => l.takeoverAllowed) ? "takeover" : after.totalLockedMm + after.capital < after.totalMm ? "belowMaintenance" : "healthy";
  return { legs, equity, maintenanceMargin: mmAll, initialMargin: imAll, free: after.capital, locked: after.totalLockedMm, broke, state: state2 };
}
function liquidationPrice(p, markets, slot, market) {
  const m = marketOf(markets, market), leg = p.legs.find((l) => l.market.equals(market));
  if (!leg || leg.side === SIDE.FLAT) return null;
  const long = leg.side === SIDE.LONG;
  const bad = (price) => {
    const moved = attempt(() => moveCounters(m, price, false, 0n));
    if (!moved.ok) return true;
    const next = { ...m, kLong: moved.kLong, kShort: moved.kShort, markPrice: price, lastOracleSlot: slot, status: STATUS.ACTIVE };
    const all = new Map(markets).set(market.toBase58(), next);
    const r4 = simulateRefresh(p, all, slot);
    if (!r4.ok) return true;
    const now = r4.portfolio.legs.find((x) => x.market.equals(market));
    if (!now || now.side === SIDE.FLAT) return true;
    const gains = r4.portfolio.legs.reduce((s3, l) => {
      const x = marketOf(r4.markets, l.market);
      return x.status === STATUS.ACTIVE && isYoung(x, slot) ? plus(s3, l.posPnl) : s3;
    }, 0n);
    return takeoverAllowed(r4.portfolio.capital, r4.portfolio.totalLockedMm, r4.portfolio.totalMm, { lock: now.lockedMm, mm: now.cachedMm, unpaid: now.posPnl }, gains);
  };
  if (bad(m.markPrice)) return m.markPrice;
  let ok = m.markPrice, no = long ? 1n : min(MAX_PRICE, m.markPrice * 1000n);
  if (!bad(no)) return null;
  while ((no > ok ? no - ok : ok - no) > 1n) {
    const mid = (ok + no) / 2n;
    if (bad(mid)) no = mid;
    else ok = mid;
  }
  return no;
}
function withdrawable(p, markets, slot) {
  const r4 = simulateRefresh(p, markets, slot);
  if (!r4.ok) return { amount: 0n, reason: r4.code === 107 ? "owes more than it has free" : r4.reason };
  for (const l of r4.portfolio.legs) {
    if (l.side === SIDE.FLAT) continue;
    const m = marketOf(r4.markets, l.market);
    if (m.status === STATUS.ACTIVE && !isYoung(m, slot)) return { amount: 0n, reason: "a price of an open position is too old" };
    if (l.lockedMm < l.cachedMm) return { amount: 0n, reason: "a position does not have its full maintenance margin locked" };
  }
  const q = r4.portfolio;
  const amount = min(q.capital, excess(min(MOST, q.capital + q.totalLockedMm), q.totalIm));
  return { amount, reason: amount === 0n ? "nothing is free above the initial margin" : null };
}
var claimable = (m, gain) => m.resolvedDen === 0n ? 0n : gain * m.resolvedNum / m.resolvedDen;
function marketActions(m, slot) {
  return {
    canStartWindDown: m.status === STATUS.ACTIVE && m.lastOracleSlot <= slot && m.maxStaleness < slot - m.lastOracleSlot,
    canResolve: m.status === STATUS.WINDDOWN && m.oiLong === 0n && m.oiShort === 0n && m.rawBasisLong === 0n && m.rawBasisShort === 0n && m.activeLegs === 0n,
    canClose: m.status === STATUS.RESOLVED && m.activeLegs === 0n && m.totalPosPnl === 0n && m.realizedPool === 0n && m.insurance === 0n && m.buffer === 0n && m.rewardAccrued === 0n
  };
}
function canClearPosition(m, leg) {
  if (m.status > STATUS.WINDDOWN || leg.side === SIDE.FLAT) return false;
  const side = sideOfMarket(m, leg.side);
  return leg.entryK === side.k && (m.status === STATUS.WINDDOWN || worth(side, leg.rawBasis) === 0n);
}

// client/risk.ts
var risk_exports = {};
__export(risk_exports, {
  CFG_SEED: () => CFG_SEED,
  EVT_FILL: () => EVT_FILL,
  EVT_ROUTE: () => EVT_ROUTE,
  MAX_OTHERS: () => MAX_OTHERS,
  MREC: () => MREC,
  NCAP_MAX: () => NCAP_MAX,
  NSCALE: () => NSCALE,
  PAD_DEFAULT: () => PAD_DEFAULT,
  PAD_MAX: () => PAD_MAX,
  PAD_MIN: () => PAD_MIN,
  RC_CFG_SIZE: () => RC_CFG_SIZE,
  RC_CFG_VERSION: () => RC_CFG_VERSION,
  RC_SEED: () => RC_SEED,
  REC_RENT: () => REC_RENT,
  REC_SEED: () => REC_SEED,
  REC_SIZE: () => REC_SIZE,
  RERR: () => RERR,
  U64_MAX: () => U64_MAX2,
  adlDust: () => adlDust,
  assertCfgBound: () => assertCfgBound,
  baseImr: () => baseImr,
  closeCap: () => closeCap,
  crank: () => crank,
  deriveRcPda: () => deriveRcPda,
  deriveRiskCfg: () => deriveRiskCfg,
  deriveTakerRec: () => deriveTakerRec,
  dynImr: () => dynImr,
  effCeil: () => effCeil,
  freshEq: () => freshEq,
  freshState: () => freshState,
  initRec: () => initRec,
  initRisk: () => initRisk,
  lpModel: () => lpModel,
  lpWithdraw: () => lpWithdraw,
  lpWithdrawLocked: () => lpWithdrawLocked,
  marginReq: () => marginReq,
  nCap: () => nCap,
  otherMarkets: () => otherMarkets,
  parseRiskCfg: () => parseRiskCfg,
  parseTakerRec: () => parseTakerRec,
  pickCanonicalCfg: () => pickCanonicalCfg,
  prepareCfg: () => prepareCfg,
  prepareCfgIxs: () => prepareCfgIxs,
  report: () => report,
  scaleU: () => scaleU,
  setDials: () => setDials,
  settledEq: () => settledEq,
  stressReq: () => stressReq,
  syncRec: () => syncRec,
  tieOk: () => tieOk,
  tierOf: () => tierOf,
  trade: () => trade2,
  utilFee: () => utilFee,
  wGateOk: () => wGateOk,
  wLive: () => wLive,
  wOf: () => wOf
});
import { PublicKey as PublicKey6, TransactionInstruction as TransactionInstruction4, SystemProgram as SystemProgram4 } from "@solana/web3.js";
var w3 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r3 = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var u642 = (b, o, v) => b.writeBigUInt64LE(v, o);
var RC_CFG_SIZE = 472;
var RC_CFG_VERSION = 7;
var RC_SEED = Buffer.from("plrc");
var REC_SEED = Buffer.from("plrt");
var CFG_SEED = Buffer.from("plrk");
var REC_SIZE = 80;
var MAX_OTHERS = 8;
var U64_MAX2 = (1n << 64n) - 1n;
var EVT_FILL = 152;
var EVT_ROUTE = 161;
var PAD_MAX = 5000n;
var PAD_MIN = 2000n;
var PAD_DEFAULT = 2000n;
var RERR = {
  progMismatch: 1020,
  bindMismatch: 1021,
  badPda: 1022,
  badParams: 1023,
  capacityFull: 1024,
  leverage: 1025,
  tooYoung: 1026,
  limitPrice: 1027,
  unauthorized: 1028,
  oiLock: 1029,
  birthMismatch: 1030,
  lpCapacity: 1031,
  recMismatch: 1032,
  lpLock: 1035,
  /** v8h (option B): LpWithdraw or a SetDials σ lowering while holder records are open (rcLong + rcShort > 0) on an ACTIVE market. docs/risk-spec-2.11.md "The LP lock while records are open" */
  recordsOpen: 1036,
  /** InitRisk (op 0) payer does not control the market's immutable rewardRecipient (directly, or through a Launcher MarketRecord that names it creator) */
  notAuthority: 1039
};
var MREC = { size: 272, magic: 1380797520, splitBump: 4, market: 40, creator: 72, splitSeed: Buffer.from("lspl") };
function deriveRiskCfg(program, market, creator) {
  return PublicKey6.findProgramAddressSync([CFG_SEED, market.toBuffer(), creator.toBuffer()], program);
}
function deriveRcPda(program, cfg) {
  return PublicKey6.findProgramAddressSync([RC_SEED, cfg.toBuffer()], program);
}
function deriveTakerRec(program, cfg, takerPortfolio) {
  return PublicKey6.findProgramAddressSync([REC_SEED, cfg.toBuffer(), takerPortfolio.toBuffer()], program);
}
function prepareCfg(program, a) {
  return new TransactionInstruction4({ programId: program, data: Buffer.from([8]), keys: [w3(deriveRiskCfg(program, a.market, a.creator)[0]), r3(a.market), r3(a.creator), r3(SystemProgram4.programId)] });
}
function prepareCfgIxs(program, a) {
  const step = prepareCfg(program, a);
  return [SystemProgram4.transfer({ fromPubkey: a.payer, toPubkey: step.keys[0].pubkey, lamports: a.lamports }), step, step];
}
function initRisk(program, a) {
  const d = Buffer.alloc(232);
  const x = a.dials;
  d.writeUInt8(0, 0);
  d.writeUInt8(a.bump, 1);
  d.writeUInt8(x.venueMode, 2);
  d.writeUInt8(x.attMaxTier, 3);
  u642(d, 8, x.lambdaBps);
  u642(d, 16, x.kinkBps);
  u642(d, 24, x.utilMaxBps);
  u642(d, 32, x.spreadBps);
  u642(d, 40, x.lLaunch);
  u642(d, 48, x.thr[0]);
  u642(d, 56, x.thr[1]);
  u642(d, 64, x.thr[2]);
  u642(d, 72, x.lev[0]);
  u642(d, 80, x.lev[1]);
  u642(d, 88, x.lev[2]);
  u642(d, 96, x.epochSlots);
  u642(d, 104, x.minAgeSlots);
  u642(d, 112, x.reportTtl);
  u642(d, 120, x.nFloorAtoms);
  x.riskAuth.toBuffer().copy(d, 128);
  x.lpAuth.toBuffer().copy(d, 160);
  x.riskKey.toBuffer().copy(d, 192);
  u642(d, 224, x.padBps ?? 0n);
  return new TransactionInstruction4({
    programId: program,
    data: d,
    keys: [
      w3(a.cfg),
      r3(a.payer, true),
      r3(a.percolator),
      r3(a.dex),
      r3(a.market),
      w3(a.lpPortfolio, true),
      r3(a.rcPda),
      ...a.launcherRecord ? [r3(a.launcherRecord)] : []
    ]
  });
}
function otherMarkets(market, marketId, held) {
  const o = held.filter((h) => !h.market.equals(market)).sort((a, b) => a.marketId < b.marketId ? -1 : a.marketId > b.marketId ? 1 : 0);
  if (o.length > MAX_OTHERS) throw new RangeError(`trade: ${o.length} other markets, at most ${MAX_OTHERS}`);
  if (o.some((h, i) => h.marketId === marketId || i > 0 && h.marketId === o[i - 1].marketId)) throw new Error("trade: two markets with one number: read the accounts again");
  return { others: o.map((h) => h.market), pos: o.filter((h) => h.marketId < marketId).length };
}
function trade2(program, a) {
  const { others, pos } = otherMarkets(a.market, a.marketId, a.held);
  const d = Buffer.alloc(24);
  d.writeUInt8(1, 0);
  d.writeUInt8(a.takerBuys ? 1 : 0, 1);
  d.writeUInt8(pos, 2);
  d.writeUInt8(a.flags ?? (a.reduceOnly ? 1 : 0), 3);
  u642(d, 8, a.qty);
  u642(d, 16, a.limitPx ?? 0n);
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction4({ programId: program, data: d, keys: [
    w3(a.cfg),
    r3(a.percolator),
    r3(a.dex),
    w3(a.market),
    w3(a.lpPortfolio),
    r3(a.rcPda),
    w3(a.takerPortfolio),
    w3(a.takerOwner, true),
    w3(rec),
    r3(SystemProgram4.programId),
    ...others.map((m) => w3(m))
  ] });
}
var cdivN = (a, b) => (a + b - 1n) / b;
var marginReq = (eff, mark, bps) => eff === 0n ? 0n : cdivN(cdivN(eff * mark, 1000000n) * bps, 10000n);
var adlDust = (eff, oi, raw) => raw === 0n || oi >= raw || eff === 0n ? 0n : (eff - 1n) / 2000000n + 1n;
var settledEq = (eq, loss, posPnl) => {
  const net = loss > posPnl ? loss - posPnl : 0n;
  return net >= eq ? 0n : eq - net;
};
function freshState(m, f, market) {
  const eq = f.capital + f.totalLockedMm;
  const l = f.legs.find((x) => x.market.equals(market) && x.sideName !== "flat" && x.rawBasis > 0n);
  if (!l) return { eq, debt: 0n };
  const k = l.sideName === "long" ? m.kLong : m.kShort;
  if (l.entryK <= k) return { eq, debt: 0n };
  const loss = cdivN(l.rawBasis * (l.entryK - k), 1000000n * 10000n);
  const net = loss > l.posPnl ? loss - l.posPnl : 0n;
  return { eq: settledEq(eq, loss, l.posPnl), debt: net > eq ? net - eq : 0n };
}
var freshEq = (m, f, market) => freshState(m, f, market).eq;
var effLeg = (m, f, market) => {
  const l = f.legs.find((x) => x.market.equals(market) && x.sideName !== "flat" && x.rawBasis > 0n);
  if (!l) return { long: false, eff: 0n, raw: 0n };
  const long = l.sideName === "long";
  return { long, raw: l.rawBasis, eff: effCeil(l.rawBasis, long ? m.oiLong : m.oiShort, long ? m.rawBasisLong : m.rawBasisShort) };
};
function stressReq(m, w4, sigma, l = w4) {
  if (w4 === 0n) return 0n;
  const up = cdivN(m.markPrice * sigma, 10000n), pS = m.markPrice + up;
  const notional = cdivN(w4 * pS, 1000000n);
  let imW = cdivN(notional * m.imBps, 10000n) + ((w4 - 1n) / 2000000n + 1n);
  if (imW < m.minMm) imW = m.minMm;
  return imW + cdivN(notional * m.tradeFeeBps, 10000n) + cdivN(l * up, 1000000n);
}
function lpModel(m, c, lp, market) {
  const s3 = effLeg(m, lp, market);
  const aL = effCeil(c.rcLong, m.oiLong, m.rawBasisLong), aS = effCeil(c.rcShort, m.oiShort, m.rawBasisShort);
  const wL = s3.long ? s3.eff + aL : aL >= s3.eff ? aL - s3.eff : 0n, wS = s3.long ? aS >= s3.eff ? aS - s3.eff : 0n : aS + s3.eff;
  const f = freshState(m, lp, market), W = wL > wS ? wL : wS, lL = wL + aL, lS = wS + aS, L = lL > lS ? lL : lS;
  const req = stressReq(m, W, c.padBps, L);
  return { long: s3.long, eff: s3.eff, wL, wS, W, L, eq: f.eq, debt: f.debt, req, ok: req <= f.eq, free: lp.capital };
}
function syncRec(program, a) {
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction4({ programId: program, data: Buffer.from([6]), keys: [w3(a.cfg), w3(rec), r3(a.takerPortfolio), r3(a.market)] });
}
function initRec(program, a) {
  const rec = a.takerRec ?? deriveTakerRec(program, a.cfg, a.takerPortfolio)[0];
  return new TransactionInstruction4({ programId: program, data: Buffer.from([7]), keys: [r3(a.cfg), w3(a.payer, true), r3(a.takerPortfolio), w3(rec), r3(SystemProgram4.programId)] });
}
var REC_RENT = 1447680n;
function parseTakerRec(b) {
  if (b.length !== REC_SIZE || b.readUInt32LE(0) !== 1414679632) throw new Error("not a TakerRec");
  return { bump: b.readUInt8(4), isLong: b.readUInt8(5) === 1, version: b.readUInt8(6), mag: b.readBigUInt64LE(8), cfg: new PublicKey6(b.subarray(16, 48)), portfolio: new PublicKey6(b.subarray(48, 80)) };
}
function crank(program, a) {
  return new TransactionInstruction4({ programId: program, data: Buffer.from([2]), keys: [w3(a.cfg), r3(a.market), r3(a.lpPortfolio)] });
}
function report(program, a) {
  const d = Buffer.alloc(32);
  d.writeUInt8(3, 0);
  u642(d, 8, a.lCapX100);
  u642(d, 16, a.nMultBps);
  u642(d, 24, a.attestedDepth);
  return new TransactionInstruction4({ programId: program, data: d, keys: [w3(a.cfg), r3(a.riskKey, true)] });
}
function setDials(program, a) {
  const d = Buffer.alloc(a.padBps !== void 0 ? 88 : 80);
  d.writeUInt8(4, 0);
  if (a.padBps !== void 0) u642(d, 80, a.padBps);
  u642(d, 8, a.lambdaBps);
  u642(d, 16, a.kinkBps);
  u642(d, 24, a.utilMaxBps);
  u642(d, 32, a.thr[0]);
  u642(d, 40, a.thr[1]);
  u642(d, 48, a.thr[2]);
  u642(d, 56, a.lev[0]);
  u642(d, 64, a.lev[1]);
  u642(d, 72, a.lev[2]);
  return new TransactionInstruction4({ programId: program, data: d, keys: [
    w3(a.cfg),
    r3(a.riskAuth, true),
    r3(a.market),
    ...a.lpPortfolio ? [r3(a.lpPortfolio)] : []
  ] });
}
function lpWithdraw(program, a) {
  const d = Buffer.alloc(16);
  d.writeUInt8(5, 0);
  u642(d, 8, a.amount);
  return new TransactionInstruction4({ programId: program, data: d, keys: [
    r3(a.cfg),
    r3(a.percolator),
    r3(a.dex),
    w3(a.lpPortfolio),
    r3(a.rcPda),
    r3(a.lpAuth, true),
    w3(a.destTok),
    r3(a.mint),
    w3(a.vault),
    r3(a.tokenProgram),
    r3(a.market)
  ] });
}
function lpWithdrawLocked(rcfg, mktStatus) {
  return (rcfg.readBigUInt64LE(440) !== 0n || rcfg.readBigUInt64LE(448) !== 0n) && mktStatus === 0;
}
function parseRiskCfg(b) {
  if (b.length !== RC_CFG_SIZE || b.readUInt32LE(0) !== 1129466960 || b.readUInt8(7) !== RC_CFG_VERSION) throw new Error("not a RiskCfg of this version");
  const pk2 = (o) => new PublicKey6(b.subarray(o, o + 32));
  const q = (o) => b.readBigUInt64LE(o);
  return {
    bump: b.readUInt8(4),
    venueMode: b.readUInt8(5),
    attMaxTier: b.readUInt8(6),
    version: b.readUInt8(7),
    percolator: pk2(8),
    dex: pk2(40),
    market: pk2(72),
    lpPortfolio: pk2(104),
    riskAuth: pk2(136),
    lpAuth: pk2(168),
    riskKey: pk2(200),
    marketId: q(232),
    lambdaBps: q(240),
    kinkBps: q(248),
    utilMaxBps: q(256),
    spreadBps: q(264),
    lLaunch: q(272),
    lTier: q(280),
    thr: [q(288), q(296), q(304)],
    lev: [q(312), q(320), q(328)],
    epochSlots: q(336),
    minAgeSlots: q(344),
    t0Slot: q(352),
    ceilX100: q(360),
    ceilSlot: q(368),
    bufferSeen: q(376),
    badDebtSlot: q(384),
    repLCap: q(392),
    repNMult: q(400),
    repDepth: q(408),
    repSlot: q(416),
    reportTtl: q(424),
    nFloorAtoms: q(432),
    rcLong: q(440),
    rcShort: q(448),
    lastTarget: q(456),
    padBps: q(464)
  };
}
var BPS = 10000n;
var cdiv = (a, b) => (a + b - 1n) / b;
var NCAP_MAX = 1000000000000000000n;
var NSCALE = 1000000000000000n;
var nCap = (c, lam, price) => {
  if (price === 0n || lam === 0n) return 0n;
  const l = lam < 100000n ? lam : 100000n;
  const v = c * l * 100n / price;
  return v < NCAP_MAX ? v : NCAP_MAX;
};
function scaleU(users, n) {
  const u = users < n ? users : n;
  if (n <= NSCALE) return [u, n];
  const s3 = n / NSCALE + 1n;
  return [u / s3, n / s3];
}
var effCeil = (rawB, oi, raw) => raw === 0n ? 0n : oi >= raw ? rawB : (rawB * oi + raw - 1n) / raw;
var closeCap = (rawB, oi, raw) => {
  if (raw === 0n || oi === 0n) return 0n;
  if (oi >= raw) return rawB < oi ? rawB : oi;
  const q = rawB * oi / raw;
  return q < oi ? q : oi;
};
var wLive = (m, lpLong, lpEff, rcL, rcS, rawRecords = true) => wOf(lpLong, lpEff, rawRecords ? effCeil(rcL, m.oiLong, m.rawBasisLong) : rcL, rawRecords ? effCeil(rcS, m.oiShort, m.rawBasisShort) : rcS);
var tieOk = (lam, im, fee) => lam <= 100000n && im <= BPS && fee <= BPS && lam * (im + fee) <= 100000000n;
var wOf = (lpLong, m, rcL, rcS) => {
  const s3 = lpLong ? m : -m;
  const x = s3 + rcL, y = rcS - s3;
  return x > y ? x : y;
};
var wGateOk = (wb, wa, n, active, handoff) => wa <= wb || !handoff && active && wa <= n;
function assertCfgBound(c, want) {
  if (!c.percolator.equals(want.percolator)) throw new Error(`RiskCfg bound to Core ${c.percolator.toBase58()}, expected ${want.percolator.toBase58()}`);
  if (want.dex && !c.dex.equals(want.dex)) throw new Error(`RiskCfg bound to dex ${c.dex.toBase58()}`);
  if (want.market && !c.market.equals(want.market)) throw new Error(`RiskCfg bound to market ${c.market.toBase58()}`);
}
function pickCanonicalCfg(cands, want) {
  const ok = [];
  for (const c of cands) {
    if (!c.owner.equals(want.rcProgram)) continue;
    let cfg;
    try {
      cfg = parseRiskCfg(c.data);
    } catch {
      continue;
    }
    try {
      assertCfgBound(cfg, want);
    } catch {
      continue;
    }
    ok.push({ key: c.key, cfg });
  }
  if (ok.length === 0) throw new Error(`no RiskCfg owned by the pinned RC ${want.rcProgram.toBase58()} for market ${want.market.toBase58()}`);
  if (ok.length > 1) throw new Error(`ambiguous: ${ok.length} RiskCfgs of the pinned RC for market ${want.market.toBase58()} (${ok.map((x) => x.key.toBase58()).join(", ")})`);
  return ok[0];
}
var baseImr = (engineImr, l) => {
  const x = cdiv(1000000n, l);
  return x < engineImr ? engineImr : x;
};
function dynImr(users0, n0, base, kink) {
  const [users, n] = scaleU(users0, n0);
  const lhs = users * BPS, rhs = kink * n;
  if (lhs <= rhs) return base;
  const v = base + cdiv((BPS - base) * (lhs - rhs), n * (BPS - kink));
  return v < BPS ? v : BPS;
}
function utilFee(users0, n0, kink, max2) {
  if (n0 === 0n || max2 === 0n) return 0n;
  const [users, n] = scaleU(users0, n0);
  const lhs = users * BPS, rhs = kink * n;
  if (lhs <= rhs) return 0n;
  const f = cdiv(max2 * (lhs - rhs), n * (BPS - kink));
  return f < max2 ? f : max2;
}
var tierOf = (d, t) => d === 0n ? 0 : d >= t[2] ? 3 : d >= t[1] ? 2 : d >= t[0] ? 1 : 0;

// e2e/rw/world.ts
var U = 1000000n;
var PRICE = 100n * U;
var LOADER = new PublicKey7("BPFLoaderUpgradeab1e11111111111111111111111");
var here = path.dirname(fileURLToPath(import.meta.url));
var elf = (env) => {
  const p = process.env[env];
  if (!p) throw new Error(`${env} is not set`);
  return fs.readFileSync(p);
};
var sha = (b) => crypto.createHash("sha256").update(b).digest("hex");
function features(net) {
  const f = new FeatureSet();
  for (const id of f.getActiveFeatures()) f.deactivate(id);
  for (const line of fs.readFileSync(path.join(here, `../../tools/live-svm/features/${net}.txt`), "utf8").split("\n")) {
    const id = line.trim().split(/\s+/)[0];
    if (id && !id.startsWith("#")) f.activate(new PublicKey7(id).toBytes(), 0n);
  }
  return f;
}
var World = class {
  svm;
  core = Keypair.generate().publicKey;
  rc = Keypair.generate().publicKey;
  payer = Keypair.generate();
  admin = Keypair.generate();
  mint = Keypair.generate().publicKey;
  dex;
  vault;
  markets = [];
  portfolios = [];
  conn;
  n = 0;
  constructor() {
    this.svm = LiteSVM.default().withFeatureSet(features(process.env.NET ?? "devnet")).withBuiltins().withLamports(10n ** 18n).withSysvars().withPrecompiles().withDefaultPrograms().withSigverify(true).withBlockhashCheck(true);
    this.addProgram(this.core, "CORE_SO");
    if (process.env.RISK_SO) this.addProgram(this.rc, "RISK_SO");
    this.slot(1000n);
    for (const k of [this.payer, this.admin]) this.sol(k.publicKey);
    const m = Buffer.alloc(82);
    m.writeUInt32LE(1, 0);
    this.admin.publicKey.toBuffer().copy(m, 4);
    m.writeBigUInt64LE(10n ** 17n, 36);
    m[44] = 6;
    m[45] = 1;
    this.put(this.mint, TOKEN_PROGRAM_ID3, m);
    const dex = Keypair.generate();
    this.dex = dex.publicKey;
    this.vault = deriveDexVault(this.core, this.dex)[0];
    this.must(createDexIxs(this.core, { dex: this.dex, payer: this.payer.publicKey, mint: this.mint, lamports: this.rent(DEX_SIZE) }), [dex]);
    this.conn = {
      getAccountInfo: async (k) => {
        const a = this.svm.getAccount(k.toBase58());
        return a.exists ? { data: Buffer.from(a.data), owner: new PublicKey7(a.programAddress), lamports: Number(a.lamports), executable: a.executable } : null;
      },
      getSlot: async () => Number(this.now())
    };
  }
  addProgram(id, env) {
    this.svm.addProgram(id.toBase58(), elf(env));
  }
  /** the loader's record of a program names `auth` as its upgrade authority */
  setUpgradeAuthority(id, auth) {
    const k = PublicKey7.findProgramAddressSync([id.toBuffer()], LOADER)[0], d = this.data(k);
    d[12] = 1;
    auth.toBuffer().copy(d, 13);
    this.put(k, LOADER, d);
  }
  // ---- machine ----
  now() {
    return this.svm.getClock().slot;
  }
  slot(s3) {
    const c = this.svm.getClock();
    c.slot = s3;
    c.unixTimestamp = 1800000000n + s3 * 2n / 5n;
    this.svm.setClock(c);
  }
  wait(n) {
    this.slot(this.now() + n);
  }
  sol(k, lamports = 100000000000n) {
    this.svm.airdrop(k.toBase58(), lamports);
  }
  rent(size) {
    return Number(this.svm.minimumBalanceForRentExemption(BigInt(size)));
  }
  put(k, owner, data, lamports = this.rent(data.length)) {
    this.svm.setAccount({ address: k.toBase58(), programAddress: owner.toBase58(), data: new Uint8Array(data), lamports: BigInt(lamports), executable: false, space: BigInt(data.length) });
  }
  has(k) {
    return this.svm.getAccount(k.toBase58()).exists;
  }
  data(k) {
    const a = this.svm.getAccount(k.toBase58());
    if (!a.exists) throw new Error(`no account ${k.toBase58()}`);
    return Buffer.from(a.data);
  }
  tokens(k) {
    return this.data(k).readBigUInt64LE(64);
  }
  tokenAccount(owner, amount = 0n, mint = this.mint) {
    const k = Keypair.generate().publicKey, d = Buffer.alloc(165);
    mint.toBuffer().copy(d, 0);
    owner.toBuffer().copy(d, 32);
    d.writeBigUInt64LE(amount, 64);
    d[108] = 1;
    this.put(k, TOKEN_PROGRAM_ID3, d);
    return k;
  }
  /** One transaction as a wallet sends it: compute limit first, legacy format. `payer` signs first. A key that an instruction wants as a
   *  signer but whose owner is not in `signers` is sent as a non-signer: then the program has to refuse it, not the network. */
  send(ixs, signers = [], payer = this.payer, dry = false) {
    this.svm.expireBlockhash();
    const have = new Map([payer, ...signers].map((k) => [k.publicKey.toBase58(), k])), wants = /* @__PURE__ */ new Set([payer.publicKey.toBase58()]);
    const fit = ixs.map((ix) => new TransactionInstruction5({ programId: ix.programId, data: ix.data, keys: ix.keys.map((k) => {
      const b = k.pubkey.toBase58(), s3 = k.isSigner && have.has(b);
      if (s3) wants.add(b);
      return { ...k, isSigner: s3 };
    }) }));
    const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 14e5 }), ...fit);
    tx.recentBlockhash = this.svm.latestBlockhash();
    tx.feePayer = payer.publicKey;
    tx.sign(...[...have].filter(([b]) => wants.has(b)).map(([, k]) => k));
    const bytes = tx.serialize({ requireAllSignatures: true, verifySignatures: true }).length;
    const wire = { messageBytes: tx.serializeMessage(), signatures: Object.fromEntries(tx.signatures.map((s3) => [s3.publicKey.toBase58(), new Uint8Array(s3.signature)])) };
    const r4 = dry ? this.svm.simulateTransaction(wire) : this.svm.sendTransaction(wire);
    const bad = "err" in r4 ? r4 : null, meta = bad || dry ? r4.meta() : r4, logs = meta.logs();
    const why = bad ? bad.toString() : "", m = logs.map((l) => /custom program error: 0x([0-9a-f]+)/i.exec(l)).find(Boolean);
    const perProgram = logs.flatMap((l) => {
      const x = /^Program (\w+) consumed (\d+) of/.exec(l);
      return x ? [{ program: x[1], cu: Number(x[2]) }] : [];
    });
    return { ok: !bad, code: bad && m ? parseInt(m[1], 16) : null, err: why, cu: Number(meta.computeUnitsConsumed()), bytes, logs, perProgram };
  }
  /** the same without effect */
  dry(ixs, signers = [], payer = this.payer) {
    return this.send(ixs, signers, payer, true);
  }
  must(ixs, signers = [], payer = this.payer) {
    const r4 = this.send(ixs, signers, payer);
    if (!r4.ok) throw new Error(`must land: ${r4.code} ${r4.err}
${r4.logs.slice(-12).join("\n")}`);
    return r4;
  }
  // ---- Core ----
  M(m) {
    return parseMarket(this.data(m.key));
  }
  P(k) {
    return parsePortfolio(this.data(k));
  }
  leg(k, m) {
    return this.P(k).legs.find((l) => l.market.equals(m.key) && l.side !== 0);
  }
  units(k, m) {
    const l = this.leg(k, m);
    return l ? l.sideName === "long" ? l.rawBasis : -l.rawBasis : 0n;
  }
  eq(k) {
    const p = this.P(k);
    return p.capital + p.totalLockedMm;
  }
  V() {
    return { dex: this.dex, mint: this.mint, vault: this.vault };
  }
  terms(o = {}) {
    return {
      imBps: 500n,
      mmBps: 250n,
      liqFeeBps: 25n,
      tradeFeeBps: 10n,
      maxMoveBps: 40n,
      maxOi: 10000000000000n,
      maxStaleness: 9000n,
      minMm: U,
      fundingCfg: 0n,
      maxFrontBps: 0n,
      rewardRecipient: this.admin.publicKey,
      insuranceAuth: this.admin.publicKey,
      bufferAuth: this.admin.publicKey,
      rentTo: this.admin.publicKey,
      ...o
    };
  }
  market(o = {}, price = PRICE) {
    const k = Keypair.generate();
    this.must(createMarketIxs(this.core, { dex: this.dex, payer: this.payer.publicKey, market: k.publicKey, mint: this.mint, oracleAuth: this.admin.publicKey, terms: this.terms(o), lamports: this.rent(MARKET_SIZE) }), [k]);
    const m = { key: k.publicKey, id: parseMarket(this.data(k.publicKey)).marketId };
    this.markets.push(m);
    this.wait(1n);
    this.tick(m, price);
    return m;
  }
  /** one oracle update; `funding` is paid by longs (side 0) or shorts (side 1) */
  tickR(m, price = this.M(m).markPrice, side = 0, funding = 0n) {
    return this.send([updateOracle(this.core, { market: m.key, oracle: this.admin.publicKey, price, side, funding })], [this.admin]);
  }
  tick(m, price) {
    const r4 = this.tickR(m, price);
    if (!r4.ok) throw new Error(`price ${price}: ${r4.code} ${r4.err}`);
  }
  /** the price walks to `goal` by the largest steps (every other slot: Core halves the step in consecutive slots); nobody is settled on the way */
  price(m, goal) {
    for (let i = 0; i < 2e3; i++) {
      const x = this.M(m);
      if (x.markPrice === goal) return;
      const most = x.markPrice * x.maxMoveBps / 10000n, d = goal > x.markPrice ? goal - x.markPrice : x.markPrice - goal, s3 = d < most ? d : most;
      if (s3 === 0n) throw new Error("the price cannot move");
      this.wait(2n);
      this.tick(m, goal > x.markPrice ? x.markPrice + s3 : x.markPrice - s3);
    }
    throw new Error("price: too far");
  }
  portfolioFor(owner) {
    const k = Keypair.generate();
    this.must(createPortfolioIxs(this.core, { dex: this.dex, portfolio: k.publicKey, owner: owner.publicKey, payer: this.payer.publicKey, lamports: this.rent(PORTFOLIO_SIZE) }), [k, owner]);
    this.portfolios.push(k.publicKey);
    return k.publicKey;
  }
  user(money, wallet = 0n) {
    const kp = Keypair.generate();
    this.sol(kp.publicKey);
    const tok = this.tokenAccount(kp.publicKey, money + wallet), pfl = this.portfolioFor(kp);
    if (money) this.deposit(pfl, money, { kp, tok });
    return { kp, key: kp.publicKey, tok, pfl };
  }
  depositIx(pfl, from, tok, amount) {
    return depositCollateral(this.core, { ...this.V(), portfolio: pfl, depositor: from.publicKey, sourceToken: tok, amount });
  }
  deposit(pfl, amount, from) {
    const kp = from?.kp ?? this.payer, tok = from?.tok ?? this.tokenAccount(kp.publicKey, amount);
    this.must([this.depositIx(pfl, kp, tok, amount)], [kp]);
  }
  fundPot(m, pot, amount) {
    const f = pot === "insurance" ? depositInsurance : depositBuffer;
    this.must([f(this.core, { ...this.V(), market: m.key, depositor: this.payer.publicKey, sourceToken: this.tokenAccount(this.payer.publicKey, amount), amount })]);
  }
  refreshIx(pfl) {
    return refreshPortfolio(this.core, { dex: this.dex, portfolio: pfl, markets: marketsOf(this.P(pfl)).map((x) => x.market) });
  }
  refresh(pfl) {
    return this.send([this.refreshIx(pfl)]);
  }
  liquidate(pfl) {
    return this.send([liquidatePortfolio(this.core, { dex: this.dex, portfolio: pfl, markets: marketsOf(this.P(pfl)).map((x) => x.market) })]);
  }
  /** a trade in Core between two users, without our program */
  p2p(m, buyer, seller, qty, price = 0n) {
    const ps = passedMarkets([this.P(buyer.pfl), this.P(seller.pfl)], [{ market: m.key, marketId: m.id }]);
    const fresh = [buyer, seller].filter((u) => this.P(u.pfl).legs.some((l) => !l.market.equals(m.key))).map((u) => this.refreshIx(u.pfl));
    return this.send([...fresh, trade(this.core, {
      dex: this.dex,
      buyerPortfolio: buyer.pfl,
      sellerPortfolio: seller.pfl,
      buyer: buyer.key,
      seller: seller.key,
      orders: ps.map((x) => ({ market: x.market, qty: x.market.equals(m.key) ? qty : 0n, price: x.market.equals(m.key) ? price : 0n }))
    })], [buyer.kp, seller.kp]);
  }
  withdraw(u, amount) {
    const p = this.P(u.pfl);
    return this.send([...p.legs.length ? [this.refreshIx(u.pfl)] : [], withdrawCollateral(this.core, { ...this.V(), portfolio: u.pfl, owner: u.key, destToken: u.tok, amount, markets: openMarketsOf(p).map((x) => x.market) })], [u.kp], u.kp);
  }
  /** the vault holds exactly what portfolios and markets say; an active market has as many longs as shorts */
  conserved() {
    let sum = 0n;
    for (const p of this.portfolios) if (this.has(p) && this.data(p).length === PORTFOLIO_SIZE) sum += this.eq(p);
    for (const m of this.markets) {
      if (!this.has(m.key) || this.data(m.key).length !== MARKET_SIZE) continue;
      const x = this.M(m);
      sum += x.realizedPool + x.insurance + x.buffer + x.rewardAccrued;
      if (x.status === 0 && x.oiLong !== x.oiShort) return `market ${m.id}: ${x.oiLong} long, ${x.oiShort} short`;
    }
    const v = this.tokens(this.vault);
    return v === sum ? null : `vault ${v}, records ${sum}`;
  }
  // ---- RiskController ----
  dials(p, o = {}) {
    return {
      lambdaBps: 10000n,
      kinkBps: 5000n,
      utilMaxBps: 100n,
      spreadBps: 20n,
      lLaunch: 1000n,
      thr: [5000n * U, 20000n * U, 100000n * U],
      lev: [1000n, 1500n, 2000n],
      epochSlots: 100n,
      minAgeSlots: 0n,
      reportTtl: 216000n,
      nFloorAtoms: 200n * U,
      venueMode: 0,
      attMaxTier: 1,
      ...p,
      ...o
    };
  }
  /** InitRisk without sending it: `[rent, prepare, prepare, LP account, InitRisk]`. `x` changes single accounts, for refusals. */
  initPool(m, o = {}, x = {}) {
    const payer = x.payer ?? this.admin, cfg = deriveRiskCfg(this.rc, m.key, payer.publicKey)[0], lp = Keypair.generate(), [riskAuth, lpAuth, riskKey] = [0, 0, 0].map(() => Keypair.generate()), [rcPda, bump] = deriveRcPda(this.rc, cfg);
    const ixs = [
      ...prepareCfgIxs(this.rc, { market: m.key, creator: payer.publicKey, payer: (x.payer ?? this.payer).publicKey, lamports: this.rent(RC_CFG_SIZE) }),
      createProgramAccount({ payer: (x.payer ?? this.payer).publicKey, account: lp.publicKey, programId: this.core, space: PORTFOLIO_SIZE, lamports: this.rent(PORTFOLIO_SIZE) }),
      initRisk(this.rc, {
        cfg,
        payer: payer.publicKey,
        percolator: this.core,
        dex: this.dex,
        market: m.key,
        lpPortfolio: lp.publicKey,
        rcPda: x.pda ?? rcPda,
        bump,
        dials: this.dials({ riskAuth: riskAuth.publicKey, lpAuth: x.lpAuth ?? lpAuth.publicKey, riskKey: riskKey.publicKey }, o),
        launcherRecord: x.record
      })
    ];
    const pool = { program: this.rc, cfg, percolator: this.core, dex: this.dex, market: m.key, lpPortfolio: lp.publicKey, rcPda, bump, riskAuth, lpAuth, riskKey, lpTok: this.tokenAccount(lpAuth.publicKey) };
    return { ixs, signers: [lp, payer], pool };
  }
  pool(m, lpMoney, o = {}) {
    const t = this.initPool(m, o);
    this.must(t.ixs, t.signers);
    this.portfolios.push(t.pool.lpPortfolio);
    if (lpMoney) this.deposit(t.pool.lpPortfolio, lpMoney);
    return t.pool;
  }
  cfg(p) {
    return parseRiskCfg(this.data(p.cfg));
  }
  recKey(p, u) {
    return deriveTakerRec(p.program, p.cfg, u.pfl)[0];
  }
  rec(p, u) {
    const k = this.recKey(p, u);
    return this.has(k) ? parseTakerRec(this.data(k)) : null;
  }
};
var pass = 0;
var failed = [];
function check(name, ok, detail = "") {
  if (ok) pass++;
  else failed.push(name);
  console.log(`${ok ? "ok  " : "FAIL"} ${name}${detail ? `: ${detail}` : ""}`);
}
function report2() {
  for (const e of ["CORE_SO", "RISK_SO", "LTV_SO", "RELAY_SO"]) if (process.env[e]) console.log(`${e} ${sha(fs.readFileSync(process.env[e]))}`);
  console.log(`${path.basename(process.argv[1])}: ${pass} ok, ${failed.length} failed (${process.env.NET ?? "devnet"} features)${failed.length ? `
  ${failed.join("\n  ")}` : ""}`);
  process.exit(failed.length || !pass ? 1 : 0);
}

// e2e/rw/risk-kit.ts
import { TOKEN_PROGRAM_ID as TOKEN_PROGRAM_ID4 } from "@solana/spl-token";

// client/risk-exit.ts
function orderIxs(a) {
  const held = marketsOf(a.taker), others = held.some((h) => !h.market.equals(a.market));
  return [
    ...others ? [refreshPortfolio(a.percolator, { dex: a.dex, portfolio: a.takerPortfolio, markets: held.map((h) => h.market) })] : [],
    trade2(a.program, {
      cfg: a.cfg,
      percolator: a.percolator,
      dex: a.dex,
      market: a.market,
      marketId: a.marketId,
      lpPortfolio: a.lpPortfolio,
      rcPda: a.rcPda,
      takerPortfolio: a.takerPortfolio,
      takerOwner: a.takerOwner,
      takerBuys: a.buys,
      qty: a.qty,
      limitPx: a.limitPx,
      reduceOnly: a.reduceOnly,
      held
    })
  ];
}

// e2e/rw/risk-kit.ts
var E = RERR;
var fx = (q) => {
  const s3 = q < 0n ? "-" : "", a = q < 0n ? -q : q;
  return `${s3}${a / 1000000n}${a % 1000000n ? "." + (a % 1000000n).toString().padStart(6, "0").replace(/0+$/, "") : ""}`;
};
function order(w4, p, m, u, buys, qty, o = {}) {
  const ixs = orderIxs({ ...p, market: m.key, marketId: m.id, taker: w4.P(u.pfl), takerPortfolio: u.pfl, takerOwner: u.key, buys, qty, limitPx: o.limitPx, reduceOnly: o.reduceOnly });
  o.edit?.(ixs[ixs.length - 1]);
  return ixs;
}
var go = (w4, p, m, u, buys, qty, o = {}) => w4.send(order(w4, p, m, u, buys, qty, o), o.signers ?? [u.kp], u.kp);
var closeAll = (w4, p, m, u, o = {}) => go(w4, p, m, u, w4.units(u.pfl, m) < 0n, U64_MAX2, { reduceOnly: true, ...o });
var sync = (w4, p, u) => w4.send([syncRec(p.program, { cfg: p.cfg, takerPortfolio: u.pfl, market: p.market })]);
var crank2 = (w4, p) => w4.send([crank(p.program, { cfg: p.cfg, market: p.market, lpPortfolio: p.lpPortfolio })]);
function lpWithdraw2(w4, p, amount, o = {}) {
  const auth = o.auth ?? p.lpAuth, ix = lpWithdraw(p.program, { ...p, lpAuth: auth.publicKey, destTok: p.lpTok, mint: w4.mint, vault: w4.vault, tokenProgram: TOKEN_PROGRAM_ID4, amount });
  o.edit?.(ix);
  return w4.send([...w4.P(p.lpPortfolio).legs.length ? [w4.refreshIx(p.lpPortfolio)] : [], ix], [auth]);
}
function state(w4, p, m) {
  const x = w4.M(m), f = w4.P(p.lpPortfolio), c = w4.cfg(p), lp = lpModel(x, c, f, m.key), N = nCap(lp.eq, c.lambdaBps, x.markPrice);
  return { x, f, c, lp, N, W: lp.W, C: lp.eq, uL: x.oiLong - (lp.long ? lp.eff : 0n), uS: x.oiShort - (lp.long ? 0n : lp.eff), mark: x.markPrice };
}
function sumsMatch(w4, p, users) {
  let l = 0n, s3 = 0n;
  for (const u of users) {
    const r4 = w4.rec(p, u);
    if (r4) {
      if (r4.isLong) l += r4.mag;
      else s3 += r4.mag;
    }
  }
  const c = w4.cfg(p);
  return c.rcLong === l && c.rcShort === s3 ? null : `cfg ${c.rcLong} / ${c.rcShort}, records ${l} / ${s3}`;
}
async function section(name, f) {
  const only = (process.env.ONLY ?? "").split(",").filter(Boolean);
  if (only.length && !only.includes(name)) return;
  try {
    await f();
  } catch (e) {
    check(`${name}.crash`, false, String(e?.stack ?? e).split("\n").slice(0, 6).join(" | "));
  }
}

// e2e/rw/risk-fuzz.ts
var seed = BigInt(process.env.SEED ?? 1);
var rnd = (n) => {
  seed = seed * 6364136223846793005n + 1442695040888963407n & (1n << 64n) - 1n;
  return Number((seed >> 33n) % BigInt(n));
};
var RUNS = Number(process.env.RUNS ?? 6);
var STEPS = Number(process.env.STEPS ?? 160);
await section("FUZZ", () => {
  let fills = 0, covered = 0, outside = 0, refusedN = 0, cuts = 0, liqs = 0, ticks = 0, ticksTried = 0, wiped = 0, hi = 100n * U, lo = 100n * U;
  const codes = {}, bad = [];
  for (let run = 0; run < RUNS; run++) {
    const w4 = new World(), m = w4.market({ tradeFeeBps: BigInt([0, 10][rnd(2)]), minMm: BigInt([1, 1e6][rnd(2)]), fundingCfg: rnd(2) ? core2_exports.fundingCfg(1000n) : 0n }), side = w4.market();
    const p = w4.pool(m, BigInt(2e3 + rnd(3e4)) * U, { utilMaxBps: 100n, lLaunch: 2000n, lev: [2000n, 2000n, 2000n], lambdaBps: BigInt([5e3, 1e4, 5e4][rnd(3)]) });
    if (rnd(2)) w4.fundPot(m, "buffer", BigInt(rnd(3e3) + 1) * U);
    const us = Array.from({ length: 5 }, () => w4.user(BigInt(50 + rnd(3e3)) * U));
    if (rnd(2)) w4.p2p(side, us[0], us[1], U);
    const q = () => {
      const k = rnd(10);
      return k === 0 ? 1n : k === 1 ? BigInt(rnd(50) + 1) : k < 6 ? BigInt(rnd(5e6) + 1) : BigInt(rnd(60) + 1) * U;
    };
    for (let i = 0; i < STEPS && bad.length < 5; i++) {
      const u = us[rnd(5)], k = rnd(100), before = state(w4, p, m), log = `run ${run} step ${i} op ${k}`;
      let r4 = null;
      if (k < 40) {
        r4 = go(w4, p, m, u, rnd(2) === 0, q());
        if (r4.ok) {
          fills++;
          const a = state(w4, p, m);
          if (a.W > before.W && a.W > a.N) bad.push(`${log}: W ${before.W} -> ${a.W} past N ${a.N}`);
        }
      } else if (k < 50) {
        if (w4.units(u.pfl, m) !== 0n) r4 = closeAll(w4, p, m, u);
      } else if (k < 60) {
        const v = us[rnd(5)];
        if (v !== u) r4 = w4.p2p(m, u, v, q());
      } else if (k < 80) {
        const x = w4.M(m);
        if (x.status === 0) {
          w4.wait(BigInt(rnd(200) + 1));
          const up = rnd(2) === 0, n = 1 + rnd(k < 70 ? 12 : 60);
          let got = 0;
          for (let j = 0; j < n; j++) {
            w4.wait(2n);
            const y2 = w4.M(m), st = y2.markPrice * BigInt(rnd(41)) / 10000n, dir = rnd(8) ? up : !up, f = x.fundingCfg !== 0n;
            if (w4.tickR(m, dir ? y2.markPrice + st : y2.markPrice - st, f && rnd(2) ? 1 : 0, f ? BigInt(rnd(5)) : 0n).ok) got++;
          }
          ticks += got;
          ticksTried += n;
          const y = w4.M(m);
          if (y.markPrice > hi) hi = y.markPrice;
          if (y.markPrice < lo) lo = y.markPrice;
          if (rnd(2)) {
            for (const v of us) if (w4.P(v.pfl).legs.length && w4.liquidate(v.pfl).ok) liqs++;
          }
        }
      } else if (k < 84) r4 = w4.refresh(u.pfl);
      else if (k < 87) r4 = w4.refresh(p.lpPortfolio);
      else if (k < 91) {
        r4 = w4.liquidate(us[rnd(5)].pfl);
        if (r4.ok) liqs++;
      } else if (k < 94) r4 = sync(w4, p, u);
      else if (k < 96) r4 = crank2(w4, p);
      else if (k < 98) r4 = lpWithdraw2(w4, p, BigInt(rnd(5e3) + 1) * U);
      else w4.deposit(rnd(2) ? p.lpPortfolio : u.pfl, BigInt(rnd(500) + 1) * U);
      if (r4 && !r4.ok) {
        refusedN++;
        const c = String(r4.code ?? r4.err.slice(0, 60));
        codes[c] = (codes[c] ?? 0) + 1;
        const gone = before.x.oiLong === 0n && before.x.rawBasisLong > 0n || before.x.oiShort === 0n && before.x.rawBasisShort > 0n;
        if (r4.code === null && gone && r4.err.includes("ArithmeticOverflow")) wiped++;
        else if (r4.code === null) bad.push(`${log}: machine error ${r4.err.slice(0, 200)}`);
      }
      if (rnd(12) === 0) {
        for (const v of [...us.map((y) => y.pfl), p.lpPortfolio]) if (w4.leg(v, m)) w4.send([w4.refreshIx(v), core2_exports.clearDeadLeg(w4.core, { market: m.key, portfolio: v })]);
      }
      const e = w4.conserved() ?? sumsMatch(w4, p, us);
      if (e) bad.push(`${log}: ${e}`);
      const s3 = state(w4, p, m);
      if (s3.x.oiLong < s3.x.rawBasisLong || s3.x.oiShort < s3.x.rawBasisShort) cuts++;
      if (s3.x.status !== 0) break;
      for (const h of us) {
        const n = w4.units(h.pfl, m), rec = w4.rec(p, h);
        if (n === 0n || !rec || rec.isLong !== n > 0n || rec.mag < (n < 0n ? -n : n)) continue;
        const worth2 = risk_exports.closeCap(n < 0n ? -n : n, n > 0n ? s3.x.oiLong : s3.x.oiShort, n > 0n ? s3.x.rawBasisLong : s3.x.rawBasisShort);
        if (worth2 === 0n) continue;
        const own = w4.dry([w4.refreshIx(h.pfl)]);
        if (!own.ok) continue;
        const t = w4.dry(order(w4, p, m, h, n < 0n, risk_exports.U64_MAX, { reduceOnly: true }), [h.kp], h.kp);
        if (t.ok) covered++;
        else if (s3.lp.ok) bad.push(`${log}: holder of ${fx(n)} cannot close (${t.code ?? t.err.slice(0, 80)}); LP ${fx(s3.lp.eff)} ${s3.lp.long ? "long" : "short"}, needs ${s3.lp.req} of ${s3.lp.eq}`);
        else {
          outside++;
          if (t.code !== 107 && t.code !== 108) bad.push(`${log}: outside the window, but ${t.code ?? t.err.slice(0, 80)}`);
        }
      }
    }
    if (bad.length) break;
  }
  check("FUZZ.invariants", bad.length === 0, bad.length ? bad.join("\n     ") : `${RUNS} runs, ${fills} fills, ${refusedN} refusals ${JSON.stringify(codes)}, ${liqs} liquidations, ${cuts} steps on a cut side, ${wiped} orders on a wiped-out side, ${ticks} of ${ticksTried} prices taken, from ${fx(lo)} to ${fx(hi)}`);
  check("FUZZ.reaches-what-it-is-for", RUNS < 6 || liqs > 0 && cuts > 0 && ticks * 10 > ticksTried * 9, `liquidations ${liqs}, cut ${cuts}, prices ${ticks}/${ticksTried}`);
  check("FUZZ.covered-closes", covered > 50, `${covered} full closes tried and possible, ${outside} refused outside the risk window`);
  void E;
});
report2();
