// A fake stack on the rewritten Core: account bytes built with the offsets of the vendored SDK (monitor/rewrite/vendor), served by FakeRpc.
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { b58decode, b58encode } from "../lib/base58.mjs";
import { findProgramAddress } from "../lib/pda.mjs";
import { normalizeManifest } from "../monitor/config.mjs";
import { runChecks } from "../monitor/check.mjs";
import { MAGIC, DEX_SIZE, MARKET_SIZE, PORTFOLIO_SIZE, PORTFOLIO_HEADER_SIZE, LEG_SIZE, PROPAMM_CTX_SIZE, K_ZERO, PREM_ZERO, SIDE, STATUS, DexOff, MktOff, PflOff, LegOff } from "../monitor/rewrite/vendor/constants.mjs";
import { FakeRpc, key, pythBytes, TOKEN_PROGRAM } from "./helpers.mjs";

export const CORE = key("rw-core"), RELAYP = key("rw-relay"), LAUNCHER = key("rw-launcher"), PROPAMM = key("rw-propamm"), MINT = key("rw-mint"), DEX = key("rw-dex");
export const GUARDIAN = key("rw-guardian"), LCFG = key("rw-launcher-cfg"), PYTH = key("rw-pyth-program"), LOADER = key("rw-loader");
export const VAULT = findProgramAddress([Buffer.from("dvlt"), b58decode(DEX)], CORE)[0];
export const PROGRAMS = { percolator: CORE, feed_relay: RELAYP, launcher: LAUNCHER, propamm: PROPAMM };
const sha = (b) => crypto.createHash("sha256").update(b).digest("hex");
export const elfOf = (name) => Buffer.from(`certified build of ${name} `.repeat(4));

const u64 = (b, o, v) => b.writeBigUInt64LE(BigInt(v), o);
const pk = (b, o, k) => b58decode(k).copy(b, o);

export function dexBytes({ vault = VAULT, mint = MINT, next = 4n } = {}) {
  const b = Buffer.alloc(DEX_SIZE); b.writeUInt32LE(MAGIC.DEX, 0); b.writeUInt8(6, DexOff.decimals); pk(b, DexOff.quoteMint, mint); pk(b, DexOff.vaultPda, vault); u64(b, DexOff.nextMarketId, next);
  return b;
}
export function tokenBytes({ amount, mint = MINT, owner = VAULT, state = 1 }) {
  const b = Buffer.alloc(165); pk(b, 0, mint); pk(b, 32, owner); u64(b, 64, amount); b.writeUInt8(state, 108); return b;
}
export function marketBytes(m) {
  const b = Buffer.alloc(MARKET_SIZE); b.writeUInt32LE(MAGIC.MARKET, 0); b.writeUInt8(m.status ?? STATUS.ACTIVE, MktOff.status);
  pk(b, MktOff.dex, m.dex ?? DEX); if (m.oracleAuth) pk(b, MktOff.oracleAuth, m.oracleAuth);
  const v = { marketId: m.id, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 5n, maxMoveBps: 6n, maxOi: 10n ** 12n, minMm: 1000n, maxStaleness: 600n, markPrice: 150_000_000n, premiumEwma: PREM_ZERO, kLong: K_ZERO, kShort: K_ZERO };
  for (const f of Object.keys(MktOff)) if (!["magic", "status", "maxFrontBps", "dex", "oracleAuth", "rewardRecipient", "insuranceAuth", "bufferAuth", "rentTo", "fundingCfg"].includes(f)) u64(b, MktOff[f], m[f] ?? v[f] ?? 0n);
  return b;
}
export function portfolioBytes({ dex = DEX, owner = key("rw-owner"), matcherCtx, capital = 0n, legs = [], totals } = {}) {
  const b = Buffer.alloc(PORTFOLIO_SIZE); b.writeUInt32LE(MAGIC.PORTFOLIO, 0); pk(b, PflOff.dex, dex); pk(b, PflOff.owner, owner); if (matcherCtx) pk(b, PflOff.matcherCtx, matcherCtx);
  let mm = 0n, im = 0n, lock = 0n;
  legs.forEach((l, i) => {
    const o = PORTFOLIO_HEADER_SIZE + i * LEG_SIZE;
    b.writeUInt8(1, o + LegOff.active); b.writeUInt8(l.side, o + LegOff.side); u64(b, o + LegOff.marketId, l.marketId); pk(b, o + LegOff.market, l.market);
    for (const f of ["rawBasis", "entryK", "posPnl", "cachedMm", "cachedIm", "lockedMm"]) u64(b, o + LegOff[f], l[f] ?? (f === "entryK" ? K_ZERO : 0n));
    mm += BigInt(l.cachedMm ?? 0n); im += BigInt(l.cachedIm ?? 0n); lock += BigInt(l.lockedMm ?? 0n);
  });
  const t = { capital, totalLockedMm: lock, totalMm: mm, totalIm: im, ...totals };
  for (const f of Object.keys(t)) u64(b, PflOff[f], t[f]);
  return b;
}
export function relayBytes({ market, source, halt = 0, mode = 1, version = 3, guardian = GUARDIAN, marketId = 1n, bump, percolator = CORE, maxSourceAge = 60n }) {
  const b = Buffer.alloc(352); b.writeUInt32LE(0x594c5246, 0); b[4] = version; b[5] = 1; b[6] = mode; b[7] = halt;
  pk(b, 8, percolator); pk(b, 72, source); pk(b, 104, PYTH); pk(b, 168, guardian); u64(b, 200, maxSourceAge); pk(b, 232, market); u64(b, 264, marketId); b[272] = bump;
  return b;
}
export function recordBytes({ market, cfg = LCFG, oracleClass = 1, marketId = 1n }) {
  const b = Buffer.alloc(272); b.writeUInt32LE(0x524d4c50, 0); b[6] = oracleClass; pk(b, 8, cfg); pk(b, 40, market); u64(b, 104, marketId); return b;
}
export function makerCtxBytes({ markets = [1n, 2n, 3n], paused = 0 } = {}) {
  const b = Buffer.alloc(PROPAMM_CTX_SIZE); b.writeUInt32LE(MAGIC.MRET, 0); b[200] = paused; b[201] = markets.length; markets.forEach((m, i) => u64(b, 208 + 8 * i, m)); return b;
}

/** an upgradeable program: Program account + ProgramData (45 B header, immutable) */
export function installProgram(rpc, id, elf, { slot = 5n, extra = 0 } = {}) {
  const pd = findProgramAddress([b58decode(id)], LOADER)[0];
  const p = Buffer.alloc(36); p.writeUInt32LE(2, 0); b58decode(pd).copy(p, 4);
  const h = Buffer.alloc(45); h.writeUInt32LE(3, 0); h.writeBigUInt64LE(slot, 4);
  rpc.set(id, p, LOADER, { executable: true }); rpc.set(pd, Buffer.concat([h, elf, Buffer.alloc(extra)]), LOADER);
  return pd;
}

export const P = { price: 150_000_000n, size: 1_000_000n, mm: 7_500_000n, im: 15_000_000n, capital: 20_000_000n };

/**
 * A healthy stack: `n` markets of our launcher (relay cfg, record, Pyth source); market 1 has one long (the trader) against one short (the maker).
 * The vault holds exactly what the accounts record, plus `surplus`. -> { rpc, cfg, ids, put }
 */
export function rewriteWorld({ n = 3, surplus = 0n, manifest = {} } = {}) {
  const rpc = new FakeRpc(); rpc.slot = 10_000n;
  const markets = [], feeds = {};
  const src = key("rw-pyth-BTC");
  rpc.set(src, pythBytes({ publishTime: rpc.ts - 5n, postedSlot: rpc.slot - 5n }), PYTH);
  feeds.BTC = { pda: src, owner: PYTH, feedId: "00".repeat(32) };
  for (let i = 1; i <= n; i++) {
    const market = key(`rw-market-${i}`), relay = key(`rw-relay-${i}`), record = key(`rw-record-${i}`);
    const [oracleAuth, bump] = findProgramAddress([Buffer.from("frly"), b58decode(relay)], RELAYP);
    markets.push({ market, relay, record, oracleAuth, bump, id: BigInt(i) });
    rpc.set(relay, relayBytes({ market, source: src, marketId: BigInt(i), bump }), RELAYP);
    rpc.set(record, recordBytes({ market, marketId: BigInt(i) }), LAUNCHER);
  }
  const money = { pool: 1_000n, insurance: 5_000_000n, buffer: 700n, fees: 300n };
  const marketState = markets.map((m, i) => ({
    id: m.id, oracleAuth: m.oracleAuth, lastOracleSlot: rpc.slot - 50n, realizedPool: money.pool, insurance: money.insurance, buffer: money.buffer, rewardAccrued: money.fees,
    ...(i === 0 ? { oiLong: P.size, oiShort: P.size, rawBasisLong: P.size, rawBasisShort: P.size, activeLegs: 2n } : {}),
  }));
  const trader = key("rw-trader"), maker = key("rw-maker"), ctx = key("rw-maker-ctx");
  const leg = (side, extra) => ({ side, marketId: 1n, market: markets[0].market, rawBasis: P.size, cachedMm: P.mm, cachedIm: P.im, lockedMm: P.mm, ...extra });
  const pf = { [trader]: { capital: P.capital, legs: [leg(SIDE.LONG)] }, [maker]: { capital: 100n * P.capital, matcherCtx: ctx, legs: [leg(SIDE.SHORT)] } };
  const put = {
    market: (i, over = {}) => { Object.assign(marketState[i], over); rpc.set(markets[i].market, marketBytes(marketState[i]), CORE); },
    relay: (i, over = {}) => rpc.set(markets[i].relay, relayBytes({ market: markets[i].market, source: src, marketId: markets[i].id, bump: markets[i].bump, ...over }), RELAYP),
    portfolio: (k, over = {}) => { Object.assign((pf[k] ??= { capital: 0n, legs: [] }), over); rpc.set(k, portfolioBytes(pf[k]), CORE); },
    vault: (amount, over = {}) => rpc.set(VAULT, tokenBytes({ amount, ...over }), TOKEN_PROGRAM),
    makerCtx: (over) => rpc.set(ctx, makerCtxBytes(over), PROPAMM),
    pyth: (ageSec) => rpc.set(src, pythBytes({ publishTime: rpc.ts - BigInt(ageSec), postedSlot: rpc.slot - 5n }), PYTH),
  };
  rpc.set(DEX, dexBytes(), CORE);
  marketState.forEach((_, i) => put.market(i));
  for (const k of Object.keys(pf)) put.portfolio(k);
  put.makerCtx();
  /** what the accounts record, added up by hand (not by the code under test) */
  const owed = () => BigInt(n) * (money.pool + money.insurance + money.buffer + money.fees) + Object.values(pf).reduce((a, p) => a + p.capital + p.legs.reduce((s, l) => s + l.lockedMm, 0n), 0n);
  put.vault(owed() + surplus);
  const programs = {};
  for (const [name, id] of Object.entries(PROGRAMS)) { const elf = elfOf(name); installProgram(rpc, id, elf); programs[name] = { id, sha256: sha(elf), len: elf.length, upgradeAuthority: null }; }
  const cfg = normalizeManifest({
    schema: "percolator-lean-stack/1", coreRules: "rewrite-v1", network: "test", genesisHash: "GENESIS", protocolOwner: GUARDIAN, dex: DEX,
    singletons: { dex: DEX, dexVault: VAULT, launcherCfg: LCFG }, programs, pythFeeds: feeds,
    markets: { BTC: { market: markets[0].market } }, maker: { portfolio: maker, ctx }, ...manifest,
  });
  return { rpc, cfg, ids: { markets, src, trader, maker, ctx, money }, put, owed };
}

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "mon-rw-"));
let files = 0;
/** what the rewrite-v1 keeper writes (src/cross-cluster/health-file.ts around Keeper.health()): one process, no per-role blocks */
export function healthFile(nowMs, { ageSec = 5, code = 0, mode = "live", reasons = [], markets } = {}) {
  const f = path.join(tmp, `health-${files++}.json`);
  fs.writeFileSync(f, JSON.stringify({ writtenAt: new Date(nowMs - ageSec * 1000).toISOString(), source: "lean-keeper", health: { code, reasons, rules: "rewrite-v1", mode, uptimeSec: 100, rounds: 50, roundsFailed: 0, markets } }));
  return f;
}

export const ALL = ["conservation", "freshness", "state", "integrity", "keeper"];
/** one full pass, as `check.mjs --once` runs it */
export async function pass(w, { state = {}, opts = {}, names = ALL } = {}) {
  const nowMs = Number(w.rpc.ts) * 1000;
  const rep = await runChecks({ rpc: w.rpc, cfg: w.cfg, state, names, opts: { nowMs, now: nowMs, retrySleepMs: 0, keeperHealthFiles: [healthFile(nowMs)], ...opts } });
  const bad = rep.results.filter((r) => r.severity !== "OK");
  return { rep, state, bad, codes: bad.map((r) => `${r.severity}:${r.code}`), of: (code) => rep.results.filter((r) => r.code === code) };
}
export { b58encode };
