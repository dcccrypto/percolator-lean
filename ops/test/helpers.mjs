// Fake chain for unit tests: raw account bytes built with the same offsets as lib/layout.mjs, served through the RpcClient surface
// the checks use (getAccount / getMultiple / getProgramAccounts / getClock / call).
import crypto from "node:crypto";
import { b58encode } from "../lib/base58.mjs";
import { DexOff, MktOff, PflOff, LegOff, RelayOff, PythOff, PYTH_DISC, MAGIC, DEX_SIZE, MARKET_SIZE, PORTFOLIO_SIZE, RELAY_CFG_SIZE } from "../lib/layout.mjs";
import { CLOCK_SYSVAR } from "../lib/rpc.mjs";
import { normalizeManifest, DEFAULTS } from "../monitor/config.mjs";
import { createProgramAddress, findProgramAddress } from "../lib/pda.mjs";
import { TOKEN_PROGRAM } from "../lib/layout.mjs";
export { TOKEN_PROGRAM };

export const key = (seed) => b58encode(crypto.createHash("sha256").update(`k:${seed}`).digest());
export const kb = (k) => { const x = Buffer.alloc(32); Buffer.from(crypto.createHash("sha256").update(`k:${k}`).digest()).copy(x); return x; };

export const CORE = key("core"), RELAYP = key("relay"), MINT = key("mint"), DEX = key("dex"), GUARDIAN = key("guardian");
// the vault is the real PDA ["dvlt", dex] of the Core program, as on chain (the monitor checks it)
export const VAULT = findProgramAddress([Buffer.from("dvlt"), b58decode(DEX)], CORE)[0];

export function dexBytes({ V, C = 0n, I = 0n, R = 0n, F = 0n, B = 0n, vault = VAULT, mint = MINT } = {}) {
  const b = Buffer.alloc(DEX_SIZE); b.writeUInt32LE(MAGIC.DEX, 0);
  kb("mint").copy(b, DexOff.quoteMint); b58decode(vault).copy(b, DexOff.vaultPda);
  for (const [o, v] of [[DexOff.vaultBalance, V ?? (C + I + R + F + B)], [DexOff.totalCapital, C], [DexOff.totalInsurance, I], [DexOff.totalResidual, R], [DexOff.totalRewards, F], [DexOff.totalBuffer, B]]) b.writeBigUInt64LE(BigInt(v), o);
  return b;
}
export function marketBytes({ id = 1n, status = 0, dex = DEX, oracleAuth = null, lastOracleSlot = 1000n, maxStaleness = 600n, insurance = 0n, realizedPool = 0n, rewardAccrued = 0n, buffer = 0n, oiLong = 0n, oiShort = 0n, maxOi = 10n ** 12n, rawBasisLong, rawBasisShort, insFronted = 0n, cumFronted = 0n, cumRepaid = 0n, adlLong = 0n, adlShort = 0n } = {}) {
  const b = Buffer.alloc(MARKET_SIZE); b.writeUInt32LE(MAGIC.MARKET, 0); b.writeUInt8(status, MktOff.status);
  b.writeBigUInt64LE(BigInt(id), MktOff.marketId); kb("dex").copy(b, MktOff.dex); if (oracleAuth) b58decode(oracleAuth).copy(b, MktOff.oracleAuth);
  const set = { lastOracleSlot, maxStaleness, insurance, realizedPool, rewardAccrued, buffer, oiLong, oiShort, maxOi, rawBasisLong: rawBasisLong ?? oiLong, rawBasisShort: rawBasisShort ?? oiShort, insFronted, cumFronted, cumRepaid, adlLong, adlShort, markPrice: 150_000_000n };
  for (const [f, v] of Object.entries(set)) b.writeBigUInt64LE(BigInt(v), MktOff[f]);
  return b;
}
export function portfolioBytes({ capital = 0n, locked = 0n, legs = [] } = {}) {
  const b = Buffer.alloc(PORTFOLIO_SIZE); b.writeUInt32LE(MAGIC.PORTFOLIO, 0); kb("dex").copy(b, PflOff.dex);
  b.writeBigUInt64LE(BigInt(capital), PflOff.capital); b.writeBigUInt64LE(BigInt(locked), PflOff.totalLockedMm);
  let mm = 0n, im = 0n, lk = 0n;
  legs.forEach((l, i) => { const o = PflOff.headerSize + i * PflOff.legStride; b.writeUInt8(1, o + LegOff.active); b.writeBigUInt64LE(BigInt(l.mm), o + LegOff.cachedMm); b.writeBigUInt64LE(BigInt(l.im), o + LegOff.cachedIm); b.writeBigUInt64LE(BigInt(l.locked), o + LegOff.lockedMm); mm += BigInt(l.mm); im += BigInt(l.im); lk += BigInt(l.locked); });
  b.writeBigUInt64LE(mm, PflOff.totalMm); b.writeBigUInt64LE(im, PflOff.totalIm); if (legs.length) b.writeBigUInt64LE(lk, PflOff.totalLockedMm);
  return b;
}
export function relayBytes({ market, source, halt = 0, maxSourceAge = 60n, guardian = GUARDIAN, marketId = 1n, pdaBump = 254 } = {}) {
  const b = Buffer.alloc(RELAY_CFG_SIZE); b.writeUInt32LE(MAGIC.RELAY_CFG, 0); b.writeUInt8(3, RelayOff.version); b.writeUInt8(1, RelayOff.sourceType); b.writeUInt8(1, RelayOff.mode); b.writeUInt8(halt, RelayOff.halt);
  Buffer.from(require58(source)).copy(b, RelayOff.sourceAccount); Buffer.from(require58(market)).copy(b, RelayOff.market); Buffer.from(require58(guardian)).copy(b, RelayOff.guardian);
  b.writeBigUInt64LE(BigInt(maxSourceAge), RelayOff.maxSourceAge); b.writeBigUInt64LE(BigInt(marketId), RelayOff.marketId); b.writeUInt8(pdaBump, RelayOff.pdaBump);
  return b;
}
import { b58decode } from "../lib/base58.mjs";
const require58 = (s) => b58decode(s);
export function pythBytes({ publishTime, postedSlot = 0n, verLevel = 1 }) {
  const b = Buffer.alloc(134); b.writeBigUInt64LE(PYTH_DISC, 0); b.writeUInt8(verLevel, PythOff.verLevel); b.writeBigInt64LE(150_000_000n, PythOff.price); b.writeBigInt64LE(BigInt(publishTime), PythOff.publishTime); b.writeBigUInt64LE(BigInt(postedSlot), PythOff.postedSlot);
  return b;
}
export function tokenBytes({ amount, mint = MINT, state = 1 }) {
  const b = Buffer.alloc(165); b58decode(mint).copy(b, 0); b.writeBigUInt64LE(BigInt(amount), 64); b.writeUInt8(state, 108); return b;
}
export function clockBytes(slot, ts) { const b = Buffer.alloc(40); b.writeBigUInt64LE(BigInt(slot), 0); b.writeBigInt64LE(BigInt(ts), 32); return b; }

/** In-memory chain. accounts: Map key -> {data, owner, lamports, executable}. */
export class FakeRpc {
  constructor() { this.accts = new Map(); this.slot = 2000n; this.ts = BigInt(Math.floor(Date.now() / 1000)); this.stats = { calls: 0, failovers: 0 }; this.activeHost = "https://fake"; this.balances = new Map(); this.genesis = "GENESIS"; this.down = false; this.log = []; }
  set(k, data, owner, extra = {}) { this.accts.set(k, { data: Buffer.from(data), owner, lamports: 1_000_000n, executable: false, ...extra }); return this; }
  del(k) { this.accts.delete(k); }
  tick(slots = 0n) { this.slot += BigInt(slots); this.ts += BigInt(slots) / 2n; }
  _need() { this.stats.calls++; if (this.down) throw new Error("fake rpc down"); }
  async getAccount(k, { dataSlice } = {}) { this._need(); this.log.push(["getAccount", k]); if (k === CLOCK_SYSVAR) return { slot: this.slot, account: { data: clockBytes(this.slot, this.ts), owner: "Sysvar", lamports: 1n, executable: false } }; return { slot: this.slot, account: this._get(k, dataSlice) }; }
  _get(k, ds) { const a = this.accts.get(k); if (!a) return null; return ds ? { ...a, data: a.data.subarray(ds.offset, ds.offset + ds.length) } : a; }
  async getMultiple(keys, { dataSlice } = {}) { this._need(); this.log.push(["getMultiple", keys.length]); return { slot: this.slot, accounts: keys.map((k) => this._get(k, dataSlice)) }; }
  async getProgramAccounts(program, { dataSize, memcmp = [] } = {}) {
    this._need(); this.log.push(["gpa", program, dataSize]);
    const accounts = [];
    for (const [k, a] of this.accts) {
      if (a.owner !== program) continue; if (dataSize !== undefined && a.data.length !== dataSize) continue;
      if (!memcmp.every((m) => b58decode(m.bytes).equals(a.data.subarray(m.offset, m.offset + b58decode(m.bytes).length)))) continue;
      accounts.push({ pubkey: k, ...a });
    }
    return { slot: this.slot, accounts };
  }
  async getClock() { this._need(); return { rpcSlot: this.slot, slot: this.slot, unixTimestamp: this.ts }; }
  async read(method, params) {
    this._need();
    if (method === "getBalance") return { value: Number(this.balances.get(params[0]) ?? 0n), slot: this.slot, endpoint: this.activeHost };
    if (method === "getGenesisHash") return { value: this.genesis, slot: null, endpoint: this.activeHost, slotless: true };
    const r = await this.call(method, params); // tests stub `call` for simulateTransaction / getSignatureStatuses / ...
    return { value: r && typeof r === "object" && "value" in r ? r.value : r, slot: this.slot, endpoint: this.activeHost };
  }
  async call(method, params) {
    this._need();
    if (method === "getBalance") return { value: Number(this.balances.get(params[0]) ?? 0n) };
    if (method === "getGenesisHash") return this.genesis;
    throw new Error(`fake rpc: ${method} not implemented`);
  }
}

/** A healthy one-dex stack: 2 markets, 3 portfolios, vault matching, a relay on market 1, all programs. Returns {rpc, cfg, ids}. */
export function healthyStack(over = {}) {
  const rpc = new FakeRpc();
  // totals: portfolios capital+locked = C; markets give I R F B
  const pf = [{ capital: 700n, locked: 100n }, { capital: 300n, locked: 0n }, { capital: 50n, locked: 0n }];
  const C = 1150n, I = 30n, R = 7n, F = 5n, B = 8n, V = C + I + R + F + B;
  rpc.set(DEX, dexBytes({ C, I, R, F, B }), CORE);
  rpc.set(VAULT, tokenBytes({ amount: V + (over.surplus ?? 0n) }), TOKEN_PROGRAM);
  const M1 = key("m1"), M2 = key("m2");
  const RELAY = key("relay-cfg-1");
  const relayPda = createProgramAddress([Buffer.from("frly"), b58decode(RELAY), Buffer.from([254])], RELAYP);
  rpc.set(M1, marketBytes({ id: 1n, oracleAuth: relayPda, lastOracleSlot: rpc.slot - 50n, maxStaleness: 600n, insurance: 20n, realizedPool: 4n, rewardAccrued: 3n, buffer: 5n, oiLong: 100n, oiShort: 100n }), CORE);
  rpc.set(M2, marketBytes({ id: 2n, lastOracleSlot: rpc.slot - 20n, maxStaleness: 600n, insurance: 10n, realizedPool: 3n, rewardAccrued: 2n, buffer: 3n, oiLong: 50n, oiShort: 50n }), CORE);
  pf.forEach((p, i) => rpc.set(key(`pf${i}`), portfolioBytes({ capital: p.capital, locked: p.locked, legs: p.locked ? [{ mm: 10, im: 20, locked: p.locked }] : [] }), CORE));
  const SRC = key("pyth-src");
  rpc.set(SRC, pythBytes({ publishTime: rpc.ts - 5n, postedSlot: rpc.slot - 5n }), "PythRecv");
  rpc.set(RELAY, relayBytes({ market: M1, source: SRC }), RELAYP);
  return { rpc, ids: { M1, M2, SRC, RELAY, V, C, I, R, F, B } };
}

export function manifestFor(extra = {}) {
  return normalizeManifest({
    schema: "percolator-lean-stack/1", network: "test", genesisHash: "GENESIS", protocolOwner: GUARDIAN, dex: DEX,
    programs: { percolator: { id: CORE, sha256: "0".repeat(64), len: 10, upgradeAuthority: null }, feed_relay: { id: RELAYP, sha256: "1".repeat(64), len: 10, upgradeAuthority: null } },
    pythFeeds: {}, ...extra,
  });
}
export const th = (o = {}) => ({ ...DEFAULTS, ...o });

/** A `fetch` for RpcClient that answers JSON-RPC from FakeRpc worlds, the way a node does (context.slot, dataSlice, filters).
 *  pick(host, method, params, n) -> { rpc: FakeRpc, bare?: true (getProgramAccounts without context) } | { status: 429 } (a transport failure) */
export function rpcFetch(pick, log = []) {
  const enc = (a) => (a ? { data: [a.data.toString("base64"), "base64"], owner: a.owner, lamports: Number(a.lamports), executable: a.executable } : null);
  let n = 0;
  return async (url, init) => {
    const { id, method, params } = JSON.parse(init.body), host = new URL(String(url)).host; n++; log.push({ host, method });
    const w = pick(host, method, params, n);
    if (w.status) return new Response("{}", { status: w.status });
    const rpc = w.rpc, context = { slot: Number(rpc.slot) }; let result;
    if (method === "getGenesisHash") result = rpc.genesis;
    else if (method === "getAccountInfo") { const { account } = await rpc.getAccount(params[0], { dataSlice: params[1]?.dataSlice }); result = { context, value: enc(account) }; }
    else if (method === "getMultipleAccounts") { const { accounts } = await rpc.getMultiple(params[0], { dataSlice: params[1]?.dataSlice }); result = { context, value: accounts.map(enc) }; }
    else if (method === "getProgramAccounts") {
      const f = params[1].filters ?? [], dataSize = f.find((x) => x.dataSize !== undefined)?.dataSize, memcmp = f.filter((x) => x.memcmp).map((x) => ({ offset: x.memcmp.offset, bytes: x.memcmp.bytes }));
      const { accounts } = await rpc.getProgramAccounts(params[0], { dataSize, memcmp }), value = accounts.map((a) => ({ pubkey: a.pubkey, account: enc(a) }));
      result = w.bare ? value : { context, value };
    } else if (method === "getBalance") result = { context, value: Number(rpc.balances.get(params[0]) ?? 0n) };
    else return new Response(JSON.stringify({ jsonrpc: "2.0", id, error: { code: -32601, message: `rpcFetch: ${method} not implemented` } }), { status: 200 });
    return new Response(JSON.stringify({ jsonrpc: "2.0", id, result }), { status: 200 });
  };
}
