// Read-only JSON-RPC client with ordered failover (RB-6). Uses global fetch (node >= 20).
// URLs can carry API keys: they are NEVER printed; errors and logs show scheme://host only.
import { parseClock } from "./layout.mjs";

export const CLOCK_SYSVAR = "SysvarC1ock11111111111111111111111111111111";
export const redactUrl = (u) => { try { const x = new URL(u); return `${x.protocol}//${x.host}`; } catch { return "<invalid-url>"; } };

/** Methods this client is allowed to send. The monitor is read-only; anything else is a bug. */
export const READ_ONLY_METHODS = new Set(["getAccountInfo", "getMultipleAccounts", "getProgramAccounts", "getSlot", "getGenesisHash", "getBlockTime", "getHealth", "getVersion", "getLatestBlockhash", "getBalance", "getTokenAccountBalance", "simulateTransaction", "getTransaction", "getSignatureStatuses"]);

export class RpcClient {
  /** urls: ordered list (primary first). opts.fetch lets tests inject a fake transport. */
  constructor(urls, opts = {}) {
    this.urls = (Array.isArray(urls) ? urls : [urls]).filter(Boolean);
    if (!this.urls.length) throw new Error("no RPC url given");
    this.fetch = opts.fetch ?? globalThis.fetch;
    this.allow = opts.allow ?? READ_ONLY_METHODS;
    this.timeoutMs = opts.timeoutMs ?? 20_000;
    this.retries = opts.retries ?? 2;
    this.backoffMs = opts.backoffMs ?? 800;
    this.stats = { calls: 0, failovers: 0 };
    this.active = 0;
    this.id = 0;
  }
  get activeHost() { return redactUrl(this.urls[this.active]); }

  async call(method, params = []) {
    if (!this.allow.has(method)) throw new Error(`RPC method ${method} is not on the allow-list of this client`);
    let lastErr;
    for (let round = 0; round <= this.retries; round++) {
      for (let k = 0; k < this.urls.length; k++) {
        const idx = (this.active + k) % this.urls.length, url = this.urls[idx];
        try {
          this.stats.calls++;
          const res = await this.fetch(url, {
            method: "POST", headers: { "content-type": "application/json" },
            body: JSON.stringify({ jsonrpc: "2.0", id: ++this.id, method, params }), signal: AbortSignal.timeout(this.timeoutMs),
          });
          if (!res.ok) throw new Error(`HTTP ${res.status}`);
          const j = await res.json();
          if (j.error) { const e = new Error(`RPC error ${j.error.code}: ${String(j.error.message).slice(0, 200)}`); e.rpcError = true; throw e; }
          if (idx !== this.active) { this.active = idx; this.stats.failovers++; }
          return j.result;
        } catch (e) {
          lastErr = new Error(`${method} @ ${redactUrl(url)}: ${e.message}`);
          if (/HTTP 429|HTTP 5\d\d|timeout/i.test(e.message) && this.backoffMs) await new Promise((r) => setTimeout(r, this.backoffMs * (round + 1)));
          if (e.rpcError && !/timeout|unavailable|rate|too many|429|node is behind|-32005/i.test(e.message)) throw lastErr; // a real answer; do not fail over on a deterministic error
        }
      }
    }
    throw lastErr;
  }

  async getAccount(key, { dataSlice, commitment = "confirmed" } = {}) {
    const r = await this.call("getAccountInfo", [key, { encoding: "base64", commitment, ...(dataSlice ? { dataSlice } : {}) }]);
    return { slot: BigInt(r.context.slot), account: decodeAcct(r.value) };
  }
  async getMultiple(keys, { dataSlice, commitment = "confirmed" } = {}) {
    const out = []; let slot = 0n;
    for (let i = 0; i < keys.length; i += 100) {
      const r = await this.call("getMultipleAccounts", [keys.slice(i, i + 100), { encoding: "base64", commitment, ...(dataSlice ? { dataSlice } : {}) }]);
      slot = BigInt(r.context.slot);
      out.push(...r.value.map(decodeAcct));
    }
    return { slot, accounts: out };
  }
  async getProgramAccounts(program, { dataSize, memcmp = [], dataSlice, commitment = "confirmed" } = {}) {
    const filters = [];
    if (dataSize !== undefined) filters.push({ dataSize });
    for (const m of memcmp) filters.push({ memcmp: { offset: m.offset, bytes: m.bytes, encoding: "base58" } });
    const r = await this.call("getProgramAccounts", [program, { encoding: "base64", commitment, withContext: true, filters, ...(dataSlice ? { dataSlice } : {}) }]);
    const list = Array.isArray(r) ? r : r.value, slot = Array.isArray(r) ? null : BigInt(r.context.slot);
    return { slot, accounts: list.map((e) => ({ pubkey: e.pubkey, ...decodeAcct(e.account) })) };
  }
  /** Cluster clock from the sysvar account: slot + unix time in one call (what on-chain freshness checks use). */
  async getClock() {
    const { slot, account } = await this.getAccount(CLOCK_SYSVAR);
    if (!account) throw new Error("clock sysvar missing");
    const c = parseClock(account.data);
    return { rpcSlot: slot, slot: c.slot, unixTimestamp: c.unixTimestamp };
  }
}

function decodeAcct(v) {
  if (!v) return null;
  return { data: Buffer.from(v.data[0], "base64"), owner: v.owner, lamports: BigInt(v.lamports), executable: !!v.executable };
}
