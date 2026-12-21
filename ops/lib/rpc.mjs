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
    // expectGenesis: every endpoint is asked for its genesis hash BEFORE its first use (and again after it failed), and an endpoint
    // on another cluster is never read from or written to. Failover can otherwise land on a different cluster mid-run.
    this.expectGenesis = opts.expectGenesis ?? null;
    // pinFirst (loopback urls, no genesis known): the FIRST endpoint's genesis becomes the pin; every other endpoint must match it, and a
    // genesis that is a well-known public cluster (opts.refuseGenesis: { hash: name }) is refused (a tunnel to mainnet is not a local validator).
    this.pinFirst = !!opts.pinFirst && !this.expectGenesis; this.refuseGenesis = opts.refuseGenesis ?? {}; this.pinned = null;
    this.verified = new Set();
    this.wrongCluster = new Map(); // url index -> { host, genesis, until }
    this.wrongClusterRecheckMs = opts.wrongClusterRecheckMs ?? 300_000;
    this.now = opts.now ?? (() => Date.now());
  }
  /** Endpoints currently known to serve another cluster than expectGenesis: [{ host, genesis }]. */
  wrongClusterEndpoints() { return [...this.wrongCluster.values()].map(({ host, genesis }) => ({ host, genesis })); }
  async _post(url, method, params) {
    const res = await this.fetch(url, {
      method: "POST", headers: { "content-type": "application/json" },
      // never follow a redirect: an endpoint that answers getGenesisHash itself and 307s everything else would send the rest of the run
      // (a signed sendTransaction included) to another host, past every genesis check. A redirect is a transport failure.
      redirect: "error",
      body: JSON.stringify({ jsonrpc: "2.0", id: ++this.id, method, params }), signal: AbortSignal.timeout(this.timeoutMs),
    });
    if (!res.ok) throw new Error(`HTTP ${res.status}`);
    const j = await res.json();
    if (j.error) { const e = new Error(`RPC error ${j.error.code}: ${String(j.error.message).slice(0, 200)}`); e.rpcError = true; throw e; }
    return j.result;
  }
  /** the genesis every endpoint must serve: the manifest / --cluster one, or (pinFirst) the first endpoint's */
  get expected() { return this.expectGenesis ?? this.pinned; }
  async _checkCluster(idx) {
    if ((!this.expectGenesis && !this.pinFirst) || this.verified.has(idx)) return;
    const bad = this.wrongCluster.get(idx);
    const wrong = (g, why) => { const e = new Error(why ?? `endpoint is on another cluster (genesis ${g}, expected ${this.expected})`); e.wrongCluster = true; return e; };
    if (bad && bad.until > this.now()) throw wrong(bad.genesis, bad.why);
    if (this.pinFirst && this.pinned === null && idx !== 0) { // the pin comes from the first endpoint only; without it nothing else can be told from another cluster
      throw wrong(null, "cannot verify this endpoint's cluster: the first endpoint's genesis hash is not known (it is down or refused), so a fallback could be any cluster");
    }
    this.stats.calls++;
    const g = await this._post(this.urls[idx], "getGenesisHash", []);
    if (this.pinFirst && this.pinned === null) {
      const pub = this.refuseGenesis[g];
      if (pub) { const why = `endpoint serves the ${pub} genesis hash but neither the manifest nor --cluster names it: refusing to read ${pub} through an unpinned loopback url (pass --cluster ${pub} if that is intended)`; this.wrongCluster.set(idx, { host: redactUrl(this.urls[idx]), genesis: g, why, until: this.now() + this.wrongClusterRecheckMs }); throw wrong(g, why); }
      this.pinned = g;
    }
    if (g !== this.expected) {
      this.wrongCluster.set(idx, { host: redactUrl(this.urls[idx]), genesis: g, until: this.now() + this.wrongClusterRecheckMs });
      throw wrong(g);
    }
    this.wrongCluster.delete(idx); this.verified.add(idx);
  }
  get activeHost() { return redactUrl(this.urls[this.active]); }

  async call(method, params = []) {
    if (!this.allow.has(method)) throw new Error(`RPC method ${method} is not on the allow-list of this client`);
    let lastErr;
    for (let round = 0; round <= this.retries; round++) {
      for (let k = 0; k < this.urls.length; k++) {
        const idx = (this.active + k) % this.urls.length, url = this.urls[idx];
        try {
          await this._checkCluster(idx);
          this.stats.calls++;
          const result = await this._post(url, method, params);
          if (idx !== this.active) { this.active = idx; this.stats.failovers++; }
          return result;
        } catch (e) {
          lastErr = new Error(`${method} @ ${redactUrl(url)}: ${e.message}`);
          if (e.wrongCluster) continue; // never fall back onto, retry or back off against an endpoint of another cluster
          if (!e.rpcError) this.verified.delete(idx); // transport failure: re-check the cluster when it comes back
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
