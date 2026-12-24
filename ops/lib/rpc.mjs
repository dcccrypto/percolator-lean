// Read-only JSON-RPC client with ordered failover (RB-6). Uses global fetch (node >= 20).
// URLs can carry API keys: they are NEVER printed; errors and logs show scheme://host only.
import { parseClock } from "./layout.mjs";

export const CLOCK_SYSVAR = "SysvarC1ock11111111111111111111111111111111";
export const redactUrl = (u) => { try { const x = new URL(u); return `${x.protocol}//${x.host}`; } catch { return "<invalid-url>"; } };

/** Methods this client is allowed to send. The monitor is read-only; anything else is a bug. */
export const READ_ONLY_METHODS = new Set(["getAccountInfo", "getMultipleAccounts", "getProgramAccounts", "getSlot", "getGenesisHash", "getBlockTime", "getHealth", "getVersion", "getLatestBlockhash", "getBalance", "getTokenAccountBalance", "simulateTransaction", "getTransaction", "getSignatureStatuses"]);

/** Methods whose answer is `{ context: { slot }, value }`: a read of chain state, the slot says how old it is. Every one of them is read through `RpcClient.read`
 *  and the monitor's per-pass context records the slot of each (ctx.rpc, monitor/ctx.mjs): the generic stale-read rule applies to every check by default. */
export const CONTEXT_METHODS = new Set(["getAccountInfo", "getMultipleAccounts", "getProgramAccounts", "getBalance", "getTokenAccountBalance", "getLatestBlockhash", "simulateTransaction", "getSignatureStatuses"]);
/** The explicit opt-out list of the stale-read rule: methods whose answer carries no slot BY NATURE. `read` refuses any method that is neither in CONTEXT_METHODS
 *  nor here, and every entry needs a written reason (test/structure.test.mjs fails on an entry without one). */
export const SLOTLESS_OPT_OUT = {
  getGenesisHash: "the identity of the cluster, not chain state: it has no slot and is compared with the pinned / manifest genesis on every pass",
  getHealth: "node liveness, not chain state; the monitor does not use it (allow-listed for operators' scripts)",
  getVersion: "node software version, not chain state; the monitor does not use it",
  getSlot: "a slot number itself, not an account read: the caller compares it; the monitor takes its slots from the Clock sysvar and from context.slot instead",
  getBlockTime: "the time of one finalised block: immutable once known; the monitor does not use it",
  getTransaction: "one past transaction (immutable once confirmed); the monitor does not use it",
};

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
    // an answer with neither result nor error (a proxy's own error body, an empty 200) is a FAILED read that is retried, never data: read as data it crashed the checks (`undefined.map`, soak 22 Dec 11:05Z)
    if (!j || j.result === undefined) throw new Error(`${method} @ ${redactUrl(url)}: answer without a result`);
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

  /** Raw JSON-RPC call: for WRITES (sendTransaction) and the slotless identity call (getGenesisHash). A READ of chain state goes through `read`
   *  (or a wrapper built on it) so that its slot and the endpoint that answered are known. */
  async call(method, params = []) {
    if (CONTEXT_METHODS.has(method)) throw new Error(`RPC ${method} is a read of chain state: use RpcClient.read (it returns the slot and the endpoint of the answer), not the raw call`);
    return (await this._call(method, params)).result;
  }
  async _call(method, params = []) {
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
          return { result, idx };
        } catch (e) {
          lastErr = new Error(`${method} @ ${redactUrl(url)}: ${e.message}`);
          if (e.wrongCluster) continue; // never fall back onto, retry or back off against an endpoint of another cluster
          if (!e.rpcError) this.verified.delete(idx); // transport failure: re-check the cluster when it comes back
          if (/HTTP 429|HTTP 5\d\d|timeout|minimum context slot/i.test(e.message) && this.backoffMs) await new Promise((r) => setTimeout(r, this.backoffMs * (round + 1)));
          if (e.rpcError && !/timeout|unavailable|rate|too many|429|node is behind|-32005|minimum context slot|-32016/i.test(e.message)) throw lastErr; // a real answer; do not fail over on a deterministic error
        }
      }
    }
    throw lastErr;
  }

  /** THE read method: every read of chain state goes through here. -> { value, slot, endpoint }
   *   value    the answer (for a context method `result.value`, e.g. the account list; a bare array for a getProgramAccounts answer without withContext)
   *   slot     BigInt context.slot of the node that answered, or null when the answer carries none (a proxy that drops it): null is "age unknown", never "fresh"
   *   endpoint scheme://host of the endpoint that served THIS call (after any failover): a pass can be served by two different nodes */
  async read(method, params = []) {
    const withCtx = CONTEXT_METHODS.has(method);
    if (!withCtx && !Object.hasOwn(SLOTLESS_OPT_OUT, method)) throw new Error(`RPC read ${method}: not a slot-carrying method and not on SLOTLESS_OPT_OUT (every read must say how old it is, or why it cannot)`);
    const { result, idx } = await this._call(method, params), endpoint = redactUrl(this.urls[idx]);
    if (!withCtx) return { value: result, slot: null, endpoint, slotless: true };
    if (result && typeof result === "object" && !Array.isArray(result) && "value" in result) {
      const sl = result.context?.slot;
      return { value: result.value, slot: sl === undefined || sl === null ? null : BigInt(sl), endpoint };
    }
    return { value: result, slot: null, endpoint };
  }
  async getAccount(key, { dataSlice, commitment = "confirmed" } = {}) {
    const r = await this.read("getAccountInfo", [key, { encoding: "base64", commitment, ...(dataSlice ? { dataSlice } : {}) }]);
    return { slot: r.slot, account: decodeAcct(r.value), endpoint: r.endpoint };
  }
  /** slot = the OLDEST slot over the pages (a list of more than 100 keys is read in pages that may be served by different nodes); null when any page has none */
  async getMultiple(keys, { dataSlice, commitment = "confirmed", minContextSlot } = {}) {
    const out = []; let slot, endpoint;
    for (let i = 0; i < keys.length; i += 100) {
      const r = await this.read("getMultipleAccounts", [keys.slice(i, i + 100), { encoding: "base64", commitment, ...(dataSlice ? { dataSlice } : {}), ...atLeast(minContextSlot) }]);
      if (slot === undefined || r.slot === null || (slot !== null && r.slot < slot)) { slot = r.slot; endpoint = r.endpoint; }
      out.push(...r.value.map(decodeAcct));
    }
    return { slot: slot === undefined ? 0n : slot, accounts: out, endpoint };
  }
  async getProgramAccounts(program, { dataSize, memcmp = [], dataSlice, commitment = "confirmed", minContextSlot } = {}) {
    const filters = [];
    if (dataSize !== undefined) filters.push({ dataSize });
    for (const m of memcmp) filters.push({ memcmp: { offset: m.offset, bytes: m.bytes, encoding: "base58" } });
    const r = await this.read("getProgramAccounts", [program, { encoding: "base64", commitment, withContext: true, filters, ...(dataSlice ? { dataSlice } : {}), ...atLeast(minContextSlot) }]);
    return { slot: r.slot, accounts: r.value.map((e) => ({ pubkey: e.pubkey, ...decodeAcct(e.account) })), endpoint: r.endpoint };
  }
  /** Cluster clock from the sysvar account: slot + unix time in one call (what on-chain freshness checks use). */
  async getClock() {
    const { slot, account, endpoint } = await this.getAccount(CLOCK_SYSVAR);
    if (!account) throw new Error("clock sysvar missing");
    const c = parseClock(account.data);
    return { rpcSlot: slot, slot: c.slot, unixTimestamp: c.unixTimestamp, endpoint };
  }
}

/** `minContextSlot` of a read: the node answers from that slot or later, or with an error (which is retried), never from before */
const atLeast = (slot) => (slot === null || slot === undefined ? {} : { minContextSlot: Number(slot) });

function decodeAcct(v) {
  if (!v) return null;
  return { data: Buffer.from(v.data[0], "base64"), owner: v.owner, lamports: BigInt(v.lamports), executable: !!v.executable };
}
