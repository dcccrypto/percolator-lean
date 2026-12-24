// Per-pass context: memoised chain reads shared by the checks, so one pass costs a fixed number of RPC calls.
import { b58encode } from "../lib/base58.mjs";
import { MARKET_SIZE, PORTFOLIO_SIZE, RELAY_CFG_SIZE, MktOff, PflOff, parseMarket, parsePortfolio, parseRelayCfg } from "../lib/layout.mjs";

/** properties of the client that a check or the runner may read through ctx.rpc: none of them reads chain state */
export const VIEW_PASS = new Set(["activeHost", "stats", "expected", "active", "wrongClusterEndpoints"]);

export function makeCtx({ rpc: rawRpc, cfg, opts = {}, state = {}, log = () => {} }) {
  const rpc = rawRpc; // the raw client: only this file's memoised getters use it (they record their own slot); checks get `ctx.rpc`, the recording view below
  const memo = new Map();
  // Every chain read records the slot of the node's answer (its `context.slot`) under its memo key. `touched` is the set of keys the CURRENT check used
  // (a memoised read used by two checks counts for both). runChecks compares them with the Clock slot after each check: a read that is far behind the
  // Clock came from a lagging node (load-balanced pool, failover onto a fallback) and cannot be used to clear anything.
  // `noSlot`: keys whose answer carried NO context slot (a getProgramAccounts answer from a proxy that drops `withContext` is a bare array): its age cannot be
  // checked, so it counts as unverifiable, never as fresh (runChecks treats a touched key in `noSlot` like a stale read).
  const slots = new Map(), touched = new Set(), noSlot = new Set();
  // One slot per key = the OLDEST slot read under it in this pass (a key read twice, once from a lagging node, stays lagging: a check that used the older answer
  // is judged by it). A read that is deliberately replaced by a fresh one (`fresh` memo re-read, `supersede` option) first forgets the old slot (`forget`).
  const note = (k, slot) => { if (slot === null || slot === undefined) { noSlot.add(k); return; } const s = BigInt(slot); if (!slots.has(k) || s < slots.get(k)) slots.set(k, s); };
  const forget = (k) => { slots.delete(k); noSlot.delete(k); };
  const once = (k, f) => { touched.add(k); if (!memo.has(k)) memo.set(k, f().then((r) => { if (k !== "clock" && r && typeof r === "object" && r.slot !== undefined) note(k, r.slot); return r; })); return memo.get(k); };
  const skipped = [], endpoints = new Map();
  // The generic stale-read rule applies to EVERY read by default: a check does not have to remember to record anything. `ctx.rpc` is a view of the client whose
  // read methods (getAccount, getMultiple, getProgramAccounts, read) record the slot, the endpoint and the "no slot" state of each answer under a key of the read
  // (same key = a re-read of the same thing: the OLDEST slot of the pass counts, unless the re-read passes `supersede: true`), and mark it touched by the CURRENT check. runChecks then treats any touched read that is behind
  // the Clock (or has no slot) as stale: the check is not evaluated and clears nothing. There is no way to read chain state through `ctx.rpc` without this:
  //   - `call` is not available to checks (it is the raw method for writes / getGenesisHash and returns no slot);
  //   - `getClock` is not available either: the Clock is the reference every other read is compared with, read once per pass by ctx.clock();
  //   - `read` of a slotless method needs an entry (with a written reason) in SLOTLESS_OPT_OUT (lib/rpc.mjs); it is the only way out of the rule.
  const rec = (k, r) => { touched.add(k); if (r.endpoint !== undefined && !(slots.has(k) && r.slot !== null && r.slot !== undefined && BigInt(r.slot) >= slots.get(k))) endpoints.set(k, r.endpoint); note(k, r.slot); return r; };
  const j = (x) => JSON.stringify(x ?? {}, (_, v) => (typeof v === "bigint" ? v.toString() : v));
  const sup = (o) => { const { supersede, ...rest } = o ?? {}; return [!!supersede, rest]; };
  // minContextSlot differs on every pass and is not part of WHAT is read: a key that carried it would be new every time (no never-goes-back rule, and a state file that grows for ever)
  const what = ({ minContextSlot: _m, ...rest }) => j(rest);
  // The view is an ALLOW-LIST: the four recording readers, and the read-only properties of the client a check or the runner needs (VIEW_PASS). Every other
  // property (`_call`, `_post`, `fetch`, `urls`, `allow`, any raw method added later) throws, so a check cannot read chain state around the recording.
  const view = new Proxy(rawRpc, {
    get(t, p) {
      switch (p) {
        case "getAccount": return async (k, o0) => { const [s, o] = sup(o0); const key = `a:${k}:${j(o)}`; if (s) forget(key); return rec(key, await t.getAccount(k, o)); };
        case "getMultiple": return async (keys, o0) => { const [s, o] = sup(o0); const key = `rd:getMultipleAccounts:${keys.join(",")}:${what(o)}`; if (s) forget(key); return rec(key, await t.getMultiple(keys, o)); };
        case "getProgramAccounts": return async (pid, o0) => { const [s, o] = sup(o0); const key = `rd:getProgramAccounts:${pid}:${what(o)}`; if (s) forget(key); return rec(key, await t.getProgramAccounts(pid, o)); };
        case "read": return async (method, params) => { const r = await t.read(method, params); if (!r.slotless) rec(`rd:${method}:${j(params)}`, r); return r; };
        case "call": return () => { throw new Error("a check cannot use rpc.call (raw, no slot): read chain state through ctx.rpc.read / getAccount / getMultiple / getProgramAccounts so the slot is recorded"); };
        case "getClock": return () => { throw new Error("a check reads the Clock through ctx.clock() (the reference every other read is compared with)"); };
        default: {
          if (typeof p === "symbol" || p === "then" || p === "toJSON" || VIEW_PASS.has(p)) { const v = Reflect.get(t, p, t); return typeof v === "function" ? v.bind(t) : v; }
          throw new Error(`a check cannot use rpc.${String(p)}: only ${[...VIEW_PASS].join(" / ")} / getAccount / getMultiple / getProgramAccounts / read are available on ctx.rpc (every chain read must record its slot)`);
        }
      }
    },
  });
  // one read shared by several checks: whoever uses it has "touched" every account read that made it, so the stale-read rule judges each of those checks
  const groups = new Map();
  const shared = async (name, load) => {
    if (!groups.has(name)) groups.set(name, (async () => { const before = new Set(touched); const value = await load(); return { value, keys: [...touched].filter((k) => !before.has(k)) }; })());
    const { value, keys } = await groups.get(name);
    for (const k of keys) touched.add(k);
    return value;
  };
  const ctx = {
    rpc: view, cfg, opts, state, log, skipped, th: cfg.thresholds, shared,
    slots, touched, noSlot, endpoints,
    /** record a read the check made itself (not through a memoised getter) */
    observe: (k, slot) => { touched.add(k); if (slot !== undefined && slot !== null) note(k, slot); }, // (null = nothing was read, e.g. no ProgramData to fetch)
    clock: () => once("clock", () => rpc.getClock()),
    /** all Market accounts of one Dex: 1 getProgramAccounts (dataSize 464 + memcmp dex@16) */
    markets: (dex, fresh = false) => { if (fresh) { memo.delete(`m:${dex}`); forget(`m:${dex}`); } return once(`m:${dex}`, async () => {
      const r = await rpc.getProgramAccounts(cfg.corePid, { dataSize: MARKET_SIZE, memcmp: [{ offset: MktOff.dex, bytes: dex }] });
      const out = [];
      for (const a of r.accounts) { try { out.push({ pubkey: a.pubkey, ...parseMarket(a.data) }); } catch (e) { skipped.push(`${a.pubkey}: ${e.message}`); } }
      out.sort((x, y) => (x.marketId < y.marketId ? -1 : 1));
      return { slot: r.slot, markets: out };
    }); },
    /** all Portfolio accounts of one Dex: 1 getProgramAccounts (dataSize 976 + memcmp dex@24); O(users) bytes */
    portfolios: (dex, fresh = false) => { if (fresh) { memo.delete(`p:${dex}`); forget(`p:${dex}`); } return once(`p:${dex}`, async () => {
      const r = await rpc.getProgramAccounts(cfg.corePid, { dataSize: PORTFOLIO_SIZE, memcmp: [{ offset: PflOff.dex, bytes: dex }] });
      const out = [];
      for (const a of r.accounts) { try { out.push({ pubkey: a.pubkey, ...parsePortfolio(a.data) }); } catch (e) { skipped.push(`${a.pubkey}: ${e.message}`); } }
      return { slot: r.slot, portfolios: out };
    }); },
    /** all FeedRelay cfgs (352 B) of the relay program: 1 getProgramAccounts, keyed by market */
    relayCfgs: () => once("relays", async () => {
      if (!cfg.relayPid) return { byMarket: new Map(), all: [], ambiguous: [] };
      const r = await rpc.getProgramAccounts(cfg.relayPid, { dataSize: RELAY_CFG_SIZE });
      const all = [];
      for (const a of r.accounts) { try { all.push({ pubkey: a.pubkey, ...parseRelayCfg(a.data) }); } catch { /* the relay root and other accounts of other sizes are filtered by dataSize; a bad magic is skipped */ } }
      // Two cfgs naming one market cannot exist today (Core sets oracleAuth once; InitRelay verifies the PDA), but if they ever do the monitor must not
      // silently look at the last one: byMarket keeps the FIRST, and `ambiguous` lists the markets (state check: CRIT RELAY_AMBIGUOUS).
      const byMarket = new Map(), cnt = new Map();
      for (const c of all) { if (c.mode === 1) cnt.set(c.market, (cnt.get(c.market) ?? 0) + 1); if (!byMarket.has(c.market)) byMarket.set(c.market, c); }
      return { slot: r.slot, byMarket, all, ambiguous: [...cnt].filter(([, n]) => n > 1).map(([market, n]) => ({ market, n, cfgs: all.filter((c) => c.market === market).map((c) => c.pubkey) })) };
    }),
    account: (key, o) => once(`a:${key}:${JSON.stringify(o ?? {})}`, () => rpc.getAccount(key, o)),
  };
  return ctx;
}
export { b58encode };
