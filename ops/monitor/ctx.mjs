// Per-pass context: memoised chain reads shared by the checks, so one pass costs a fixed number of RPC calls.
import { b58encode } from "../lib/base58.mjs";
import { MARKET_SIZE, PORTFOLIO_SIZE, RELAY_CFG_SIZE, MktOff, PflOff, parseMarket, parsePortfolio, parseRelayCfg } from "../lib/layout.mjs";

export function makeCtx({ rpc, cfg, opts = {}, state = {}, log = () => {} }) {
  const memo = new Map();
  // Every chain read records the slot of the node's answer (its `context.slot`) under its memo key. `touched` is the set of keys the CURRENT check used
  // (a memoised read used by two checks counts for both). runChecks compares them with the Clock slot after each check: a read that is far behind the
  // Clock came from a lagging node (load-balanced pool, failover onto a fallback) and cannot be used to clear anything.
  // `noSlot`: keys whose answer carried NO context slot (a getProgramAccounts answer from a proxy that drops `withContext` is a bare array): its age cannot be
  // checked, so it counts as unverifiable, never as fresh (runChecks treats a touched key in `noSlot` like a stale read).
  const slots = new Map(), touched = new Set(), noSlot = new Set();
  const once = (k, f) => { touched.add(k); if (!memo.has(k)) memo.set(k, f().then((r) => { if (k !== "clock" && r && typeof r === "object") { if (r.slot === null) noSlot.add(k); else if (r.slot !== undefined) { slots.set(k, BigInt(r.slot)); noSlot.delete(k); } } return r; })); return memo.get(k); };
  const skipped = [];
  const ctx = {
    rpc, cfg, opts, state, log, skipped, th: cfg.thresholds,
    slots, touched, noSlot,
    /** record a read the check made itself (not through a memoised getter) */
    observe: (k, slot) => { touched.add(k); if (slot !== undefined && slot !== null) slots.set(k, BigInt(slot)); }, // (null = nothing was read, e.g. no ProgramData to fetch)
    clock: () => once("clock", () => rpc.getClock()),
    /** all Market accounts of one Dex: 1 getProgramAccounts (dataSize 464 + memcmp dex@16) */
    markets: (dex, fresh = false) => { if (fresh) memo.delete(`m:${dex}`); return once(`m:${dex}`, async () => {
      const r = await rpc.getProgramAccounts(cfg.corePid, { dataSize: MARKET_SIZE, memcmp: [{ offset: MktOff.dex, bytes: dex }] });
      const out = [];
      for (const a of r.accounts) { try { out.push({ pubkey: a.pubkey, ...parseMarket(a.data) }); } catch (e) { skipped.push(`${a.pubkey}: ${e.message}`); } }
      out.sort((x, y) => (x.marketId < y.marketId ? -1 : 1));
      return { slot: r.slot, markets: out };
    }); },
    /** all Portfolio accounts of one Dex: 1 getProgramAccounts (dataSize 976 + memcmp dex@24); O(users) bytes */
    portfolios: (dex, fresh = false) => { if (fresh) memo.delete(`p:${dex}`); return once(`p:${dex}`, async () => {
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
