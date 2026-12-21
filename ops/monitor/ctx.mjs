// Per-pass context: memoised chain reads shared by the checks, so one pass costs a fixed number of RPC calls.
import { b58encode } from "../lib/base58.mjs";
import { MARKET_SIZE, PORTFOLIO_SIZE, RELAY_CFG_SIZE, MktOff, PflOff, parseMarket, parsePortfolio, parseRelayCfg } from "../lib/layout.mjs";

export function makeCtx({ rpc, cfg, opts = {}, state = {}, log = () => {} }) {
  const memo = new Map();
  const once = (k, f) => { if (!memo.has(k)) memo.set(k, f()); return memo.get(k); };
  const skipped = [];
  const ctx = {
    rpc, cfg, opts, state, log, skipped, th: cfg.thresholds,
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
      if (!cfg.relayPid) return { byMarket: new Map(), all: [] };
      const r = await rpc.getProgramAccounts(cfg.relayPid, { dataSize: RELAY_CFG_SIZE });
      const all = [];
      for (const a of r.accounts) { try { all.push({ pubkey: a.pubkey, ...parseRelayCfg(a.data) }); } catch { /* the relay root and other accounts of other sizes are filtered by dataSize; a bad magic is skipped */ } }
      return { byMarket: new Map(all.map((c) => [c.market, c])), all };
    }),
    account: (key, o) => once(`a:${key}:${JSON.stringify(o ?? {})}`, () => rpc.getAccount(key, o)),
  };
  return ctx;
}
export { b58encode };
