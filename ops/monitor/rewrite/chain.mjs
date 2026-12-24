// What one pass reads of the rewritten Core, in as few requests as possible (the devnet gateway gives every service on the Mac about 2 per second), and the same
// number of requests whether there are 3 markets or 500:
//   core(ctx)     1 getMultipleAccounts (each Dex and its vault) + 1 getProgramAccounts of the whole Core program. One answer of one node holds every Dex, market
//                 and portfolio at ONE slot, which the money equation and the sums over positions need. `minContextSlot` keeps it from being older than the vault read.
//   serving(ctx)  1 getProgramAccounts (FeedRelay cfgs) + 1 (Launcher records): which markets the keeper serves (rewrite/IFACE-keeper.md)
//   side(ctx)     1 getMultipleAccounts per 100 keys: every relay source of a served market, every manifest Pyth feed, the maker's settings
// Parsers: ./vendor (generated from @percolator/lean, see vendor/PINS.json). No offset is written here.
import { parseMarket, parsePortfolio } from "./vendor/accounts.mjs";
import { MAGIC, DEX_SIZE, MARKET_SIZE, PORTFOLIO_SIZE, STATUS } from "./vendor/constants.mjs";
import { parseRelayCfg, RELAY_CFG_SIZE } from "./vendor/feedrelay.mjs";
import { parseMarketRecord, MARKET_RECORD_SIZE } from "./vendor/launcher.mjs";
import { findProgramAddress, createProgramAddress } from "../../lib/pda.mjs";
import { b58decode } from "../../lib/base58.mjs";

export const SEED_VAULT = "dvlt";
const vaults = new Map();
/** PDA(["dvlt", dex], Core): the only address Core's vault can have */
export function vaultOf(corePid, dex) {
  const k = `${corePid}|${dex}`;
  if (!vaults.has(k)) vaults.set(k, findProgramAddress([Buffer.from(SEED_VAULT), b58decode(dex)], corePid)[0]);
  return vaults.get(k);
}
const marker = (b) => (b.length >= 4 ? b.readUInt32LE(0) : 0);

/** one reading of Core: the Dex/vault pairs (at `vaultSlot`), then everything Core owns (at `slot` >= vaultSlot) */
export async function readCore(ctx) {
  const core = ctx.cfg.corePid, dexes = ctx.cfg.dexes.map((d) => d.dex), keys = [...dexes, ...dexes.map((d) => vaultOf(core, d))];
  const pair = await ctx.rpc.getMultiple(keys, { supersede: true });
  const scan = await ctx.rpc.getProgramAccounts(core, { minContextSlot: pair.slot, supersede: true });
  const markets = [], portfolios = [], seen = new Set();
  for (const a of scan.accounts) {
    seen.add(a.pubkey);
    const m = marker(a.data), size = a.data.length;
    try {
      if (size === MARKET_SIZE && m === MAGIC.MARKET) {
        const p = parseMarket(a.data);
        markets.push({ pubkey: a.pubkey, ...p, dexKey: p.dex.toBase58(), oracleAuthKey: p.oracleAuth.toBase58() });
      } else if (size === PORTFOLIO_SIZE && m === MAGIC.PORTFOLIO) {
        const p = parsePortfolio(a.data);
        portfolios.push({ pubkey: a.pubkey, raw: a.data, ...p, dexKey: p.dex.toBase58() });
      } else if (!(size === DEX_SIZE && m === MAGIC.DEX) && m !== 0 && m !== MAGIC.CLOSED) {
        ctx.skipped.push(`${a.pubkey}: ${size} bytes with marker 0x${m.toString(16)}`); // an account Core wrote that is none of the three: the layout moved
      }
    } catch (e) { ctx.skipped.push(`${a.pubkey}: ${e.message}`); }
  }
  markets.sort((x, y) => (x.marketId < y.marketId ? -1 : x.marketId > y.marketId ? 1 : 0));
  const pairs = new Map(dexes.map((d, i) => [d, { account: pair.accounts[i], vaultKey: keys[dexes.length + i], vault: pair.accounts[dexes.length + i] }]));
  return { vaultSlot: pair.slot, slot: scan.slot, pairs, markets, portfolios, seen };
}
export const core = (ctx) => ctx.shared("core", () => readCore(ctx));
export const marketsOfDex = (c, dex) => c.markets.filter((m) => m.dexKey === dex);
export const portfoliosOfDex = (c, dex) => c.portfolios.filter((p) => p.dexKey === dex);
/** a scan that does not even hold the Dex is not a reading of the program (a provider that cut or emptied the answer): nothing may be concluded from what it lacks */
export const scanComplete = (c, dex) => !c.pairs.get(dex)?.account || c.seen.has(dex);
/** every read of a market list goes through here: a cut answer is an error, never an empty stack */
export async function marketsFor(ctx, dex) {
  const c = await core(ctx);
  if (!scanComplete(c, dex)) throw new Error(`the getProgramAccounts answer does not hold the Dex ${dex}: it is incomplete`);
  return marketsOfDex(c, dex);
}

const relayView = (pubkey, c) => ({
  pubkey, version: c.version, mode: c.mode, halt: c.halt, sourceType: c.sourceType, percolator: c.percolator.toBase58(), sourceAccount: c.sourceAccount.toBase58(),
  guardian: c.guardian.toBase58(), maxSourceAge: c.maxSourceAge, pdaBump: c.pdaBump,
});

/** -> { relayByAuth: Map oracleAuth -> relay cfg, records: Map market -> Launcher record } */
export const serving = (ctx) => ctx.shared("serving", async () => {
  const relayByAuth = new Map(), records = new Map(), { relayPid, launcherPid } = ctx.cfg;
  // `minContextSlot` on every read: the gateway keeps a getProgramAccounts answer for 20 s by its parameters (about 50 devnet slots, more than snapshotLagSlots),
  // and an answer of that age would leave freshness, state and keeper unevaluated. It also keeps these reads from being older than the Core's.
  const at = (await core(ctx)).vaultSlot;
  if (relayPid) {
    const r = await ctx.rpc.getProgramAccounts(relayPid, { dataSize: RELAY_CFG_SIZE, minContextSlot: at });
    for (const a of r.accounts) {
      let c;
      try { c = relayView(a.pubkey, parseRelayCfg(a.data)); } catch { continue; }
      // the cfg that drives a market is the one whose PDA the market names as its oracle authority: a cfg that only CLAIMS a market is nobody's
      try { relayByAuth.set(createProgramAddress([Buffer.from("frly"), b58decode(a.pubkey), Buffer.from([c.pdaBump])], relayPid), c); } catch { /* bad bump */ }
    }
  }
  if (launcherPid) {
    const r = await ctx.rpc.getProgramAccounts(launcherPid, { dataSize: MARKET_RECORD_SIZE, minContextSlot: at });
    for (const a of r.accounts) {
      let x;
      try { x = parseMarketRecord(a.data); } catch { continue; }
      if (ctx.cfg.launcherCfgs.length && !ctx.cfg.launcherCfgs.includes(x.cfg.toBase58())) continue;
      records.set(x.market.toBase58(), { pubkey: a.pubkey, oracleClass: x.oracleClass });
    }
  }
  return { relayByAuth, records };
});

/**
 * Will the keeper serve this market (rewrite/IFACE-keeper.md)? A market of the manifest is ours and is judged in any case. Anybody can make a market: one the keeper
 * does not serve may stand still for ever, and that is not a fault of the stack.
 * -> { required, served, why, relay }   why = what keeps the keeper away (null = nothing)
 */
export function served(cfg, sv, m) {
  const required = cfg.manifestMarkets.some((x) => x.market === m.pubkey);
  const relay = sv.relayByAuth.get(m.oracleAuthKey) ?? null;
  // only a stack without a FeedRelay prices its own markets another way (the OracleAdapter); where there is one, a manifest market must have its cfg
  const adapter = required && !relay && !cfg.relayPid;
  const feeds = new Set(cfg.pythFeeds.map((f) => f.pda));
  let why = null;
  if (adapter) why = null; // a manifest market on the OracleAdapter has no relay cfg
  else if (!relay) why = "no FeedRelay cfg is its oracle authority";
  else if (relay.version !== 3 || relay.mode !== 1) why = `its relay cfg is version ${relay.version} mode ${relay.mode}, not 3 / 1`;
  else if (relay.percolator !== cfg.corePid) why = "its relay cfg names another Core";
  else if (cfg.guardian && relay.guardian !== cfg.guardian) why = "its relay guardian is not the protocol owner";
  else if (feeds.size && !feeds.has(relay.sourceAccount)) why = "its price source is not a feed that our pusher posts";
  else if (cfg.launcherPid && sv.records.get(m.pubkey)?.oracleClass !== 1) why = "no Launcher record of class 1 under our launcher cfg";
  return { required, served: required || why === null, why, relay };
}

/** -> read(key) = { account, slot } for the relay sources of served markets, the manifest feeds and the maker's settings, all from one batched request */
export const side = (ctx) => ctx.shared("side", async () => {
  const c = await core(ctx), sv = await serving(ctx), keys = new Set(ctx.cfg.pythFeeds.map((f) => f.pda));
  for (const m of c.markets) { if (m.status !== STATUS.ACTIVE) continue; const s = served(ctx.cfg, sv, m); if (s.served && s.relay) keys.add(s.relay.sourceAccount); }
  if (ctx.cfg.maker) keys.add(ctx.cfg.maker.ctx);
  const list = [...keys], r = list.length ? await ctx.rpc.getMultiple(list, { minContextSlot: c.vaultSlot }) : { accounts: [], slot: null }, of = new Map(list.map((k, i) => [k, r.accounts[i]]));
  return async (k) => {
    if (!of.has(k)) throw new Error(`side read: ${k} was not asked for`);
    return { account: of.get(k), slot: r.slot };
  };
});
