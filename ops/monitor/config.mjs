// Manifest loading. The monitor is manifest-driven: program ids, certified hashes, expected upgrade authority and the
// Dex list all come from ONE data file (the stack manifest, schema percolator-lean-stack/1, or a release manifest of the
// same shape). An optional top-level "monitor" object overrides thresholds. Nothing about a program is hard-coded here.
import fs from "node:fs";
import { isPubkey } from "../lib/base58.mjs";

export const DEFAULTS = {
  priceWarnFrac: 0.5, priceCritFrac: 0.9,       // oracle age vs market maxStaleness
  sourceWarnFrac: 0.5, sourceCritFrac: 0.9,     // relay source age vs relay maxSourceAge
  pythWarnSec: 120, pythCritSec: 300,           // manifest push feeds (publishTime vs clock)
  newMarketGraceSlots: 750,                      // a market first seen ACTIVE has this many slots (~5 min) to get its first crank before PRICE_STALE_PAST_MAX / PRICE_AGE_CRIT (soak 22 Dec: markets 87 and 89 were activated minutes after creation, the keeper admitted and cranked them within 2 min, and CRIT fired for opens nobody could have made)
  pythFutureSlots: 25,                           // PYTH_POSTED_FUTURE only when postedSlot is more than this many slots ahead of the Clock slot read (a pusher on a node ahead of the monitor's node is 2-4 slots ahead all day: soak 22 Dec, 13 false alerts)
  keeperFileWarnSec: 60, keeperFileCritSec: 120,
  keeperOkWarnSec: 120, keeperOkCritSec: 300,   // age of the last successful crank
  keeperErrWarn: 3, keeperErrCrit: 10,
  solFloorWarn: 0.2, solFloorCrit: 0.05, solCeiling: null,
  indexerPassWarnSec: 120, indexerPassCritSec: 300, indexerLagWarnSlots: 300, indexerLagCritSlots: 1500,
  snapshotLagSlots: 30,                          // accounts read more than this many slots behind the Clock slot = a lagging node (RPC_STALE_READ, CONS_STALE_SNAPSHOT)
  clockLagSec: 120,                              // |wall clock - cluster Clock sysvar| above this = a stuck/lagging RPC node (RPC_CLOCK_LAG)
  consConfirmWarnSec: 900, consConfirmCritSec: 3600, // CONS_NOT_CONFIRMED: no COMPLETE (portfolio-sum) conservation pass for this Dex for this long
  deepEvery: 1,                                  // run the O(portfolios) conservation sum every Nth pass
  keeperOpenWarnSlots: 300, keeperOpenCritSlots: 750, // rewrite-v1: a portfolio that the keeper could liquidate or take over, still so this long after the monitor first saw it
  integrityRefetchSec: 3600,                     // re-hash the ELF at least this often even if ProgramData did not change
};

export function loadManifest(path) {
  const m = JSON.parse(fs.readFileSync(path, "utf8"));
  return normalizeManifest(m);
}

export function normalizeManifest(m) {
  if (!m || typeof m !== "object") throw new Error("manifest is not an object");
  if (m.schema !== undefined && !String(m.schema).startsWith("percolator-lean-stack/")) throw new Error(`unsupported manifest schema ${m.schema}`);
  const programs = {};
  for (const [name, p] of Object.entries(m.programs ?? {})) {
    if (!isPubkey(p.id)) throw new Error(`manifest program ${name}: bad id`);
    if (p.sha256 !== undefined && !/^[0-9a-f]{64}$/.test(p.sha256)) throw new Error(`manifest program ${name}: bad sha256`);
    programs[name] = {
      name, id: p.id, sha256: p.sha256 ?? null, len: p.len ?? null, retired: !!p.retired,
      // upgradeAuthority: a pubkey, or null / "burned" / "none" = must be non-upgradeable (authority removed); undefined = not specified
      upgradeAuthority: p.upgradeAuthority === undefined ? undefined : (p.upgradeAuthority === null || ["burned", "none"].includes(p.upgradeAuthority) ? null : p.upgradeAuthority),
    };
  }
  // Dexes are keyed by PUBKEY (two entries can never overwrite each other), labels are made unique, and an entry that is present but
  // not a valid pubkey is a CONFIG error (CRIT CONFIG_BAD_DEX at run time), never silently dropped.
  const dexes = new Map(), configErrors = [];
  const addDex = (label, k, src) => {
    if (k === undefined || k === null) return;
    if (!isPubkey(k)) { configErrors.push({ code: "CONFIG_BAD_DEX", subject: src, reason: `manifest ${src} is not a valid Dex public key: ${JSON.stringify(String(k)).slice(0, 80)}` }); return; }
    if (dexes.has(k)) return;
    let l = label, n = 2; const taken = () => [...dexes.values()].includes(l);
    while (taken()) l = `${label}-${n++}`;
    dexes.set(k, l);
  };
  addDex("dex", m.dex, "dex"); addDex("dex-singleton", m.singletons?.dex, "singletons.dex");
  addDex("dex-gated", m.singletons?.launcherGated?.dex, "singletons.launcherGated.dex");
  if (m.monitor?.dexes !== undefined && !Array.isArray(m.monitor.dexes)) configErrors.push({ code: "CONFIG_BAD_DEX", subject: "monitor.dexes", reason: "manifest monitor.dexes is not a list" });
  for (const d of Array.isArray(m.monitor?.dexes) ? m.monitor.dexes : []) addDex(`dex-${String(d).slice(0, 6)}`, d, `monitor.dexes[${JSON.stringify(String(d)).slice(0, 40)}]`);
  const dexVaults = new Map();
  for (const [dk, vk] of [[m.singletons?.dex ?? m.dex, m.singletons?.dexVault], [m.singletons?.launcherGated?.dex, m.singletons?.launcherGated?.dexVault]]) if (isPubkey(dk) && isPubkey(vk) && !dexVaults.has(dk)) dexVaults.set(dk, vk);
  // coreRules picks the check set: "rewrite-v1" = the rewritten Core (monitor/rewrite/), absent or "portfolio-v1" = the Core before it. Anything else is refused:
  // the wrong layout finds no account of its size and would report an empty, healthy stack.
  const coreRules = m.coreRules ?? null;
  if (coreRules !== null && !["rewrite-v1", "portfolio-v1"].includes(coreRules)) throw new Error(`unsupported manifest coreRules ${JSON.stringify(coreRules)}`);
  if (coreRules === "rewrite-v1") {
    if (!programs.percolator) throw new Error("manifest (rewrite-v1): programs.percolator is missing");
    if (!dexes.size) throw new Error("manifest (rewrite-v1): no dex");
  }
  const manifestMarkets = Object.entries(m.markets ?? {}).filter(([, x]) => isPubkey(x?.market)).map(([name, x]) => ({ name, market: x.market }));
  const maker = isPubkey(m.maker?.portfolio) && isPubkey(m.maker?.ctx) ? { portfolio: m.maker.portfolio, ctx: m.maker.ctx } : null;
  const launcherCfgs = [m.singletons?.launcherCfg, m.singletons?.launcherCfgDelay300].filter((k) => isPubkey(k));
  const feeds = Object.entries(m.pythFeeds ?? {}).map(([name, f]) => ({ name, pda: f.pda, owner: f.owner, feedId: f.feedId })).filter((f) => isPubkey(f.pda));
  return {
    network: m.network ?? null, genesisHash: m.genesisHash ?? null, coreRev: m.coreRev ?? null,
    corePid: programs.percolator?.id ?? m.legacy?.percolator ?? null,
    relayPid: programs.feed_relay?.id ?? null,
    coreRules, launcherPid: programs.launcher?.id ?? null, propAmmPid: programs.propamm?.id ?? null, launcherCfgs, manifestMarkets, maker,
    guardian: m.protocolOwner ?? null,
    programs, dexes: [...dexes].map(([dex, label]) => ({ label, dex })), dexVaults, configErrors, pythFeeds: feeds,
    thresholds: { ...DEFAULTS, ...(m.monitor?.thresholds ?? {}) },
    expectedHalted: m.monitor?.expectedHalted ?? [],
  };
}
