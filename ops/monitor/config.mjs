// Manifest loading. The monitor is manifest-driven: program ids, certified hashes, expected upgrade authority and the
// Dex list all come from ONE data file (the stack manifest, schema percolator-lean-stack/1, or a release manifest of the
// same shape). An optional top-level "monitor" object overrides thresholds. Nothing about a program is hard-coded here.
import fs from "node:fs";
import { isPubkey } from "../lib/base58.mjs";

export const DEFAULTS = {
  priceWarnFrac: 0.5, priceCritFrac: 0.9,       // oracle age vs market maxStaleness
  sourceWarnFrac: 0.5, sourceCritFrac: 0.9,     // relay source age vs relay maxSourceAge
  pythWarnSec: 120, pythCritSec: 300,           // manifest push feeds (publishTime vs clock)
  keeperFileWarnSec: 60, keeperFileCritSec: 120,
  keeperOkWarnSec: 120, keeperOkCritSec: 300,   // age of the last successful crank
  keeperErrWarn: 3, keeperErrCrit: 10,
  solFloorWarn: 0.2, solFloorCrit: 0.05, solCeiling: null,
  indexerPassWarnSec: 120, indexerPassCritSec: 300, indexerLagWarnSlots: 300, indexerLagCritSlots: 1500,
  deepEvery: 1,                                  // run the O(portfolios) conservation sum every Nth pass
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
  const dexes = new Map();
  const addDex = (label, k) => { if (isPubkey(k) && ![...dexes.values()].includes(k)) dexes.set(label, k); };
  addDex("dex", m.dex); addDex("dex", m.singletons?.dex);
  if (m.singletons?.launcherGated?.dex) addDex("dex-gated", m.singletons.launcherGated.dex);
  for (const d of m.monitor?.dexes ?? []) addDex(`dex-${String(d).slice(0, 6)}`, d);
  const feeds = Object.entries(m.pythFeeds ?? {}).map(([name, f]) => ({ name, pda: f.pda, owner: f.owner, feedId: f.feedId })).filter((f) => isPubkey(f.pda));
  return {
    network: m.network ?? null, genesisHash: m.genesisHash ?? null, coreRev: m.coreRev ?? null,
    corePid: programs.percolator?.id ?? m.legacy?.percolator ?? null,
    relayPid: programs.feed_relay?.id ?? null,
    guardian: m.protocolOwner ?? null,
    programs, dexes: [...dexes].map(([label, dex]) => ({ label, dex })), pythFeeds: feeds,
    thresholds: { ...DEFAULTS, ...(m.monitor?.thresholds ?? {}) },
    expectedHalted: m.monitor?.expectedHalted ?? [],
  };
}
