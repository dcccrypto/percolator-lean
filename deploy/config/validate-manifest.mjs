#!/usr/bin/env node
// validate-manifest.mjs - checks a Lean stack manifest (schema percolator-lean-stack/1).
//
//   node deploy/config/validate-manifest.mjs [--strict] [--not-in <other manifest>] <manifest.json>
//
//   default   shape check: every value that is set must be well formed; UNSET / <placeholder> values are allowed (a template)
//   --strict  a release manifest: no UNSET / <placeholder> anywhere (NOT_DEPLOYED only for programs / keys that may be left out of the release set)
//   --not-in  no program id / ProgramData / singleton address may also appear in the given manifest (a mainnet manifest must not carry devnet ids)
//
// Exit 0 valid, 1 invalid (problems on stderr, one per line), 2 usage error. No dependencies, no network, no secrets.
// The network-specific constants below (genesis hash, USDC, Pyth programs, the SOL/BTC/ETH feed ids) are the ones verified read-only on 2026-12-21;
// see deploy/config/STACK-OPTIONS.md. Everything else (program set, hashes, authorities) comes from the manifest.
import fs from "node:fs";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";

export const SCHEMA = "percolator-lean-stack/1";
export const NETWORKS = {
  "mainnet-beta": { genesisHash: "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d", usdc: "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v", feedModes: ["mainnet-sponsored", "self-push"] },
  devnet: { genesisHash: "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG", usdc: null, feedModes: null },
};
export const PYTH_PUSH_PROGRAM = "pythWSnswVUd12oZpeFP8e9CVaEqJg25g1Vtc2biRsT";
export const PYTH_RECEIVER = "rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ";
/** Pyth feed ids are cluster independent (hex, no 0x). Only checked for these symbols; other symbols are checked for shape. */
export const KNOWN_FEED_IDS = {
  SOL: "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d",
  BTC: "e62df6c8b4a85fe1a67db44dc12de5db330f7ac66b72dc658afedf0f4a415b43",
  ETH: "ff61491a931112ddf1bd8147cd1b641375f79f5825126d665480874634fd0ace",
};
const CORE = ["percolator", "oracle_adapter", "reward_module", "insurance_module", "oracle_amm_matcher", "percolator_vault"];
/** programs the release set may leave out (RC / LongTailVault design is open; BetaGate only when mainnet beta is ungated; the legacy RC is devnet-only) */
/** present in every release manifest (a deleted entry is not a decision; write NOT_DEPLOYED for an optional one) */
const REQUIRED_COMPANIONS = ["launcher", "feed_relay", "buffer_tranche", "position_custody", "earn_tranche"];
const OPTIONAL_PROGRAMS = new Set(["long_tail_vault", "risk_controller", "risk_controller_legacy", "betagate"]);
const ADDR_SINGLETONS = ["dex", "dexVault", "quoteMint", "launcherCfg", "launcherFeedRegistry", "relayRoot", "custodyCfg", "earnPins", "btranchePins"];
const OPTIONAL_SINGLETONS = new Set(["betaGateCfg", "ltvRoot", "launcherCfgDelay300", "launcherFeedRegistryDelay300", "launcherGated"]);
const ADDR_TOP = ["dex", "pythPushProgram", "pythReceiver", "relayRegistrar", "protocolOwner", "funder"];

export const NOT_DEPLOYED = "NOT_DEPLOYED";
export const isUnset = (v) => v === "UNSET" || (typeof v === "string" && /^<[^>]*>$/.test(v));

// ---- base58 / ed25519 helpers (no dependencies) ----
const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
export function b58decode(s) {
  let n = 0n;
  for (const c of s) { const i = B58.indexOf(c); if (i < 0) return null; n = n * 58n + BigInt(i); }
  const bytes = [];
  while (n > 0n) { bytes.unshift(Number(n & 0xffn)); n >>= 8n; }
  for (const c of s) { if (c === "1") bytes.unshift(0); else break; }
  return Buffer.from(bytes);
}
export function b58encode(buf) {
  let n = 0n;
  for (const b of buf) n = n * 256n + BigInt(b);
  let s = "";
  while (n > 0n) { s = B58[Number(n % 58n)] + s; n /= 58n; }
  for (const b of buf) { if (b === 0) s = "1" + s; else break; }
  return s;
}
export const isPubkey = (v) => typeof v === "string" && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(v) && b58decode(v)?.length === 32;

const P = (1n << 255n) - 19n;
const D = (-121665n * modPow(121666n, P - 2n, P)) % P;
function modPow(b, e, m) { let r = 1n; b %= m; if (b < 0n) b += m; while (e > 0n) { if (e & 1n) r = (r * b) % m; b = (b * b) % m; e >>= 1n; } return r; }
/** true when the 32 bytes decode to a point on the ed25519 curve (such an address cannot be a PDA) */
export function onCurve(bytes) {
  const b = Buffer.from(bytes); b[31] &= 0x7f;
  let y = 0n; for (let i = 31; i >= 0; i--) y = (y << 8n) | BigInt(b[i]);
  if (y >= P) return false;
  const y2 = (y * y) % P, u = (y2 - 1n + P) % P, v = (D * y2 + 1n) % P;
  const x2 = (u * modPow(v, P - 2n, P)) % P;
  return x2 === 0n || modPow(x2, (P - 1n) / 2n, P) === 1n;
}
export function findPda(seeds, programId) {
  const pid = b58decode(programId);
  for (let bump = 255; bump >= 0; bump--) {
    const h = crypto.createHash("sha256").update(Buffer.concat([...seeds, Buffer.from([bump]), pid, Buffer.from("ProgramDerivedAddress")])).digest();
    if (!onCurve(h)) return { address: b58encode(h), bump };
  }
  throw new Error("no PDA");
}
export function pythFeedPda(feedIdHex, shard, pushProgram) {
  const s = Buffer.alloc(2); s.writeUInt16LE(shard);
  return findPda([s, Buffer.from(feedIdHex, "hex")], pushProgram);
}

// ---- validation ----
function walk(o, path, f) {
  if (o && typeof o === "object") for (const [k, v] of Object.entries(o)) walk(v, path ? `${path}.${k}` : k, f);
  else f(path, o);
}

export function validateManifest(m, { strict = false, notIn = null } = {}) {
  const errors = [], unset = [];
  const err = (e) => errors.push(e);
  if (!m || typeof m !== "object" || Array.isArray(m)) return { errors: ["manifest is not an object"], unset };
  if (m.schema !== SCHEMA) err(`schema must be ${SCHEMA}, got ${JSON.stringify(m.schema)}`);
  const net = NETWORKS[m.network];
  if (!net) { err(`network must be one of ${Object.keys(NETWORKS).join(", ")}, got ${JSON.stringify(m.network)}${m.network === "mainnet" ? " (use mainnet-beta)" : ""}`); return { errors, unset }; }
  const mainnet = m.network === "mainnet-beta";

  // every UNSET / placeholder, and the mock ban
  walk(m, "", (path, v) => {
    if (isUnset(v)) unset.push(path);
    if (typeof v === "string" && /mock/i.test(v) && mainnet) err(`${path}: a mainnet manifest must not carry a mock mode (${JSON.stringify(v)})`);
  });
  if (mainnet) walk(m, "", (path) => { if (/mock/i.test(path)) err(`${path}: a mainnet manifest must not carry mock keys`); });
  if (strict) for (const p of unset) err(`${p}: UNSET (strict mode accepts no UNSET / placeholder value)`);

  // a set (or required) value: UNSET only when not strict
  const addr = (path, v, { optional = false } = {}) => {
    if (isUnset(v)) return;
    if (v === NOT_DEPLOYED || (v === null && !mainnet)) { if (!optional) err(`${path}: ${v === null ? "null" : NOT_DEPLOYED} is not allowed here (required)`); return; }
    if (!isPubkey(v)) err(`${path}: not a base58 32-byte public key (${JSON.stringify(v)})`);
  };

  if (m.genesisHash !== net.genesisHash) err(`genesisHash must be ${net.genesisHash} for ${m.network}, got ${JSON.stringify(m.genesisHash)}`);
  if (m.legacy && typeof m.legacy === "object" && "usdc" in m.legacy && m.legacy.usdc !== m.mint) err("legacy.usdc must equal mint");
  if (net.usdc && m.mint !== net.usdc) err(`mint must be mainnet USDC ${net.usdc}, got ${JSON.stringify(m.mint)}`);
  addr("mint", m.mint);
  for (const k of ADDR_TOP) addr(k, m[k]);
  if (m.pythPushProgram !== PYTH_PUSH_PROGRAM) err(`pythPushProgram must be ${PYTH_PUSH_PROGRAM}, got ${JSON.stringify(m.pythPushProgram)}`);
  if (m.pythReceiver !== PYTH_RECEIVER) err(`pythReceiver must be ${PYTH_RECEIVER}, got ${JSON.stringify(m.pythReceiver)}`);
  for (const k of ["coreRev", "leanSvmRev"]) if (!isUnset(m[k]) && !/^[0-9a-f]{7,40}$/.test(String(m[k]))) err(`${k}: not a git revision (${JSON.stringify(m[k])})`);
  if (!isUnset(m.generatedAt) && Number.isNaN(Date.parse(m.generatedAt))) err(`generatedAt: not a date (${JSON.stringify(m.generatedAt)})`);

  // singletons
  const s = m.singletons;
  if (!s || typeof s !== "object") err("singletons: missing");
  else {
    for (const k of ADDR_SINGLETONS) addr(`singletons.${k}`, s[k]);
    for (const k of OPTIONAL_SINGLETONS) if (k !== "launcherGated" && k in s) addr(`singletons.${k}`, s[k], { optional: true });
    if (!isUnset(s.quoteMint) && s.quoteMint !== m.mint) err("singletons.quoteMint must equal mint");
    if (!isUnset(s.dex) && !isUnset(m.dex) && s.dex !== m.dex) err("singletons.dex must equal dex");
    for (const k of ["launcherProtocolBps", "launcherBufferBps", "launcherLpBps"]) if (!isUnset(s[k]) && !(Number.isInteger(s[k]) && s[k] >= 0 && s[k] <= 10_000)) err(`singletons.${k}: integer 0..10000 expected (${JSON.stringify(s[k])})`);
    for (const k of ["launcherVersion", "launcherBufDelay", "launcherBufCooldown"]) if (!isUnset(s[k]) && !(Number.isInteger(s[k]) && s[k] >= 0)) err(`singletons.${k}: non-negative integer expected (${JSON.stringify(s[k])})`);
    const g = s.launcherGated;
    if (g && typeof g === "object") for (const [k, v] of Object.entries(g)) if (["cfg", "feedRegistry", "dex", "dexVault", "betaGateCfg", "gateAuthority"].includes(k)) addr(`singletons.launcherGated.${k}`, v, { optional: true });
  }

  // programs
  const progs = m.programs;
  const ids = new Map();
  if (!progs || typeof progs !== "object") err("programs: missing");
  else {
    for (const c of CORE) if (!progs[c]) err(`programs.${c}: missing (a core program is never optional)`);
    for (const c of [...REQUIRED_COMPANIONS, ...[...OPTIONAL_PROGRAMS].filter((k) => k !== "risk_controller_legacy")]) if (!(c in progs)) err(`programs.${c}: entry missing (write ${NOT_DEPLOYED} explicitly to leave an optional program out of the release)`);
    for (const [name, p] of Object.entries(progs)) {
      const at = (f) => `programs.${name}.${f}`;
      if (!p || typeof p !== "object") { err(`programs.${name}: not an object`); continue; }
      if (p.role !== "core" && p.role !== "companion") err(`${at("role")}: core | companion expected`);
      if (CORE.includes(name) && p.role !== "core") err(`${at("role")}: ${name} is a core program`);
      const optional = OPTIONAL_PROGRAMS.has(name);
      const fields = ["id", "programData", "sha256", "len", "upgradeAuthority"];
      const nd = fields.filter((f) => p[f] === NOT_DEPLOYED);
      if (nd.length) {
        if (!optional) err(`programs.${name}: ${NOT_DEPLOYED} is only allowed for ${[...OPTIONAL_PROGRAMS].join(", ")}`);
        else if (nd.length !== fields.length) err(`programs.${name}: ${NOT_DEPLOYED} must be set on all of ${fields.join(", ")} or none`);
        continue;
      }
      addr(at("id"), p.id); addr(at("programData"), p.programData);
      if (p.upgradeAuthority !== "BURNED") addr(at("upgradeAuthority"), p.upgradeAuthority);
      if (!isUnset(p.sha256) && !/^[0-9a-f]{64}$/.test(String(p.sha256))) err(`${at("sha256")}: 64 lowercase hex characters expected`);
      if (!isUnset(p.len) && !(Number.isInteger(p.len) && p.len > 0)) err(`${at("len")}: positive integer expected`);
      if (!isUnset(p.id)) { if (ids.has(p.id)) err(`${at("id")}: same id as programs.${ids.get(p.id)}`); ids.set(p.id, name); }
    }
    const pd = new Map();
    for (const [name, p] of Object.entries(progs)) if (p && isPubkey(p.programData)) { if (pd.has(p.programData)) err(`programs.${name}.programData: same as programs.${pd.get(p.programData)}`); pd.set(p.programData, name); }
  }

  // Pyth feeds
  const feeds = m.pythFeeds;
  if (!feeds || typeof feeds !== "object" || !Object.keys(feeds).length) err("pythFeeds: at least one market feed is required");
  else for (const [sym, f] of Object.entries(feeds)) {
    const at = (x) => `pythFeeds.${sym}.${x}`;
    if (!/^[0-9a-f]{64}$/.test(String(f.feedId))) err(`${at("feedId")}: 64 lowercase hex characters (no 0x) expected`);
    else if (KNOWN_FEED_IDS[sym] && f.feedId !== KNOWN_FEED_IDS[sym]) err(`${at("feedId")}: not the Pyth feed id of ${sym}/USD (${KNOWN_FEED_IDS[sym]})`);
    if (!(Number.isInteger(f.shard) && f.shard >= 0 && f.shard <= 0xffff)) err(`${at("shard")}: integer 0..65535 expected`);
    if (f.pushProgram !== m.pythPushProgram) err(`${at("pushProgram")}: must equal pythPushProgram`);
    if (f.owner !== m.pythReceiver) err(`${at("owner")}: must equal pythReceiver`);
    if (typeof f.mode !== "string" || !f.mode) err(`${at("mode")}: required`);
    else {
      if (mainnet && !net.feedModes.includes(f.mode)) err(`${at("mode")}: ${JSON.stringify(f.mode)} is not a mainnet mode (${net.feedModes.join(" | ")})`);
      if (mainnet && /mock|devnet/i.test(f.mode)) err(`${at("mode")}: a mainnet manifest must not carry a ${f.mode} price mode`);
    }
    if (/^[0-9a-f]{64}$/.test(String(f.feedId)) && Number.isInteger(f.shard) && f.shard >= 0 && f.shard <= 0xffff) {
      const d = pythFeedPda(f.feedId, f.shard, PYTH_PUSH_PROGRAM);
      if (f.pda !== d.address) err(`${at("pda")}: ${JSON.stringify(f.pda)} is not the PDA of (shard ${f.shard}, feedId) under the push program (${d.address})`);
      if (f.bump !== d.bump) err(`${at("bump")}: ${JSON.stringify(f.bump)} is not the canonical bump (${d.bump})`);
    }
  }

  // a mainnet manifest must not carry ids from another (devnet) manifest
  if (notIn) {
    const other = new Set();
    const collect = (x) => { if (!x || typeof x !== "object") return; for (const n of Object.keys(x.programs ?? {})) { const p = x.programs[n]; if (isPubkey(p?.id)) other.add(p.id); if (isPubkey(p?.programData)) other.add(p.programData); } for (const v of Object.values(x.singletons ?? {})) if (isPubkey(v)) other.add(v); if (isPubkey(x.dex)) other.add(x.dex); };
    collect(notIn);
    const shared = new Set([PYTH_PUSH_PROGRAM, PYTH_RECEIVER]);
    walk(m, "", (path, v) => { if (isPubkey(v) && other.has(v) && !shared.has(v) && v !== m.mint) err(`${path}: ${v} also appears in the --not-in manifest`); });
  }
  return { errors: [...new Set(errors)], unset };
}

function main(argv) {
  const strict = argv.includes("--strict");
  const ni = argv.indexOf("--not-in");
  const notInPath = ni >= 0 ? argv[ni + 1] : null;
  const files = argv.filter((a, i) => !a.startsWith("--") && !(ni >= 0 && i === ni + 1));
  if (files.length !== 1 || (ni >= 0 && !notInPath)) { console.error("usage: validate-manifest.mjs [--strict] [--not-in <other manifest>] <manifest.json>"); return 2; }
  let m, other = null;
  try { m = JSON.parse(fs.readFileSync(files[0], "utf8")); if (notInPath) other = JSON.parse(fs.readFileSync(notInPath, "utf8")); } catch (e) { console.error(`cannot read manifest: ${e.message}`); return 2; }
  const { errors, unset } = validateManifest(m, { strict, notIn: other });
  if (errors.length) { for (const e of errors) console.error(`INVALID ${e}`); console.error(`${errors.length} problem(s)`); return 1; }
  console.log(`OK ${m.network} ${strict ? "strict" : "shape"}${unset.length ? ` (${unset.length} UNSET value(s) left: template)` : ""}`);
  return 0;
}
if (process.argv[1] && fileURLToPath(import.meta.url) === fs.realpathSync(process.argv[1])) process.exit(main(process.argv.slice(2)));
