#!/usr/bin/env node
// Lean beta monitor: one read-only checker, pluggable checks, OK / WARN / CRIT with machine-readable codes.
//   node ops/monitor/check.mjs --manifest M.json --rpc URL [--rpc URL2 ...] [--indexer URL] [--keeper-health-file F ...]
//        [--once | --interval SECONDS] [--format json|text] [--alerts] [--state-file F] [--heartbeat-file F]
//        [--checks conservation,freshness,keeper,integrity,state] [--deep-every N] [--fee-payer PUBKEY] [--ack-halted CFG,...]
//        [--dex PUBKEY ...] [--test-alert]
// Exit code: 0 all OK, 1 worst is WARN, 2 worst is CRIT (also: monitor error), 64 usage.
// Secrets: the RPC url may carry an API key. Prefer MONITOR_RPC_URL (comma separated, primary first) or --rpc-file PATH over --rpc,
// so the key is not in `ps`. Urls are never printed (host only).
import fs from "node:fs";
import { isMain } from "../lib/ismain.mjs";
import path from "node:path";
import { parseArgs } from "node:util";
import { RpcClient } from "../lib/rpc.mjs";
import { loadManifest, DEFAULTS } from "./config.mjs";
import { makeCtx } from "./ctx.mjs";
import { worst, toJson, crit, warn, ok, SEV } from "./result.mjs";
import { checkConservation } from "./checks/conservation.mjs";
import { checkFreshness } from "./checks/freshness.mjs";
import { checkKeeper } from "./checks/keeper.mjs";
import { checkIntegrity } from "./checks/integrity.mjs";
import { checkState } from "./checks/state.mjs";
import { AlertRouter, sinksFromEnv, sendHeartbeat, testAlert, configFromEnv } from "./alerts.mjs";

export const CHECKS = { conservation: checkConservation, freshness: checkFreshness, state: checkState, integrity: checkIntegrity, keeper: checkKeeper };

/** One pass. Never throws: a check that throws becomes a CRIT MONITOR_CHECK_ERROR (a broken monitor must not look healthy). */
export async function runChecks({ rpc, cfg, opts = {}, state = {}, names = Object.keys(CHECKS), log = () => {} }) {
  const ctx = makeCtx({ rpc, cfg, opts, state, log });
  const results = [];
  // 0. the RPC itself: reachable, right cluster
  let clock;
  try {
    clock = await ctx.clock();
    if (cfg.genesisHash) {
      const g = await rpc.call("getGenesisHash");
      if (g !== cfg.genesisHash) results.push(crit("rpc", "RPC_WRONG_CLUSTER", rpc.activeHost, `RPC genesis ${g} != manifest genesis ${cfg.genesisHash}: pointed at the wrong cluster, all other results are meaningless`));
    }
    if (rpc.stats.failovers > (state.rpcFailovers ?? 0)) { results.push(warn("rpc", "RPC_FAILOVER", rpc.activeHost, `RPC failed over to ${rpc.activeHost} (${rpc.stats.failovers - (state.rpcFailovers ?? 0)} time(s)); primary is unhealthy (RB-6)`)); }
    state.rpcFailovers = rpc.stats.failovers;
  } catch (e) {
    results.push(crit("rpc", "RPC_UNREACHABLE", rpc.activeHost, `no RPC endpoint answered: ${e.message} (RB-6). Chain checks skipped.`));
    return finish(results, null, ctx);
  }
  for (const n of names) {
    const f = CHECKS[n];
    if (!f) { results.push(crit("monitor", "MONITOR_UNKNOWN_CHECK", n, `unknown check ${n}`)); continue; }
    try { results.push(...(await f(ctx))); }
    catch (e) { results.push(crit(n, "MONITOR_CHECK_ERROR", n, `check ${n} threw: ${String(e.message).slice(0, 300)}`)); }
  }
  if (ctx.skipped.length) results.push(warn("monitor", "MONITOR_UNPARSED_ACCOUNTS", "chain", `${ctx.skipped.length} program account(s) matched a filter but did not parse (layout drift?): ${ctx.skipped.slice(0, 2).join("; ")}`));
  return finish(results, clock, ctx);
}

function finish(results, clock, ctx) {
  const counts = { OK: 0, WARN: 0, CRIT: 0 };
  for (const r of results) counts[r.severity]++;
  return { at: new Date().toISOString(), slot: clock?.slot ?? null, unixTimestamp: clock?.unixTimestamp ?? null, rpcHost: ctx.rpc.activeHost, rpcCalls: ctx.rpc.stats.calls, worst: worst(results), counts, results };
}

export function formatText(rep, { showOk = false } = {}) {
  const lines = [`${rep.at}  worst=${rep.worst}  OK ${rep.counts.OK}  WARN ${rep.counts.WARN}  CRIT ${rep.counts.CRIT}  slot ${rep.slot}  rpc ${rep.rpcHost} (${rep.rpcCalls} calls)`];
  const sorted = [...rep.results].sort((a, b) => SEV[b.severity] - SEV[a.severity]);
  for (const r of sorted) if (showOk || r.severity !== "OK") lines.push(`${r.severity.padEnd(4)} ${r.code.padEnd(26)} ${r.subject}  ${r.reason}`);
  if (!showOk) for (const r of sorted) if (r.severity === "OK" && /SUMMARY|_OK$/.test(r.code)) lines.push(`ok   ${r.code.padEnd(26)} ${r.subject}  ${r.reason}`);
  return lines.join("\n");
}

const loadState = (f) => { try { return JSON.parse(fs.readFileSync(f, "utf8")); } catch { return {}; } };
const saveState = (f, s) => { const t = `${f}.${process.pid}.tmp`; fs.writeFileSync(t, toJson(s)); fs.renameSync(t, f); };

async function main() {
  let a;
  try {
    a = parseArgs({ options: {
      manifest: { type: "string" }, rpc: { type: "string", multiple: true }, "rpc-file": { type: "string" }, indexer: { type: "string" },
      "keeper-health-file": { type: "string", multiple: true }, once: { type: "boolean" }, interval: { type: "string" }, format: { type: "string", default: "text" },
      alerts: { type: "boolean" }, "state-file": { type: "string" }, "heartbeat-file": { type: "string" }, checks: { type: "string" }, "deep-every": { type: "string" },
      "fee-payer": { type: "string" }, "ack-halted": { type: "string" }, dex: { type: "string", multiple: true }, "test-alert": { type: "boolean" }, "show-ok": { type: "boolean" }, help: { type: "boolean", short: "h" },
    } }).values;
  } catch (e) { console.error(e.message); process.exit(64); }
  if (a.help) { console.log(fs.readFileSync(new URL(import.meta.url), "utf8").split("\n").filter((l) => l.startsWith("//")).map((l) => l.slice(3)).join("\n")); return; }
  if (a["test-alert"]) {
    const r = await testAlert(sinksFromEnv(process.env));
    console.log(JSON.stringify(r, null, 1)); process.exit(r.sent?.some((x) => !x.ok) ? 2 : 0);
  }
  if (!a.manifest) { console.error("--manifest is required"); process.exit(64); }
  let urls = a.rpc ?? [];
  if (a["rpc-file"]) urls = urls.concat(fs.readFileSync(a["rpc-file"], "utf8").split(/[\s,]+/).filter(Boolean));
  if (!urls.length && process.env.MONITOR_RPC_URL) urls = process.env.MONITOR_RPC_URL.split(",").map((s) => s.trim()).filter(Boolean);
  if (!urls.length && process.env.MONITOR_RPC_URL_FILE) urls = fs.readFileSync(process.env.MONITOR_RPC_URL_FILE, "utf8").split(/[\s,]+/).filter(Boolean);
  if (!urls.length) { console.error("no RPC url: --rpc, --rpc-file, MONITOR_RPC_URL or MONITOR_RPC_URL_FILE"); process.exit(64); }
  const cfg = loadManifest(a.manifest);
  for (const d of a.dex ?? []) if (!cfg.dexes.some((x) => x.dex === d)) cfg.dexes.push({ label: `dex-${d.slice(0, 6)}`, dex: d });
  const names = a.checks ? a.checks.split(",") : Object.keys(CHECKS);
  const rpc = new RpcClient(urls);
  const stateFile = a["state-file"] ?? null;
  const state = stateFile ? loadState(stateFile) : {};
  const sinks = a.alerts ? sinksFromEnv(process.env) : [];
  if (a.alerts && !sinks.length) { console.error("warning: --alerts given but no alert sink is configured (see ops/ALERTS.md); alerts go to stdout"); sinks.push(...sinksFromEnv({ ALERT_STDOUT: "1" })); }
  const router = a.alerts ? new AlertRouter({ sinks, state, config: configFromEnv(), log: (m) => console.error(m) }) : null;
  const opts = {
    keeperHealthFiles: a["keeper-health-file"] ?? [], indexer: a.indexer ?? null, feePayer: a["fee-payer"] ?? process.env.KEEPER_FEE_PAYER ?? null,
    deepEvery: Number(a["deep-every"] ?? cfg.thresholds.deepEvery), ackHalted: a["ack-halted"] ? a["ack-halted"].split(",") : [],
  };
  const env = process.env;
  if (env.KEEPER_SOL_FLOOR) cfg.thresholds.solFloorWarn = Number(env.KEEPER_SOL_FLOOR);
  if (env.KEEPER_SOL_CRIT_FLOOR) cfg.thresholds.solFloorCrit = Number(env.KEEPER_SOL_CRIT_FLOOR);
  if (env.KEEPER_SOL_CEILING) cfg.thresholds.solCeiling = Number(env.KEEPER_SOL_CEILING);
  void DEFAULTS; void path;
  const once = a.once || !a.interval;
  let stop = false;
  process.on("SIGINT", () => { stop = true; }); process.on("SIGTERM", () => { stop = true; });
  let last;
  do {
    let rep, okRun = true;
    try { rep = await runChecks({ rpc, cfg, opts, state, names }); }
    catch (e) { okRun = false; rep = { at: new Date().toISOString(), worst: "CRIT", counts: { OK: 0, WARN: 0, CRIT: 1 }, rpcHost: rpc.activeHost, rpcCalls: rpc.stats.calls, slot: null, results: [crit("monitor", "MONITOR_FAILED", "monitor", e.message)] }; }
    if (router) { try { await router.process(rep.results); } catch (e) { console.error(`alert routing failed: ${e.message}`); okRun = false; } }
    if (stateFile) saveState(stateFile, state);
    console.log(a.format === "json" ? toJson(rep, a.once ? 2 : undefined) : formatText(rep, { showOk: a["show-ok"] }));
    await sendHeartbeat({ env, file: a["heartbeat-file"], okRun });
    last = rep;
    if (!once && !stop) await new Promise((r) => setTimeout(r, Number(a.interval) * 1000));
  } while (!once && !stop);
  process.exit(last.worst === "CRIT" ? 2 : last.worst === "WARN" ? 1 : 0);
}

if (isMain(import.meta.url)) main().catch((e) => { console.error(`monitor error: ${e.message}`); process.exit(2); });
export { ok };
