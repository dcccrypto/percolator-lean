#!/usr/bin/env node
// Lean beta monitor: one read-only checker, pluggable checks, OK / WARN / CRIT with machine-readable codes.
//   node ops/monitor/check.mjs --manifest M.json --rpc URL [--rpc URL2 ...] [--indexer URL] [--keeper-health-file F ...]
//        [--once | --interval SECONDS] [--format json|text] [--alerts] [--state-file F] [--heartbeat-file F]
//        [--checks conservation,freshness,keeper,integrity,state] [--deep-every N] [--fee-payer PUBKEY] [--ack-halted CFG,...] [--ack-surplus DEX,...|all]
//        [--dex PUBKEY ...] [--cluster devnet|testnet|mainnet-beta|localnet] [--test-alert]
// --cluster: needed when the manifest has no genesisHash and an RPC url is not a loopback address (env MONITOR_CLUSTER). Without a genesis hash the
//   per-endpoint cluster check is off, so the monitor refuses to start (exit 64) rather than let a failover read another cluster.
// --alerts: needs a REAL sink (Telegram, Slack, Discord, webhook; stdout is only a log) and a sound sink configuration, else exit 64 (and a /fail heartbeat).
// Exit code: 0 all OK, 1 worst is WARN, 2 worst is CRIT (also: monitor error), 64 usage.
// Secrets: the RPC url may carry an API key. Prefer MONITOR_RPC_URL (comma separated, primary first) or --rpc-file PATH over --rpc,
// so the key is not in `ps`. Urls are never printed (host only).
import fs from "node:fs";
import { isMain } from "../lib/ismain.mjs";
import path from "node:path";
import { parseArgs } from "node:util";
import { RpcClient } from "../lib/rpc.mjs";
import { isPubkey } from "../lib/base58.mjs";
import { resolveGenesis } from "../lib/genesis.mjs";
import { loadManifest, DEFAULTS } from "./config.mjs";
import { makeCtx } from "./ctx.mjs";
import { worst, toJson, crit, warn, ok, SEV } from "./result.mjs";
import { checkConservation } from "./checks/conservation.mjs";
import { checkFreshness } from "./checks/freshness.mjs";
import { checkKeeper } from "./checks/keeper.mjs";
import { checkIntegrity } from "./checks/integrity.mjs";
import { checkState } from "./checks/state.mjs";
import { AlertRouter, sinksFromEnv, sendHeartbeat, testAlert, configFromEnv, sinkConfigProblems, hasRealSink } from "./alerts.mjs";

export const CHECKS = { conservation: checkConservation, freshness: checkFreshness, state: checkState, integrity: checkIntegrity, keeper: checkKeeper };

/** One pass. Never throws: a check that throws becomes a CRIT MONITOR_CHECK_ERROR (a broken monitor must not look healthy).
 *  The report carries `ran`: the checks that COMPLETED this pass. The alert router only resolves alerts of checks that ran, so an RPC outage
 *  (or a check that threw, or a --checks subset) can never announce RESOLVED for a fund-loss alert it did not re-evaluate.
 *  Two more ways a check that ran can still be blind, both reported as "not evaluated" instead of "clear":
 *   - the RPC itself is untrustworthy this pass (RPC_CLOCK_LAG: stuck node; wrong cluster on the active host): NO chain check counts as ran;
 *   - a check skipped part of its work (conservation portfolio sum on a --deep-every skip pass): it returns `rs.notEvaluated` = [{ code, subject }]
 *     and the report carries them as `notEvaluated` so the router leaves exactly those alerts alone. */
export async function runChecks({ rpc, cfg, opts = {}, state = {}, names = Object.keys(CHECKS), log = () => {} }) {
  const ctx = makeCtx({ rpc, cfg, opts, state, log });
  const results = [], ran = [], notEvaluated = [], f0 = rpc.stats.failovers;
  let unreliable = false; // the RPC answered, but its answers cannot be used to clear anything
  for (const e of cfg.configErrors ?? []) results.push(crit("config", e.code, e.subject, e.reason));
  // 0. the RPC itself: reachable, right cluster, not stuck
  let clock;
  try {
    clock = await ctx.clock();
    for (const w of rpc.wrongClusterEndpoints?.() ?? []) results.push(crit("rpc", "RPC_WRONG_CLUSTER", w.host, `RPC endpoint ${w.host} serves genesis ${w.genesis}, not the manifest's ${cfg.genesisHash}: it was NOT used; remove it from the rpc list (a mixed list is a misconfiguration)`));
    if (cfg.genesisHash) {
      const g = await rpc.call("getGenesisHash");
      if (g !== cfg.genesisHash) { unreliable = true; results.push(crit("rpc", "RPC_WRONG_CLUSTER", rpc.activeHost, `RPC genesis ${g} != manifest genesis ${cfg.genesisHash}: pointed at the wrong cluster, all other results are meaningless`)); }
    }
    // WARN on every pass that is served by a fallback (or that had to fail over): a `--once` process (cron, launchd, systemd) starts on the
    // primary each time, so counting failovers against the previous pass would page once and then go quiet while the primary stays dead.
    if ((rpc.active ?? 0) !== 0 || rpc.stats.failovers > f0) results.push(warn("rpc", "RPC_FAILOVER", rpc.activeHost, `this pass was served by fallback ${rpc.activeHost} (${rpc.stats.failovers - f0} failover(s) in this pass): the primary endpoint is unhealthy (RB-6)`));
    // A stuck or lagging node answers every read with an old but self-consistent snapshot, and every age below is computed against ITS clock.
    const lag = Number(BigInt(Math.floor((opts.nowMs ?? Date.now()) / 1000)) - clock.unixTimestamp), limit = cfg.thresholds.clockLagSec;
    if (Math.abs(lag) > limit) unreliable = true;
    if (Math.abs(lag) > limit) results.push(crit("rpc", "RPC_CLOCK_LAG", rpc.activeHost, `cluster clock (Clock sysvar, slot ${clock.slot}) is ${lag > 0 ? `${lag}s BEHIND` : `${-lag}s AHEAD of`} this host's wall clock (limit ${limit}s): the RPC node is stuck/lagging (or this host's clock is wrong). Every age and balance below comes from that snapshot and cannot be trusted (RB-6)`, { lagSec: lag, limitSec: limit, slot: clock.slot }));
    if (opts.stateStatus && opts.stateStatus !== "ok" && opts.requireState) results.push(warn("monitor", "MONITOR_NO_STATE", "state-file", `${opts.stateStatus === "none" ? "no --state-file is configured" : opts.stateStatus === "missing" ? "the state file did not exist (first pass, or it was deleted)" : "the state file is corrupt or unreadable and was ignored"}: the surplus-shrink check (CONS_SURPLUS_DECREASED) and the integrity cache need the previous pass. Set MONITOR_STATE_FILE to a persistent path`));
    ran.push("rpc");
  } catch (e) {
    const wc = rpc.wrongClusterEndpoints?.() ?? [];
    if (wc.length) for (const w of wc) results.push(crit("rpc", "RPC_WRONG_CLUSTER", w.host, `RPC endpoint ${w.host} serves genesis ${w.genesis}, not the manifest's ${cfg.genesisHash}: it was not used`));
    results.push(crit("rpc", "RPC_UNREACHABLE", rpc.activeHost, `no usable RPC endpoint answered: ${e.message} (RB-6). Chain checks skipped.`));
    return finish(results, null, ctx, ran);
  }
  for (const n of names) {
    const f = CHECKS[n];
    if (!f) { results.push(crit("monitor", "MONITOR_UNKNOWN_CHECK", n, `unknown check ${n}`)); continue; }
    try {
      const rs = await f(ctx); results.push(...rs);
      // a check that reported "could not read" did not re-evaluate its subjects; on an untrustworthy RPC nothing was evaluated at all
      if (!unreliable && !rs.some((r) => r.data?.incomplete)) { ran.push(n); for (const x of rs.notEvaluated ?? []) notEvaluated.push({ check: n, ...x }); }
    }
    catch (e) { results.push(crit(n, "MONITOR_CHECK_ERROR", n, `check ${n} threw: ${String(e.message).slice(0, 300)}`)); }
  }
  if (ctx.skipped.length) results.push(warn("monitor", "MONITOR_UNPARSED_ACCOUNTS", "chain", `${ctx.skipped.length} program account(s) matched a filter but did not parse (layout drift?): ${ctx.skipped.slice(0, 2).join("; ")}`));
  ran.push("monitor", "config");
  return finish(results, clock, ctx, ran, notEvaluated);
}

function finish(results, clock, ctx, ran = [], notEvaluated = []) {
  const counts = { OK: 0, WARN: 0, CRIT: 0 };
  for (const r of results) counts[r.severity]++;
  return { at: new Date().toISOString(), slot: clock?.slot ?? null, unixTimestamp: clock?.unixTimestamp ?? null, rpcHost: ctx.rpc.activeHost, rpcCalls: ctx.rpc.stats.calls, worst: worst(results), counts, ran, notEvaluated, results };
}

export function formatText(rep, { showOk = false } = {}) {
  const lines = [`${rep.at}  worst=${rep.worst}  OK ${rep.counts.OK}  WARN ${rep.counts.WARN}  CRIT ${rep.counts.CRIT}  slot ${rep.slot}  rpc ${rep.rpcHost} (${rep.rpcCalls} calls)`];
  const sorted = [...rep.results].sort((a, b) => SEV[b.severity] - SEV[a.severity]);
  for (const r of sorted) if (showOk || r.severity !== "OK") lines.push(`${r.severity.padEnd(4)} ${r.code.padEnd(26)} ${r.subject}  ${r.reason}`);
  if (!showOk) for (const r of sorted) if (r.severity === "OK" && /SUMMARY|_OK$/.test(r.code)) lines.push(`ok   ${r.code.padEnd(26)} ${r.subject}  ${r.reason}`);
  return lines.join("\n");
}

/** -> { state, status }: status ok | missing (no such file) | corrupt (unreadable / not a JSON object). A bad file is never trusted, and never silent. */
export const loadState = (f) => {
  let raw;
  try { raw = fs.readFileSync(f, "utf8"); } catch (e) { return { state: {}, status: e.code === "ENOENT" ? "missing" : "corrupt" }; }
  try { const j = JSON.parse(raw); if (j && typeof j === "object" && !Array.isArray(j)) return { state: j, status: "ok" }; } catch { /* fall through */ }
  return { state: {}, status: "corrupt" };
};
const saveState = (f, s) => { const t = `${f}.${process.pid}.tmp`; fs.writeFileSync(t, toJson(s)); fs.renameSync(t, f); };

async function main() {
  let a;
  try {
    a = parseArgs({ options: {
      manifest: { type: "string" }, rpc: { type: "string", multiple: true }, "rpc-file": { type: "string" }, indexer: { type: "string" },
      "keeper-health-file": { type: "string", multiple: true }, once: { type: "boolean" }, interval: { type: "string" }, format: { type: "string", default: "text" },
      alerts: { type: "boolean" }, "state-file": { type: "string" }, "heartbeat-file": { type: "string" }, checks: { type: "string" }, "deep-every": { type: "string" },
      "fee-payer": { type: "string" }, cluster: { type: "string" }, "ack-surplus": { type: "string" }, "ack-halted": { type: "string" }, dex: { type: "string", multiple: true }, "test-alert": { type: "boolean" }, "show-ok": { type: "boolean" }, help: { type: "boolean", short: "h" },
    } }).values;
  } catch (e) { console.error(e.message); process.exit(64); }
  if (a.help) { console.log(fs.readFileSync(new URL(import.meta.url), "utf8").split("\n").filter((l) => l.startsWith("//")).map((l) => l.slice(3)).join("\n")); return; }
  if (a["test-alert"]) {
    const r = await testAlert(sinksFromEnv(process.env));
    console.log(JSON.stringify(r, null, 1)); process.exit(r.sent?.some((x) => !x.ok) || !r.delivered ? 2 : 0);
  }
  if (!a.manifest) { console.error("--manifest is required"); process.exit(64); }
  let urls = a.rpc ?? [];
  if (a["rpc-file"]) urls = urls.concat(fs.readFileSync(a["rpc-file"], "utf8").split(/[\s,]+/).filter(Boolean));
  if (!urls.length && process.env.MONITOR_RPC_URL) urls = process.env.MONITOR_RPC_URL.split(",").map((s) => s.trim()).filter(Boolean);
  if (!urls.length && process.env.MONITOR_RPC_URL_FILE) urls = fs.readFileSync(process.env.MONITOR_RPC_URL_FILE, "utf8").split(/[\s,]+/).filter(Boolean);
  if (!urls.length) { console.error("no RPC url: --rpc, --rpc-file, MONITOR_RPC_URL or MONITOR_RPC_URL_FILE"); process.exit(64); }
  const cfg = loadManifest(a.manifest);
  try { cfg.genesisHash = resolveGenesis({ manifestGenesis: cfg.genesisHash, cluster: a.cluster ?? (process.env.MONITOR_CLUSTER || undefined), urls }); } catch (e) { console.error(e.message); process.exit(64); }
  for (const d of a.dex ?? []) {
    if (!isPubkey(d)) cfg.configErrors.push({ code: "CONFIG_BAD_DEX", subject: "--dex", reason: `--dex ${JSON.stringify(String(d)).slice(0, 80)} is not a valid public key` });
    else if (!cfg.dexes.some((x) => x.dex === d)) { let l = `dex-${d.slice(0, 6)}`, n = 2; const base = l; while (cfg.dexes.some((x) => x.label === l)) l = `${base}-${n++}`; cfg.dexes.push({ label: l, dex: d }); }
  }
  const names = a.checks ? a.checks.split(",") : Object.keys(CHECKS);
  const rpc = new RpcClient(urls, { expectGenesis: cfg.genesisHash }); // every endpoint's genesis is checked before it is used (failover cannot change cluster silently)
  const stateFile = a["state-file"] ?? null;
  const loaded = stateFile ? loadState(stateFile) : { state: {}, status: "none" };
  const state = loaded.state;
  const sinks = a.alerts ? sinksFromEnv(process.env) : [];
  if (a.alerts) {
    const problems = sinkConfigProblems(process.env);
    if (problems.length || !hasRealSink(sinks)) {
      console.error(`--alerts: ${problems.length ? `the alert sink configuration is broken: ${problems.join("; ")}` : "no real alert sink is configured (Telegram, Slack, Discord or webhook; ALERT_STDOUT is only a log and does not count)"}. Refusing to run a monitor that cannot page anyone (see ops/ALERTS.md).`);
      await sendHeartbeat({ env: process.env, file: a["heartbeat-file"], okRun: false }); // best effort: tell the dead man's switch this monitor is not healthy
      process.exit(64);
    }
  }
  const router = a.alerts ? new AlertRouter({ sinks, state, config: configFromEnv(), log: (m) => console.error(m) }) : null;
  const opts = {
    keeperHealthFiles: a["keeper-health-file"] ?? [], indexer: a.indexer ?? null, feePayer: a["fee-payer"] ?? process.env.KEEPER_FEE_PAYER ?? null,
    deepEvery: Number(a["deep-every"] ?? cfg.thresholds.deepEvery), ackHalted: a["ack-halted"] ? a["ack-halted"].split(",") : [], ackSurplus: a["ack-surplus"] ? a["ack-surplus"].split(",") : [],
    stateStatus: loaded.status, requireState: !!(a.alerts || a.interval) || loaded.status === "corrupt",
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
    if (router) {
      try {
        await router.process(rep.results, Date.now(), { ran: rep.ran ?? [], notEvaluated: rep.notEvaluated ?? [] });
        if (router.lastFailed > 0) { console.error(`alert delivery FAILED for ${router.lastFailed} notification(s): no real sink accepted them (stdout does not count); they are retried next pass`); okRun = false; }
      } catch (e) { console.error(`alert routing failed: ${e.message}`); okRun = false; }
    }
    if (stateFile) { saveState(stateFile, state); opts.stateStatus = "ok"; }
    console.log(a.format === "json" ? toJson(rep, a.once ? 2 : undefined) : formatText(rep, { showOk: a["show-ok"] }));
    await sendHeartbeat({ env, file: a["heartbeat-file"], okRun });
    last = rep;
    if (!once && !stop) await new Promise((r) => setTimeout(r, Number(a.interval) * 1000));
  } while (!once && !stop);
  process.exit(last.worst === "CRIT" ? 2 : last.worst === "WARN" ? 1 : 0);
}

if (isMain(import.meta.url)) main().catch((e) => { console.error(`monitor error: ${e.message}`); process.exit(2); });
export { ok };
