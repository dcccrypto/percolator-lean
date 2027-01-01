// Check (c): keeper liveness, fee-payer balance, indexer health and indexer lag.
//
// Keeper health file (written by the keeper every few seconds; svc/lean-keeper scripts/lean-health.sh reads the same files):
//   { writtenAt: ISO, health: { code: 0 ok | 1 degraded | 2,3 down, uptimeSec, reasons[],
//       crank: { lastOkMs, consecutiveErrors, staleMarkets, lastSlot }, relay: { lastOkMs, consecutiveErrors, halted, perMarket{...} } } }
// File age comes from writtenAt (fallback: mtime). lean-health.sh calls a file older than 90 s DOWN; we WARN at 60 s, CRIT at 120 s.
//
// Indexer GET /health (lean-indexer src/lean/service.ts): { ok, status: ok|catching-up|degraded|stale, behind, lastPassAgeSec,
//   passes, lastError, newestSlot, counts, skippedSignatures }. 503 when no pass completed for 5 minutes.
import fs from "node:fs";
import { ok, warn, crit } from "../result.mjs";

const C = "keeper";

export async function checkKeeper(ctx) {
  const out = [], o = ctx.opts;
  for (const f of o.keeperHealthFiles ?? []) out.push(...keeperFile(ctx, f));
  if (o.feePayer) out.push(...(await feePayer(ctx)));
  if (o.indexer) out.push(...(await indexer(ctx)));
  if (!(o.keeperHealthFiles ?? []).length && !o.feePayer && !o.indexer) out.push(warn(C, "KEEPER_NOT_CONFIGURED", "keeper", "no keeper health file, fee payer or indexer url given: keeper/indexer liveness is not monitored"));
  return out;
}

export function keeperFile(ctx, file, roles = ["crank", "relay"]) {
  const th = ctx.th, now = ctx.opts.nowMs ?? Date.now(), name = `keeper:${file.split("/").pop()}`, out = [];
  let raw, mtimeMs;
  try { raw = fs.readFileSync(file, "utf8"); mtimeMs = fs.statSync(file).mtimeMs; }
  catch (e) { return [crit(C, "KEEPER_FILE_MISSING", name, `keeper health file unreadable: ${e.code ?? e.message} (keeper not running or wrong path)`, { file, incomplete: true })]; }
  let j;
  try { j = JSON.parse(raw); } catch { return [crit(C, "KEEPER_FILE_CORRUPT", name, "keeper health file is not valid JSON", { file, incomplete: true })]; }
  const h = j.health ?? j;
  const writtenMs = j.writtenAt && !Number.isNaN(Date.parse(j.writtenAt)) ? Date.parse(j.writtenAt) : mtimeMs;
  const fileAge = Math.max(0, Math.round((now - writtenMs) / 1000));
  const data = { file, fileAgeSec: fileAge, code: h.code, uptimeSec: h.uptimeSec };
  if (fileAge >= th.keeperFileCritSec) out.push(crit(C, "KEEPER_FILE_STALE", name, `health file is ${fileAge}s old (crit at ${th.keeperFileCritSec}s): the keeper is down or hung (RB-1)`, data));
  else if (fileAge >= th.keeperFileWarnSec) out.push(warn(C, "KEEPER_FILE_AGE", name, `health file is ${fileAge}s old (warn at ${th.keeperFileWarnSec}s)`, data));
  if (h.code === 2 || h.code === 3) out.push(crit(C, "KEEPER_CODE_DOWN", name, `keeper reports code ${h.code}: ${(h.reasons ?? [])[0] ?? "no reason given"}`, data));
  else if (h.code === 1) out.push(warn(C, "KEEPER_CODE_DEGRADED", name, `keeper reports degraded (code 1): ${(h.reasons ?? [])[0] ?? "no reason given"}`, data));
  // markets that it should serve and leaves out for want of room (LEAN_MAX_MARKETS): their price stands still for whoever trades there, however healthy the rest is
  const cut = Number(h.markets?.cut ?? 0);
  if (cut > 0) out.push(crit(C, "KEEPER_MARKETS_LEFT_OUT", name, `${cut} market(s) get no price: the keeper serves ${h.markets.served ?? "?"} and has no room for more (raise LEAN_MAX_MARKETS and LEAN_RPC_PER_MIN, RB-1)`, { ...data, served: h.markets.served, cut }));
  // the rewrite-v1 keeper says whether it signs: a dry one reads and decides and does nothing, with code 0
  if (h.rules === "rewrite-v1" && h.mode !== "live") out.push(crit(C, "KEEPER_NOT_LIVE", name, `the keeper runs in ${h.mode ?? "an unknown"} mode: it sends no transaction (start it live, RB-1)`, data));
  for (const role of roles) {
    const r = h[role];
    if (!r || typeof r !== "object") continue;
    if (typeof r.lastOkMs === "number") {
      const age = Math.max(0, Math.round((now - r.lastOkMs) / 1000));
      if (age >= th.keeperOkCritSec) out.push(crit(C, "KEEPER_LAST_OK_CRIT", `${name}/${role}`, `last successful ${role} tick was ${age}s ago (crit at ${th.keeperOkCritSec}s)`, { ...data, role, lastOkAgeSec: age }));
      else if (age >= th.keeperOkWarnSec) out.push(warn(C, "KEEPER_LAST_OK_WARN", `${name}/${role}`, `last successful ${role} tick was ${age}s ago (warn at ${th.keeperOkWarnSec}s)`, { ...data, role, lastOkAgeSec: age }));
    }
    const ce = Number(r.consecutiveErrors ?? 0);
    if (ce >= th.keeperErrCrit) out.push(crit(C, "KEEPER_ERRORS_CRIT", `${name}/${role}`, `${ce} consecutive ${role} tick errors`, { ...data, role, consecutiveErrors: ce }));
    else if (ce >= th.keeperErrWarn) out.push(warn(C, "KEEPER_ERRORS_WARN", `${name}/${role}`, `${ce} consecutive ${role} tick errors`, { ...data, role, consecutiveErrors: ce }));
  }
  const stale = Number(h.crank?.staleMarkets ?? 0);
  if (stale > 0) out.push(warn(C, "KEEPER_STALE_MARKETS", name, `keeper reports ${stale} market(s) with a stale oracle (alarm from the keeper itself)`, { ...data, staleMarkets: stale }));
  if (!out.length) out.push(ok(C, "KEEPER_OK", name, `health file ${fileAge}s old, code ${h.code ?? "?"}, uptime ${h.uptimeSec ?? "?"}s`, data));
  return out;
}

export async function feePayer(ctx) {
  const th = ctx.th, key = ctx.opts.feePayer, subject = "keeper-fee-payer";
  const r = await ctx.rpc.read("getBalance", [key, { commitment: "confirmed" }]); // read: the slot of the answer is recorded (a lagging node must not show a fee payer that is no longer there)
  const sol = Number(r.value) / 1e9, data = { feePayer: key, lamports: BigInt(r.value), sol };
  if (sol < th.solFloorCrit) return [crit(C, "FEEPAYER_CRIT_LOW", subject, `fee payer holds ${sol.toFixed(4)} SOL, below the critical floor ${th.solFloorCrit}: cranks will stop (RB-1)`, data)];
  if (sol < th.solFloorWarn) return [warn(C, "FEEPAYER_LOW", subject, `fee payer holds ${sol.toFixed(4)} SOL, below the floor ${th.solFloorWarn}`, data)];
  if (th.solCeiling !== null && th.solCeiling !== undefined && sol > th.solCeiling) return [warn(C, "FEEPAYER_HIGH", subject, `fee payer holds ${sol.toFixed(4)} SOL, above the ceiling ${th.solCeiling}: a hot key should not hold this much`, data)];
  return [ok(C, "FEEPAYER_OK", subject, `${sol.toFixed(4)} SOL`, data)];
}

export async function indexer(ctx) {
  const th = ctx.th, base = ctx.opts.indexer.replace(/\/+$/, ""), subject = "indexer", f = ctx.opts.fetch ?? globalThis.fetch;
  let j, status;
  try {
    const res = await f(`${base}/health`, { signal: AbortSignal.timeout(10_000) });
    status = res.status; j = await res.json();
  } catch (e) { return [crit(C, "INDEXER_UNREACHABLE", subject, `GET /health failed: ${e.message}`, { incomplete: true })]; }
  const out = [], data = { httpStatus: status, status: j.status, behind: j.behind, lastPassAgeSec: j.lastPassAgeSec, newestSlot: j.newestSlot };
  if (j.ok === false || status >= 500) out.push(crit(C, "INDEXER_NOT_OK", subject, `indexer reports ok=false (status ${j.status}, HTTP ${status}): no pass completed recently (RB-7)`, data));
  else if (j.status === "degraded") out.push(warn(C, "INDEXER_DEGRADED", subject, `indexer degraded: ${j.skippedSignatures ?? "?"} transactions given up on; lastError "${String(j.lastError ?? "").slice(0, 120)}"`, data));
  else if (j.status === "catching-up" || j.behind) out.push(warn(C, "INDEXER_BEHIND", subject, `indexer is catching up (behind=${j.behind})`, data));
  if (typeof j.lastPassAgeSec === "number") {
    if (j.lastPassAgeSec >= th.indexerPassCritSec) out.push(crit(C, "INDEXER_PASS_AGE_CRIT", subject, `last indexer pass ${j.lastPassAgeSec}s ago (crit at ${th.indexerPassCritSec}s)`, data));
    else if (j.lastPassAgeSec >= th.indexerPassWarnSec) out.push(warn(C, "INDEXER_PASS_AGE_WARN", subject, `last indexer pass ${j.lastPassAgeSec}s ago (warn at ${th.indexerPassWarnSec}s)`, data));
  }
  if (j.lastError && j.ok !== false && j.status === "ok") out.push(warn(C, "INDEXER_LAST_ERROR", subject, `lastError: ${String(j.lastError).slice(0, 160)}`, data));
  // lag vs chain: newestSlot is the slot of the newest PROCESSED transaction, so on a quiet chain it trails the tip without any fault.
  // The lag alarm therefore applies only when the indexer says it is `behind`, never on an idle chain. `catching-up` without `behind` is no lag (INDEXER_BEHIND says it),
  // and a newestSlot of 0 names no slot: a process that has processed nothing yet.
  if (j.behind && Number(j.newestSlot) > 0) {
    const clock = await ctx.clock(), lag = clock.slot - BigInt(j.newestSlot);
    data.lagSlots = lag;
    if (lag >= BigInt(th.indexerLagCritSlots)) out.push(crit(C, "INDEXER_LAG_CRIT", subject, `indexer is behind and ${lag} slots behind the chain (crit at ${th.indexerLagCritSlots})`, data));
    else if (lag >= BigInt(th.indexerLagWarnSlots)) out.push(warn(C, "INDEXER_LAG_WARN", subject, `indexer is behind and ${lag} slots behind the chain (warn at ${th.indexerLagWarnSlots})`, data));
  }
  if (!out.length) out.push(ok(C, "INDEXER_OK", subject, `ok, pass ${j.lastPassAgeSec}s ago, newest slot ${j.newestSlot}`, data));
  return out;
}
