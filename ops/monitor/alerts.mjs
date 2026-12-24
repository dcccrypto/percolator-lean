// Alert routing: sinks (Telegram, Slack, Discord, generic webhook, stdout), dedupe, confirmation, flap suppression,
// escalation and a dead man's switch heartbeat. Credentials come ONLY from the environment or from files named by the
// environment (VAR or VAR_FILE); nothing is read from the repo and nothing secret is ever logged (a failing sink reports its
// name and the HTTP status, never the URL, which for Telegram contains the bot token).
//
// Environment (all optional; a sink is configured when its secret is present):
//   ALERT_TELEGRAM_TOKEN | ALERT_TELEGRAM_TOKEN_FILE   + ALERT_TELEGRAM_CHAT_ID [+ ALERT_TELEGRAM_ESCALATION_CHAT_ID]
//   ALERT_SLACK_WEBHOOK  | ALERT_SLACK_WEBHOOK_FILE
//   ALERT_DISCORD_WEBHOOK| ALERT_DISCORD_WEBHOOK_FILE
//   ALERT_WEBHOOK_URL    | ALERT_WEBHOOK_URL_FILE        (+ ALERT_WEBHOOK_ESCALATION_URL | _FILE)
//   ALERT_STDOUT=1                                       (print alerts to stdout: a LOG copy only, see below)
//
// stdout is a log, not a pager: it is never counted as a delivery. A notification that only stdout accepted is "undelivered" (retried every pass,
// the pass is reported failed, /fail heartbeat), and `--alerts` / `--watch-heartbeat` refuse to start without at least one real sink (Telegram, Slack,
// Discord, webhook). A sink that is half configured (token without chat id, a *_FILE that is set but unreadable or empty) is a startup error too:
// silently dropping it would leave stdout as the only "sink" and every alert would go to a log file nobody reads.
//   ALERT_HEARTBEAT_URL  | ALERT_HEARTBEAT_URL_FILE      (dead man's switch ping target, e.g. a healthchecks.io check URL)
//   ALERT_ESCALATE_AFTER_MIN (30)  ALERT_CONFIRM_WARN (2)  ALERT_CONFIRM_CRIT (1)  ALERT_REPEAT_CRIT_MIN (30)  ALERT_REPEAT_WARN_MIN (240)
//   ALERT_FLAP_MAX (4)  ALERT_FLAP_WINDOW_MIN (30)  ALERT_RESOLVE_CONFIRM (2)
import fs from "node:fs";
import { isMain } from "../lib/ismain.mjs";

export function readSecret(env, name) {
  const v = env[name];
  if (v) return String(v).trim();
  const f = env[`${name}_FILE`];
  if (f) { try { return fs.readFileSync(f, "utf8").trim(); } catch { return null; } }
  return null;
}

const post = async (fetchFn, url, body, name) => {
  let res;
  try { res = await fetchFn(url, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body), redirect: "error", signal: AbortSignal.timeout(10_000) }); } // a 301/302 on a POST is followed as a GET and answers 200 without delivering anything: refuse redirects
  catch (e) { throw new Error(`sink ${name} failed: ${e.name === "TimeoutError" ? "timeout" : "network error"}`); }
  if (!res.ok) throw new Error(`sink ${name} failed: HTTP ${res.status}`);
};

const SECRET_NAMES = ["ALERT_TELEGRAM_TOKEN", "ALERT_SLACK_WEBHOOK", "ALERT_DISCORD_WEBHOOK", "ALERT_WEBHOOK_URL", "ALERT_WEBHOOK_ESCALATION_URL", "ALERT_HEARTBEAT_URL"];
/** Misconfigurations that would silently drop a sink (or the heartbeat): returned as human-readable problems; callers refuse to start on any. */
export function sinkConfigProblems(env = process.env) {
  const p = [];
  for (const name of SECRET_NAMES) {
    if (env[name]) { if (!String(env[name]).trim()) p.push(`${name} is set but empty (only whitespace): that sink would be silently dropped`); continue; }
    const f = env[`${name}_FILE`];
    if (!f) continue;
    let v;
    try { v = fs.readFileSync(f, "utf8").trim(); } catch (e) { p.push(`${name}_FILE is set but cannot be read (${e.code ?? "error"}): that sink would be silently dropped`); continue; }
    if (!v) p.push(`${name}_FILE is set but the file is empty`);
  }
  const tokenSet = !!(env.ALERT_TELEGRAM_TOKEN || env.ALERT_TELEGRAM_TOKEN_FILE);
  const chat = String(env.ALERT_TELEGRAM_CHAT_ID ?? "").trim();
  if (tokenSet && !chat) p.push("ALERT_TELEGRAM_TOKEN(_FILE) is set but ALERT_TELEGRAM_CHAT_ID is empty (no Telegram chat id): no Telegram sink would be built");
  if (!tokenSet && (chat || String(env.ALERT_TELEGRAM_ESCALATION_CHAT_ID ?? "").trim())) p.push("a Telegram chat id is set but there is no ALERT_TELEGRAM_TOKEN(_FILE): no Telegram sink would be built");
  return p;
}
/** At least one PRIMARY sink that can actually reach a human (not the stdout log copy, not an escalation-only sink: FIRING goes to primaries first,
 *  and an escalation sink alone would never be told about anything but a CRIT that a primary already delivered). */
export const hasRealSink = (sinks) => sinks.some((s) => !s.logOnly && s.role === "primary");

export const ICON = { CRIT: "[CRIT]", WARN: "[WARN]", OK: "[OK]" };
export function format(m) {
  const head = `${m.kind === "RESOLVED" ? "[RESOLVED]" : ICON[m.severity] ?? ""} ${m.kind === "FIRING" ? "" : `${m.kind} `}${m.title}`.replace(/\s+/g, " ").trim();
  return `${head}\n${m.text}${m.runbook ? `\nrunbook: ${m.runbook}` : ""}`;
}

/** Build sinks from env. deps.fetch / deps.out are injectable for tests. */
export function sinksFromEnv(env = process.env, deps = {}) {
  const fetchFn = deps.fetch ?? globalThis.fetch, out = deps.out ?? ((s) => process.stdout.write(`${s}\n`)), sinks = [];
  const tg = readSecret(env, "ALERT_TELEGRAM_TOKEN");
  if (tg) {
    const mkTg = (chat, role) => ({ name: role === "escalation" ? "telegram-escalation" : "telegram", role, send: (m) => post(fetchFn, `https://api.telegram.org/bot${tg}/sendMessage`, { chat_id: chat, text: format(m), disable_web_page_preview: true }, "telegram") });
    if (String(env.ALERT_TELEGRAM_CHAT_ID ?? "").trim()) sinks.push(mkTg(String(env.ALERT_TELEGRAM_CHAT_ID).trim(), "primary"));
    if (String(env.ALERT_TELEGRAM_ESCALATION_CHAT_ID ?? "").trim()) sinks.push(mkTg(String(env.ALERT_TELEGRAM_ESCALATION_CHAT_ID).trim(), "escalation"));
  }
  const sl = readSecret(env, "ALERT_SLACK_WEBHOOK");
  if (sl) sinks.push({ name: "slack", role: "primary", send: (m) => post(fetchFn, sl, { text: format(m) }, "slack") });
  const dc = readSecret(env, "ALERT_DISCORD_WEBHOOK");
  if (dc) sinks.push({ name: "discord", role: "primary", send: (m) => post(fetchFn, dc, { content: format(m).slice(0, 1900) }, "discord") });
  const wh = readSecret(env, "ALERT_WEBHOOK_URL");
  if (wh) sinks.push({ name: "webhook", role: "primary", send: (m) => post(fetchFn, wh, { ...m, formatted: format(m) }, "webhook") });
  const whe = readSecret(env, "ALERT_WEBHOOK_ESCALATION_URL");
  if (whe) sinks.push({ name: "webhook-escalation", role: "escalation", send: (m) => post(fetchFn, whe, { ...m, formatted: format(m) }, "webhook-escalation") });
  if (env.ALERT_STDOUT === "1" || deps.stdout) sinks.push({ name: "stdout", role: "primary", logOnly: true, send: async (m) => out(format(m)) });
  return sinks;
}

export function configFromEnv(env = process.env) {
  const n = (k, d) => (env[k] !== undefined && env[k] !== "" && !Number.isNaN(Number(env[k])) ? Number(env[k]) : d);
  return {
    confirm: { WARN: n("ALERT_CONFIRM_WARN", 2), CRIT: n("ALERT_CONFIRM_CRIT", 1) },
    repeatMin: { WARN: n("ALERT_REPEAT_WARN_MIN", 240), CRIT: n("ALERT_REPEAT_CRIT_MIN", 30) },
    escalateAfterMin: n("ALERT_ESCALATE_AFTER_MIN", 30), flapMax: n("ALERT_FLAP_MAX", 4), flapWindowMin: n("ALERT_FLAP_WINDOW_MIN", 30), resolveConfirm: n("ALERT_RESOLVE_CONFIRM", 2),
  };
}

// WARNs that must page on their first pass: an operator's acknowledgement of lost surplus (an audit record, never a flap) and a lost state file
// (the alert records and the surplus latch are gone: waiting a second pass would let the loss pass unnoticed)
const ONE_PASS = new Set(["CONS_SURPLUS_ACKED", "MONITOR_NO_STATE"]);
const keyOf = (r) => `${r.check}|${r.code}|${r.subject}`;
const MIN = 60_000;

export class AlertRouter {
  /** state: the persisted object (state.alerts is used). runbooks: optional code-prefix -> runbook map. */
  constructor({ sinks, state, config = configFromEnv(), log = () => {}, runbooks = RUNBOOKS }) {
    this.sinks = sinks; this.state = state; this.cfg = config; this.log = log; this.runbooks = runbooks;
    this.recs = (state.alerts ??= {});
  }
  runbookFor(r) { for (const [re, rb] of this.runbooks) if (re.test(r.code)) return rb; return null; }

  async emit(m, escalate = false) {
    return this.emitTo(escalate ? this.sinks : this.sinks.filter((s) => s.role === "primary"), m);
  }
  async emitTo(list, m) {
    const res = [];
    for (const s of list) { try { await s.send(m); res.push({ sink: s.name, ok: true, logOnly: !!s.logOnly }); } catch (e) { res.push({ sink: s.name, ok: false, logOnly: !!s.logOnly, error: e.message }); this.log(e.message); } }
    return res;
  }

  /** results: output of runChecks. Returns the list of notifications emitted (for tests and logs). */
  async process(results, nowMs = Date.now(), { ran = null, notEvaluated = [] } = {}) {
    // ran: names of the checks that COMPLETED this pass (runChecks().ran). An alert is only cleared by a pass in which its own check ran; null = all (legacy).
    // notEvaluated: [{check, code, subject}] results a check that DID run could not evaluate this pass (portfolio sum on a --deep-every skip pass ...); code "*" = any code.
    // A notification that NO sink accepted is not "sent": the record stays unsent and the next pass retries; this.lastFailed counts them (the monitor then reports a failed pass).
    this.lastFailed = 0; this.lastDegraded = 0; // lastDegraded: delivered, but a real sink refused it (a dead pager: the pass is reported failed)
    const c = this.cfg, notes = [], seen = new Set();
    const note = async (kind, rec, r, escalate = false) => {
      const m = { kind, severity: r.severity, key: rec.key, title: `${r.code} ${r.subject}`, text: kind === "RESOLVED" ? `${rec.lastReason} -- cleared` : r.reason, code: r.code, subject: r.subject, check: r.check, firstSeen: new Date(rec.firstSeen).toISOString(), runbook: this.runbookFor(r) };
      let sent = await this.emit(m, escalate), delivered = sent.some((x) => x.ok && !x.logOnly); // the stdout log never counts as delivered
      // A CRIT that no primary sink accepted must not wait for a primary that is dead: tell the escalation sinks now (they would otherwise only hear about it
      // as ESCALATED, which needs a delivered FIRING first: with a dead primary that never came).
      if (!delivered && !escalate && r.severity === "CRIT") { sent = sent.concat(await this.emitTo(this.sinks.filter((s) => s.role !== "primary"), m)); delivered = sent.some((x) => x.ok && !x.logOnly); }
      if (!delivered) this.lastFailed++;
      else if (sent.some((x) => !x.ok && !x.logOnly)) this.lastDegraded++;
      notes.push({ kind, key: rec.key, severity: r.severity, sent, delivered });
      return delivered;
    };
    for (const r of results) {
      if (r.severity === "OK") continue;
      const key = keyOf(r); seen.add(key);
      const rec = (this.recs[key] ??= { key, firstSeen: nowMs, consecutive: 0, clear: 0, fires: [], active: false });
      if (!rec.active) { rec.active = true; rec.firstSeen = nowMs; rec.consecutive = 0; rec.sentSev = undefined; rec.escalatedAt = undefined; }
      rec.consecutive++; rec.clear = 0; rec.lastSeen = nowMs; rec.lastReason = r.reason;
      const prevSev = rec.sev; rec.sev = r.severity;
      rec.fires = rec.fires.filter((t) => nowMs - t < c.flapWindowMin * MIN);
      const need = ONE_PASS.has(r.code) ? 1 : c.confirm[r.severity] ?? 1;
      const upgraded = rec.sentSev === "WARN" && r.severity === "CRIT";
      if (rec.flapping) {
        if (rec.fires.length === 0 || nowMs - rec.fires[rec.fires.length - 1] >= c.flapWindowMin * MIN) { if (await note("FIRING", rec, r)) { rec.flapping = false; rec.sentSev = r.severity; rec.sentAt = nowMs; rec.fires.push(nowMs); } }
        continue;
      }
      if (rec.sentSev === undefined && rec.consecutive >= need) {
        if (rec.fires.length >= c.flapMax) { if (await note("FLAPPING", rec, { ...r, reason: `${rec.fires.length} firings in ${c.flapWindowMin} min: further notifications for this alert are suppressed until it is stable for ${c.flapWindowMin} min. Last: ${r.reason}` })) { rec.flapping = true; rec.sentSev = r.severity; rec.sentAt = nowMs; } continue; }
        if (await note("FIRING", rec, r)) { rec.sentSev = r.severity; rec.sentAt = nowMs; rec.fires.push(nowMs); }
      } else if (upgraded) {
        if (await note("FIRING", rec, r)) { rec.sentSev = "CRIT"; rec.sentAt = nowMs; }
      } else if (rec.sentSev !== undefined) {
        const rep = (c.repeatMin[rec.sentSev] ?? 240) * MIN;
        if (!rec.escalatedAt && nowMs - rec.firstSeen >= c.escalateAfterMin * (r.severity === "CRIT" ? 1 : 8) * MIN) { if (await note("ESCALATED", rec, { ...r, reason: `unresolved for ${Math.round((nowMs - rec.firstSeen) / MIN)} min. ${r.reason}` }, true)) { rec.escalatedAt = nowMs; rec.sentAt = nowMs; } }
        else if (nowMs - rec.sentAt >= rep) { if (await note("REMINDER", rec, { ...r, reason: `still firing since ${new Date(rec.firstSeen).toISOString()}. ${r.reason}` })) rec.sentAt = nowMs; }
      }
      void prevSev;
    }
    for (const [key, rec] of Object.entries(this.recs)) {
      if (seen.has(key) || !rec.active) continue;
      if (ran && !ran.includes(key.split("|")[0])) continue; // its check did not complete this pass: unknown, NOT clear
      { const [kc, kcode, ksub] = key.split("|"); if (notEvaluated.some((n) => n.check === kc && (n.code === "*" || n.code === kcode) && n.subject === ksub)) continue; } // this subject was not evaluated: unknown, NOT clear
      rec.clear++;
      if (rec.sentSev === undefined) rec.consecutive = 0; // a blip before the first notification resets the confirmation count
      if (rec.clear >= c.resolveConfirm) {
        if (rec.sentSev !== undefined && !rec.flapping && !(await note("RESOLVED", rec, { severity: "OK", code: key.split("|")[1], subject: key.split("|")[2], check: key.split("|")[0], reason: "" }))) continue; // RESOLVED not delivered: stay active, retry next pass
        rec.active = false; rec.consecutive = 0;
        rec.sentSev = undefined; rec.escalatedAt = undefined;
      }
    }
    for (const [key, rec] of Object.entries(this.recs)) if (!rec.active && !rec.flapping && rec.fires.filter((t) => nowMs - t < c.flapWindowMin * MIN).length === 0 && nowMs - (rec.lastSeen ?? 0) > c.flapWindowMin * MIN) delete this.recs[key];
    return notes;
  }
}

/** code regex -> runbook file (relative to ops/) */
export const RUNBOOKS = [
  [/^CONS_/, "runbooks/RB-3-conservation-violation.md"],
  [/^(RELAY_HALTED)/, "runbooks/RB-4-halt-feedrelay.md"],
  [/^(STATE_WINDDOWN)/, "runbooks/RB-5-wind-down.md"],
  [/^(PRICE_|RELAY_SOURCE|RELAY_NO|PYTH_|STATE_REDUCE)/, "runbooks/RB-2-stale-price-feed.md"],
  [/^(KEEPER_|FEEPAYER_)/, "runbooks/RB-1-keeper-down.md"],
  [/^INDEXER_/, "runbooks/RB-7-indexer.md"],
  [/^(RPC_)/, "runbooks/RB-6-rpc-outage.md"],
  [/^INTEG_/, "runbooks/RB-9-bad-deploy.md"],
  [/^STATE_(MARKET|MAKER)/, "runbooks/RB-9-bad-deploy.md"],
];

/** Dead man's switch: ping the heartbeat URL after every completed pass (and /fail when the monitor itself failed). The external
 *  service (healthchecks.io, Better Stack, an uptime robot ...) alerts when pings STOP, so a dead, hung or disconnected monitor is
 *  detectable. A heartbeat file is also written for local watchers (`node alerts.mjs --watch-heartbeat FILE`). */
export async function sendHeartbeat({ env = process.env, fetch: fetchFn = globalThis.fetch, file, okRun = true, nowMs = Date.now() } = {}) {
  if (file) { try { fs.writeFileSync(file, JSON.stringify({ at: new Date(nowMs).toISOString(), ok: okRun })); } catch { /* best effort */ } }
  const url = readSecret(env, "ALERT_HEARTBEAT_URL");
  if (!url) return { sent: false, reason: "no heartbeat url configured" };
  try {
    const res = await fetchFn(okRun ? url : `${url.replace(/\/+$/, "")}/fail`, { method: "GET", redirect: "error", signal: AbortSignal.timeout(10_000) });
    return { sent: res.ok, status: res.status };
  } catch { return { sent: false, reason: "network error" }; }
}

/** A hand-run `--ack-surplus` pass has no router: send the CONS_SURPLUS_ACKED results to every real sink as one-shot audit notices. Returns the number delivered; logs (never throws) when nothing could be sent. */
export async function auditAck(rep, sinks, log = () => {}) {
  const acked = (rep.results ?? []).filter((r) => r.code === "CONS_SURPLUS_ACKED"); let n = 0;
  const real = sinks.filter((s) => !s.logOnly && s.role === "primary");
  for (const r of acked) {
    const m = { kind: "FIRING", severity: "WARN", key: `${r.check}|${r.code}|${r.subject}`, title: `${r.code} ${r.subject}`, text: r.reason, code: r.code, subject: r.subject, check: r.check, firstSeen: new Date().toISOString(), runbook: "runbooks/RB-3-conservation-violation.md" };
    let ok = false;
    for (const s of real) { try { await s.send(m); ok = true; } catch (e) { log(e.message); } }
    if (ok) n++; else log(`the acknowledgement of ${r.subject} was applied but NO real sink accepted the audit notice: tell the Decider yourself`);
  }
  return n;
}

/** `--test-alert`: send one test message to every CONFIGURED sink; sends nothing (and says so) when none is configured. */
export async function testAlert(sinks, env = process.env) {
  if (!sinks.length) return { sent: [], delivered: false, note: "no alert sink is configured (set ALERT_TELEGRAM_*, ALERT_SLACK_WEBHOOK, ALERT_DISCORD_WEBHOOK or ALERT_WEBHOOK_URL): nothing was sent" };
  const m = { kind: "TEST", severity: "WARN", key: "test", title: "TEST alert", text: `monitor test alert at ${new Date().toISOString()}: if you can read this the sink works.`, runbook: null };
  const sent = [];
  for (const s of sinks) { try { await s.send(m); sent.push({ sink: s.name, ok: true, logOnly: !!s.logOnly }); } catch (e) { sent.push({ sink: s.name, ok: false, logOnly: !!s.logOnly, error: e.message }); } }
  void env;
  const delivered = sent.some((x) => x.ok && !x.logOnly);
  return { sent, delivered, ...(delivered ? {} : { note: "NOTHING WAS DELIVERED: stdout is a log, not a pager, and no real sink accepted the message" }) };
}

/** Standalone watcher for the heartbeat FILE (run it from a different host/cron than the monitor): alert when it is older than maxAgeSec. */
export async function watchHeartbeat({ file, maxAgeSec, sinks, nowMs = Date.now() }) {
  let age = Infinity, passOk = true;
  try { const j = JSON.parse(fs.readFileSync(file, "utf8")); age = Math.round((nowMs - Date.parse(j.at)) / 1000); passOk = j.ok !== false; } catch { /* unreadable => treated as dead */ }
  if (age <= maxAgeSec && passOk) return { alive: true, ageSec: age };
  const m = { kind: "FIRING", severity: "CRIT", key: "monitor-dead", title: "MONITOR_SILENT monitor", text: age <= maxAgeSec ? `the monitor heartbeat file ${file} is fresh (${age}s) but its last pass FAILED (ok:false: alert delivery or the pass itself failed): the monitor cannot be trusted to alert` : `the monitor heartbeat file ${file} is ${Number.isFinite(age) ? `${age}s old` : "missing/unreadable"} (limit ${maxAgeSec}s): the monitor is down, hung or cannot write: nobody is watching the protocol`, runbook: "runbooks/RB-1-keeper-down.md (monitor section)" };
  const sent = [];
  for (const s of sinks) { try { await s.send(m); sent.push({ sink: s.name, ok: true, logOnly: !!s.logOnly }); } catch (e) { sent.push({ sink: s.name, ok: false, logOnly: !!s.logOnly, error: e.message }); } }
  return { alive: false, ageSec: age, passOk, sent, delivered: sent.some((x) => x.ok && !x.logOnly) };
}

if (isMain(import.meta.url)) {
  const args = process.argv.slice(2);
  const sinks = sinksFromEnv(process.env, { stdout: args.includes("--stdout") });
  if (args.includes("--test-alert")) {
    const r = await testAlert(sinks);
    console.log(JSON.stringify(r, null, 1));
    process.exit(r.sent?.some((x) => !x.ok) || !r.delivered ? 2 : 0);
  } else if (args.includes("--watch-heartbeat")) {
    const file = args[args.indexOf("--watch-heartbeat") + 1], max = Number(args[args.indexOf("--max-age-sec") + 1] || 300);
    // a watcher with no sink would "fire" to nobody: refuse to run (crontab.example sources monitor.env on this line)
    const problems = sinkConfigProblems(process.env);
    if (problems.length) { console.error(`alert sink configuration is broken: ${problems.join("; ")}`); process.exit(64); }
    if (!hasRealSink(sinks)) { console.error("no real alert sink is configured in the environment (a primary sink is needed: ALERT_TELEGRAM_*, ALERT_SLACK_WEBHOOK, ALERT_DISCORD_WEBHOOK or ALERT_WEBHOOK_URL; stdout is only a log and an escalation sink alone is not enough): the watcher would alert nobody. Source monitor.env first."); process.exit(64); }
    const r = await watchHeartbeat({ file, maxAgeSec: max, sinks });
    console.log(JSON.stringify(r));
    process.exit(r.alive ? 0 : 2);
  } else { console.error("usage: alerts.mjs --test-alert [--stdout] | --watch-heartbeat FILE [--max-age-sec 300]"); process.exit(64); }
}
