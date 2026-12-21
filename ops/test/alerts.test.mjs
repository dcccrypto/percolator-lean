import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { AlertRouter, sinksFromEnv, configFromEnv, sendHeartbeat, testAlert, watchHeartbeat, readSecret, format } from "../monitor/alerts.mjs";

const MIN = 60_000, T0 = Date.parse("2026-12-21T00:00:00Z");
const R = (sev, code = "CONS_SUM", subject = "dex:abc", reason = "bad") => ({ check: "conservation", code, severity: sev, subject, reason, data: {} });
const mkRouter = (cfgOver = {}) => {
  const sent = [], sinks = [{ name: "p", role: "primary", send: async (m) => sent.push({ to: "p", ...m }) }, { name: "e", role: "escalation", send: async (m) => sent.push({ to: "e", ...m }) }];
  const state = {}; const router = new AlertRouter({ sinks, state, config: { ...configFromEnv({}), ...cfgOver } });
  return { router, sent, state };
};
const kinds = (sent) => sent.map((s) => `${s.to}:${s.kind}`);

test("CRIT fires immediately once; the same alert is deduped on later passes", async () => {
  const { router, sent } = mkRouter();
  await router.process([R("CRIT")], T0); await router.process([R("CRIT")], T0 + MIN); await router.process([R("CRIT")], T0 + 2 * MIN);
  assert.deepEqual(kinds(sent), ["p:FIRING"]);
});
test("WARN needs 2 consecutive observations (confirmation), a one-off WARN never pages", async () => {
  const { router, sent } = mkRouter();
  await router.process([R("WARN", "PRICE_AGE_WARN")], T0); assert.equal(sent.length, 0);
  await router.process([], T0 + MIN); await router.process([R("WARN", "PRICE_AGE_WARN")], T0 + 2 * MIN); assert.equal(sent.length, 0);
  await router.process([R("WARN", "PRICE_AGE_WARN")], T0 + 3 * MIN); assert.deepEqual(kinds(sent), ["p:FIRING"]);
});
test("WARN -> CRIT upgrade notifies at once", async () => {
  const { router, sent } = mkRouter();
  await router.process([R("WARN", "X")], T0); await router.process([R("WARN", "X")], T0 + MIN);
  await router.process([R("CRIT", "X")], T0 + 2 * MIN);
  assert.deepEqual(sent.map((s) => `${s.kind}:${s.severity}`), ["FIRING:WARN", "FIRING:CRIT"]);
});
test("RESOLVED after 2 clean passes, only if it was notified", async () => {
  const { router, sent } = mkRouter();
  await router.process([R("CRIT")], T0); await router.process([], T0 + MIN); assert.equal(sent.length, 1);
  await router.process([], T0 + 2 * MIN); assert.deepEqual(kinds(sent), ["p:FIRING", "p:RESOLVED"]);
  const b = mkRouter(); await b.router.process([R("WARN")], T0); await b.router.process([], T0 + MIN); await b.router.process([], T0 + 2 * MIN); assert.equal(b.sent.length, 0);
});
test("escalation after N minutes goes to the escalation sink too; reminders repeat on the CRIT interval", async () => {
  const { router, sent } = mkRouter();
  await router.process([R("CRIT")], T0);
  await router.process([R("CRIT")], T0 + 29 * MIN); assert.equal(sent.length, 1);
  await router.process([R("CRIT")], T0 + 31 * MIN); assert.deepEqual(kinds(sent), ["p:FIRING", "p:ESCALATED", "e:ESCALATED"]);
  await router.process([R("CRIT")], T0 + 40 * MIN); assert.equal(sent.length, 3);
  await router.process([R("CRIT")], T0 + 62 * MIN); assert.ok(kinds(sent).includes("p:REMINDER"));
});
test("flapping: after flapMax re-fires within the window further firings are suppressed with one FLAPPING notice", async () => {
  const { router, sent } = mkRouter({ flapMax: 3, flapWindowMin: 60 });
  let t = T0;
  for (let i = 0; i < 6; i++) { await router.process([R("CRIT", "F")], t); t += MIN; await router.process([], t); t += MIN; await router.process([], t); t += MIN; }
  const k = kinds(sent);
  assert.equal(k.filter((x) => x === "p:FIRING").length, 3); assert.equal(k.filter((x) => x === "p:FLAPPING").length, 1);
});
test("distinct subjects are distinct alerts", async () => {
  const { router, sent } = mkRouter();
  await router.process([R("CRIT", "CONS_SUM", "dexA"), R("CRIT", "CONS_SUM", "dexB")], T0); assert.equal(sent.length, 2);
});
test("state survives a restart (persisted object): no duplicate FIRING", async () => {
  const a = mkRouter(); await a.router.process([R("CRIT")], T0);
  const sent2 = []; const r2 = new AlertRouter({ sinks: [{ name: "p", role: "primary", send: async (m) => sent2.push(m) }], state: JSON.parse(JSON.stringify(a.state)), config: configFromEnv({}) });
  await r2.process([R("CRIT")], T0 + MIN); assert.equal(sent2.length, 0);
});

// ---------------- sinks and secrets
test("--test-alert sends NOTHING when no sink is configured", async () => {
  const fetches = []; const sinks = sinksFromEnv({}, { fetch: async (...a) => { fetches.push(a); return { ok: true }; } });
  assert.equal(sinks.length, 0); const r = await testAlert(sinks); assert.deepEqual(r.sent, []); assert.match(r.note, /nothing was sent/); assert.equal(fetches.length, 0);
});
test("sinks read credentials from env or *_FILE; telegram/slack/discord/webhook post the right payload; failures never leak the token", async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "mon-alert-")); const tf = path.join(dir, "tg"); fs.writeFileSync(tf, "SECRET-TOKEN\n");
  const calls = []; const f = async (url, init) => { calls.push({ url, body: JSON.parse(init.body) }); return { ok: !url.includes("down"), status: url.includes("down") ? 500 : 200 }; };
  const env = { ALERT_TELEGRAM_TOKEN_FILE: tf, ALERT_TELEGRAM_CHAT_ID: "42", ALERT_SLACK_WEBHOOK: "https://hooks.slack.test/x", ALERT_DISCORD_WEBHOOK: "https://discord.test/down", ALERT_WEBHOOK_URL: "https://wh.test/y" };
  const sinks = sinksFromEnv(env, { fetch: f }); assert.deepEqual(sinks.map((s) => s.name), ["telegram", "slack", "discord", "webhook"]);
  const r = await testAlert(sinks);
  assert.equal(calls.find((c) => c.url.includes("api.telegram.org/botSECRET-TOKEN/sendMessage")).body.chat_id, "42");
  assert.ok(calls.find((c) => c.url === "https://hooks.slack.test/x").body.text.includes("TEST alert"));
  assert.ok(calls.find((c) => c.url === "https://wh.test/y").body.formatted);
  const bad = r.sent.find((s) => s.sink === "discord"); assert.equal(bad.ok, false); assert.ok(!JSON.stringify(r).includes("SECRET-TOKEN")); assert.ok(!bad.error.includes("discord.test"));
  assert.equal(readSecret({ A: " v " }, "A"), "v"); assert.equal(readSecret({}, "A"), null); assert.equal(readSecret({ A_FILE: "/nonexistent" }, "A"), null);
});
test("a sink that throws does not stop the other sinks or the router", async () => {
  const sent = []; const sinks = [{ name: "bad", role: "primary", send: async () => { throw new Error("sink bad failed: HTTP 500"); } }, { name: "ok", role: "primary", send: async (m) => sent.push(m) }];
  const router = new AlertRouter({ sinks, state: {}, config: configFromEnv({}), log: () => {} }); const n = await router.process([R("CRIT")], T0);
  assert.equal(sent.length, 1); assert.equal(n[0].sent.find((s) => s.sink === "bad").ok, false);
});
test("messages carry the runbook for the code", async () => {
  const { router, sent } = mkRouter(); await router.process([R("CRIT", "CONS_VAULT_SHORT")], T0);
  assert.match(sent[0].runbook, /RB-3/); assert.match(format(sent[0]), /runbook: runbooks\/RB-3/);
});

// ---------------- dead man's switch
test("heartbeat: pings the URL on success and /fail on a failed run, writes the file; no URL -> not sent", async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "mon-hb-")), file = path.join(dir, "hb.json"); const urls = [];
  const f = async (u) => { urls.push(u); return { ok: true, status: 200 }; };
  assert.equal((await sendHeartbeat({ env: {}, fetch: f, file })).sent, false); assert.ok(fs.existsSync(file));
  const env = { ALERT_HEARTBEAT_URL: "https://hc.test/ping/abc" };
  assert.equal((await sendHeartbeat({ env, fetch: f, file })).sent, true); await sendHeartbeat({ env, fetch: f, file, okRun: false });
  assert.deepEqual(urls, ["https://hc.test/ping/abc", "https://hc.test/ping/abc/fail"]);
});
test("heartbeat watcher: alive when fresh, pages through the sinks when the file is old or missing", async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "mon-hbw-")), file = path.join(dir, "hb.json"); const sent = [];
  const sinks = [{ name: "p", role: "primary", send: async (m) => sent.push(m) }];
  fs.writeFileSync(file, JSON.stringify({ at: new Date(T0).toISOString(), ok: true }));
  assert.equal((await watchHeartbeat({ file, maxAgeSec: 300, sinks, nowMs: T0 + 100_000 })).alive, true); assert.equal(sent.length, 0);
  assert.equal((await watchHeartbeat({ file, maxAgeSec: 300, sinks, nowMs: T0 + 400_000 })).alive, false); assert.equal(sent.length, 1);
  assert.equal((await watchHeartbeat({ file: path.join(dir, "nope"), maxAgeSec: 300, sinks, nowMs: T0 })).alive, false); assert.equal(sent.length, 2);
});
