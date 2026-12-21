#!/usr/bin/env node
// Mutation gate: copies ops/ to a temp dir, applies ONE textual mutation at a time to production code, runs the unit tests and
// requires them to FAIL. A surviving mutant means a safety property is not pinned by a test. Exit 1 if any mutant survives.
// Usage: node test/mutants.mjs [--only NAME]
import fs from "node:fs";
import { isMain } from "../lib/ismain.mjs";
import os from "node:os";
import path from "node:path";
import { spawn } from "node:child_process";

const ROOT = path.resolve(new URL("..", import.meta.url).pathname);
export const MUTANTS = [
  { name: "cons-drop-sum-comparison", file: "monitor/checks/conservation.mjs", from: "if (sum !== d.vaultBalance)", to: "if (false)", why: "C+I+R+F+B == V comparison removed" },
  { name: "cons-vault-short-flipped", file: "monitor/checks/conservation.mjs", from: "if (t.amount < d.vaultBalance)", to: "if (t.amount > d.vaultBalance + 1000000n)", why: "SPL < V (insolvent vault) comparison flipped" },
  { name: "cons-surplus-decrease-ignored", file: "monitor/checks/conservation.mjs", from: "if (surplus < prev && t.amount >= d.vaultBalance)", to: "if (false)", why: "surplus-never-decreases check removed" },
  { name: "cons-market-sum-dropped", file: "monitor/checks/conservation.mjs", from: "if (got !== want) p.push({ code: \"CONS_MARKET_SUM\"", to: "if (false) p.push({ code: \"CONS_MARKET_SUM\"", why: "per-market bucket sums not compared with the Dex totals" },
  { name: "cons-capital-sum-dropped", file: "monitor/checks/conservation.mjs", from: "if (cap !== d.totalCapital)", to: "if (false)", why: "sum of portfolio capital vs C removed" },
  { name: "cons-no-retry-confirm", file: "monitor/checks/conservation.mjs", from: "attempt < 2", to: "attempt < 0", why: "cross-account mismatches reported without a confirming re-read (would false-alarm on races)" },
  { name: "fresh-crit-threshold-moved", file: "monitor/checks/freshness.mjs", from: "frac(age, ms, th.priceCritFrac)", to: "frac(age, ms, 0.999)", why: "90% CRIT threshold flipped to 99.9%" },
  { name: "fresh-warn-threshold-moved", file: "monitor/checks/freshness.mjs", from: "if (age >= warnSlots)", to: "if (age >= warnSlots * 2n)", why: "WARN threshold doubled" },
  { name: "fresh-relay-horizon-dropped", file: "monitor/checks/freshness.mjs", from: "if (hb > warnSlots) warnSlots = hb;", to: "", why: "relay heartbeat horizon removed (healthy relay markets would WARN)" },
  { name: "fresh-stale-past-max-lost", file: "monitor/checks/freshness.mjs", from: "if (age >= ms) out.push(crit(C, \"PRICE_STALE_PAST_MAX\"", to: "if (false) out.push(crit(C, \"PRICE_STALE_PAST_MAX\"", why: "past-maxStaleness CRIT removed" },
  { name: "source-stale-lost", file: "monitor/checks/freshness.mjs", from: "if (age > max) return [crit(C, \"RELAY_SOURCE_STALE\"", to: "if (false) return [crit(C, \"RELAY_SOURCE_STALE\"", why: "relay source stale check removed" },
  { name: "state-ignore-halted", file: "monitor/checks/state.mjs", from: "if (relay && relay.halt !== 0)", to: "if (false)", why: "halted flag ignored" },
  { name: "state-halted-always-acked", file: "monitor/checks/state.mjs", from: "const isAck = acked.has(relay.pubkey) || acked.has(m.pubkey);", to: "const isAck = true;", why: "every halt treated as acknowledged (WARN instead of CRIT)" },
  { name: "state-winddown-ignored", file: "monitor/checks/state.mjs", from: "if (m.status === STATUS.WINDDOWN) out.push(", to: "if (false) out.push(", why: "wind-down state not reported" },
  { name: "integ-hash-not-compared", file: "monitor/checks/integrity.mjs", from: "elf.length === p.len && h === p.sha256", to: "elf.length === p.len && true", why: "ELF sha256 not compared with the certified hash" },
  { name: "integ-tail-not-checked", file: "monitor/checks/integrity.mjs", from: "h === p.sha256 && tail.every((x) => x === 0);", to: "h === p.sha256 && true;", why: "bytes after the certified length ignored" },
  { name: "integ-authority-ignored", file: "monitor/checks/integrity.mjs", from: "else if (p.upgradeAuthority !== hdr.authority)", to: "else if (false)", why: "upgrade authority mismatch ignored" },
  { name: "keeper-file-age-ignored", file: "monitor/checks/keeper.mjs", from: "if (fileAge >= th.keeperFileCritSec)", to: "if (false)", why: "stale keeper health file ignored" },
  { name: "keeper-code-down-ignored", file: "monitor/checks/keeper.mjs", from: "if (h.code === 2 || h.code === 3)", to: "if (false)", why: "keeper code 2/3 ignored" },
  { name: "feepayer-floor-ignored", file: "monitor/checks/keeper.mjs", from: "if (sol < th.solFloorCrit)", to: "if (false)", why: "critical SOL floor ignored" },
  { name: "indexer-not-ok-ignored", file: "monitor/checks/keeper.mjs", from: "if (j.ok === false || status >= 500)", to: "if (false)", why: "indexer ok=false ignored" },
  { name: "rpc-wrong-cluster-ignored", file: "monitor/check.mjs", from: "if (g !== cfg.genesisHash)", to: "if (false)", why: "genesis-hash cluster check removed" },
  { name: "rpc-allowlist-widened", file: "lib/rpc.mjs", from: "export const READ_ONLY_METHODS = new Set([\"getAccountInfo\",", to: "export const READ_ONLY_METHODS = new Set([\"sendTransaction\", \"getAccountInfo\",", why: "a write method on the read-only allow-list" },
  { name: "alerts-no-dedupe", file: "monitor/alerts.mjs", from: "if (rec.sentSev === undefined && rec.consecutive >= need) {", to: "if (rec.consecutive >= need) {", why: "dedupe removed: the same alert is re-sent every pass" },
  { name: "alerts-no-confirmation", file: "monitor/alerts.mjs", from: "const need = c.confirm[r.severity] ?? 1;", to: "const need = 1;", why: "WARN confirmation (flap guard) removed" },
  { name: "alerts-no-escalation", file: "monitor/alerts.mjs", from: "if (!rec.escalatedAt && nowMs - rec.firstSeen", to: "if (false && nowMs - rec.firstSeen", why: "escalation removed" },
  { name: "alerts-test-sends-without-sink", file: "monitor/alerts.mjs", from: "if (!sinks.length) return { sent: [], note:", to: "if (false) return { sent: [], note:", why: "--test-alert behaviour with no sink changed" },
  { name: "alerts-token-leak", file: "monitor/alerts.mjs", from: "throw new Error(`sink ${name} failed: HTTP ${res.status}`);", to: "throw new Error(`sink ${name} failed: HTTP ${res.status} ${url}`);", why: "failing sink leaks its url (Telegram token)" },
  { name: "halt-send-without-flag", file: "tools/halt-relay.mjs", from: "const send = args.send === true;", to: "const send = true;", why: "halt tool sends without --send" },
  { name: "halt-mainnet-guard-dropped", file: "tools/halt-relay.mjs", from: "if (isMainnet) {", to: "if (false) {", why: "mainnet approval guard removed" },
  { name: "halt-genesis-check-dropped", file: "tools/halt-relay.mjs", from: "if (genesis !== want)", to: "if (false)", why: "cluster/genesis match check removed" },
  { name: "halt-wrong-opcode", file: "tools/halt-relay.mjs", from: "Buffer.from([2, halt ? 1 : 0])", to: "Buffer.from([1, halt ? 1 : 0])", why: "SetHalt opcode changed to Push" },
];

if (isMain(import.meta.url)) {
  const only = process.argv.includes("--only") ? process.argv[process.argv.indexOf("--only") + 1] : null;
  const tmp = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "ops-mutants-"));
  let survived = 0, killed = 0, skipped = 0;
  // async spawn + --test-force-exit: a mutant that breaks the HTTP-served CLI test must not leave the test server open and hang the run
  const run = (dir) => new Promise((resolve) => {
    const files = fs.readdirSync(path.join(dir, "test")).filter((f) => f.endsWith(".test.mjs")).map((f) => `test/${f}`);
    const c = spawn(process.execPath, ["--test", "--test-force-exit", "--test-timeout=60000", ...files], { cwd: dir, stdio: ["ignore", "pipe", "pipe"] });
    let out = ""; c.stdout.on("data", (d) => { out += d; if (process.env.MUTANTS_DEBUG) process.stderr.write(d); }); c.stderr.on("data", (d) => { out += d; if (process.env.MUTANTS_DEBUG) process.stderr.write(d); });
    const t = setTimeout(() => c.kill("SIGKILL"), 240_000);
    c.on("exit", (code) => { clearTimeout(t); resolve({ status: code ?? 1, stdout: out }); });
  });
  const base = path.join(tmp, "base");
  fs.cpSync(ROOT, base, { recursive: true, filter: (s) => !/node_modules|drills|evidence|\.git/.test(s) });
  const b = await run(base);
  if (b.status !== 0) { console.error("baseline tests fail; fix them before mutating\n" + b.stdout.slice(-2000)); process.exit(2); }
  for (const m of MUTANTS) {
    if (only && m.name !== only) continue;
    const dir = path.join(tmp, m.name); fs.cpSync(base, dir, { recursive: true });
    const f = path.join(dir, m.file);
    if (!fs.existsSync(f)) { console.log(`SKIP     ${m.name} (${m.file} not present yet)`); skipped++; continue; }
    const src = fs.readFileSync(f, "utf8"), n = src.split(m.from).length - 1;
    if (n !== 1) { console.log(`INVALID  ${m.name}: pattern occurs ${n} times in ${m.file}`); survived++; continue; }
    fs.writeFileSync(f, src.replace(m.from, () => m.to));
    const r = await run(dir);
    if (r.status === 0) { console.log(`SURVIVED ${m.name}: ${m.why}`); survived++; } else { console.log(`killed   ${m.name}`); killed++; }
    fs.rmSync(dir, { recursive: true, force: true });
  }
  fs.rmSync(tmp, { recursive: true, force: true });
  console.log(`\n${killed} killed, ${survived} survived/invalid, ${skipped} skipped, ${MUTANTS.length} defined`);
  process.exit(survived ? 1 : 0);
}
