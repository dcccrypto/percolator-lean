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
  { name: "cons-surplus-decrease-ignored", file: "monitor/checks/conservation.mjs", from: "if (surplus < prev) {", to: "if (false) {", why: "surplus-never-decreases check removed" },
  { name: "cons-market-sum-dropped", file: "monitor/checks/conservation.mjs", from: "if (got !== want) p.push({ code: \"CONS_MARKET_SUM\"", to: "if (false) p.push({ code: \"CONS_MARKET_SUM\"", why: "per-market bucket sums not compared with the Dex totals" },
  { name: "cons-capital-sum-dropped", file: "monitor/checks/conservation.mjs", from: "if (cap !== d.totalCapital)", to: "if (false)", why: "sum of portfolio capital vs C removed" },
  { name: "cons-no-retry-confirm", file: "monitor/checks/conservation.mjs", from: "attempt < 2", to: "attempt < 0", why: "cross-account mismatches reported without a confirming re-read (would false-alarm on races)" },
  { name: "fresh-crit-threshold-moved", file: "monitor/checks/freshness.mjs", from: "frac(age, ms, th.priceCritFrac)", to: "frac(age, ms, 0.999)", why: "90% CRIT threshold flipped to 99.9%" },
  { name: "fresh-warn-threshold-moved", file: "monitor/checks/freshness.mjs", from: "if (age >= warnSlots)", to: "if (age >= warnSlots * 2n)", why: "WARN threshold doubled" },
  { name: "fresh-relay-horizon-dropped", file: "monitor/checks/freshness.mjs", from: "if (hb > warnSlots) warnSlots = hb;", to: "", why: "relay heartbeat horizon removed (healthy relay markets would WARN)" },
  { name: "fresh-stale-past-max-lost", file: "monitor/checks/freshness.mjs", from: "if (age > ms) out.push(crit(C, \"PRICE_STALE_PAST_MAX\"", to: "if (false) out.push(crit(C, \"PRICE_STALE_PAST_MAX\"", why: "past-maxStaleness CRIT removed" },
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
  { name: "alerts-no-confirmation", file: "monitor/alerts.mjs", from: "const need = ONE_PASS.has(r.code) ? 1 : c.confirm[r.severity] ?? 1;", to: "const need = 1;", why: "WARN confirmation (flap guard) removed" },
  { name: "alerts-no-escalation", file: "monitor/alerts.mjs", from: "if (!rec.escalatedAt && nowMs - rec.firstSeen", to: "if (false && nowMs - rec.firstSeen", why: "escalation removed" },
  { name: "alerts-test-sends-without-sink", file: "monitor/alerts.mjs", from: "if (!sinks.length) return { sent: [], delivered: false, note:", to: "if (false) return { sent: [], delivered: false, note:", why: "--test-alert behaviour with no sink changed" },
  { name: "alerts-token-leak", file: "monitor/alerts.mjs", from: "throw new Error(`sink ${name} failed: HTTP ${res.status}`);", to: "throw new Error(`sink ${name} failed: HTTP ${res.status} ${url}`);", why: "failing sink leaks its url (Telegram token)" },
  { name: "halt-send-without-flag", file: "tools/halt-relay.mjs", from: "const send = args.send === true;", to: "const send = true;", why: "halt tool sends without --send" },
  { name: "halt-mainnet-guard-dropped", file: "tools/halt-relay.mjs", from: "if (isMainnet) {", to: "if (false) {", why: "mainnet approval guard removed" },
  { name: "halt-genesis-check-dropped", file: "tools/halt-relay.mjs", from: "if (genesis !== want)", to: "if (false)", why: "cluster/genesis match check removed" },
  { name: "halt-wrong-opcode", file: "tools/halt-relay.mjs", from: "Buffer.from([2, halt ? 1 : 0])", to: "Buffer.from([1, halt ? 1 : 0])", why: "SetHalt opcode changed to Push" },
  // ---- review round 1 (reports/review-monitor.md): the reviewer's mutants M1..M4, then one mutant per fix
  { name: "rvw-M1-vault-mint-unchecked", file: "monitor/checks/conservation.mjs", from: "if (t.mint !== d.quoteMint)", to: "if (false)", why: "review M1: vault mint check dropped" },
  { name: "rvw-M2-halt-verified-always", file: "tools/halt-relay.mjs", from: "const verified = now.halt === (halt ? 1 : 0);", to: "const verified = true;", why: "review M2: the tool reports the halt verified even when it did not land" },
  { name: "rvw-M3-vault-short-by-one-tolerated", file: "monitor/checks/conservation.mjs", from: "if (t.amount < d.vaultBalance)", to: "if (t.amount + 1n < d.vaultBalance)", why: "review M3: a 1-unit vault shortfall is tolerated" },
  { name: "rvw-M4-surplus-shrink-tolerates-10", file: "monitor/checks/conservation.mjs", from: "if (surplus < prev) {", to: "if (surplus + 10n < prev) {", why: "review M4: surplus shrink up to 10 tolerated" },
  { name: "halt-failover-allowed", file: "tools/halt-relay.mjs", from: "new RpcClient([u], {", to: "new RpcClient(urls, {", why: "F1: the halt tool's client fails over between urls (genesis checked on one, send on another)" },
  { name: "halt-no-genesis-recheck-before-send", file: "tools/halt-relay.mjs", from: "if (g2 !== genesis) {", to: "if (false) {", why: "F1: genesis not re-checked right before sendTransaction" },
  { name: "halt-simulate-signed", file: "tools/halt-relay.mjs", from: "const raw = serializeTx(t.message, t.signers, {});", to: "const raw = serializeTx(t.message, t.signers, signer ? { [signer.publicKey]: signer } : {});", why: "F2: the simulation payload carries a valid signature" },
  { name: "halt-keypair-without-send-accepted", file: "tools/halt-relay.mjs", from: "if (args.keypair && !send) return", to: "if (false) return", why: "F2: --keypair accepted (and the key read) in a dry run" },
  { name: "halt-emit-without-simulation-gate", file: "tools/halt-relay.mjs", from: "if (failed) { say({ event: \"done\", ok: false, sent: false, note:", to: "if (false) { say({ event: \"done\", ok: false, sent: false, note:", why: "F3: a failing simulation no longer stops --emit-unsigned (or a send)" },
  { name: "halt-market-first-cfg-wins", file: "tools/halt-relay.mjs", from: "if (hits.length !== 1) throw guard(", to: "if (hits.length < 0) throw guard(", why: "F12: --market with zero or several cfgs is not refused" },
  { name: "halt-relay-pda-unchecked", file: "tools/halt-relay.mjs", from: "if (m.oracleAuth !== pda) throw guard(", to: "if (false) throw guard(", why: "F12: the cfg is not checked to be the market's oracleAuth PDA" },
  { name: "halt-marketid-unchecked", file: "tools/halt-relay.mjs", from: "if (m.marketId !== c.marketId) throw guard(", to: "if (false) throw guard(", why: "F12: cfg marketId vs market marketId not compared" },
  { name: "halt-duplicate-cfg-unchecked", file: "tools/halt-relay.mjs", from: "if (same.length > 1) throw guard(", to: "if (false) throw guard(", why: "F12: several cfgs for one market accepted via --cfg/--all" },
  { name: "rpc-endpoint-genesis-unchecked", file: "lib/rpc.mjs", from: "if (g !== this.expected) {", to: "if (false) {", why: "F1 (monitor): a failover endpoint on another cluster is used" },
  { name: "monitor-wrong-cluster-endpoints-unreported", file: "monitor/check.mjs", from: "for (const w of rpc.wrongClusterEndpoints?.() ?? []) results.push(", to: "for (const w of []) results.push(", why: "F1 (monitor): a skipped wrong-cluster endpoint is not reported" },
  { name: "config-bad-dex-silent", file: "monitor/config.mjs", from: "if (!isPubkey(k)) { configErrors.push({", to: "if (!isPubkey(k)) { [].push({", why: "F4: an invalid dex entry is dropped silently" },
  { name: "config-dex-labels-collide", file: "monitor/config.mjs", from: "while (taken()) l = `${label}-${n++}`;", to: "", why: "F4: dex labels are not made unique" },
  { name: "config-dex-keyed-by-label", file: "monitor/config.mjs", from: "if (dexes.has(k)) return;", to: "if (dexes.has(k) || [...dexes.values()].includes(label)) return;", why: "F4: a dex whose label is taken is dropped (the old overwrite bug)" },
  { name: "rpc-clock-lag-ignored", file: "monitor/check.mjs", from: "if (Math.abs(lag) > limit) results.push(crit(\"rpc\", \"RPC_CLOCK_LAG\"", to: "if (false) results.push(crit(\"rpc\", \"RPC_CLOCK_LAG\"", why: "F5: stuck/lagging RPC clock not checked" },
  { name: "alerts-undelivered-counts-as-sent", file: "monitor/alerts.mjs", from: "escalate), delivered = sent.some((x) => x.ok && !x.logOnly);", to: "escalate), delivered = true;", why: "F6: an alert no sink accepted is recorded as sent" },
  { name: "check-delivery-failure-not-reported", file: "monitor/check.mjs", from: "if (router.lastFailed > 0) {", to: "if (false) {", why: "F6: failed delivery keeps the pass green (heartbeat ok)" },
  { name: "heartbeat-ok-false-ignored", file: "monitor/alerts.mjs", from: "passOk = j.ok !== false;", to: "passOk = true;", why: "F7: watcher ignores ok:false" },
  { name: "watcher-without-sink-runs", file: "monitor/alerts.mjs", from: "if (!hasRealSink(sinks)) { console.error(\"no real alert sink", to: "if (false) { console.error(\"no real alert sink", why: "F7: watcher with no sink fires to nobody" },
  { name: "alerts-resolve-ignores-ran", file: "monitor/alerts.mjs", from: "if (ran && !ran.includes(key.split(\"|\")[0])) continue;", to: "", why: "F8: an alert is cleared by a pass in which its check did not run" },
  { name: "check-incomplete-counts-as-ran", file: "monitor/check.mjs", from: "if (!unreliable && !stale && !rs.some((r) => r.data?.incomplete)) {", to: "if (!unreliable && !stale) {", why: "F8: a check that could not read its data counts as having run" },
  { name: "fresh-stale-off-by-one", file: "monitor/checks/freshness.mjs", from: "if (age > ms) out.push(crit(C, \"PRICE_STALE_PAST_MAX\"", to: "if (age >= ms) out.push(crit(C, \"PRICE_STALE_PAST_MAX\"", why: "F9: PRICE_STALE_PAST_MAX at age == maxStaleness (Op 14 still fails 105 there)" },
  { name: "state-missing-warn-dropped", file: "monitor/check.mjs", from: "if (opts.stateStatus && opts.stateStatus !== \"ok\" && opts.requireState)", to: "if (false)", why: "F10: no/corrupt state file is silent" },
  { name: "state-corrupt-trusted", file: "monitor/check.mjs", from: "return { state: {}, status: \"corrupt\" };\n};", to: "return { state: {}, status: \"ok\" };\n};", why: "F10: a corrupt state file looks fine" },
  { name: "cons-vault-identity-dropped", file: "monitor/checks/conservation.mjs", from: "if (idp.length) p.push(", to: "if (false) p.push(", why: "F11: vault account identity not verified" },
  { name: "cons-vault-owner-unchecked", file: "monitor/checks/conservation.mjs", from: "if (s.vaultOwner !== TOKEN_PROGRAM)", to: "if (false)", why: "F11: vault owner program not verified" },
  { name: "cons-vault-pda-unchecked", file: "monitor/checks/conservation.mjs", from: "if (s.expectedVault && s.expectedVault !== s.vaultKey)", to: "if (false)", why: "F11: vault address vs PDA([dvlt, dex]) not verified" },
  { name: "cons-vault-manifest-unchecked", file: "monitor/checks/conservation.mjs", from: "if (s.manifestVault && s.manifestVault !== s.vaultKey)", to: "if (false)", why: "F11: vault vs manifest dexVault not compared" },
  { name: "state-relay-ambiguity-silent", file: "monitor/checks/state.mjs", from: "for (const a of relays.ambiguous ?? [])", to: "for (const a of [])", why: "F12 (monitor): two relay cfgs for one market not reported" },
  { name: "ctx-relay-last-wins", file: "monitor/ctx.mjs", from: "if (!byMarket.has(c.market)) byMarket.set(c.market, c);", to: "byMarket.set(c.market, c);", why: "F12 (monitor): the LAST cfg of a market is the one judged" },
  // ---- review round 2 (reports/recheck-monitor.md): the reviewer's four surviving mutants N1m..N4m, my own three, then one mutant per other new guard
  { name: "rvw2-N1m-no-genesis-recheck-after-transport-failure", file: "lib/rpc.mjs", from: "if (!e.rpcError) this.verified.delete(idx);", to: "", why: "recheck N1m: an endpoint that came back after a transport failure is trusted without asking for its genesis again" },
  { name: "rvw2-N2m-undelivered-resolved-clears", file: "monitor/alerts.mjs", from: "check: key.split(\"|\")[0], reason: \"\" }))) continue;", to: "check: key.split(\"|\")[0], reason: \"\" }))) void 0;", why: "recheck N2m: a RESOLVED that no sink accepted still clears the alert" },
  { name: "rvw2-N3m-undelivered-escalated-marked", file: "monitor/alerts.mjs", from: "}, true)) { rec.escalatedAt = nowMs; rec.sentAt = nowMs; }", to: "}, true) || true) { rec.escalatedAt = nowMs; rec.sentAt = nowMs; }", why: "recheck N3m: an ESCALATED that no sink accepted is marked escalated and never retried" },
  { name: "rvw2-N4m-vault-missing-not-incomplete", file: "monitor/checks/conservation.mjs", from: "let s = await snapshot(ctx, dex, d0.vault, deep, false);\n  if (s.missingVault) return [crit(C, \"CONS_VAULT_MISSING\", subject, `vault token account ${d0.vault} does not exist`, { dex, vault: d0.vault, incomplete: true })];", to: "let s = await snapshot(ctx, dex, d0.vault, deep, false);\n  if (s.missingVault) return [crit(C, \"CONS_VAULT_MISSING\", subject, `vault token account ${d0.vault} does not exist`, { dex, vault: d0.vault })];", why: "recheck N4m: CONS_VAULT_MISSING without `incomplete` counts the conservation check as run" },
  { name: "rvw2-stdout-counts-as-delivery", file: "monitor/alerts.mjs", from: "escalate), delivered = sent.some((x) => x.ok && !x.logOnly);", to: "escalate), delivered = sent.some((x) => x.ok);", why: "N1: the stdout log copy counts as a delivery (a dead pager gives a green pass)" },
  { name: "rvw2-clock-lag-pass-counts-as-ran", file: "monitor/check.mjs", from: "if (!unreliable && !stale && !rs.some(", to: "if (!stale && !rs.some(", why: "N3: checks of a pass on a stuck node (RPC_CLOCK_LAG / wrong cluster) count as ran and resolve fund-loss alerts" },
  { name: "rvw2-deep-skip-not-reported", file: "monitor/checks/conservation.mjs", from: "const notEvaluated = s.portfolios ? [] : [", to: "const notEvaluated = true ? [] : [", why: "N2: the portfolio-derived codes are not reported as not evaluated on a --deep-every skip pass" },
  { name: "rvw2-router-ignores-not-evaluated", file: "monitor/alerts.mjs", from: "if (notEvaluated.some((n) => n.check === kc", to: "if (false && notEvaluated.some((n) => n.check === kc", why: "N2: the router clears alerts whose subject was reported not evaluated" },
  { name: "rvw2-rpc-follows-redirects", file: "lib/rpc.mjs", from: "      redirect: \"error\",\n", to: "", why: "N5: the RPC client follows a redirect to another host past the genesis check" },
  { name: "rvw2-sink-follows-redirects", file: "monitor/alerts.mjs", from: "body: JSON.stringify(body), redirect: \"error\", signal", to: "body: JSON.stringify(body), signal", why: "N5: a sink that answers 301 is followed as a GET and counted as delivered" },
  { name: "rvw2-surplus-baseline-lowered", file: "monitor/checks/conservation.mjs", from: "if (!decreased) { if (!probs.length)", to: "if (true) { if (!probs.length)", why: "N4: the surplus baseline is lowered after a decrease, so it resolves by itself" },
  { name: "rvw2-surplus-ack-ignored", file: "monitor/checks/conservation.mjs", from: "const acked = (ctx.opts.ackSurplus ?? []).some(", to: "const acked = false && (ctx.opts.ackSurplus ?? []).some(", why: "N4: --ack-surplus does nothing" },
  { name: "rvw2-failover-only-new-failovers", file: "monitor/check.mjs", from: "if ((rpc.active ?? 0) !== 0 || rpc.stats.failovers > f0)", to: "if (rpc.stats.failovers > f0)", why: "N9: a monitor that stays on the fallback stops warning after the pass that failed over" },
  { name: "rvw2-failover-never-warns", file: "monitor/check.mjs", from: "if ((rpc.active ?? 0) !== 0 || rpc.stats.failovers > f0)", to: "if (false)", why: "N9: RPC_FAILOVER never raised" },
  { name: "rvw2-vanished-market-resolves", file: "monitor/checks/freshness.mjs", from: "out.notEvaluated.push({ code: \"*\", subject }, { code: \"*\", subject: `${subject}/relay` });", to: "", why: "N8: a market missing from getProgramAccounts resolves its price alert" },
  { name: "rvw2-genesis-optional-everywhere", file: "lib/genesis.mjs", from: "if (cluster === \"localnet\" || urls.every(isLoopback)) {", to: "if (true) {", why: "N7: a missing genesisHash is accepted for any rpc url" },
  { name: "rvw2-genesis-cluster-vs-manifest", file: "lib/genesis.mjs", from: "if (fromCluster && fromCluster !== manifestGenesis) throw", to: "if (false) throw", why: "N7: --cluster that contradicts the manifest's genesisHash is accepted" },
  { name: "rvw2-no-real-sink-required", file: "monitor/check.mjs", from: "if (problems.length || !hasRealSink(sinks)) {", to: "if (problems.length) {", why: "N1: --alerts starts with stdout as its only sink" },
  { name: "rvw2-sink-problems-ignored", file: "monitor/check.mjs", from: "if (problems.length || !hasRealSink(sinks)) {", to: "if (!hasRealSink(sinks)) {", why: "N1: --alerts starts with a half-configured sink" },
  { name: "rvw2-unreadable-secret-file-silent", file: "monitor/alerts.mjs", from: "catch (e) { p.push(`${name}_FILE is set but cannot be read", to: "catch (e) { void (`${name}_FILE is set but cannot be read", why: "N1 (A3): an unreadable *_FILE silently drops the sink" },
  { name: "rvw2-empty-chat-id-silent", file: "monitor/alerts.mjs", from: "if (tokenSet && !chat) p.push(", to: "if (false) p.push(", why: "N1 (A2): a Telegram token with an empty chat id silently builds no sink" },
  { name: "rvw2-halt-all-ignores-bad-dex", file: "tools/halt-relay.mjs", from: "if (args.all && cfg.configErrors.length) return refuse(", to: "if (false) return refuse(", why: "N11: --all silently skips a Dex whose manifest entry is invalid" },
  { name: "rvw2-halt-output-buffered", file: "tools/halt-relay.mjs", from: "out.push(o); deps.emit?.(o); };", to: "out.push(o); };", why: "N10: halt events are not written as they happen (Ctrl-C after the send shows nothing)" },
  { name: "pda-curve-check-dropped", file: "lib/pda.mjs", from: "if (!isOnCurve(pubkeyBytes(a))) return [a, bump];", to: "return [a, bump];", why: "PDA search takes bump 255 even when that address is on the curve" },
  // ---- review round 3 (reports/recheck2-monitor.md): one mutant per new guard, and the two surviving mutants of round 2 (X1, X5)
  { name: "rvw3-X1-heartbeat-follows-redirects", file: "monitor/alerts.mjs", from: "{ method: \"GET\", redirect: \"error\", signal", to: "{ method: \"GET\", signal", why: "X1: the heartbeat GET follows a redirect (a 302 counts as a sent heartbeat)" },
  { name: "rvw3-X5-ack-covers-every-dex", file: "monitor/checks/conservation.mjs", from: "const acked = (ctx.opts.ackSurplus ?? []).some((x) => x === `${dex}:${surplus}`);", to: "const acked = (ctx.opts.ackSurplus ?? []).some((x) => x.endsWith(`:${surplus}`));", why: "X5: an acknowledgement of one Dex acknowledges every Dex with the same surplus" },
  { name: "rvw3-ack-covers-any-value", file: "monitor/checks/conservation.mjs", from: "const acked = (ctx.opts.ackSurplus ?? []).some((x) => x === `${dex}:${surplus}`);", to: "const acked = (ctx.opts.ackSurplus ?? []).some((x) => x.startsWith(`${dex}:`));", why: "U2: an acknowledgement covers every later decrease of that Dex, not the value it names" },
  { name: "rvw3-ack-vault-short", file: "monitor/checks/conservation.mjs", from: "if (acked && t.amount >= d.vaultBalance) {", to: "if (acked) {", why: "U2: an acknowledgement also swallows a decrease that is a vault shortfall" },
  { name: "rvw3-surplus-latch-dropped-on-shortfall", file: "monitor/checks/conservation.mjs", from: "if (surplus < prev) {", to: "if (surplus < prev && t.amount >= d.vaultBalance) {", why: "U1: the surplus latch is released when the decrease turns into a vault shortfall (RESOLVED while the shortfall fires)" },
  { name: "rvw3-snapshot-older-than-seen-accepted", file: "monitor/checks/conservation.mjs", from: "const behindSeen = lastSlot !== null && s.slot < lastSlot,", to: "const behindSeen = false,", why: "NEW-1: a snapshot older than the highest slot already seen for the Dex is evaluated (and can resolve)" },
  { name: "rvw3-snapshot-behind-clock-accepted", file: "monitor/checks/conservation.mjs", from: "behindClock = clock.slot - s.slot > limit;", to: "behindClock = false;", why: "NEW-1: accounts read far behind the Clock slot are evaluated (and can resolve)" },
  { name: "rvw3-last-slot-not-kept", file: "monitor/checks/conservation.mjs", from: "if (lastSlot === null || s.slot > lastSlot) st.lastSlot = s.slot.toString();", to: "", why: "NEW-1: the highest slot seen is not kept in the state" },
  { name: "rvw3-stale-snapshot-counts-as-ran", file: "monitor/checks/conservation.mjs", from: "{ dex, slot: s.slot, lastSlot, clockSlot: clock.slot, incomplete: true })];", to: "{ dex, slot: s.slot, lastSlot, clockSlot: clock.slot })];", why: "NEW-1: CONS_STALE_SNAPSHOT is not incomplete, so the conservation check counts as run and resolves" },
  { name: "rvw3-stale-read-not-checked", file: "monitor/check.mjs", from: "if (lagging.length) {", to: "if (false) {", why: "NEW-1: other checks (state, freshness, integrity) evaluate accounts read far behind the Clock" },
  { name: "rvw3-stale-read-counts-as-ran", file: "monitor/check.mjs", from: "if (!unreliable && !stale && !rs.some(", to: "if (!unreliable && !rs.some(", why: "NEW-1: a check that read a stale snapshot counts as run" },
  { name: "rvw3-failover-judged-after-clock-only", file: "monitor/check.mjs", from: "if ((rpc.active ?? 0) !== 0 || rpc.stats.failovers > f0) results.push(warn(\"rpc\", \"RPC_FAILOVER\", rpc.activeHost, `this pass was served by fallback ${rpc.activeHost} (${rpc.stats.failovers - f0} failover(s) in this pass)", to: "if (false) results.push(warn(\"rpc\", \"RPC_FAILOVER\", rpc.activeHost, `this pass was served by fallback ${rpc.activeHost} (${rpc.stats.failovers - f0} failover(s) in this pass)", extra: [["    ran.push(\"rpc\");", "    if ((rpc.active ?? 0) !== 0 || rpc.stats.failovers > f0) results.push(warn(\"rpc\", \"RPC_FAILOVER\", rpc.activeHost, \"early\"));\n    ran.push(\"rpc\");"]], why: "NEW-1: a failover in the middle of the pass (after the Clock read) is not reported" },
  { name: "rvw3-integrity-read-not-observed", file: "monitor/checks/integrity.mjs", from: "ctx.observe(\"integ:programs\", pRead.slot);", to: "", extra: [["ctx.observe(\"integ:heads\", hRead.slot);", ""]], why: "NEW-1: the integrity check does not record the slot of the program accounts it read" },
  { name: "rvw3-slot-lag-bound-removed", file: "monitor/config.mjs", from: "snapshotLagSlots: 30,", to: "snapshotLagSlots: 1000000,", why: "NEW-1: the accepted snapshot lag is unbounded" },
  { name: "rvw3-ctx-slot-not-recorded", file: "monitor/ctx.mjs", from: "slots.set(k, BigInt(r.slot)); return r;", to: "return r;", why: "NEW-1: memoised reads do not record their slot (the stale-read check sees nothing)" },
  { name: "rvw3-escalation-fallback-dropped", file: "monitor/alerts.mjs", from: "if (!delivered && !escalate && r.severity === \"CRIT\") {", to: "if (false) {", why: "S8: a CRIT with a dead primary sink never reaches the escalation sink" },
  { name: "rvw3-escalation-fallback-for-warn", file: "monitor/alerts.mjs", from: "if (!delivered && !escalate && r.severity === \"CRIT\") {", to: "if (!delivered && !escalate) {", why: "S8: every undelivered notification is sent to the escalation sinks, WARNs included" },
  { name: "rvw3-degraded-not-counted", file: "monitor/alerts.mjs", from: "else if (sent.some((x) => !x.ok && !x.logOnly)) this.lastDegraded++;", to: "", why: "S8: a dead primary sink with a healthy escalation sink gives a green pass" },
  { name: "rvw3-degraded-not-reported", file: "monitor/check.mjs", from: "if (router.lastDegraded > 0) {", to: "if (false) {", why: "S8: the CLI ignores a degraded delivery (heartbeat stays ok)" },
  { name: "rvw3-escalation-only-is-a-sink", file: "monitor/alerts.mjs", from: "sinks.some((s) => !s.logOnly && s.role === \"primary\");", to: "sinks.some((s) => !s.logOnly);", why: "S8: an escalation-only configuration passes the startup check" },
  { name: "rvw3-no-state-needs-two-passes", file: "monitor/alerts.mjs", from: "const ONE_PASS = new Set([\"CONS_SURPLUS_ACKED\", \"MONITOR_NO_STATE\"]);", to: "const ONE_PASS = new Set([\"CONS_SURPLUS_ACKED\"]);", why: "U3: a lost state file (alert records and the surplus latch) pages only after a second pass" },
  { name: "rvw3-ack-needs-two-passes", file: "monitor/alerts.mjs", from: "const ONE_PASS = new Set([\"CONS_SURPLUS_ACKED\", \"MONITOR_NO_STATE\"]);", to: "const ONE_PASS = new Set([\"MONITOR_NO_STATE\"]);", why: "U2: the acknowledgement of a surplus loss is not paged on its first pass" },
  { name: "rvw3-whitespace-secret-silent", file: "monitor/alerts.mjs", from: "if (!String(env[name]).trim()) p.push(", to: "if (false) p.push(", why: "S7: a whitespace-only secret silently drops its sink" },
  { name: "rvw3-whitespace-chat-id-silent", file: "monitor/alerts.mjs", from: "const chat = String(env.ALERT_TELEGRAM_CHAT_ID ?? \"\").trim();", to: "const chat = env.ALERT_TELEGRAM_CHAT_ID;", why: "S7: a whitespace-only Telegram chat id is accepted" },
  { name: "rvw3-source-alert-keyed-by-market", file: "monitor/checks/freshness.mjs", from: "const subject = sourceSubject(f.data.source), many = list.length > 1;", to: "const many = list.length > 1, subject = many ? sourceSubject(f.data.source) : f.subject;", why: "V2: a source alert changes its subject when the number of relays changes (and resolves while the source is still stale)" },
  { name: "rvw3-vanished-source-alert-resolves", file: "monitor/checks/freshness.mjs", from: "if (srcState[pk]) out.notEvaluated.push({ code: \"*\", subject: srcState[pk] });", to: "", why: "V2: a market that vanishes lets its relay's source alert resolve" },
  { name: "rvw3-loopback-genesis-not-pinned", file: "monitor/check.mjs", from: "pinFirst: !cfg.genesisHash,", to: "pinFirst: false,", why: "G1: loopback urls with no genesis are not pinned to the first endpoint (and a public genesis is read)" },
  { name: "rvw3-pin-from-any-endpoint", file: "lib/rpc.mjs", from: "if (this.pinFirst && this.pinned === null && idx !== 0) {", to: "if (false) {", why: "G1: the pin may come from a fallback when the first endpoint is down" },
  { name: "rvw3-public-genesis-accepted-unpinned", file: "lib/rpc.mjs", from: "const pub = this.refuseGenesis[g];", to: "const pub = null;", why: "G1: a loopback url that serves a public cluster's genesis is accepted without --cluster" },
  { name: "rvw3-halt-not-covered-dropped", file: "tools/halt-relay.mjs", from: "notCovered: mineActive.filter(", to: "notCovered: [].filter(", why: "H6: --all does not name the markets no relay covers" },
  { name: "rvw3-halt-not-covered-counts-winddown", file: "tools/halt-relay.mjs", from: "if (pm.status === STATUS.ACTIVE) mineActive.push(m.pubkey);", to: "mineActive.push(m.pubkey);", why: "H6: notCovered lists markets that are no longer ACTIVE" },
  { name: "rvw3-read-error-flaps-on-skip-pass", file: "monitor/checks/conservation.mjs", from: "[\"CONS_CAPITAL_SUM\", \"CONS_PORTFOLIO_LEGS\", \"CONS_READ_ERROR\"]", to: "[\"CONS_CAPITAL_SUM\", \"CONS_PORTFOLIO_LEGS\"]", why: "D3: a portfolio-read CONS_READ_ERROR resolves on the next --deep-every skip pass and fires again" },
  { name: "rvw3-state-oi-dropped", file: "monitor/checks/state.mjs", from: "out.push(ok(C, \"STATE_OI\"", to: "void (ok(C, \"STATE_OI\"", why: "L9: the per-market open interest the runbooks tell on call to watch is not in the output" },
  { name: "rvw3-ack-format-unchecked", file: "monitor/check.mjs", from: "if (extra.length || !isPubkey(d) || !/^\\d+$/.test(v ?? \"\")) {", to: "if (extra.length || !isPubkey(d)) {", why: "U2: --ack-surplus accepts a bare Dex (no value)" },
  { name: "rvw3-ack-with-interval", file: "monitor/check.mjs", from: "if (ackSurplus.length && a.interval) {", to: "if (false) {", why: "U2: --ack-surplus is accepted in a long-running service" },
  { name: "rvw3-ack-without-state-file", file: "monitor/check.mjs", from: "if (ackSurplus.length && !stateFile) {", to: "if (false) {", why: "U2: --ack-surplus without --state-file silently does nothing" },
  { name: "rvw3-ack-unknown-dex", file: "monitor/check.mjs", from: "if (!cfg.dexes.some((d) => d.dex === x.split(\":\")[0])) {", to: "if (false) {", why: "U2: --ack-surplus for a Dex that is not monitored is accepted" },
  // docs are pinned by tests too: reverting one claim must fail a test
  { name: "rvw3-doc-rb8-halt-unhalt-trading", file: "runbooks/RB-8-compromised-key.md", from: "**freeze a market's mark** (a halt does not stop trading)", to: "halt/un-halt trading", why: "NEW-2: RB-8 says the guardian can halt/un-halt trading" },
  { name: "rvw3-doc-rb8-realistic-damage", file: "runbooks/RB-8-compromised-key.md", from: "the holder can do more than \"halt\". A halt does not stop trading", to: "`SetHalt` is the only action the guardian has, so the realistic damage is a halt and a chosen wind-down time. A halt does not stop trading", why: "NEW-2: RB-8 caps a stolen guardian key at a halt" },
  { name: "rvw3-doc-rb8-no-oi-watch", file: "runbooks/RB-8-compromised-key.md", from: "`STATE_OI` (`oiLong`/`oiShort` per market; growth while `RELAY_HALTED` is the frozen-price trading)", to: "(nothing to watch)", why: "NEW-2: RB-8 does not tell on call what to watch" },
  { name: "rvw3-doc-rb9-stop-new-risk", file: "runbooks/RB-9-bad-deploy.md", from: "and tell the Decider. There is no on-chain pause", to: "and stop new risk if not. There is no on-chain pause", why: "NEW-2: RB-9 says the operator stops new risk" },
  { name: "rvw3-doc-rb8-halt-contains-upgrade", file: "runbooks/RB-8-compromised-key.md", from: "RB-9. **A halt does not contain this:**", to: "halt all relays (RB-4) at once (guardian must be a different key), then RB-9. **A halt does not contain this:**", why: "NEW-2: RB-8 step 2 relies on a halt as containment" },
  { name: "rvw3-doc-rb4-ack-halted-service", file: "runbooks/RB-4-halt-feedrelay.md", from: "list the cfgs under `monitor.expectedHalted` in the manifest (a cron-mode monitor reads it every pass; a long-running `--interval` service needs a restart). `--ack-halted <cfg1,cfg2>` is **per process and not persisted**: a one-off `mon --ack-halted ...` silences only that run, the service keeps paging.", to: "re-run the monitor with `--ack-halted <cfg1,cfg2>`.", why: "L9: RB-4 tells the operator a one-off --ack-halted silences the service" },
  { name: "rvw3-doc-rb4-nothing-on-chain", file: "runbooks/RB-4-halt-feedrelay.md", from: "nothing on chain stops bilateral opens and vault-LP fills before the window ends (an owner-operated OracleAmm LP can end its own quotes with `RequestAmmExit`, step 4b).", to: "nothing on chain can do that before the window ends.", why: "L10: RB-4 claims nothing on chain can stop new risk, for every LP setup" },
  { name: "rvw3-doc-rb4-catch-up-silent", file: "runbooks/RB-4-halt-feedrelay.md", from: "The mark then **catches up** to the real price at the clamp rate, and every position opened or kept at the frozen mark inside the window collects that whole move: a loss to counterparties, buffer and insurance.", to: "", why: "L10: RB-4 4b does not say what un-halting does to positions opened at the frozen mark" },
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
    // one mutation = one `from`/`to` pair, plus optional `extra: [[from, to], ...]` pairs in the same file (a guard that MOVED needs two edits); every pattern must occur exactly once
    let src = fs.readFileSync(f, "utf8"), bad = null;
    for (const [from, to] of [[m.from, m.to], ...(m.extra ?? [])]) { const n = src.split(from).length - 1; if (n !== 1) { bad = `pattern ${JSON.stringify(from.slice(0, 50))} occurs ${n} times in ${m.file}`; break; } src = src.replace(from, () => to); }
    if (bad) { console.log(`INVALID  ${m.name}: ${bad}`); survived++; continue; }
    fs.writeFileSync(f, src);
    const r = await run(dir);
    if (r.status === 0) { console.log(`SURVIVED ${m.name}: ${m.why}`); survived++; } else { console.log(`killed   ${m.name}`); killed++; }
    fs.rmSync(dir, { recursive: true, force: true });
  }
  fs.rmSync(tmp, { recursive: true, force: true });
  console.log(`\n${killed} killed, ${survived} survived/invalid, ${skipped} skipped, ${MUTANTS.length} defined`);
  process.exit(survived ? 1 : 0);
}
