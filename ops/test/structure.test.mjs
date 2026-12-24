// Structure test: every RPC call site in ops/lib, ops/monitor and ops/tools is on a reviewed list, with the route it takes and a written reason.
// The class of bug found in four review rounds (a read served by a lagging node gives a false OK / RESOLVED) came back at a NEW call site each time. The rule now:
//   - chain state is read ONLY through RpcClient.read() -> { value, slot, endpoint } (getAccount / getMultiple / getProgramAccounts / getClock are built on it);
//   - a check gets `ctx.rpc`, a view that records the slot of every read, so the stale-read rule in runChecks applies to it by default;
//   - the raw `call` is for writes and the slotless genesis hash only; anything else slotless needs an entry with a reason in SLOTLESS_OPT_OUT (lib/rpc.mjs).
// A new call site, a call that bypasses the wrapper, or a changed count fails this test until someone adds the site below WITH a reason.
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { SLOTLESS_OPT_OUT, CONTEXT_METHODS, READ_ONLY_METHODS } from "../lib/rpc.mjs";

const OPS = new URL("..", import.meta.url).pathname;
const walk = (d) => fs.readdirSync(d, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(path.join(d, e.name)) : e.name.endsWith(".mjs") ? [path.join(d, e.name)] : []));
const files = ["lib", "monitor", "tools"].flatMap((d) => walk(path.join(OPS, d))).map((f) => path.relative(OPS, f)).sort();
// source without comments (a comment may mention a call; only code sends requests)
// ...and with the spellings that hide a call normalised: `a?.b(` and `a["b"](` / `a['b'](` / a[`b`](` are `a.b(`; the quote of a method literal is always "
export const normalise = (t) => t.replace(/\?\./g, ".").replace(/\[\s*["'`]([A-Za-z_$][\w$]*)["'`]\s*\]/g, ".$1").replace(/['`]([A-Za-z]+)['`]/g, '"$1"');
const src = (f) => normalise(fs.readFileSync(path.join(OPS, f), "utf8").replace(/\/\*[\s\S]*?\*\//g, "").split("\n").map((l) => l.replace(/(^|\s)\/\/.*$/, "$1")).join("\n"));
const SITE = /([A-Za-z_$][\w$]*(?:\.[A-Za-z_$][\w$]*)*)\.(getAccount|getMultiple|getProgramAccounts|getClock|read|call|_call|_post)\(\s*("[A-Za-z]+")?/g;

/** route: how the read reaches the stale-read rule.
 *   recorded       through ctx.rpc (monitor/ctx.mjs view): the slot, endpoint and "no slot" state are recorded for the current check, runChecks judges them
 *   memoised       ctx.mjs getters (markets, portfolios, relayCfgs, account, clock): each records the slot of its answer under its memo key (once())
 *   reference      the Clock read: the reference every other slot is compared with (not itself compared; its own staleness is the highest-Clock-slot rule)
 *   client         inside RpcClient: built on read()/_call, nothing else
 *   view           the recording view itself (delegates to the client, then records)
 *   slotless       getGenesisHash: on SLOTLESS_OPT_OUT, with a written reason there
 *   write          sendTransaction: a write, never a read
 *   tool-read      the halt tool: an operator tool, not a check; reads through the client wrappers / read() and has its own guards (see reason)
 */
const REVIEWED = [
  { site: 'lib/rpc.mjs :: this._call(', n: 2, route: "client", reason: "call() and read() are the only two users of the transport method; call() refuses CONTEXT_METHODS, so the raw route cannot read chain state" },
  { site: 'lib/rpc.mjs :: this._post(', n: 2, route: "client", reason: "_call() sends every request through it and _checkCluster() asks the genesis hash: the transport itself, the only place that sends a request" },
  { site: 'lib/rpc.mjs :: this.getAccount(', n: 1, route: "client", reason: "getClock() is built on getAccount(), which is built on read(): the Clock is the reference read" },
  { site: 'lib/rpc.mjs :: this.read("getAccountInfo"', n: 1, route: "client", reason: "getAccount() is a thin wrapper over read(): slot and endpoint are returned with the account" },
  { site: 'lib/rpc.mjs :: this.read("getMultipleAccounts"', n: 1, route: "client", reason: "getMultiple() pages 100 keys per call over read() and reports the OLDEST page slot" },
  { site: 'lib/rpc.mjs :: this.read("getProgramAccounts"', n: 1, route: "client", reason: "getProgramAccounts() is a thin wrapper over read(); an answer without context.slot returns slot null, which the rule treats as stale" },
  { site: 'monitor/check.mjs :: rpc.call("getGenesisHash"', n: 1, route: "slotless", reason: "the per-pass cluster identity check: genesis is not chain state and has no slot (SLOTLESS_OPT_OUT.getGenesisHash)" },
  { site: 'monitor/checks/conservation.mjs :: rpc.getMultiple(', n: 1, route: "recorded", reason: "`rpc` is `ctx.rpc` (const { rpc } = ctx): the Dex + vault pair; its slot is recorded by the view and also kept per Dex (CONS_STALE_SNAPSHOT)" },
  { site: 'monitor/checks/integrity.mjs :: ctx.rpc.getAccount(', n: 1, route: "recorded", reason: "the FULL ProgramData read (recheck 4 NEW-4): recorded by the view; its own header must carry the deploy slot of the header read, else nothing is hashed or cached" },
  { site: 'monitor/checks/integrity.mjs :: ctx.rpc.getMultiple(', n: 2, route: "recorded", reason: "program accounts and ProgramData headers: recorded by the view (no explicit observe() needed any more)" },
  { site: 'monitor/checks/keeper.mjs :: ctx.rpc.read("getBalance"', n: 1, route: "recorded", reason: "fee-payer balance: a context method, recorded by the view, so a lagging node cannot show a fee payer that is gone (was an unchecked call)" },
  { site: 'monitor/rewrite/chain.mjs :: ctx.rpc.getMultiple(', n: 2, route: "recorded", reason: "the Dex + vault pair and the one batched read of relay sources, Pyth feeds and maker settings: recorded by the view under ctx.shared, so every check that uses them is judged by their slots" },
  { site: 'monitor/rewrite/chain.mjs :: ctx.rpc.getProgramAccounts(', n: 3, route: "recorded", reason: "everything Core owns (minContextSlot = the vault read), the FeedRelay cfgs and the Launcher records: recorded by the view under ctx.shared" },
  { site: 'monitor/rewrite/conservation.mjs :: ctx.rpc.getMultiple(', n: 1, route: "recorded", reason: "the vault read again behind the scan when money may have moved between the two reads: recorded by the view, and used only when its slot is not older than the scan's" },
  { site: 'monitor/ctx.mjs :: rpc.getAccount(', n: 1, route: "memoised", reason: "ctx.account(): memoised, its slot is recorded under the memo key by once()" },
  { site: 'monitor/ctx.mjs :: rpc.getClock(', n: 1, route: "reference", reason: "ctx.clock(): the Clock every read is compared with, read once per pass" },
  { site: 'monitor/ctx.mjs :: rpc.getProgramAccounts(', n: 3, route: "memoised", reason: "ctx.markets / portfolios / relayCfgs: memoised, the slot (or 'no slot') is recorded under the memo key by once()" },
  { site: 'monitor/ctx.mjs :: t.getAccount(', n: 1, route: "view", reason: "the recording view of ctx.rpc: delegates and records" },
  { site: 'monitor/ctx.mjs :: t.getMultiple(', n: 1, route: "view", reason: "the recording view of ctx.rpc: delegates and records" },
  { site: 'monitor/ctx.mjs :: t.getProgramAccounts(', n: 1, route: "view", reason: "the recording view of ctx.rpc: delegates and records" },
  { site: 'monitor/ctx.mjs :: t.read(', n: 1, route: "view", reason: "the recording view of ctx.rpc: delegates and records (slotless methods are not recorded)" },
  { site: 'tools/halt-relay.mjs :: c.call("getGenesisHash"', n: 1, route: "slotless", reason: "endpoint pinning: the first url that answers its genesis hash (SLOTLESS_OPT_OUT.getGenesisHash)" },
  { site: 'tools/halt-relay.mjs :: rpc.call("getGenesisHash"', n: 2, route: "slotless", reason: "genesis checked at start (injected client) and again right before every send (SLOTLESS_OPT_OUT.getGenesisHash)" },
  { site: 'tools/halt-relay.mjs :: rpc.call("sendTransaction"', n: 1, route: "write", reason: "the only write of ops/: a signed SetHalt, sent to one pinned endpoint after its genesis was re-checked" },
  { site: 'tools/halt-relay.mjs :: rpc.read("getLatestBlockhash"', n: 2, route: "tool-read", reason: "blockhash for the simulation, and a fresh one per chunk right before it is signed and sent: a stale one makes the simulation or the send fail (fails closed; send-failed per chunk)" },
  { site: 'tools/halt-relay.mjs :: rpc.read("getSignatureStatuses"', n: 1, route: "tool-read", reason: "confirmation poll: a lagging node answers null and the tool keeps polling, then reports send-failed (fails closed)" },
  { site: 'tools/halt-relay.mjs :: rpc.read("simulateTransaction"', n: 1, route: "tool-read", reason: "unsigned dry run: a failed simulation stops the run; a lagging node can only make it fail" },
  { site: 'tools/halt-relay.mjs :: rpc.getClock(', n: 1, route: "tool-read", reason: "the verifying read after a send: the node's Clock must be near this host's wall clock and the cfg reads within 30 slots of it, else exit 2 (not confirmed)" },
  { site: 'tools/halt-relay.mjs :: rpc.getAccount(', n: 2, route: "tool-read", reason: "relay cfg resolution, the post-send verify of every selected relay: operator tool with one pinned endpoint; every selected cfg is checked against its market and PDA, and the verify reads the cfg back (a lagging read says halt unchanged: reported as not verified)" },
  { site: 'tools/halt-relay.mjs :: rpc.getMultiple(', n: 1, route: "tool-read", reason: "the markets of the selected cfgs: owner, marketId and oracleAuth PDA are all re-checked against the cfg" },
  { site: 'tools/halt-relay.mjs :: rpc.getProgramAccounts(', n: 2, route: "tool-read", reason: "all relay cfgs / the Dex's markets, to refuse a cfg that is not the only one of its market" },
];
/** files that may touch `fetch` at all, and why (none of them sends an RPC request except lib/rpc.mjs) */
const FETCH_FILES = {
  "lib/rpc.mjs": "the JSON-RPC transport itself (the one place that sends a request to a node)",
  "monitor/alerts.mjs": "alert sinks (Telegram, Slack, Discord, webhook) and the dead man's switch heartbeat: not chain reads",
  "monitor/checks/keeper.mjs": "GET /health of the indexer service: an HTTP service of ours, not an RPC node (the Clock is read through ctx.clock() for its lag)",
};

/** the SDK copies: parsers and arithmetic. They are excused from the client-access spelling rules because they cannot reach a client (the test below pins what they import) */
const VENDOR = "monitor/rewrite/vendor/";
test("STRUCTURE: the vendored SDK code imports nothing but itself and base58", () => {
  for (const f of files.filter((x) => x.startsWith(VENDOR))) {
    for (const m of src(f).matchAll(/(?:from|import)\s*\(?\s*"([^"]+)"/g)) assert.match(m[1], /^\.\/[\w-]+\.mjs$|^\.\.\/\.\.\/\.\.\/lib\/base58\.mjs$/, `${f} imports ${m[1]}`);
    assert.doesNotMatch(src(f), /\bfetch\b|\brpc\b|Connection/, f);
  }
});

const scan = () => {
  const found = new Map();
  for (const f of files) for (const m of src(f).matchAll(SITE)) { const k = `${f} :: ${m[1]}.${m[2]}(${m[3] ?? ""}`; found.set(k, (found.get(k) ?? 0) + 1); }
  return found;
};

test("STRUCTURE: every RPC call site in lib/, monitor/ and tools/ is on the reviewed list, with the same count (a new or removed site fails until reviewed)", () => {
  const found = scan(), listed = new Map(REVIEWED.map((r) => [r.site, r.n]));
  const unreviewed = [...found].filter(([k, n]) => listed.get(k) !== n).map(([k, n]) => `${k} x${n}`);
  const gone = [...listed].filter(([k]) => !found.has(k)).map(([k]) => k);
  assert.deepEqual(unreviewed, [], `RPC call sites that are not on the reviewed list (or whose count changed): add them to REVIEWED in test/structure.test.mjs with a route and a reason, after checking that the read is slot-checked`);
  assert.deepEqual(gone, [], "reviewed sites that no longer exist: remove them from the list");
  assert.equal(new Set(REVIEWED.map((r) => r.site)).size, REVIEWED.length, "duplicate entries");
});
test("STRUCTURE: every reviewed site carries a route and a written reason", () => {
  const routes = new Set(["recorded", "memoised", "reference", "client", "view", "slotless", "write", "tool-read"]);
  for (const r of REVIEWED) { assert.ok(routes.has(r.route), r.site); assert.ok(typeof r.reason === "string" && r.reason.length >= 40, `${r.site}: needs a written reason`); }
});
test("STRUCTURE: the routes are what they claim to be", () => {
  for (const r of REVIEWED) {
    const [file, call] = r.site.split(" :: "), arg = call.match(/\("([A-Za-z]+)"$/)?.[1];
    if (r.route === "recorded") { assert.ok(file.startsWith("monitor/checks/") || file.startsWith("monitor/rewrite/"), r.site); assert.match(call, /^(ctx\.rpc|rpc)\./, r.site); }
    if (r.route === "slotless") { assert.ok(Object.hasOwn(SLOTLESS_OPT_OUT, arg), `${r.site}: ${arg} is not on SLOTLESS_OPT_OUT`); assert.ok(!CONTEXT_METHODS.has(arg), r.site); }
    if (r.route === "write") assert.equal(arg, "sendTransaction");
    if (r.route === "tool-read") assert.ok(file.startsWith("tools/"), r.site);
    if (arg && ["recorded", "tool-read"].includes(r.route) && r.site.includes(".read(")) assert.ok(CONTEXT_METHODS.has(arg), `${r.site}: read() of a slotless method needs SLOTLESS_OPT_OUT`);
    if (arg && r.route !== "client") assert.ok(READ_ONLY_METHODS.has(arg) || arg === "sendTransaction", `${r.site}: ${arg} is not an allowed method`);
  }
});
test("STRUCTURE: nothing in monitor/checks/ uses the raw call, makes a client, or reads the Clock itself; `rpc` there is ctx.rpc", () => {
  for (const f of files.filter((x) => x.startsWith("monitor/checks/") || (x.startsWith("monitor/rewrite/") && !x.startsWith(VENDOR)))) {
    const t = src(f);
    assert.doesNotMatch(t, /\.call\(|\._call\(|\.getClock\(|new RpcClient|RpcClient\b.*from|import .*rpc\.mjs/, `${f} bypasses the recording view`);
    if (/\brpc\.(getMultiple|getAccount|getProgramAccounts|read)\(/.test(t.replace(/ctx\.rpc\./g, ""))) assert.match(t, /const \{ rpc \} = ctx;/, `${f}: a bare \`rpc\` must be ctx.rpc`);
  }
});
test("STRUCTURE: only these files touch `fetch`; every RPC request is sent by lib/rpc.mjs", () => {
  const withFetch = files.filter((f) => /\bfetch\b|\bfetchFn\b/.test(src(f)));
  assert.deepEqual(withFetch, Object.keys(FETCH_FILES).sort(), "a new file uses fetch: a request to an RPC node must go through RpcClient; anything else needs an entry with a reason");
  for (const [f, why] of Object.entries(FETCH_FILES)) assert.ok(why.length >= 30, f);
});
test("STRUCTURE: an RPC method name appears as a string literal only at the call sites above (no hand-made JSON-RPC request elsewhere)", () => {
  const names = [...READ_ONLY_METHODS, "sendTransaction"], re = new RegExp(`(?<!case )"(${names.join("|")})"`, "g");
  for (const f of files.filter((x) => x !== "lib/rpc.mjs")) {
    const text = src(f).split("\n").filter((l) => !/\ballow = new Set\(/.test(l)).join("\n"); // (the halt tool's own allow-list is a declaration, not a request)
    const lits = [...text.matchAll(re)].length, sites = [...text.matchAll(SITE)].filter((m) => m[3] && names.includes(m[3].slice(1, -1))).length;
    assert.equal(lits, sites, `${f}: ${lits} RPC method literal(s) but only ${sites} at reviewed call sites`);
  }
});
test("STRUCTURE: every context-bearing method is handled by RpcClient.read, and every allowed method is either context-bearing or has an opt-out reason", () => {
  for (const m of READ_ONLY_METHODS) assert.ok(CONTEXT_METHODS.has(m) || Object.hasOwn(SLOTLESS_OPT_OUT, m), `${m} is allowed but neither slot-checked nor opted out with a reason`);
});

// ---- the structural guard (recheck 5): tokens, not spellings. The raw transport names exist in lib/rpc.mjs and nowhere else; the client has a fixed set of methods;
// nothing outside lib/rpc.mjs may reach a client through a computed or destructured property. (The runtime half: the ctx.rpc view throws for every other property.)
const RAW = ["_call", "_post", "_checkCluster"];
test("STRUCTURE: the raw transport names (_call, _post, _checkCluster) appear in no file but lib/rpc.mjs, however they are spelled (token scan)", () => {
  for (const f of files.filter((x) => x !== "lib/rpc.mjs")) {
    const raw = fs.readFileSync(path.join(OPS, f), "utf8").replace(/\/\*[\s\S]*?\*\//g, "").split("\n").map((l) => l.replace(/(^|\s)\/\/.*$/, "$1")).join("\n");
    for (const t of RAW) assert.doesNotMatch(raw, new RegExp(`(?<![\\w$])${t}(?![\\w$])`), `${f} names ${t}: only lib/rpc.mjs may (it is the unrecorded transport)`);
    assert.doesNotMatch(raw, /["'`]_?(?:_|c|p)[\w]*["'`]\s*\+|\+\s*["'`]_|String\.fromCharCode/, `${f}: building a property name from pieces`);
  }
});
test("STRUCTURE: lib/rpc.mjs: the transport names are used exactly where reviewed, and RpcClient has exactly the reviewed methods (a new raw method fails here)", () => {
  const t = src("lib/rpc.mjs"), cnt = (n) => [...t.matchAll(new RegExp(`(?<![\\w$])${n}(?![\\w$])`, "g"))].length;
  assert.deepEqual([cnt("_post"), cnt("_call"), cnt("_checkCluster")], [3, 3, 2], "a new use of the raw transport in lib/rpc.mjs: review it, then change these counts");
  const body = t.slice(t.indexOf("export class RpcClient"), t.indexOf("function decodeAcct"));
  const methods = [...body.matchAll(/^  (?:async )?(?:get )?([A-Za-z_$][\w$]*)\(/gm)].map((m) => m[1]).filter((n) => n !== "constructor").sort();
  assert.deepEqual(methods, ["_call", "_checkCluster", "_post", "activeHost", "call", "expected", "getAccount", "getClock", "getMultiple", "getProgramAccounts", "read", "wrongClusterEndpoints"].sort(), "RpcClient gained or lost a method: review whether it reads chain state around read()");
  assert.equal([...t.matchAll(/RpcClient\.prototype|Object\.assign\(\s*RpcClient/g)].length, 0, "no methods added to RpcClient from outside its class body");
});
test("STRUCTURE: no computed property access and no destructuring on a client or on ctx.rpc in monitor/ and tools/ (the receiver of a read is always a plain `.name`)", () => {
  for (const f of files.filter((x) => (x.startsWith("monitor/") && !x.startsWith(VENDOR)) || x.startsWith("tools/"))) {
    const t = src(f);
    assert.doesNotMatch(t, /\b(?:rpc|client|view|c)\s*\[/, `${f}: computed access on a client`);
    assert.doesNotMatch(t, /\}\s*=\s*(?:ctx\.)?(?:rpc|client|view)\b(?!\s*[.(])/, `${f}: destructuring a client or ctx.rpc`);
    assert.doesNotMatch(t, /\b(?:const|let|var)\s+\w+\s*=\s*(?:ctx\.)?rpc\.(?:getAccount|getMultiple|getProgramAccounts|read|call)\b(?!\()/, `${f}: a method taken off the client without calling it`);
  }
});
