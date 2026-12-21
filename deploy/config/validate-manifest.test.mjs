// node --test deploy/config/   (no dependencies)
import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import crypto from "node:crypto";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import path from "node:path";
import { validateManifest, pythFeedPda, b58encode, isPubkey, NETWORKS, PYTH_PUSH_PROGRAM, KNOWN_FEED_IDS } from "./validate-manifest.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const read = (f) => JSON.parse(fs.readFileSync(path.join(here, f), "utf8"));
const TEMPLATE = () => read("stack-manifest.mainnet.template.json");
const DEVNET = () => read("test/fixtures/stack-manifest.devnet.fixture.json");
const CLI = path.join(here, "validate-manifest.mjs");
const key = (n) => b58encode(crypto.createHash("sha256").update(`test-key-${n}`).digest());

/** the template with every UNSET filled by a well formed value (a release manifest as the deploy plan would produce it) */
function filled() {
  const m = TEMPLATE(); let n = 0;
  const fill = (o) => { for (const [k, v] of Object.entries(o)) {
    if (v && typeof v === "object") { fill(v); continue; }
    if (v !== "UNSET") continue;
    if (k === "sha256") o[k] = crypto.createHash("sha256").update(`elf${n++}`).digest("hex");
    else if (k === "len") o[k] = 100_000 + n++;
    else if (k === "coreRev" || k === "leanSvmRev") o[k] = "a653dcf";
    else if (k === "generatedAt") o[k] = "2027-01-10T00:00:00.000Z";
    else if (/Bps$/.test(k) || k === "protocolBps" || k === "bufferBps" || k === "lpBps") o[k] = 1000;
    else if (/version|Version|Delay|Cooldown/.test(k)) o[k] = 1;
    else o[k] = key(n++);
  } };
  fill(m);
  for (const k of ["launcherCfgDelay300", "launcherFeedRegistryDelay300"]) m.singletons[k] = "NOT_DEPLOYED";
  m.singletons.quoteMint = m.mint; m.singletons.dex = m.dex;
  return m;
}
const errs = (m, o) => validateManifest(m, o).errors;
const has = (list, re) => list.some((e) => re.test(e));

test("template: shape ok, strict refuses (UNSET), same top-level keys as the devnet manifest", () => {
  const t = TEMPLATE();
  assert.deepEqual(errs(t), []);
  const strict = errs(t, { strict: true });
  assert.ok(strict.length > 50 && has(strict, /programs\.percolator\.id: UNSET/) && has(strict, /dex: UNSET/));
  assert.deepEqual(Object.keys(t), Object.keys(DEVNET()));
  assert.deepEqual(Object.keys(t.programs), Object.keys(DEVNET().programs));
  assert.deepEqual(Object.keys(t.pythFeeds), Object.keys(DEVNET().pythFeeds));
  assert.deepEqual(Object.keys(t.singletons), Object.keys(DEVNET().singletons));
});

test("template carries the verified mainnet constants and no mock / devnet mode", () => {
  const t = TEMPLATE();
  assert.equal(t.network, "mainnet-beta");
  assert.equal(t.genesisHash, NETWORKS["mainnet-beta"].genesisHash);
  assert.equal(t.mint, "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");
  assert.equal(t.pythPushProgram, PYTH_PUSH_PROGRAM);
  assert.ok(!/mock|devnet/i.test(JSON.stringify(t.pythFeeds)));
  for (const [sym, id] of Object.entries(KNOWN_FEED_IDS)) assert.equal(t.pythFeeds[sym].feedId, id);
});

test("a fully filled mainnet manifest passes strict; <from deploy plan> placeholders do not", () => {
  assert.deepEqual(errs(filled(), { strict: true }), []);
  const m = filled(); m.programs.launcher.id = "<from deploy plan>";
  assert.deepEqual(errs(m), []);
  assert.ok(has(errs(m, { strict: true }), /programs\.launcher\.id: UNSET/));
});

test("PDA derivation (no deps) reproduces the devnet manifest feeds, so the off-curve check is right", () => {
  for (const [sym, f] of Object.entries(DEVNET().pythFeeds)) {
    const d = pythFeedPda(f.feedId, f.shard, PYTH_PUSH_PROGRAM);
    assert.equal(d.address, f.pda, sym); assert.equal(d.bump, f.bump, sym);
  }
});

test("the devnet manifest validates strict as devnet (and a mainnet-flavoured copy of it does not)", () => {
  assert.deepEqual(errs(DEVNET(), { strict: true }), []);
  const m = DEVNET(); m.network = "mainnet-beta";
  const e = errs(m);
  assert.ok(has(e, /genesisHash must be 5eykt/) && has(e, /mint must be mainnet USDC/) && has(e, /devnet-sponsored/));
});

test("genesis hash of the other cluster is refused", () => {
  const m = filled(); m.genesisHash = NETWORKS.devnet.genesisHash;
  assert.ok(has(errs(m), /genesisHash must be 5eykt/));
  const d = DEVNET(); d.genesisHash = NETWORKS["mainnet-beta"].genesisHash;
  assert.ok(has(errs(d), /genesisHash must be EtWT/));
});

test("network name: mainnet is refused with a hint; unknown refused", () => {
  const m = filled(); m.network = "mainnet";
  assert.ok(has(errs(m), /use mainnet-beta/));
  m.network = "testnet"; assert.ok(has(errs(m), /network must be one of/));
});

test("mint: only mainnet USDC on mainnet; quoteMint must follow mint", () => {
  const m = filled(); m.mint = key("other"); m.singletons.quoteMint = m.mint;
  assert.ok(has(errs(m), /mint must be mainnet USDC/));
  const q = filled(); q.singletons.quoteMint = key("q");
  assert.ok(has(errs(q), /quoteMint must equal mint/));
});

test("mock price modes are refused on mainnet, in any field", () => {
  for (const mode of ["mock", "mock-pyth", "devnet-sponsored", "anything"]) {
    const m = filled(); m.pythFeeds.SOL.mode = mode;
    assert.ok(errs(m, { strict: true }).length > 0, mode);
  }
  const m = filled(); m.priceSource = "mock";
  assert.ok(has(errs(m), /mock/));
  const k = filled(); k.mockFeeds = { SOL: key(1) };
  assert.ok(has(errs(k), /mock keys/));
  assert.deepEqual(errs(filled()), []);
});

test("pyth feeds: feed id, pda, bump, shard, push program and owner are checked", () => {
  let m = filled(); m.pythFeeds.SOL.feedId = KNOWN_FEED_IDS.BTC;
  assert.ok(has(errs(m), /not the Pyth feed id of SOL/));
  m = filled(); m.pythFeeds.BTC.feedId = "0x" + KNOWN_FEED_IDS.BTC;
  assert.ok(has(errs(m), /64 lowercase hex/));
  m = filled(); m.pythFeeds.ETH.pda = key("pda");
  assert.ok(has(errs(m), /is not the PDA of/));
  m = filled(); m.pythFeeds.ETH.bump = 1;
  assert.ok(has(errs(m), /canonical bump/));
  m = filled(); m.pythFeeds.SOL.shard = 1;
  assert.ok(has(errs(m), /is not the PDA of/));
  m = filled(); m.pythFeeds.SOL.shard = 70000;
  assert.ok(has(errs(m), /shard/));
  m = filled(); m.pythFeeds.SOL.pushProgram = key("x");
  assert.ok(has(errs(m), /pushProgram/));
  m = filled(); m.pythFeeds.SOL.owner = key("x");
  assert.ok(has(errs(m), /owner/));
  m = filled(); m.pythReceiver = key("r");
  assert.ok(has(errs(m), /pythReceiver must be/));
  m = filled(); m.pythFeeds = {};
  assert.ok(has(errs(m), /at least one market feed/));
});

test("programs: malformed ids / hashes, duplicates, missing core, NOT_DEPLOYED rules", () => {
  let m = filled(); m.programs.launcher.id = "not-a-key";
  assert.ok(has(errs(m), /programs\.launcher\.id: not a base58/));
  m = filled(); m.programs.launcher.sha256 = "ABC";
  assert.ok(has(errs(m), /sha256/));
  m = filled(); m.programs.launcher.len = -5;
  assert.ok(has(errs(m), /len/));
  m = filled(); m.programs.feed_relay.id = m.programs.launcher.id;
  assert.ok(has(errs(m), /same id as programs\.launcher/));
  m = filled(); m.programs.feed_relay.programData = m.programs.launcher.programData;
  assert.ok(has(errs(m), /programData: same as/));
  m = filled(); delete m.programs.percolator;
  assert.ok(has(errs(m), /programs\.percolator: missing/));
  // an optional program may be left out of the release set, all fields together
  m = filled(); for (const f of ["id", "programData", "sha256", "len", "upgradeAuthority"]) m.programs.long_tail_vault[f] = "NOT_DEPLOYED";
  assert.deepEqual(errs(m, { strict: true }), []);
  m.programs.long_tail_vault.len = 5;
  assert.ok(has(errs(m), /all of id, programData/));
  // a required program may not
  m = filled(); for (const f of ["id", "programData", "sha256", "len", "upgradeAuthority"]) m.programs.launcher[f] = "NOT_DEPLOYED";
  assert.ok(has(errs(m), /NOT_DEPLOYED is only allowed for/));
  m = filled(); m.singletons.custodyCfg = "NOT_DEPLOYED";
  assert.ok(has(errs(m), /custodyCfg: NOT_DEPLOYED is not allowed/));
});

test("authority policy is expressible: a Squads key, or BURNED", () => {
  const m = filled(); m.programs.launcher.upgradeAuthority = "BURNED"; m.programs.percolator.upgradeAuthority = key("squads");
  assert.deepEqual(errs(m, { strict: true }), []);
  m.programs.launcher.upgradeAuthority = "garbage";
  assert.ok(has(errs(m), /upgradeAuthority/));
});

test("numeric singletons: bps and version are checked", () => {
  let m = filled(); m.singletons.launcherProtocolBps = 10_001;
  assert.ok(has(errs(m), /launcherProtocolBps/));
  m = filled(); m.singletons.launcherVersion = "ten";
  assert.ok(has(errs(m), /launcherVersion/));
  m = filled(); m.coreRev = "main";
  assert.ok(has(errs(m), /coreRev/));
  m = filled(); m.generatedAt = "yesterday";
  assert.ok(has(errs(m), /generatedAt/));
});

test("--not-in: a mainnet manifest carrying a devnet program id is refused", () => {
  const dev = DEVNET();
  assert.deepEqual(errs(filled(), { strict: true, notIn: dev }), []);
  const m = filled(); m.programs.percolator.id = dev.programs.percolator.id;
  assert.ok(has(errs(m, { notIn: dev }), /also appears in the --not-in manifest/));
  const s = filled(); s.singletons.launcherCfg = dev.singletons.launcherCfg;
  assert.ok(has(errs(s, { notIn: dev }), /launcherCfg/));
});

test("schema is checked", () => {
  const m = filled(); m.schema = "percolator-lean-stack/2";
  assert.ok(has(errs(m), /schema must be/));
  assert.deepEqual(errs(null), ["manifest is not an object"]);
});

test("isPubkey needs 32 bytes", () => {
  assert.ok(isPubkey(key(1)));
  assert.ok(!isPubkey("1111"));
  assert.ok(!isPubkey("0OIl" + key(1).slice(4)));
});

function cli(args, input) {
  const r = spawnSync(process.execPath, [CLI, ...args], { encoding: "utf8" });
  return { code: r.status, out: r.stdout, err: r.stderr };
}
test("CLI exit codes: template shape 0, template --strict 1, devnet strict 0, usage 2, unreadable 2", () => {
  const T = path.join(here, "stack-manifest.mainnet.template.json");
  assert.equal(cli([T]).code, 0);
  const s = cli(["--strict", T]); assert.equal(s.code, 1); assert.match(s.err, /INVALID programs\.percolator\.id: UNSET/);
  assert.equal(cli(["--strict", path.join(here, "test/fixtures/stack-manifest.devnet.fixture.json")]).code, 0);
  assert.equal(cli([]).code, 2);
  assert.equal(cli(["/nonexistent/x.json"]).code, 2);
  assert.equal(cli(["--not-in", path.join(here, "test/fixtures/stack-manifest.devnet.fixture.json"), T]).code, 0);
});

// review notes (PR 32)
import { test as test2 } from "node:test";
test2("a deleted companion entry is refused, NOT_DEPLOYED is explicit", async () => {
  const fs = await import("node:fs"); const assert = (await import("node:assert")).default;
  const m = JSON.parse(fs.readFileSync(new URL("./stack-manifest.mainnet.template.json", import.meta.url), "utf8"));
  delete m.programs.launcher; delete m.programs.betagate;
  const r = validateManifest(m, { strict: false });
  assert.ok(r.errors.some((e) => /programs\.launcher: entry missing/.test(e)));
  assert.ok(r.errors.some((e) => /programs\.betagate: entry missing/.test(e)));
});
test2("legacy.usdc must equal mint", async () => {
  const fs = await import("node:fs"); const assert = (await import("node:assert")).default;
  const m = JSON.parse(fs.readFileSync(new URL("./stack-manifest.mainnet.template.json", import.meta.url), "utf8"));
  m.legacy = { ...(m.legacy || {}), usdc: "So11111111111111111111111111111111111111112" };
  assert.ok(validateManifest(m, {}).errors.some((e) => /legacy\.usdc must equal mint/.test(e)));
});
