// Review round 2 (recheck D1): the retry rule must never let a later read erase an earlier read that showed a bad authority,
// bad bytes or a missing account. Every case below is a sequence of reads (node = { store, slot }) served per read of a program.
import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { verifyWithRetry, annotateReads, renderReads, endpointPolicy, genesisGate } from '../verify-onchain.mjs';
import { programDataAddress, makeRpc } from '../lib/common.mjs';
import { ID_A, ID_B, AUTH, VAULT, OTHER, fakeElf, deploy, fixtureRelease, mockRpc, ticker, mockServer, runAsync } from './helpers.mjs';

const D = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const elfA = fakeElf(4000, 1), elfB = fakeElf(3000, 2);
const rel = fixtureRelease([elfA, elfB]);
const pA = rel.programs[0], pB = rel.programs[1];
const mk = (o = {}) => { const s = new Map(); deploy(s, pA, ID_A, elfA, o); return s; };
const node = (o, slot) => ({ store: mk(o), slot });
/** A load-balanced endpoint: read number k of a program (2 getAccount calls) is served by seq[k] (the last node repeats). */
function pool(seq) { let i = 0; return { async getAccount(a) { const n = seq[Math.min(Math.floor(i / 2), seq.length - 1)]; i++; return mockRpc(n.store, n.slot).getAccount(a); } }; }
const clock = () => { let t = 0, calls = 0; return { now: () => t, sleep: async (ms) => { t += ms; calls++; }, calls: () => calls }; };
const base = { release: rel, ids: { alpha: ID_A }, only: ['alpha'] };
async function go(rpcs, expectAuthority, { prior = null, secs = 90 } = {}) {
  const c = clock();
  const r = await verifyWithRetry({ ...base, rpcs, expectAuthority, priorAuthority: prior }, { retrySecs: secs, intervalMs: 3000, now: c.now, sleep: c.sleep });
  return { r: r[0], ok: r.every((x) => x.ok), c, text: r.flatMap((x) => x.diffs).join(' | ') };
}

// ---- the lucky-read class: a pass must never rest on reads that are older than a read that failed ----
test('D1 A1: newer read shows the attacker, later reads come from a lagging replica showing the expected authority: FAIL, the attacker read is kept', async () => {
  // OTHER is not the prior holder: final at once, and the pass that follows can never be reached
  const x = await go([pool([node({ authority: OTHER }, 2000), node({ authority: VAULT }, 1990), node({ authority: VAULT }, 1990)])], VAULT, { prior: AUTH });
  assert.equal(x.ok, false); assert.equal(x.c.calls(), 0); assert.match(x.text, new RegExp(`upgrade authority is ${OTHER}`));
  assert.equal(x.r.reads.length, 1); assert.equal(x.r.reads[0].rpcs[0].authority, OTHER);
  // the failing read IS retryable (the prior holder) but the lagging replica is older than it: "not yet", FAIL at the deadline
  const y = await go([pool([node({ authority: AUTH }, 2000), node({ authority: VAULT }, 1990), node({ authority: VAULT }, 1990)])], VAULT, { prior: AUTH });
  assert.equal(y.ok, false); assert.match(y.text, /OLDER than an earlier read/); assert.ok(y.r.reads.length > 3);
  assert.equal(y.r.reads[0].rpcs[0].authority, AUTH, 'the first read stays in the record');
});
test('D1 A2: the passing reads are 1000 slots BEHIND the failing read: FAIL', async () => {
  const x = await go([pool([node({ authority: AUTH }, 2000), node({ authority: VAULT }, 1000), node({ authority: VAULT }, 1000)])], VAULT, { prior: AUTH });
  assert.equal(x.ok, false); assert.match(x.text, /OLDER than an earlier read/);
});
test('D1 A3: 2 RPCs, both load-balanced, the last two reads of both hit lagging replicas (inside --max-slot-skew): FAIL', async () => {
  const r1 = pool([node({ authority: AUTH }, 2000), node({ authority: VAULT }, 1990), node({ authority: VAULT }, 1990)]);
  const r2 = pool([node({ authority: AUTH }, 2001), node({ authority: VAULT }, 1991), node({ authority: VAULT }, 1991)]);
  const x = await go([r1, r2], VAULT, { prior: AUTH });
  assert.equal(x.ok, false); assert.match(x.text, /rpc1: context slot 1990 is OLDER/); assert.match(x.text, /rpc2: context slot 1991 is OLDER/);
});
test('D1 A4: programdata is missing on the fresh node, a lagging replica still has it: FAIL; a node that is merely newer later passes', async () => {
  const closed = mk({ authority: VAULT }); closed.delete(programDataAddress(ID_A));
  const x = await go([pool([{ store: closed, slot: 2000 }, node({ authority: VAULT }, 1990), node({ authority: VAULT }, 1990)])], VAULT, { prior: AUTH });
  assert.equal(x.ok, false); assert.match(x.text, /OLDER than an earlier read/);
  // the legitimate shape: the deploy is not visible yet, then it is (slots go forward): PASS after two good reads
  const y = await go([pool([{ store: closed, slot: 2000 }, node({ authority: VAULT }, 2010), node({ authority: VAULT }, 2020)])], VAULT, { prior: AUTH });
  assert.equal(y.ok, true); assert.equal(y.r.reads.length, 3); assert.match(y.r.reads[0].diffs.join(), /does not exist/);
});
test('D1 A5: the attacker holds the authority when verify starts and hands it back later: FAIL at the first read, the attacker key is in the output and in the record', async () => {
  // step n.4 shape: expected = the deployer, no prior holder
  const x = await go([pool([node({ authority: OTHER }, 2000), node({ authority: AUTH }, 2010), node({ authority: AUTH }, 2020)])], AUTH);
  assert.equal(x.ok, false); assert.equal(x.c.calls(), 0); assert.ok(x.text.includes(OTHER)); assert.equal(x.r.reads[0].rpcs[0].authority, OTHER);
  // step n.6 shape: a third key that is neither the new nor the prior holder is final, too
  const y = await go([pool([node({ authority: OTHER }, 2000), node({ authority: VAULT }, 2010), node({ authority: VAULT }, 2020)])], VAULT, { prior: AUTH });
  assert.equal(y.ok, false); assert.equal(y.c.calls(), 0); assert.ok(y.text.includes(OTHER));
});
test('D1 A6: replica rotation F,F,P,P and alternating F,P,F do not pass', async () => {
  const a = await go([pool([node({ authority: AUTH }, 2000), node({ authority: AUTH }, 2005), node({ authority: VAULT }, 1990), node({ authority: VAULT }, 1990)])], VAULT, { prior: AUTH });
  assert.equal(a.ok, false);
  const b = await go([pool([node({ authority: AUTH }, 2000), node({ authority: VAULT }, 2010), node({ authority: AUTH }, 2020)])], VAULT, { prior: AUTH, secs: 9 });
  assert.equal(b.ok, false);
});
test('D1 A7/A8: tampered bytes first (final at once); expected burn but the chain shows another key and a stale replica shows None: FAIL', async () => {
  const bad = Buffer.from(elfA); bad[7] ^= 1; const t = new Map(); deploy(t, pA, ID_A, bad, { authority: VAULT });
  const x = await go([pool([{ store: t, slot: 2000 }, node({ authority: VAULT }, 1990), node({ authority: VAULT }, 1990)])], VAULT, { prior: AUTH });
  assert.equal(x.ok, false); assert.equal(x.c.calls(), 0);
  const y = await go([pool([node({ authority: OTHER }, 2000), node({ authority: null }, 1990), node({ authority: null }, 1990)])], null, { prior: AUTH });
  assert.equal(y.ok, false); assert.equal(y.c.calls(), 0);
});

// ---- the plan's step n.6 must stay workable: the finalized view lags after set-upgrade-authority ----
test('N6: older slots show the OLD authority (the prior holder), newer slots show the NEW one: PASS, and the old reads stay in the record', async () => {
  const x = await go([pool([node({ authority: AUTH }, 2000), node({ authority: AUTH }, 2008), node({ authority: AUTH }, 2016), node({ authority: AUTH }, 2024), node({ authority: VAULT }, 2032), node({ authority: VAULT }, 2040)])], VAULT, { prior: AUTH });
  assert.equal(x.ok, true, x.text); assert.equal(x.r.reads.length, 6);
  assert.deepEqual(x.r.reads.map((q) => q.rpcs[0].authority), [AUTH, AUTH, AUTH, AUTH, VAULT, VAULT]);
  assert.deepEqual(x.r.reads.map((q) => q.ok), [false, false, false, false, true, true]);
  assert.match(renderReads([x.r]), /read 1 \+0s alpha FAIL rpc1@2000 /);
  const b = await go([pool([node({ authority: AUTH }, 2000), node({ authority: AUTH }, 2008), node({ authority: AUTH }, 2016), node({ authority: null }, 2024), node({ authority: null }, 2032)])], null, { prior: AUTH });
  assert.equal(b.ok, true, b.text);
});
test('N6: with 2 RPCs, each RPC moves on at its own time: PASS; an RPC that goes back to the old holder after a pass restarts the confirmation', async () => {
  const r1 = pool([node({ authority: AUTH }, 2000), node({ authority: VAULT }, 2010), node({ authority: VAULT }, 2020), node({ authority: VAULT }, 2030)]);
  const r2 = pool([node({ authority: AUTH }, 2001), node({ authority: AUTH }, 2011), node({ authority: VAULT }, 2021), node({ authority: VAULT }, 2031)]);
  const x = await go([r1, r2], VAULT, { prior: AUTH });
  assert.equal(x.ok, true, x.text); assert.equal(x.r.reads.length, 4);
});
test('N6: the new authority never arrives: FAIL at the deadline, not earlier; a read at the same slot with a different answer does not count', async () => {
  const x = await go([pool([node({ authority: AUTH }, 2000)])], VAULT, { prior: AUTH, secs: 9 });
  assert.equal(x.ok, false); assert.equal(x.c.calls(), 3);
  // same slot, different answers: contradicting. It becomes a pass only at a strictly newer slot
  const y = await go([pool([node({ authority: AUTH }, 2000), node({ authority: VAULT }, 2000), node({ authority: VAULT }, 2000)])], VAULT, { prior: AUTH, secs: 9 });
  assert.equal(y.ok, false); assert.match(y.text, /not newer than the failing read at slot 2000/);
  const z = await go([pool([node({ authority: AUTH }, 2000), node({ authority: VAULT }, 2000), node({ authority: VAULT }, 2006), node({ authority: VAULT }, 2012)])], VAULT, { prior: AUTH });
  assert.equal(z.ok, true, z.text);
});
test('no prior holder given: every authority difference is final at once (no retry, no sleep)', async () => {
  const x = await go([pool([node({ authority: AUTH }, 2000), node({ authority: VAULT }, 2010), node({ authority: VAULT }, 2020)])], VAULT);
  assert.equal(x.ok, false); assert.equal(x.c.calls(), 0); assert.equal(x.r.reads.length, 1);
});
test('a first-read pass is returned at once with one recorded read (no extra read, nothing printed)', async () => {
  const x = await go([pool([node({ authority: VAULT }, 2000)])], VAULT, { prior: AUTH });
  assert.equal(x.ok, true); assert.equal(x.c.calls(), 0); assert.equal(x.r.reads.length, 1); assert.equal(renderReads([x.r]), '');
});
test('annotateReads: per-RPC state, an older pass turns into a retryable "not yet", a final failure stays final', () => {
  const st = {};
  const res = (slot, ok = true, retryable = false) => [{ name: 'p', ok, retryable, diffs: ok ? [] : ['x'], perRpc: [{ slot, pdSlot: slot, ok, authority: AUTH, diffs: [] }] }];
  annotateReads(res(100), st, { round: 1, tMs: 0 });
  const older = annotateReads(res(90), st, { round: 2, tMs: 3000 })[0];
  assert.equal(older.ok, false); assert.equal(older.retryable, true);
  const fin = annotateReads(res(95, false, false), st, { round: 3, tMs: 6000 })[0];
  assert.equal(fin.retryable, false);
  assert.equal(st.p.reads.length, 3);
});

// ---- the reviewer's MY1 / MY2: "any other difference is final" with 2 programs and with 2 RPCs ----
test('MY1: alpha tampered next to a missing beta is final after ONE read, even if the backend serves the good state later', async () => {
  const good = new Map(); deploy(good, pA, ID_A, elfA); deploy(good, pB, ID_B, elfB);
  const badA = Buffer.from(elfA); badA[3] ^= 1; const tam = new Map(); deploy(tam, pA, ID_A, badA); // beta missing
  const tk = ticker(); let n = 0;
  const flaky = { async getAccount(a) { return (n++ < 3 ? mockRpc(tam, tk) : mockRpc(good, tk)).getAccount(a); } };
  const c = clock();
  const r = await verifyWithRetry({ rpcs: [flaky], release: rel, ids: { alpha: ID_A, beta: ID_B }, expectAuthority: AUTH }, { retrySecs: 60, now: c.now, sleep: c.sleep });
  assert.equal(c.calls(), 0); assert.equal(r[0].ok, false); assert.match(r[0].diffs.join(), /sha256/); assert.equal(r[0].retryable, false);
});
test('MY2: rpc1 serves tampered bytes while rpc2 lags (missing): final after ONE read', async () => {
  const good = new Map(); deploy(good, pA, ID_A, elfA);
  const badA = Buffer.from(elfA); badA[3] ^= 1; const tam = new Map(); deploy(tam, pA, ID_A, badA);
  const tk1 = ticker(), tk2 = ticker(); let n = 0, m = 0;
  const r1 = { async getAccount(a) { return (n++ < 2 ? mockRpc(tam, tk1) : mockRpc(good, tk1)).getAccount(a); } };
  const r2 = { async getAccount(a) { return (m++ < 1 ? mockRpc(new Map(), tk2) : mockRpc(good, tk2)).getAccount(a); } };
  const c = clock();
  const r = await verifyWithRetry({ rpcs: [r1, r2], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: AUTH }, { retrySecs: 60, now: c.now, sleep: c.sleep });
  assert.equal(c.calls(), 0); assert.equal(r[0].ok, false); assert.equal(r[0].retryable, false);
});
test('a wrong-bytes read in the middle of an authority wait is final (the prior-holder state does not shelter other differences)', async () => {
  const bad = Buffer.from(elfA); bad[11] ^= 1; const t = new Map(); deploy(t, pA, ID_A, bad, { authority: AUTH });
  const x = await go([pool([node({ authority: AUTH }, 2000), { store: t, slot: 2010 }, node({ authority: VAULT }, 2020), node({ authority: VAULT }, 2030)])], VAULT, { prior: AUTH });
  assert.equal(x.ok, false); assert.equal(x.c.calls(), 1); assert.match(x.text, /sha256/);
});

// ---- endpoints ----
test('endpointPolicy: --rpc and --rpc2 on the same remote host are one provider (refused, URLs not echoed); loopback twice is the rehearsal', () => {
  const e = endpointPolicy({ cluster: 'mainnet-beta', urls: ['https://rpc.example/key-one', 'https://RPC.example/key-two'] });
  assert.match(e, /same host/); assert.ok(!e.includes('key-one') && !e.includes('rpc.example'));
  assert.equal(endpointPolicy({ cluster: 'mainnet-beta', urls: ['https://a.example/k', 'https://b.example/k'] }), null);
  assert.equal(endpointPolicy({ cluster: 'localnet', urls: ['http://127.0.0.1:18899', 'http://127.0.0.1:18899'] }), null);
  assert.equal(endpointPolicy({ cluster: 'mainnet-beta', urls: ['http://127.0.0.1:8899', 'https://a.example'] }), null);
  assert.equal(endpointPolicy({ cluster: 'devnet', urls: ['https://a.example'] }), null);
});
test('genesisGate: --cluster localnet refuses a testnet genesis too', async () => {
  const TESTNET = '4uhcVJyU9pJkvQyS88uRDiswHXSCkY3zQawwpjk2NsNY';
  const r = await genesisGate([{ async getGenesisHash() { return TESTNET; } }], 'localnet');
  assert.match(r.error, /is testnet, but --cluster localnet/);
});

// ---- CLI: every read is printed and written to --json ----
async function withServer(authority, fn) {
  const s = new Map(); deploy(s, pA, ID_A, elfA, { authority });
  const m = await mockServer(s); const t = mkdtempSync(join(tmpdir(), 'retrytest-'));
  try {
    writeFileSync(join(t, 'rel.json'), JSON.stringify(rel)); writeFileSync(join(t, 'ids.json'), JSON.stringify({ alpha: ID_A, beta: ID_B }));
    await fn({ m, t, base: ['--rpc', m.url, '--release', join(t, 'rel.json'), '--program-id-map', join(t, 'ids.json'), '--only', 'alpha'], V: (a) => runAsync(D, 'verify-onchain.mjs', a) });
  } finally { await m.close(); rmSync(t, { recursive: true }); }
}
test('verify CLI: a foreign authority is final at once even with --retry-secs 30; the failing read is printed and in --json', async () => {
  await withServer(OTHER, async ({ t, base, V }) => {
    const t0 = Date.now();
    const r = await V([...base, '--expect-authority', VAULT, '--prior-authority', AUTH, '--retry-secs', '30', '--json', join(t, 'o.json')]);
    assert.equal(r.status, 1, r.out); assert.ok(Date.now() - t0 < 15000, 'not retried for 30 s'); assert.ok(r.out.includes(OTHER));
    const j = JSON.parse(readFileSync(join(t, 'o.json'), 'utf8'));
    assert.equal(j.results[0].reads.length, 1); assert.equal(j.results[0].reads[0].rpcs[0].authority, OTHER); assert.equal(j.priorAuthority, AUTH);
  });
});
test('verify CLI: with --prior-authority the old holder is retried until the deadline; every read is printed and written to --json', async () => {
  await withServer(AUTH, async ({ t, base, V }) => {
    const r = await V([...base, '--expect-authority', VAULT, '--prior-authority', AUTH, '--retry-secs', '3', '--json', join(t, 'o.json')]);
    assert.equal(r.status, 1, r.out); assert.match(r.out, /READS \(every read of this run/); assert.match(r.out, /read 1 \+0s alpha FAIL/); assert.match(r.out, /read 2 \+3s alpha FAIL/);
    const j = JSON.parse(readFileSync(join(t, 'o.json'), 'utf8'));
    assert.ok(j.results[0].reads.length >= 2); assert.ok(j.results[0].reads.every((q) => q.rpcs[0].authority === AUTH && q.ok === false));
  });
});
test('verify CLI: --prior-authority must be a key and needs an authority expectation; two RPCs on one remote host are refused before any request', async () => {
  await withServer(AUTH, async ({ m, base, V }) => {
    const bad = await V([...base, '--expect-authority', VAULT, '--prior-authority', 'notakey']); assert.equal(bad.status, 2, bad.out);
    const no = await V([...base, '--no-authority-check', '--prior-authority', AUTH]); assert.equal(no.status, 2, no.out);
    m.seen.length = 0;
    const same = await V(['--rpc', 'https://rpc.example/one', '--rpc2', 'https://rpc.example/two', '--cluster', 'mainnet-beta', '--release', base[3], '--program-id-map', base[5], '--expect-authority', VAULT]);
    assert.equal(same.status, 2, same.out); assert.match(same.out, /same host/); assert.ok(!same.out.includes('/one'));
    assert.equal(m.seen.length, 0);
  });
});

// ---- review round 3: MM1 / MM2 / MM3 pinned (each read = 2 getAccount calls; seqCalls serves ONE call per entry, the last repeats) ----
function seqCalls(seq) { let i = 0; return { async getAccount(a) { const n = seq[Math.min(i++, seq.length - 1)]; return mockRpc(n.store, n.slot).getAccount(a); } }; }
const F = (slot) => node({ authority: AUTH }, slot); // failing read, but retryable (the prior holder)
const P = (slot) => node({ authority: VAULT }, slot);
test('MM1 / E4: a read whose program call is at 2010 and programdata call at 1990 (load-balanced split) after a failing read at 2000 does not count', async () => {
  const x = await go([seqCalls([F(2000), F(2000), P(2010), P(1990), P(2020), P(2020), P(2030), P(2030)])], VAULT, { prior: AUTH });
  assert.equal(x.r.reads[1].ok, false); assert.match(x.r.reads[1].diffs.join(), /context slot 1990 is OLDER/);
  assert.equal(x.ok, true); assert.equal(x.r.reads.length, 4, 'reads 3 and 4 are the two counting passes');
});
test('MM2: a failing read split prog@1990/pd@2000, then a pass at exactly 2000: the pass is not newer than the failing read, it does not count', async () => {
  const x = await go([seqCalls([F(1990), F(2000), P(2000), P(2000), P(2010), P(2010), P(2020), P(2020)])], VAULT, { prior: AUTH });
  assert.match(x.r.reads[1].diffs.join(), /not newer than the failing read at slot 2000/);
  assert.equal(x.ok, true); assert.equal(x.r.reads.length, 4);
});
test('MM3: F@2000, P@2010, F(prior)@2020, P@2030 is not a PASS on that read: the failing read resets the streak, a confirming read is needed', async () => {
  const x = await go([pool([F(2000), P(2010), F(2020), P(2030), P(2040)])], VAULT, { prior: AUTH });
  assert.equal(x.ok, true); assert.equal(x.r.reads.length, 5); assert.equal(x.r.reads[3].ok, true);
  const y = await go([pool([F(2000), P(2010), F(2020), P(2030), F(2040)])], VAULT, { prior: AUTH, secs: 12 });
  assert.equal(y.ok, false, 'a single pass between failures is never enough');
});

// ---- review round 3 L1: no context slot = RPC error (exit 2), never a read the slot rule skips ----
const fetchJson = (result) => async () => ({ ok: true, status: 200, json: async () => ({ jsonrpc: '2.0', id: 1, result }) });
const acctResult = (ctx) => ({ ...ctx, value: { owner: 'x', executable: false, lamports: 1, data: ['', 'base64'] } });
test('L1 makeRpc.getAccount: a result without an integer context.slot is an error (found account, missing account, string/float/null slot, null result)', async () => {
  for (const r of [acctResult({}), acctResult({ context: {} }), acctResult({ context: { slot: '2000' } }), acctResult({ context: { slot: 2000.5 } }), acctResult({ context: { slot: null } }), { context: {}, value: null }, null]) {
    await assert.rejects(makeRpc('http://x', { fetchImpl: fetchJson(r), retries: 0 }).getAccount(ID_A), /context\.slot/, JSON.stringify(r));
  }
  const ok = await makeRpc('http://x', { fetchImpl: fetchJson(acctResult({ context: { slot: 2000 } })), retries: 0 }).getAccount(ID_A);
  assert.equal(ok.slot, 2000);
  assert.equal((await makeRpc('http://x', { fetchImpl: fetchJson({ context: { slot: 7 }, value: null }), retries: 0 }).getAccount(ID_A)).slot, 7);
});
test('L1 CLI: a node that drops context.slot gives exit 2 (not a PASS, not a FAIL)', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA, { authority: VAULT });
  const m = await mockServer(s, { noSlot: true }); const t = mkdtempSync(join(tmpdir(), 'retrytest-'));
  try {
    writeFileSync(join(t, 'rel.json'), JSON.stringify(rel)); writeFileSync(join(t, 'ids.json'), JSON.stringify({ alpha: ID_A }));
    const r = await runAsync(D, 'verify-onchain.mjs', ['--rpc', m.url, '--release', join(t, 'rel.json'), '--program-id-map', join(t, 'ids.json'), '--expect-authority', VAULT, '--rpc-retries', '0']);
    assert.equal(r.status, 2, r.out); assert.match(r.out, /context\.slot/);
  } finally { await m.close(); rmSync(t, { recursive: true }); }
});

// ---- review round 3 L3: per-call timeout, --json on exit 2, the expectations in the JSON header ----
test('L3 makeRpc: every call carries an AbortSignal; a node that never answers is an error after timeoutMs (no retry hang)', async () => {
  let sig = null;
  // AbortSignal.timeout timers are unref'd (a real socket keeps the loop alive); a ref'd timer stands in for the socket here
  const hang = (url, init) => { sig = init.signal; return new Promise((_, rej) => { const keep = setInterval(() => {}, 1000); init.signal.addEventListener('abort', () => { clearInterval(keep); rej(init.signal.reason); }); }); };
  const t0 = Date.now();
  await assert.rejects(makeRpc('http://x', { fetchImpl: hang, retries: 0, timeoutMs: 80 }).call('getGenesisHash'));
  assert.ok(sig instanceof AbortSignal); assert.ok(Date.now() - t0 < 3000);
  let n = 0;
  await assert.rejects(makeRpc('http://x', { fetchImpl: (u, i) => { n++; return hang(u, i); }, retries: 2, timeoutMs: 30, backoffMs: 1 }).call('getGenesisHash'));
  assert.equal(n, 3);
});
test('L3 CLI: an RPC that stops answering after one read gives exit 2 within the timeout, and --json holds that read plus an error field', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA, { authority: AUTH });
  const m = await mockServer(s, { hangAfter: 2 }); const t = mkdtempSync(join(tmpdir(), 'retrytest-'));
  try {
    writeFileSync(join(t, 'rel.json'), JSON.stringify(rel)); writeFileSync(join(t, 'ids.json'), JSON.stringify({ alpha: ID_A }));
    const t0 = Date.now();
    const r = await runAsync(D, 'verify-onchain.mjs', ['--rpc', m.url, '--release', join(t, 'rel.json'), '--program-id-map', join(t, 'ids.json'), '--only', 'alpha', '--expect-authority', VAULT, '--prior-authority', AUTH, '--retry-secs', '60', '--rpc-timeout-ms', '1500', '--rpc-retries', '0', '--json', join(t, 'o.json')]);
    assert.equal(r.status, 2, r.out); assert.ok(Date.now() - t0 < 8000, 'ended by the 1,500 ms timeout, not the 15 s default or the 60 s deadline');
    const j = JSON.parse(readFileSync(join(t, 'o.json'), 'utf8'));
    assert.equal(typeof j.error, 'string'); assert.ok(j.error.length > 0);
    assert.equal(j.results[0].reads.length, 1); assert.equal(j.results[0].reads[0].ok, false); assert.equal(j.results[0].reads[0].rpcs[0].authority, AUTH);
    assert.equal(j.rpcTimeoutMs, 1500);
  } finally { await m.close(); rmSync(t, { recursive: true }); }
});
test('L3 CLI: an RPC error after a failing read gives exit 2 and --json has the failing read and the error; a bad --rpc-timeout-ms / --rpc-retries is a usage error', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA, { authority: AUTH });
  const m = await mockServer(s, { failAfter: 2 }); const t = mkdtempSync(join(tmpdir(), 'retrytest-'));
  try {
    writeFileSync(join(t, 'rel.json'), JSON.stringify(rel)); writeFileSync(join(t, 'ids.json'), JSON.stringify({ alpha: ID_A }));
    const base = ['--rpc', m.url, '--release', join(t, 'rel.json'), '--program-id-map', join(t, 'ids.json'), '--only', 'alpha', '--expect-authority', VAULT];
    const r = await runAsync(D, 'verify-onchain.mjs', [...base, '--prior-authority', AUTH, '--retry-secs', '60', '--rpc-retries', '0', '--json', join(t, 'o.json')]);
    assert.equal(r.status, 2, r.out); assert.match(r.out, /HTTP 500/);
    const j = JSON.parse(readFileSync(join(t, 'o.json'), 'utf8'));
    assert.match(j.error, /HTTP 500/); assert.equal(j.results[0].reads.length, 1); assert.equal(j.results[0].reads[0].rpcs[0].authority, AUTH);
    assert.equal((await runAsync(D, 'verify-onchain.mjs', [...base, '--rpc-timeout-ms', '0'])).status, 2);
    assert.equal((await runAsync(D, 'verify-onchain.mjs', [...base, '--rpc-retries', '1.5'])).status, 2);
  } finally { await m.close(); rmSync(t, { recursive: true }); }
});
test('L3 CLI: the --json header records what was asked for (expectAuthority, only, allowZeroTail, maxSlotSkew)', async () => {
  await withServer(VAULT, async ({ t, base, V }) => {
    const r = await V([...base, '--expect-authority', VAULT, '--allow-zero-tail', '--max-slot-skew', '77', '--json', join(t, 'o.json')]);
    assert.equal(r.status, 0, r.out);
    const j = JSON.parse(readFileSync(join(t, 'o.json'), 'utf8'));
    assert.equal(j.expectAuthority, VAULT); assert.deepEqual(j.only, ['alpha']); assert.equal(j.allowZeroTail, true); assert.equal(j.maxSlotSkew, 77);
    const b = await V([...base, '--expect-authority', 'none', '--json', join(t, 'b.json')]);
    assert.equal(b.status, 1, b.out);
    const jb = JSON.parse(readFileSync(join(t, 'b.json'), 'utf8'));
    assert.equal(jb.expectAuthority, 'none'); assert.equal(jb.allowZeroTail, false); assert.equal(jb.maxSlotSkew, 300);
    const n = await V([...base, '--no-authority-check', '--json', join(t, 'n.json')]);
    assert.equal(JSON.parse(readFileSync(join(t, 'n.json'), 'utf8')).expectAuthority, 'unchecked'); assert.equal(n.status, 0);
  });
});
