import test from 'node:test';
import assert from 'node:assert/strict';
import { verifyProgram, verifyAll, verifyWithRetry, expectedFromPlan, endpointPolicy, genesisGate, renderResults, COMMITMENTS, DEFAULT_MAX_SLOT_SKEW } from '../verify-onchain.mjs';
import { LOADER_V3 } from '../lib/common.mjs';
import { ID_A, ID_B, AUTH, VAULT, OTHER, fakeElf, mockRpc, ticker, deploy, fixtureRelease, programAccountData, programDataData } from './helpers.mjs';
import { programDataAddress } from '../lib/common.mjs';

const elfA = fakeElf(3000, 1), elfB = fakeElf(1500, 2);
const rel = fixtureRelease([elfA, elfB]);
const pA = rel.programs[0];
const run = (store, o = {}) => verifyProgram(mockRpc(store), pA, ID_A, { expectAuthority: AUTH, ...o });

test('healthy deployment passes (exact bytes, matching authority)', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA);
  const r = await run(s);
  assert.equal(r.ok, true, r.diffs.join('; '));
  assert.equal(r.facts.authority, AUTH);
});
test('burned program passes only with expectAuthority null', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA, { authority: null });
  assert.equal((await run(s, { expectAuthority: null })).ok, true);
  const bad = await run(s, { expectAuthority: AUTH });
  assert.equal(bad.ok, false); assert.match(bad.diffs[0], /None \(burned\)/);
});
test('NEG wrong byte', async () => {
  const s = new Map(); const e = Buffer.from(elfA); e[1500] ^= 1; deploy(s, pA, ID_A, e);
  const r = await run(s); assert.equal(r.ok, false); assert.match(r.diffs.join(), /sha256/);
});
test('NEG wrong authority', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA, { authority: OTHER });
  const r = await run(s); assert.equal(r.ok, false); assert.match(r.diffs.join(), new RegExp(`upgrade authority is ${OTHER}`));
});
test('NEG authority present when burn expected', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA);
  const r = await run(s, { expectAuthority: null }); assert.equal(r.ok, false); assert.match(r.diffs.join(), /want None/);
});
test('NEG zero tail without flag; accepted with flag; non-zero tail rejected even with flag', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA, { tail: 64 });
  const a = await run(s); assert.equal(a.ok, false); assert.match(a.diffs.join(), /zero tail needs/);
  const b = await run(s, { allowZeroTail: true }); assert.equal(b.ok, true, b.diffs.join()); assert.equal(b.facts.zeroTail, 64);
  const s2 = new Map(); deploy(s2, pA, ID_A, elfA, { tail: 64, tailByte: 7 });
  const c = await run(s2, { allowZeroTail: true }); assert.equal(c.ok, false); assert.match(c.diffs.join(), /not all zero/);
});
test('NEG ELF shorter than certified', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA.subarray(0, 2999));
  for (const z of [false, true]) { const r = await run(s, { allowZeroTail: z }); assert.equal(r.ok, false); }
  assert.match((await run(s, { allowZeroTail: true })).diffs.join(), /ELF length 2999 < certified 3000/);
});
test('NEG not executable', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA, { executable: false });
  const r = await run(s); assert.equal(r.ok, false); assert.match(r.diffs.join(), /not executable/);
});
test('NEG loader mismatch (program and programdata)', async () => {
  const other = 'BPFLoader2111111111111111111111111111111111';
  const s = new Map(); deploy(s, pA, ID_A, elfA, { programOwner: other });
  const r = await run(s); assert.equal(r.ok, false); assert.match(r.diffs.join(), /owner is BPFLoader2/);
  const s2 = new Map(); deploy(s2, pA, ID_A, elfA, { pdOwner: other });
  const r2 = await run(s2); assert.equal(r2.ok, false); assert.match(r2.diffs.join(), /programdata owner/);
});
test('NEG account missing', async () => {
  const r = await run(new Map()); assert.equal(r.ok, false); assert.match(r.diffs[0], /does not exist/);
});
test('NEG programdata missing / points at the wrong programdata', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA); s.delete(programDataAddress(ID_A));
  assert.match((await run(s)).diffs.join(), /programdata account .* does not exist/);
  const s2 = new Map(); deploy(s2, pA, ID_A, elfA, { programData: programAccountData(ID_B) });
  assert.match((await run(s2)).diffs.join(), /!= derived PDA/);
});
test('NEG bad state tags', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA);
  s.get(ID_A).data = Buffer.alloc(36); // tag 0
  assert.match((await run(s)).diffs.join(), /state tag 0 != 2/);
  const s2 = new Map(); deploy(s2, pA, ID_A, elfA);
  const pd = s2.get(programDataAddress(ID_A)); pd.data = Buffer.from(pd.data); pd.data.writeUInt32LE(1, 0);
  assert.match((await run(s2)).diffs.join(), /state tag 1 != 3/);
});
test('NEG program account of wrong size', async () => {
  const s = new Map(); deploy(s, pA, ID_A, elfA); s.get(ID_A).data = Buffer.concat([programAccountData(ID_A), Buffer.alloc(4)]);
  assert.match((await run(s)).diffs.join(), /want 36/);
});
test('verifyAll: 2 RPCs agree -> pass; disagree -> RPC DISAGREEMENT', async () => {
  const a = new Map(), b = new Map();
  for (const s of [a, b]) { deploy(s, rel.programs[0], ID_A, elfA); deploy(s, rel.programs[1], ID_B, elfB); }
  const ids = { alpha: ID_A, beta: ID_B };
  const ok = await verifyAll({ rpcs: [mockRpc(a), mockRpc(b)], release: rel, ids, expectAuthority: AUTH });
  assert.ok(ok.every((r) => r.ok), JSON.stringify(ok.map((r) => r.diffs)));
  const e = Buffer.from(elfB); e[0] ^= 0xff; deploy(b, rel.programs[1], ID_B, e); // stale / lying RPC
  const bad = await verifyAll({ rpcs: [mockRpc(a), mockRpc(b)], release: rel, ids, expectAuthority: AUTH });
  assert.equal(bad[0].ok, true); assert.equal(bad[1].ok, false);
  assert.match(bad[1].diffs.join('\n'), /RPC DISAGREEMENT/);
});
test('verifyAll: missing id, unknown --only, plan-driven authority', async () => {
  const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA, { authority: VAULT }); deploy(s, rel.programs[1], ID_B, elfB, { authority: null });
  const plan = { programs: [{ name: 'alpha', authority: { kind: 'squads', target: VAULT, policy: `squads:${VAULT}` } }, { name: 'beta', authority: { kind: 'burn', target: null, policy: 'burn' } }] };
  const r = await verifyAll({ rpcs: [mockRpc(s)], release: rel, ids: { alpha: ID_A, beta: ID_B }, plan });
  assert.ok(r.every((x) => x.ok), JSON.stringify(r.map((x) => x.diffs)));
  const noid = await verifyAll({ rpcs: [mockRpc(s)], release: rel, ids: { alpha: ID_A }, plan });
  assert.equal(noid[1].ok, false); assert.match(noid[1].diffs[0], /no program id/);
  await assert.rejects(verifyAll({ rpcs: [mockRpc(s)], release: rel, ids: {}, only: ['nope'] }), /not in the release set/);
  // swap: plan says burn but chain has authority
  s.set(programDataAddress(ID_B), { owner: LOADER_V3, executable: false, lamports: 1n, data: programDataData({ elf: elfB, authority: AUTH }) });
  const sw = await verifyAll({ rpcs: [mockRpc(s)], release: rel, ids: { alpha: ID_A, beta: ID_B }, plan });
  assert.equal(sw[1].ok, false);
});
test('expectedFromPlan: burn -> null; UNSET refuses; unknown program throws', () => {
  assert.equal(expectedFromPlan({ programs: [{ name: 'x', authority: { kind: 'burn' } }] }, 'x'), null);
  assert.throws(() => expectedFromPlan({ programs: [{ name: 'x', authority: { kind: 'squads', target: 'UNSET', policy: 'squads:UNSET' } }] }, 'x'), /not concrete/);
  assert.throws(() => expectedFromPlan({ programs: [] }, 'x'), /no program/);
});
test('verifyWithRetry: passes once the deployment becomes visible; gives up at the deadline', async () => {
  const { verifyWithRetry } = await import('../verify-onchain.mjs');
  const s = new Map(); let t = 0, calls = 0;
  const args = { rpcs: [mockRpc(s, ticker())], release: rel, ids: { alpha: ID_A, beta: ID_B }, only: ['alpha'], expectAuthority: AUTH };
  const sleep = async (ms) => { t += ms; calls++; if (calls === 2) deploy(s, rel.programs[0], ID_A, elfA); };
  const ok = await verifyWithRetry(args, { retrySecs: 30, intervalMs: 3000, now: () => t, sleep });
  assert.equal(ok[0].ok, true); assert.equal(calls, 3); // 2 sleeps until visible + 1 before the confirming read
  const s2 = new Map(); t = 0; calls = 0;
  const no = await verifyWithRetry({ ...args, rpcs: [mockRpc(s2, ticker())] }, { retrySecs: 9, intervalMs: 3000, now: () => t, sleep: async (ms) => { t += ms; calls++; } });
  assert.equal(no[0].ok, false); assert.equal(calls, 3);
  const once = await verifyWithRetry({ ...args, rpcs: [mockRpc(s2, ticker())] }, { retrySecs: 0, now: () => t, sleep: async () => { throw new Error('must not sleep'); } });
  assert.equal(once[0].ok, false);
});

// ---------------- review round 1 ----------------
const MAINNET = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d', DEVNET = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';

test('endpointPolicy: unknown cluster refused; non-loopback needs --cluster; localnet needs loopback', () => {
  const U = (...u) => u;
  assert.match(endpointPolicy({ cluster: 'mainnet', urls: U('http://127.0.0.1:8899') }), /unknown --cluster/);
  assert.match(endpointPolicy({ cluster: 'testnet', urls: U('https://x.example') }), /unknown --cluster/);
  assert.match(endpointPolicy({ cluster: null, urls: U('https://api.mainnet-beta.solana.com') }), /--cluster is required/);
  assert.match(endpointPolicy({ cluster: null, urls: U('http://127.0.0.1:8899', 'https://x.example') }), /--cluster is required/);
  assert.match(endpointPolicy({ cluster: null, urls: U('not a url') }), /--cluster is required/);
  assert.match(endpointPolicy({ cluster: null, urls: U('http://127.0.0.1.evil.example:8899') }), /--cluster is required/);
  assert.match(endpointPolicy({ cluster: null, urls: U('http://localhost.evil.example') }), /--cluster is required/);
  assert.match(endpointPolicy({ cluster: 'localnet', urls: U('https://x.example') }), /loopback/);
  for (const u of ['http://127.0.0.1:8899', 'http://localhost:8899', 'http://[::1]:8899', 'http://127.1.2.3']) assert.equal(endpointPolicy({ cluster: null, urls: [u] }), null, u);
  for (const c of ['mainnet-beta', 'devnet']) assert.equal(endpointPolicy({ cluster: c, urls: U('https://x.example', 'http://127.0.0.1') }), null);
  assert.equal(endpointPolicy({ cluster: 'localnet', urls: U('http://127.0.0.1:1') }), null);
});
test('genesisGate: compares the genesis hash per RPC and always reports it', async () => {
  const g = (h) => ({ async getGenesisHash() { return h; } });
  const ok = await genesisGate([g(MAINNET), g(MAINNET)], 'mainnet-beta');
  assert.equal(ok.error, null); assert.equal(ok.lines.length, 2); assert.ok(ok.lines[0].includes(MAINNET));
  assert.match((await genesisGate([g(DEVNET)], 'mainnet-beta')).error, new RegExp(`rpc1 genesis ${DEVNET} is not mainnet-beta`));
  assert.match((await genesisGate([g(MAINNET), g(DEVNET)], 'mainnet-beta')).error, /rpc2 genesis/);
  assert.match((await genesisGate([g(MAINNET)], 'devnet')).error, /is not devnet/);
  assert.match((await genesisGate([g(MAINNET)], 'localnet')).error, /is mainnet-beta, but --cluster localnet/);
  assert.equal((await genesisGate([g('L'.repeat(43))], 'localnet')).error, null);
  const none = await genesisGate([g(MAINNET)], null); assert.equal(none.error, null); assert.ok(none.lines[0].includes(MAINNET)); assert.match(none.lines[0], /not compared/);
});
test('verifyAll: an empty --only and a missing authority expectation are refused; --no-authority-check is explicit and marked', async () => {
  const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA); deploy(s, rel.programs[1], ID_B, elfB);
  const ids = { alpha: ID_A, beta: ID_B };
  await assert.rejects(verifyAll({ rpcs: [mockRpc(s, ticker())], release: rel, ids, expectAuthority: AUTH, only: [] }), /--only is empty/);
  await assert.rejects(verifyAll({ rpcs: [mockRpc(s, ticker())], release: rel, ids }), /no authority expectation/);
  await assert.rejects(verifyAll({ rpcs: [], release: rel, ids, expectAuthority: AUTH }), /no RPC/);
  const r = await verifyAll({ rpcs: [mockRpc(s, ticker())], release: rel, ids, noAuthorityCheck: true });
  assert.ok(r.every((x) => x.ok && x.authorityChecked === false));
  assert.match(renderResults(r), /PASS \(AUTHORITY NOT CHECKED\)/);
  // not checking really does not check: a foreign authority passes, but never as a plain PASS
  const s2 = new Map(); deploy(s2, rel.programs[0], ID_A, elfA, { authority: OTHER }); deploy(s2, rel.programs[1], ID_B, elfB, { authority: null });
  const r2 = await verifyAll({ rpcs: [mockRpc(s2, ticker())], release: rel, ids, noAuthorityCheck: true });
  assert.ok(r2.every((x) => x.ok)); assert.doesNotMatch(renderResults(r2).replace(/AUTHORITY NOT CHECKED/g, ''), /PASS\b(?!\s*\()/ );
  const checked = await verifyAll({ rpcs: [mockRpc(s, ticker())], release: rel, ids, expectAuthority: AUTH });
  assert.doesNotMatch(renderResults(checked), /AUTHORITY NOT CHECKED/);
  // an empty release set checks nothing and says so with zero rows (the CLI turns that into exit 1)
  assert.deepEqual(await verifyAll({ rpcs: [mockRpc(s, ticker())], release: { programs: [] }, ids, expectAuthority: AUTH }), []);
});
test('verifyAll passes the commitment to every account read', async () => {
  const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA);
  const seen = []; const rpc = { async getAccount(a, c) { seen.push(c); return mockRpc(s, ticker()).getAccount(a); } };
  await verifyAll({ rpcs: [rpc], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: AUTH, commitment: 'confirmed' });
  assert.deepEqual(seen, ['confirmed', 'confirmed']);
  seen.length = 0; await verifyAll({ rpcs: [rpc], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: AUTH });
  assert.deepEqual(seen, ['finalized', 'finalized']);
  assert.deepEqual(COMMITMENTS, ['finalized', 'confirmed']);
});
test('retry: only while an account is missing; a FAIL on present bytes is final; one passing program does not stop the retry', async () => {
  const args = (s, extra = {}) => ({ rpcs: [mockRpc(s, ticker())], release: rel, ids: { alpha: ID_A, beta: ID_B }, expectAuthority: AUTH, ...extra });
  const clock = () => { let t = 0, calls = 0; return { now: () => t, sleep: async (ms) => { t += ms; calls++; }, calls: () => calls }; };
  // (a) wrong bytes present from the start: returned after ONE read, no sleep
  { const s = new Map(); const bad = Buffer.from(elfB); bad[5] ^= 1; deploy(s, rel.programs[0], ID_A, elfA); deploy(s, rel.programs[1], ID_B, bad);
    const c = clock(); const r = await verifyWithRetry(args(s), { retrySecs: 60, ...c }); assert.equal(c.calls(), 0); assert.equal(r[1].ok, false); assert.equal(r[1].retryable, false); }
  // (b) alpha passes at once, beta only appears after two sleeps: the loop must keep going until beta is there
  { const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA); const c = clock();
    const sleep = async (ms) => { await c.sleep(ms); if (c.calls() === 2) deploy(s, rel.programs[1], ID_B, elfB); };
    const r = await verifyWithRetry(args(s), { retrySecs: 60, now: c.now, sleep }); assert.equal(c.calls(), 3); assert.ok(r.every((x) => x.ok)); }
  // (c) beta missing, then it appears with WRONG bytes: the first present-bytes FAIL ends the loop (no waiting for a lucky read)
  { const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA); const c = clock(); const bad = Buffer.from(elfB); bad[9] ^= 1;
    const sleep = async (ms) => { await c.sleep(ms); if (c.calls() === 1) deploy(s, rel.programs[1], ID_B, bad); };
    const r = await verifyWithRetry(args(s), { retrySecs: 60, now: c.now, sleep }); assert.equal(c.calls(), 1); assert.equal(r[1].ok, false); assert.match(r[1].diffs.join(), /sha256/); }
  // (d) flapping backend: tampered first, certified later: the tampered read is final
  { const s = new Map(), good = new Map(); const bad = Buffer.from(elfA); bad[3] ^= 1; deploy(s, rel.programs[0], ID_A, bad); deploy(good, rel.programs[0], ID_A, elfA);
    let n = 0; const flaky = { async getAccount(a) { return (n++ < 2 ? mockRpc(s, ticker()) : mockRpc(good)).getAccount(a); } };
    const c = clock(); const r = await verifyWithRetry({ rpcs: [flaky], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: AUTH }, { retrySecs: 60, ...c });
    assert.equal(r[0].ok, false); assert.equal(c.calls(), 0); }
  // (e) a program account with a wrong owner AND a missing programdata is not "just not visible yet": final
  { const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA, { programOwner: 'BPFLoader2111111111111111111111111111111111' }); s.delete(programDataAddress(ID_A));
    const c = clock(); const r = await verifyWithRetry(args(s, { only: ['alpha'] }), { retrySecs: 60, ...c }); assert.equal(r[0].ok, false); assert.equal(c.calls(), 0); }
  // (f) 2 RPCs: one lags (account missing), the other has it: retried, then agrees
  { const a = new Map(), b = new Map(); deploy(a, rel.programs[0], ID_A, elfA); const c = clock();
    const sleep = async (ms) => { await c.sleep(ms); deploy(b, rel.programs[0], ID_A, elfA); };
    const r = await verifyWithRetry({ rpcs: [mockRpc(a, ticker()), mockRpc(b, ticker())], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: AUTH }, { retrySecs: 60, now: c.now, sleep });
    assert.equal(r[0].ok, true); assert.equal(c.calls(), 2); }
  // (g) just after set-upgrade-authority the finalized view still shows the old authority: an authority-ONLY difference is retried, then confirmed
  { const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA, { authority: AUTH }); const c = clock();
    const sleep = async (ms) => { await c.sleep(ms); if (c.calls() === 2) deploy(s, rel.programs[0], ID_A, elfA, { authority: VAULT }); };
    const r = await verifyWithRetry({ rpcs: [mockRpc(s, ticker())], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: VAULT, priorAuthority: AUTH }, { retrySecs: 60, now: c.now, sleep });
    assert.equal(r[0].ok, true); assert.equal(c.calls(), 3); }
  // (h) an authority that never arrives is a FAIL at the deadline
  { const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA, { authority: AUTH }); const c = clock();
    const r = await verifyWithRetry({ rpcs: [mockRpc(s, ticker())], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: VAULT, priorAuthority: AUTH }, { retrySecs: 9, now: c.now, sleep: c.sleep });
    assert.equal(r[0].ok, false); assert.match(r[0].diffs.join(), /upgrade authority is/); assert.equal(c.calls(), 3); }
  // (i) wrong authority AND wrong bytes: not "authority only": final at once
  { const s = new Map(); const bad = Buffer.from(elfA); bad[2] ^= 1; deploy(s, rel.programs[0], ID_A, bad, { authority: AUTH }); const c = clock();
    const r = await verifyWithRetry({ rpcs: [mockRpc(s, ticker())], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: VAULT, priorAuthority: AUTH }, { retrySecs: 60, now: c.now, sleep: c.sleep });
    assert.equal(r[0].ok, false); assert.equal(c.calls(), 0); }
  // (j) flapping authority: a pass that follows failures must be reproduced; the confirming read decides
  { const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA, { authority: AUTH }); const c = clock();
    const sleep = async (ms) => { await c.sleep(ms); deploy(s, rel.programs[0], ID_A, elfA, { authority: c.calls() === 1 ? VAULT : OTHER }); }; // good for one read, then not
    const r = await verifyWithRetry({ rpcs: [mockRpc(s, ticker())], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: VAULT, priorAuthority: AUTH }, { retrySecs: 60, now: c.now, sleep });
    assert.equal(r[0].ok, false); assert.equal(c.calls(), 2); }
  // (k) no failure before the pass: no extra read
  { const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA); const c = clock();
    const r = await verifyWithRetry({ rpcs: [mockRpc(s, ticker())], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: AUTH }, { retrySecs: 60, now: c.now, sleep: c.sleep }); assert.equal(r[0].ok, true); assert.equal(c.calls(), 0); }
});
test('slots: a context slot before the last-deploy slot is a stale / lying RPC (FAIL), in one-RPC mode too', async () => {
  const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA); // deployed at slot 100
  const r = await verifyProgram(mockRpc(s, 99), pA, ID_A, { expectAuthority: AUTH });
  assert.equal(r.ok, false); assert.match(r.diffs.join(), /context slot 99 is before the programdata last-deploy slot 100/);
  assert.equal((await verifyProgram(mockRpc(s, 100), pA, ID_A, { expectAuthority: AUTH })).ok, true);
  assert.equal((await verifyProgram(mockRpc(s, 1), pA, ID_A, { expectAuthority: AUTH })).ok, false);
});
test('slots (2 RPCs): same facts but a stale slot, or slots too far apart, is a FAIL; within the skew passes; last-deploy slots must agree', async () => {
  const mk = () => { const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA); return s; };
  const v = (r1, r2, extra = {}) => verifyAll({ rpcs: [r1, r2], release: rel, ids: { alpha: ID_A }, only: ['alpha'], expectAuthority: AUTH, ...extra });
  assert.equal((await v(mockRpc(mk(), 1234), mockRpc(mk(), 1234)))[0].ok, true);
  assert.equal((await v(mockRpc(mk(), 1234), mockRpc(mk(), 1234 + DEFAULT_MAX_SLOT_SKEW)))[0].ok, true);
  const skew = await v(mockRpc(mk(), 1234), mockRpc(mk(), 1234 + DEFAULT_MAX_SLOT_SKEW + 1));
  assert.equal(skew[0].ok, false); assert.match(skew[0].diffs.join(), /RPC SLOT SKEW/);
  assert.equal((await v(mockRpc(mk(), 1234), mockRpc(mk(), 1234 + 50), { maxSlotSkew: 10 }))[0].ok, false);
  const stale = await v(mockRpc(mk(), 1234), mockRpc(mk(), 1)); // rpc2 stale: slot 1 < deploy slot 100 AND far from rpc1
  assert.equal(stale[0].ok, false); assert.match(stale[0].diffs.join('\n'), /rpc2: RPC context slot 1 is before/);
  const bothStale = await v(mockRpc(mk(), 1), mockRpc(mk(), 1)); // two stale RPCs agree with each other, still a FAIL
  assert.equal(bothStale[0].ok, false);
  const other = new Map(); deploy(other, rel.programs[0], ID_A, elfA); other.get(programDataAddress(ID_A)).data = programDataData({ slot: 150n, elf: elfA });
  const dis = await v(mockRpc(mk(), 1234), mockRpc(other, 1234)); assert.equal(dis[0].ok, false); assert.match(dis[0].diffs.join(), /RPC DISAGREEMENT/);
});
