import test from 'node:test';
import assert from 'node:assert/strict';
import { verifyProgram, verifyAll, expectedFromPlan } from '../verify-onchain.mjs';
import { LOADER_V3 } from '../lib/common.mjs';
import { ID_A, ID_B, AUTH, VAULT, OTHER, fakeElf, mockRpc, deploy, fixtureRelease, programAccountData, programDataData } from './helpers.mjs';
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
  const args = { rpcs: [mockRpc(s)], release: rel, ids: { alpha: ID_A, beta: ID_B }, only: ['alpha'], expectAuthority: AUTH };
  const sleep = async (ms) => { t += ms; calls++; if (calls === 2) deploy(s, rel.programs[0], ID_A, elfA); };
  const ok = await verifyWithRetry(args, { retrySecs: 30, intervalMs: 3000, now: () => t, sleep });
  assert.equal(ok[0].ok, true); assert.equal(calls, 2);
  const s2 = new Map(); t = 0; calls = 0;
  const no = await verifyWithRetry({ ...args, rpcs: [mockRpc(s2)] }, { retrySecs: 9, intervalMs: 3000, now: () => t, sleep: async (ms) => { t += ms; calls++; } });
  assert.equal(no[0].ok, false); assert.equal(calls, 3);
  const once = await verifyWithRetry({ ...args, rpcs: [mockRpc(s2)] }, { retrySecs: 0, now: () => t, sleep: async () => { throw new Error('must not sleep'); } });
  assert.equal(once[0].ok, false);
});
