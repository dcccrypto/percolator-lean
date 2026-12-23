import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { LOADER_V3, programDataAddress } from '../lib/common.mjs';
import { ID_A, ID_B, AUTH, fakeElf, deploy, fixtureRelease, mockServer, runAsync } from './helpers.mjs';

const D = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const run = (script, args, opts = {}) => spawnSync('node', [join(D, script), ...args], { encoding: 'utf8', ...opts });
const tmp = () => mkdtempSync(join(tmpdir(), 'deploytest-'));

test('check-release CLI: real devnet-track.json passes (exit 0)', () => {
  const r = run('check-release.mjs', ['--release', join(D, 'devnet-track.json')]); assert.equal(r.status, 0, r.stderr); assert.match(r.stdout, /OK \(14 programs/);
});
test('check-release CLI: drifted copy fails (exit 1), unreadable fails (exit 2)', () => {
  const t = tmp();
  const rel = JSON.parse(readFileSync(join(D, 'devnet-track.json'), 'utf8')); rel.programs[0].sha256 = '0'.repeat(64);
  writeFileSync(join(t, 'r.json'), JSON.stringify(rel));
  const r = run('check-release.mjs', ['--release', join(t, 'r.json')]); assert.equal(r.status, 1); assert.match(r.stderr, /DRIFT/);
  assert.equal(run('check-release.mjs', ['--release', join(t, 'nope.json')]).status, 2);
  assert.equal(run('check-release.mjs', ['--bogus']).status, 2);
  rmSync(t, { recursive: true });
});
test('plan CLI: draft writes plan.json + PLAN.md (exit 0); --final-plan refuses (exit 1) and writes nothing', () => {
  const t = tmp();
  const ok = run('plan.mjs', ['--cluster', 'localnet', '--out', t]); assert.equal(ok.status, 0, ok.stderr);
  const plan = JSON.parse(readFileSync(join(t, 'plan.json'), 'utf8')); assert.equal(plan.schema, 'percolator-lean-plan/1'); assert.equal(plan.programs.length, 14);
  const t2 = tmp();
  const bad = run('plan.mjs', ['--cluster', 'mainnet-beta', '--final-plan', '--out', t2]); assert.equal(bad.status, 1); assert.match(bad.stderr, /REFUSED/);
  assert.throws(() => readFileSync(join(t2, 'plan.json')));
  assert.equal(run('plan.mjs', []).status, 2);
  assert.equal(run('plan.mjs', ['--cluster', 'mainnet-beta', '--rent-source', 'rpc']).status, 2);
  rmSync(t, { recursive: true }); rmSync(t2, { recursive: true });
});
test('verify-onchain CLI against a mock JSON-RPC server: PASS exit 0, tampered exit 1, 2-RPC disagreement exit 1', async () => {
  const elfA = fakeElf(2500, 1), elfB = fakeElf(900, 2);
  const rel = fixtureRelease([elfA, elfB]);
  const mk = async (tamper) => {
    const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA); deploy(s, rel.programs[1], ID_B, tamper ? Buffer.concat([elfB.subarray(0, 899), Buffer.from([0xee])]) : elfB);
    return mockServer(s);
  };
  const good = await mk(false), bad = await mk(true);
  const t = tmp();
  try {
    writeFileSync(join(t, 'rel.json'), JSON.stringify(rel)); writeFileSync(join(t, 'ids.json'), JSON.stringify({ alpha: ID_A, beta: ID_B }));
    const args = (...u) => ['--release', join(t, 'rel.json'), '--program-id-map', join(t, 'ids.json'), '--expect-authority', AUTH, ...u];
    const V = (a) => runAsync(D, 'verify-onchain.mjs', a);
    const p1 = await V(['--rpc', good.url, ...args()]); assert.equal(p1.status, 0, p1.out); assert.match(p1.out, /2\/2 PASS/);
    const p2 = await V(['--rpc', bad.url, ...args()]); assert.equal(p2.status, 1, p2.out); assert.match(p2.out, /FAIL/);
    const p3 = await V(['--rpc', good.url, '--rpc2', bad.url, ...args()]); assert.equal(p3.status, 1); assert.match(p3.out, /RPC DISAGREEMENT/);
    const p4 = await V(['--rpc', good.url, '--rpc2', good.url, ...args(), '--only', 'alpha']); assert.equal(p4.status, 0, p4.out); assert.match(p4.out, /1\/1 PASS \(2 RPCs agree\)/);
    const p5 = await V(['--rpc', good.url, '--release', join(t, 'rel.json')]); assert.equal(p5.status, 2);
    const p6 = await V(['--rpc', good.url, ...args(), '--expect-authority-from', join(t, 'x.json')]); assert.equal(p6.status, 2);
  } finally { await good.close(); await bad.close(); rmSync(t, { recursive: true }); }
});
