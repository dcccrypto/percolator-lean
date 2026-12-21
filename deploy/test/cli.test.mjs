import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createServer } from 'node:http';
import { mkdtempSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { LOADER_V3, programDataAddress } from '../lib/common.mjs';
import { ID_A, ID_B, AUTH, fakeElf, deploy, fixtureRelease } from './helpers.mjs';

const D = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const run = (script, args, opts = {}) => spawnSync('node', [join(D, script), ...args], { encoding: 'utf8', ...opts });
const tmp = () => mkdtempSync(join(tmpdir(), 'deploytest-'));

test('check-release CLI: real release.json passes (exit 0)', () => {
  const r = run('check-release.mjs', []); assert.equal(r.status, 0, r.stderr); assert.match(r.stdout, /OK \(14 programs/);
});
test('check-release CLI: drifted copy fails (exit 1), unreadable fails (exit 2)', () => {
  const t = tmp();
  const rel = JSON.parse(readFileSync(join(D, 'release.json'), 'utf8')); rel.programs[0].sha256 = '0'.repeat(64);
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
  const mkServer = async (tamper) => {
    const s = new Map(); deploy(s, rel.programs[0], ID_A, elfA); deploy(s, rel.programs[1], ID_B, tamper ? Buffer.concat([elfB.subarray(0, 899), Buffer.from([0xee])]) : elfB);
    const srv = createServer((req, res) => {
      let body = ''; req.on('data', (c) => (body += c)).on('end', () => {
        const j = JSON.parse(body); const a = s.get(j.params[0]);
        res.setHeader('content-type', 'application/json');
        res.end(JSON.stringify({ jsonrpc: '2.0', id: j.id, result: { context: { slot: 7 }, value: a ? { owner: a.owner, executable: a.executable, lamports: Number(a.lamports), data: [a.data.toString('base64'), 'base64'] } : null } }));
      });
    });
    await new Promise((r) => srv.listen(0, '127.0.0.1', r));
    return { srv, url: `http://127.0.0.1:${srv.address().port}` };
  };
  const good = await mkServer(false), bad = await mkServer(true);
  const t = tmp();
  writeFileSync(join(t, 'rel.json'), JSON.stringify(rel)); writeFileSync(join(t, 'ids.json'), JSON.stringify({ alpha: ID_A, beta: ID_B }));
  const args = (...u) => ['--release', join(t, 'rel.json'), '--program-id-map', join(t, 'ids.json'), '--expect-authority', AUTH, ...u];
  const spawnAsync = (a) => new Promise((res) => { const c = spawnSync('node', [join(D, 'verify-onchain.mjs'), ...a], { encoding: 'utf8' }); res(c); });
  // spawnSync blocks the event loop; run the CLI in a child via async spawn instead
  const { spawn } = await import('node:child_process');
  const runAsync = (a) => new Promise((res) => { const c = spawn('node', [join(D, 'verify-onchain.mjs'), ...a]); let o = ''; c.stdout.on('data', (d) => (o += d)); c.stderr.on('data', (d) => (o += d)); c.on('close', (code) => res({ status: code, out: o })); });
  const p1 = await runAsync(['--rpc', good.url, ...args()]); assert.equal(p1.status, 0, p1.out); assert.match(p1.out, /2\/2 PASS/);
  const p2 = await runAsync(['--rpc', bad.url, ...args()]); assert.equal(p2.status, 1, p2.out); assert.match(p2.out, /FAIL/);
  const p3 = await runAsync(['--rpc', good.url, '--rpc2', bad.url, ...args()]); assert.equal(p3.status, 1); assert.match(p3.out, /RPC DISAGREEMENT/);
  const p4 = await runAsync(['--rpc', good.url, '--rpc2', good.url, ...args(), '--only', 'alpha']); assert.equal(p4.status, 0, p4.out); assert.match(p4.out, /1\/1 PASS \(2 RPCs agree\)/);
  const p5 = await runAsync(['--rpc', good.url, '--release', join(t, 'rel.json')]); assert.equal(p5.status, 2);
  const p6 = await runAsync(['--rpc', good.url, ...args(), '--expect-authority-from', join(t, 'x.json')]); assert.equal(p6.status, 2);
  good.srv.close(); bad.srv.close(); rmSync(t, { recursive: true });
});
