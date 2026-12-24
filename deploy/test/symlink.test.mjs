// Review round 2 (recheck N1): a CLI reached through a symlinked path (macOS /tmp -> /private/tmp) used to run NOTHING and exit 0,
// because `import.meta.url` is the real path and `process.argv[1]` is the path as typed. Every CLI is run through a symlink here.
import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, symlinkSync, writeFileSync, readFileSync, readdirSync, realpathSync, rmSync, mkdirSync, existsSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { isMain } from '../lib/common.mjs';
import { ID_A, ID_B, AUTH, fakeElf, deploy, fixtureRelease, mockServer, runAsync } from './helpers.mjs';

const D = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const REPO = resolve(D, '..');
const CLIS = readdirSync(D).filter((f) => f.endsWith('.mjs')).sort(); // every top-level script: a new CLI is covered without touching this file
const GUARDED = ['check-cluster.mjs', 'check-release.mjs', 'compare-built.mjs', 'plan.mjs', 'verify-onchain.mjs']; // importable by the tests, so they have a main guard

function linked() {
  const t = mkdtempSync(join(tmpdir(), 'symlinktest-'));
  symlinkSync(REPO, join(t, 'repo')); symlinkSync(D, join(t, 'deploydir'));
  return { t, repo: join(t, 'repo'), dir: join(t, 'deploydir'), done: () => rmSync(t, { recursive: true }) };
}

test('the CLI list covers every top-level script, and the guarded ones are the importable five', () => {
  assert.ok(CLIS.length >= 7, CLIS.join());
  for (const g of GUARDED) assert.ok(CLIS.includes(g), g);
});
test('no CLI hand-writes the argv[1] comparison any more (isMain() resolves both sides)', () => {
  for (const f of CLIS) {
    const src = readFileSync(join(D, f), 'utf8');
    assert.doesNotMatch(src, /process\.argv\[1\]\s*\)?\s*===|===\s*fileURLToPath\(import\.meta\.url\)|resolve\(process\.argv\[1\]\)/, `${f} compares argv[1] by hand`);
    if (GUARDED.includes(f)) assert.match(src, /if \(isMain\(import\.meta\.url\)\) /, `${f} has no isMain guard`);
  }
});
test('isMain: real path, symlinked script, symlinked directory; false for another file, a missing path and no argv[1]', () => {
  const L = linked();
  try {
    const url = new URL('../verify-onchain.mjs', import.meta.url).href;
    assert.equal(isMain(url, join(D, 'verify-onchain.mjs')), true);
    assert.equal(isMain(url, join(L.dir, 'verify-onchain.mjs')), true, 'symlinked directory');
    symlinkSync(join(D, 'verify-onchain.mjs'), join(L.t, 'v.mjs'));
    assert.equal(isMain(url, join(L.t, 'v.mjs')), true, 'symlinked file');
    assert.equal(isMain(url, join(D, 'plan.mjs')), false);
    assert.equal(isMain(url, join(L.t, 'nope.mjs')), false);
    assert.equal(isMain(url, undefined), false);
  } finally { L.done(); }
});
test('every CLI run through a symlinked path with a bad argument exits non-zero and says why (never silent exit 0)', () => {
  const L = linked();
  try {
    for (const f of CLIS) for (const base of [D, L.dir, join(L.repo, 'deploy')]) {
      const r = spawnSync('node', [join(base, f), '--no-such-flag-xyz'], { encoding: 'utf8' });
      assert.notEqual(r.status, 0, `${f} via ${base === D ? 'real path' : 'symlink'} exited ${r.status}`);
      assert.ok((r.stdout + r.stderr).trim().length > 0, `${f} printed nothing`);
    }
  } finally { L.done(); }
});
test('through a symlink: check-release passes (exit 0, prints OK), a drifted release fails (exit 1), plan writes its files', () => {
  const L = linked();
  try {
    const track = join(D, 'devnet-track.json');   // devnet track branch: the manifest that matches the companions hash files
    const ok = spawnSync('node', [join(L.dir, 'check-release.mjs'), '--release', track], { encoding: 'utf8' });
    assert.equal(ok.status, 0, ok.stderr); assert.match(ok.stdout, /OK \(14 programs/);
    const rel = JSON.parse(readFileSync(track, 'utf8')); rel.programs[0].sha256 = '0'.repeat(64);
    writeFileSync(join(L.t, 'r.json'), JSON.stringify(rel));
    // --preserve-symlinks-main keeps the symlink in import.meta.url too: both sides must still be resolved
    const keep = spawnSync('node', ['--preserve-symlinks-main', '--preserve-symlinks', join(L.repo, 'deploy', 'check-release.mjs'), '--release', track], { encoding: 'utf8' });
    assert.equal(keep.status, 0, keep.stderr); assert.match(keep.stdout, /OK \(14 programs/);
    const bad = spawnSync('node', [join(L.dir, 'check-release.mjs'), '--release', join(L.t, 'r.json')], { encoding: 'utf8' });
    assert.equal(bad.status, 1); assert.match(bad.stderr, /DRIFT/);
    const out = join(L.t, 'plan-out');
    const pl = spawnSync('node', [join(L.dir, 'plan.mjs'), '--cluster', 'localnet', '--out', out], { encoding: 'utf8' });
    assert.equal(pl.status, 0, pl.stderr); assert.ok(existsSync(join(out, 'plan.json')));
  } finally { L.done(); }
});
test('through a symlink: compare-built on a garbage ELF exits 1; build-certified.sh --use-built exits 1 too (it used to exit 0)', () => {
  const L = linked();
  try {
    mkdirSync(join(L.t, 'elfs')); writeFileSync(join(L.t, 'elfs', 'percolator_betagate.so'), Buffer.from('garbage'));
    const rel = JSON.parse(readFileSync(join(D, 'release.json'), 'utf8')); const bg = rel.programs.find((p) => p.name === 'betagate');
    if (bg.elf !== 'percolator_betagate.so') writeFileSync(join(L.t, 'elfs', bg.elf), Buffer.from('garbage'));
    const cb = spawnSync('node', [join(L.dir, 'compare-built.mjs'), '--dir', join(L.t, 'elfs'), '--only', 'betagate', '--mode', 'use-built'], { encoding: 'utf8' });
    assert.equal(cb.status, 1, cb.stdout + cb.stderr); assert.match(cb.stdout, /MISMATCH|DIFF|differ|!=|0\/1 identical/i);
    const bc = spawnSync(join(L.repo, 'deploy', 'build-certified.sh'), ['--use-built', join(L.t, 'elfs'), 'betagate'], { encoding: 'utf8' });
    assert.equal(bc.status, 1, bc.stdout + bc.stderr); assert.match(bc.stdout, /0\/1 identical/);
    const real = spawnSync(join(D, 'build-certified.sh'), ['--use-built', join(L.t, 'elfs'), 'betagate'], { encoding: 'utf8' });
    assert.equal(real.status, 1);
  } finally { L.done(); }
});
test('through a symlink: verify-onchain really reads the RPC (PASS exit 0, a wrong byte exit 1), never "no output, exit 0"', async () => {
  const L = linked();
  const elfs = [fakeElf(2500, 1), fakeElf(900, 2)];
  const rel = fixtureRelease(elfs); rel.programs.forEach((p) => { p.inReleaseSet = p.name === 'alpha'; });
  const good = new Map(); deploy(good, rel.programs[0], ID_A, elfs[0]);
  const e = Buffer.from(elfs[0]); e[100] ^= 1; const bad = new Map(); deploy(bad, rel.programs[0], ID_A, e);
  const mg = await mockServer(good), mb = await mockServer(bad);
  try {
    writeFileSync(join(L.t, 'rel.json'), JSON.stringify(rel)); writeFileSync(join(L.t, 'ids.json'), JSON.stringify({ alpha: ID_A, beta: ID_B }));
    const args = (m) => ['--rpc', m.url, '--release', join(L.t, 'rel.json'), '--program-id-map', join(L.t, 'ids.json'), '--expect-authority', AUTH];
    const ok = await runAsync(L.dir, 'verify-onchain.mjs', args(mg)); assert.equal(ok.status, 0, ok.out); assert.match(ok.out, /1\/1 PASS/);
    const no = await runAsync(L.dir, 'verify-onchain.mjs', args(mb)); assert.equal(no.status, 1, no.out); assert.match(no.out, /sha256/);
    const cc = await runAsync(L.dir, 'check-cluster.mjs', ['--rpc', mg.url, '--cluster', 'localnet', '--elf-dir', join(L.t, 'none'), '--release', join(L.t, 'rel.json')]);
    assert.notEqual(cc.status, 0); assert.ok(cc.out.trim().length > 0, 'check-cluster must say something');
  } finally { await mg.close(); await mb.close(); L.done(); }
});
