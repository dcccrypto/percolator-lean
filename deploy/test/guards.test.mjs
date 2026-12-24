// CLI-level guards from review round 1 (deploy-review R1-R5 and must-fix 1-4): every way an operator mistake used to give a false PASS.
import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, writeFileSync, readFileSync, rmSync, mkdirSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { compareDir, unknownNames } from '../compare-built.mjs';
import { ID_A, ID_B, AUTH, fakeElf, deploy, fixtureRelease, mockServer, runAsync } from './helpers.mjs';

const D = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const run = (script, args, opts = {}) => spawnSync('node', [join(D, script), ...args], { encoding: 'utf8', ...opts });
const tmp = () => mkdtempSync(join(tmpdir(), 'deployguard-'));
const MAINNET = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d';

async function withMock(fn, { elfs = [fakeElf(2500, 1), fakeElf(900, 2)], inReleaseSet = true, mock = {}, tamperBeta = false } = {}) {
  const rel = fixtureRelease(elfs);
  rel.programs.forEach((p) => { p.inReleaseSet = inReleaseSet; });
  const s = new Map(); deploy(s, rel.programs[0], ID_A, elfs[0]); deploy(s, rel.programs[1], ID_B, tamperBeta ? Buffer.concat([elfs[1].subarray(0, 899), Buffer.from([0xee])]) : elfs[1]);
  const m = await mockServer(s, mock);
  const t = tmp();
  try {
    writeFileSync(join(t, 'rel.json'), JSON.stringify(rel)); writeFileSync(join(t, 'ids.json'), JSON.stringify({ alpha: ID_A, beta: ID_B }));
    const base = ['--release', join(t, 'rel.json'), '--program-id-map', join(t, 'ids.json')];
    await fn({ m, t, base, V: (a) => runAsync(D, 'verify-onchain.mjs', a) });
  } finally { await m.close(); rmSync(t, { recursive: true }); }
}

test('verify CLI: --cluster must be a known name (mainnet is a typo for mainnet-beta: exit 2, no PASS)', async () => {
  await withMock(async ({ m, base, V }) => {
    for (const bad of ['mainnet', 'Mainnet-Beta', 'testnet', '']) {
      const r = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, '--cluster', bad]);
      assert.equal(r.status, 2, `${bad}: ${r.out}`); assert.match(r.out, /unknown --cluster/); assert.doesNotMatch(r.out, /PASS/);
    }
  });
});
test('verify CLI: a non-loopback RPC without --cluster is refused before any request (exit 2); loopback without --cluster is allowed and prints the genesis hash', async () => {
  await withMock(async ({ m, base, V }) => {
    const r = await V(['--rpc', 'http://192.0.2.1:8899', ...base, '--expect-authority', AUTH]);
    assert.equal(r.status, 2, r.out); assert.match(r.out, /--cluster is required/);
    const r2 = await V(['--rpc', 'https://api.mainnet-beta.solana.com', ...base, '--expect-authority', AUTH]);
    assert.equal(r2.status, 2); assert.match(r2.out, /--cluster is required/);
    const r3 = await V(['--rpc', m.url, '--rpc2', 'http://192.0.2.1:8899', ...base, '--expect-authority', AUTH]);
    assert.equal(r3.status, 2); assert.match(r3.out, /--cluster is required/);
    const ok = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH]);
    assert.equal(ok.status, 0, ok.out); assert.ok(ok.out.includes(`rpc1 genesis ${m.genesis}`), 'the RPC genesis hash is always printed');
    assert.match(ok.out, /genesis not compared/);
  });
});
test('verify CLI: --cluster localnet on a non-loopback host is refused', async () => {
  await withMock(async ({ base, V }) => {
    const r = await V(['--rpc', 'http://192.0.2.1:8899', ...base, '--expect-authority', AUTH, '--cluster', 'localnet']);
    assert.equal(r.status, 2, r.out); assert.match(r.out, /loopback/);
  });
});
test('verify CLI: the genesis hash is compared (a localnet that claims mainnet-beta or devnet exits 2, no PASS)', async () => {
  await withMock(async ({ m, base, V }) => {
    for (const c of ['mainnet-beta', 'devnet']) {
      const r = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, '--cluster', c]);
      assert.equal(r.status, 2, r.out); assert.match(r.out, new RegExp(`genesis ${m.genesis} is not ${c}`)); assert.doesNotMatch(r.out, /PASS/);
    }
    const ok = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, '--cluster', 'localnet']);
    assert.equal(ok.status, 0, ok.out); assert.ok(ok.out.includes(`rpc1 genesis ${m.genesis}`));
  });
  // a "localnet" whose genesis IS mainnet is refused
  await withMock(async ({ m, base, V }) => {
    const r = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, '--cluster', 'localnet']);
    assert.equal(r.status, 2, r.out); assert.match(r.out, /but --cluster localnet/);
  }, { mock: { genesis: MAINNET } });
});
test('verify CLI: an authority flag is required; --no-authority-check passes only with AUTHORITY NOT CHECKED printed beside the PASS', async () => {
  await withMock(async ({ m, base, V, t }) => {
    const none = await V(['--rpc', m.url, ...base]);
    assert.equal(none.status, 2, none.out); assert.match(none.out, /authority flag is required/); assert.doesNotMatch(none.out, /PASS/);
    const ok = await V(['--rpc', m.url, ...base, '--no-authority-check']);
    assert.equal(ok.status, 0, ok.out);
    assert.match(ok.out, /PASS \(AUTHORITY NOT CHECKED\)/); assert.match(ok.out, /2\/2 PASS.*AUTHORITY NOT CHECKED/);
    const both = await V(['--rpc', m.url, ...base, '--no-authority-check', '--expect-authority', AUTH]);
    assert.equal(both.status, 2);
    const withAuth = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH]);
    assert.equal(withAuth.status, 0); assert.doesNotMatch(withAuth.out, /AUTHORITY NOT CHECKED/);
    const j = join(t, 'out.json'); await V(['--rpc', m.url, ...base, '--no-authority-check', '--json', j]);
    assert.equal(JSON.parse(readFileSync(j, 'utf8')).authorityChecked, false);
  });
});
test('verify CLI: a wrong authority is a FAIL (exit 1) and --no-authority-check does not hide a byte mismatch', async () => {
  await withMock(async ({ m, base, V }) => {
    const r = await V(['--rpc', m.url, ...base, '--expect-authority', ID_B]);
    assert.equal(r.status, 1, r.out); assert.match(r.out, /upgrade authority is/);
  });
  await withMock(async ({ m, base, V }) => {
    const r = await V(['--rpc', m.url, ...base, '--no-authority-check']);
    assert.equal(r.status, 1, r.out); assert.match(r.out, /FAIL/); assert.doesNotMatch(r.out, /2\/2 PASS/);
  }, { tamperBeta: true });
});
test('verify CLI: an empty selection never passes (--only , exit 2; an empty release set exit 1)', async () => {
  await withMock(async ({ m, base, V }) => {
    for (const only of [',', '', ' , ']) {
      const r = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, '--only', only]);
      assert.equal(r.status, 2, `[${only}] ${r.out}`); assert.match(r.out, /--only is empty/); assert.doesNotMatch(r.out, /PASS/);
    }
    const r = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, '--only', 'nope']);
    assert.equal(r.status, 2); assert.match(r.out, /not in the release set/);
  });
  await withMock(async ({ m, base, V }) => {
    const r = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH]);
    assert.equal(r.status, 1, r.out); assert.match(r.out, /0 programs were checked/); assert.doesNotMatch(r.out, /0\/0 PASS/);
  }, { inReleaseSet: false });
});
test('verify CLI: --commitment is validated and reaches every account read (finalized by default)', async () => {
  await withMock(async ({ m, base, V }) => {
    const r = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH]);
    assert.equal(r.status, 0, r.out); assert.ok(m.seen.length >= 4); assert.ok(m.seen.every((c) => c === 'finalized'), JSON.stringify(m.seen));
    m.seen.length = 0;
    const r2 = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, '--commitment', 'confirmed']);
    assert.equal(r2.status, 0, r2.out); assert.ok(m.seen.every((c) => c === 'confirmed'), JSON.stringify(m.seen));
    m.seen.length = 0;
    const r3 = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, '--commitment', 'processed']);
    assert.equal(r3.status, 2, r3.out); assert.equal(m.seen.length, 0, 'no RPC read happens with a refused commitment');
    const r4 = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, '--commitment', 'bogus']);
    assert.equal(r4.status, 2);
  });
});
test('verify CLI: bad numbers are usage errors (a NaN --retry-secs must not retry forever)', async () => {
  await withMock(async ({ m, base, V }) => {
    for (const a of [['--retry-secs', 'abc'], ['--retry-secs', '-5'], ['--max-slot-skew', 'x']]) {
      const r = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, ...a]);
      assert.equal(r.status, 2, `${a}: ${r.out}`);
    }
  });
});
test('verify CLI: present bytes that mismatch are final (no retry for --retry-secs 20); the missing-account retry itself is covered with an injected clock in verify.test.mjs', async () => {
  await withMock(async ({ m, base, V }) => {
    const t0 = Date.now();
    const r = await V(['--rpc', m.url, ...base, '--expect-authority', AUTH, '--retry-secs', '20']);
    assert.equal(r.status, 1, r.out); assert.match(r.out, /sha256/);
    assert.ok(Date.now() - t0 < 15000, 'a wrong-bytes FAIL returns at once, it is not retried for 20 s');
  }, { tamperBeta: true });
});

// ---- compare-built / build-certified ----
const REL = () => JSON.parse(readFileSync(join(D, 'release.json'), 'utf8'));
test('compare-built: unknown names and an empty --only exit 2, a missing file exits 1, an empty release set exits 1; --use-built is labelled', () => {
  const t = tmp(); mkdirSync(join(t, 'elfs'));
  try {
    const rel = REL();
    const bad1 = run('compare-built.mjs', ['--dir', join(t, 'elfs'), '--only', 'betagat']); assert.equal(bad1.status, 2, bad1.stdout + bad1.stderr); assert.match(bad1.stderr, /not in the release set/);
    const bad2 = run('compare-built.mjs', ['--dir', join(t, 'elfs'), '--only', ',']); assert.equal(bad2.status, 2); assert.match(bad2.stderr, /empty/);
    const bad3 = run('compare-built.mjs', ['--dir', join(t, 'elfs'), '--only', 'betagate,betagat']); assert.equal(bad3.status, 2);
    const miss = run('compare-built.mjs', ['--dir', join(t, 'elfs'), '--only', 'betagate', '--mode', 'use-built']); assert.equal(miss.status, 1); assert.match(miss.stdout, /MISSING/); assert.match(miss.stdout, /0\/1 identical/);
    // a program that exists in release.json but is outside the release set is "unknown" too
    rel.programs[0].inReleaseSet = false; const outside = rel.programs[0].name;
    writeFileSync(join(t, 'r.json'), JSON.stringify(rel));
    const o = run('compare-built.mjs', ['--release', join(t, 'r.json'), '--dir', join(t, 'elfs'), '--only', outside]); assert.equal(o.status, 2, o.stdout);
    rel.programs.forEach((p) => { p.inReleaseSet = false; }); writeFileSync(join(t, 'none.json'), JSON.stringify(rel));
    const none = run('compare-built.mjs', ['--release', join(t, 'none.json'), '--dir', join(t, 'elfs')]); assert.equal(none.status, 1, none.stdout); assert.match(none.stdout, /0 programs compared/);
    assert.equal(run('compare-built.mjs', ['--release', join(t, 'r.json'), '--emit-build-spec', outside]).status, 2);
    assert.equal(run('compare-built.mjs', ['--emit-build-spec', 'betagat']).status, 2);
    assert.equal(run('compare-built.mjs', ['--emit-build-spec', 'betagate']).status, 0);
  } finally { rmSync(t, { recursive: true }); }
});
test('compare-built: --mode use-built prints the weaker-guarantee label, --mode rebuilt does not', () => {
  const t = tmp();
  try {
    const rel = REL(); rel.programs.forEach((p) => { p.inReleaseSet = p.name === 'betagate'; });
    const p = rel.programs.find((x) => x.name === 'betagate');
    const elf = fakeElf(100, 3); writeFileSync(join(t, p.elf), elf);
    p.sha256 = require_sha(elf); p.len = elf.length; writeFileSync(join(t, 'r.json'), JSON.stringify(rel));
    const a = run('compare-built.mjs', ['--release', join(t, 'r.json'), '--dir', t, '--mode', 'use-built']); assert.equal(a.status, 0, a.stdout + a.stderr);
    assert.match(a.stdout, /1\/1 identical/); assert.match(a.stdout, /WEAKER GUARANTEE \(--use-built\).*nothing was rebuilt/);
    const b = run('compare-built.mjs', ['--release', join(t, 'r.json'), '--dir', t, '--mode', 'rebuilt']); assert.equal(b.status, 0); assert.doesNotMatch(b.stdout, /WEAKER GUARANTEE/);
    assert.equal(run('compare-built.mjs', ['--release', join(t, 'r.json'), '--dir', t, '--mode', 'x']).status, 2);
  } finally { rmSync(t, { recursive: true }); }
});
import { createHash } from 'node:crypto';
const require_sha = (b) => createHash('sha256').update(b).digest('hex');

test('build-certified.sh: --use-built with a typo or empty name fails (exit 2) and labels the weaker guarantee; rebuild mode refuses an unclean / wrong-rev pin and a typo before building', () => {
  const sh = (args, env = {}) => spawnSync('bash', [join(D, 'build-certified.sh'), ...args], { encoding: 'utf8', env: { ...process.env, ...env } });
  const t = tmp(); mkdirSync(join(t, 'elfs'));
  try {
    const typo = sh(['--use-built', join(t, 'elfs'), 'betagat']); assert.equal(typo.status, 2, typo.stdout + typo.stderr); assert.doesNotMatch(typo.stdout, /0\/0 identical/);
    const ok = sh(['--use-built', join(t, 'elfs'), 'betagate']); assert.equal(ok.status, 1); assert.match(ok.stdout, /WEAKER GUARANTEE/);
    // rebuild mode: the pin must be a git checkout of coreRev and clean
    const notGit = sh(['--out', join(t, 'out'), 'betagate'], { PIN_DIR: t }); assert.equal(notGit.status, 1, notGit.stdout + notGit.stderr); assert.match(notGit.stderr, /not a clean checkout of coreRev/);
    const git = (...a) => spawnSync('git', ['-C', join(t, 'pin'), '-c', 'user.name=t', '-c', 'user.email=t@t', ...a], { encoding: 'utf8' });
    mkdirSync(join(t, 'pin')); git('init', '-q'); writeFileSync(join(t, 'pin', 'f'), 'x'); git('add', 'f'); git('commit', '-q', '-m', 'x');
    const head = git('rev-parse', 'HEAD').stdout.trim();
    const rel = REL(); rel.coreRev = head.slice(0, 12); writeFileSync(join(t, 'rel-ok.json'), JSON.stringify(rel));
    rel.coreRev = 'a653dcf'; writeFileSync(join(t, 'rel-wrong.json'), JSON.stringify(rel));
    const wrong = sh(['--out', join(t, 'out'), 'betagate'], { PIN_DIR: join(t, 'pin'), RELEASE_JSON: join(t, 'rel-wrong.json') }); assert.equal(wrong.status, 1, wrong.stdout + wrong.stderr); assert.match(wrong.stderr + wrong.stdout, /PIN REV/);
    writeFileSync(join(t, 'pin', 'g'), 'untracked');
    const dirty = sh(['--out', join(t, 'out'), 'betagate'], { PIN_DIR: join(t, 'pin'), RELEASE_JSON: join(t, 'rel-ok.json') }); assert.equal(dirty.status, 1); assert.match(dirty.stderr + dirty.stdout, /PIN DIRTY/);
    rmSync(join(t, 'pin', 'g'));
    // clean pin at coreRev: a typo is exit 2 BEFORE any build starts
    const typo2 = sh(['--out', join(t, 'out'), 'betagat'], { PIN_DIR: join(t, 'pin'), RELEASE_JSON: join(t, 'rel-ok.json') }); assert.equal(typo2.status, 2, typo2.stdout + typo2.stderr); assert.doesNotMatch(typo2.stdout, /== build/);
  } finally { rmSync(t, { recursive: true }); }
});

test('compareDir / unknownNames (library level): unknown and empty selections throw instead of returning 0 rows', () => {
  const rel = fixtureRelease([fakeElf(10, 1), fakeElf(20, 2)]);
  const read = () => fakeElf(10, 1);
  assert.deepEqual(unknownNames(rel, ['alpha', 'zzz']), ['zzz']);
  assert.throws(() => compareDir(rel, '/x', { only: ['alphaa'], exists: () => true, read }), /not in the release set: alphaa/);
  assert.throws(() => compareDir(rel, '/x', { only: [], exists: () => true, read }), /--only is empty/);
  assert.equal(compareDir(rel, '/x', { only: ['alpha'], exists: () => true, read }).length, 1);
  assert.equal(compareDir(rel, '/x', { exists: () => false }).every((r) => r.status === 'MISSING'), true);
});

test('check-release CLI: an on-curve squads: vault is refused (exit 1); --allow-wallet-squads-target is the rehearsal-only opt-out', () => {
  const t = tmp();
  try {
    const rel = JSON.parse(readFileSync(join(D, 'devnet-track.json'), 'utf8')); rel.programs[0].authority = { policy: `squads:${ID_A}`, timelockHours: 72 };
    writeFileSync(join(t, 'r.json'), JSON.stringify(rel));
    const r = run('check-release.mjs', ['--release', join(t, 'r.json')]); assert.equal(r.status, 1, r.stdout); assert.match(r.stderr, /on the ed25519 curve/);
    const ok = run('check-release.mjs', ['--release', join(t, 'r.json'), '--allow-wallet-squads-target']); assert.equal(ok.status, 0, ok.stderr);
  } finally { rmSync(t, { recursive: true }); }
});
