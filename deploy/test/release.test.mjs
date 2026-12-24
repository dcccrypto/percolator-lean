import test from 'node:test';
import assert from 'node:assert/strict';
import { resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { checkRelease, checkPinGit, pinGitState, parseHashFile, parseLeanIndex } from '../check-release.mjs';
import { programDataAddress } from '../lib/common.mjs';
import { mkdtempSync, writeFileSync, mkdirSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';
import { ID_A } from './helpers.mjs';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..', '..');
const H1 = 'a'.repeat(64), H2 = 'b'.repeat(64);
const prog = (o = {}) => ({ name: 'alpha', role: 'addon', inReleaseSet: true, elf: 'alpha.so', sha256: H1, len: 100, devnetId: 'H6i59rTwGHj4sSWnSar18K79X2ag5xhD5o6Q9X2sS7bN', hashFile: 'ci/a.txt', hashFileEntry: 'build/alpha.so', authority: { policy: 'UNSET', timelockHours: null }, recommendedAuthority: { policy: 'squads:UNSET', timelockHours: 72 }, maxLenFactor: 1, ...o });
const rel = (...ps) => ({ schema: 'percolator-lean-release/1', programs: ps });
const files = (m) => ({ root: '/r', exists: (p) => p in m, readFile: (p) => m[p] });
const F = { '/r/ci/a.txt': `${H1}  build/alpha.so\n`, '/r/ci/b.txt': `${H2}  build/beta.so\n` };

test('consistent release passes', () => assert.deepEqual(checkRelease(rel(prog()), files(F)), []));
test('NEG hash drift', () => {
  const e = checkRelease(rel(prog({ sha256: H2 })), files(F)); assert.match(e.join(), /HASH DRIFT/);
});
test('NEG len drift when the hash file carries a size', () => {
  const e = checkRelease(rel(prog({ hashFile: 'ci/c.txt' })), files({ '/r/ci/c.txt': `${H1}  99  build/alpha.so  x\n` })); assert.match(e.join(), /LEN DRIFT/);
});
test('NEG missing hash file / missing entry', () => {
  assert.match(checkRelease(rel(prog()), files({})).join(), /does not exist/);
  assert.match(checkRelease(rel(prog({ hashFileEntry: 'build/zzz.so' })), files(F)).join(), /has no entry/);
});
test('NEG duplicate name / duplicate devnet id / duplicate sha', () => {
  const e = checkRelease(rel(prog(), prog()), files(F)).join('\n');
  assert.match(e, /duplicate name/); assert.match(e, /duplicate devnetId/); assert.match(e, /same sha256/);
});
test('NEG field validation', () => {
  const bad = (o) => checkRelease(rel(prog(o)), files(F)).join('\n');
  assert.match(bad({ sha256: 'xyz' }), /sha256 is not 64/);
  assert.match(bad({ len: 0 }), /len must be/);
  assert.match(bad({ role: 'x' }), /role must be/);
  assert.match(bad({ inReleaseSet: 'yes' }), /inReleaseSet/);
  assert.match(bad({ authority: { policy: 'multisig:abc', timelockHours: null } }), /authority.policy invalid/);
  assert.match(bad({ authority: { policy: 'squads:notakey', timelockHours: 24 } }), /not a base58 key/);
  assert.match(bad({ authority: { policy: 'burn', timelockHours: -1 } }), /timelockHours/);
  assert.match(bad({ maxLenFactor: 0.5 }), /maxLenFactor/);
  assert.match(bad({ maxLen: 10, maxLenFactor: 1 }), /maxLen must be/);
  assert.match(bad({ devnetId: 'short' }), /devnetId/);
  assert.match(checkRelease({ schema: 'x', programs: [prog()] }, files(F)).join(), /schema/);
  assert.match(checkRelease({ schema: 'percolator-lean-release/1', programs: [] }, files(F)).join(), /empty/);
});
test('devnet manifest cross-check', () => {
  const stack = { programs: { alpha: { id: 'H6i59rTwGHj4sSWnSar18K79X2ag5xhD5o6Q9X2sS7bN', sha256: H2, len: 100 } } };
  assert.match(checkRelease(rel(prog()), { ...files(F), stackManifest: stack }).join(), /devnet manifest sha256/);
});
test('parseHashFile ignores comments; parseLeanIndex reads the pin index shape', () => {
  assert.equal(parseHashFile(`# c\n\n${H1}  build/x.so\n`).length, 1);
  const lean = `def CertifiedTarget.expectedSize : CertifiedTarget → Nat\n  | .core => 12\n\n/-- d -/\ndef CertifiedTarget.expectedDigest : CertifiedTarget → String\n  | .core => "${H1}"\n\ndef CertifiedTarget.elfFile : CertifiedTarget → String\n  | .core => "percolator.so"\n\ndef CertifiedTarget.entry : CertifiedTarget → String\n  | .core => "Percolator.Core.entrypoint"\n\n`;
  assert.deepEqual(parseLeanIndex(lean), [{ sha256: H1, size: 12, file: 'percolator.so', entry: 'Percolator.Core.entrypoint' }]);
});
// DEVNET TRACK branch: the companions hash files are the track build, so the manifest checked against them is devnet-track.json.
test('REAL devnet-track.json agrees with the repo hash files (the CI gate)', () => {
  const r = JSON.parse(readFileSync(resolve(ROOT, 'deploy/devnet-track.json'), 'utf8'));
  assert.deepEqual(checkRelease(r, { root: ROOT }), []);
  assert.equal(r.programs.filter((p) => p.inReleaseSet).length, 14);
});
test('REAL release.json is the untouched mainnet manifest and its Core rows still equal the release snapshot', () => {
  const raw = readFileSync(resolve(ROOT, 'deploy/release.json'));
  assert.equal(createHash('sha256').update(raw).digest('hex'), '5767dc1f1d819dff4bf7abf3e93b2a42390c28085a0aeeb9bea05a42ad36b9f0', 'release.json describes MAINNET: do not edit it on the devnet track');
  const r = JSON.parse(raw);
  const snap = parseHashFile(readFileSync(resolve(ROOT, 'deploy/core-certified-bp1222.txt'), 'utf8'));
  const core = r.programs.filter((p) => p.role === 'core');
  assert.equal(core.length, 6);
  for (const p of core) {
    const row = snap.find((x) => x.tokens.includes(p.hashFileEntry));
    assert.deepEqual([row?.sha256, row?.size], [p.sha256, p.len], p.name);
  }
});
test('REAL devnet-track.json: flipping one hash nibble is caught', () => {
  const r = JSON.parse(readFileSync(resolve(ROOT, 'deploy/devnet-track.json'), 'utf8'));
  r.programs[7].sha256 = (r.programs[7].sha256[0] === '0' ? '1' : '0') + r.programs[7].sha256.slice(1);
  assert.match(checkRelease(r, { root: ROOT }).join(), /HASH DRIFT/);
});

test('NEG elf must be a plain .so file name (it goes unquoted into shell commands)', () => {
  const bad = (elf) => checkRelease(rel(prog({ elf })), files(F)).join('\n');
  for (const e of ['../x.so', 'a/b.so', 'a b.so', 'a;rm -rf x.so', '$(id).so', 'x.so;', '-x.so', '.x.so', 'x', 'x.elf', '', null, 'a`b`.so', "a'b.so"]) assert.match(bad(e), /not a plain file name/, JSON.stringify(e));
  for (const e of ['percolator.so', 'percolator_betagate.so', 'a-b.c_d.so']) assert.doesNotMatch(bad(e), /plain file name/, e);
  for (const f of ['deploy/release.json', 'deploy/devnet-track.json']) for (const p of JSON.parse(readFileSync(resolve(ROOT, f), 'utf8')).programs) assert.match(p.elf, /^[A-Za-z0-9_][A-Za-z0-9_.-]*\.so$/);
});
test('NEG a squads: target that is on the ed25519 curve is a wallet, not a Squads vault PDA', () => {
  const pda = programDataAddress(ID_A); // a PDA: off-curve by construction
  const pol = (t) => ({ policy: `squads:${t}`, timelockHours: 72 });
  assert.match(checkRelease(rel(prog({ authority: pol(ID_A) })), files(F)).join('\n'), /on the ed25519 curve.*PDA/);
  assert.match(checkRelease(rel(prog({ recommendedAuthority: pol(ID_A) })), files(F)).join('\n'), /recommendedAuthority.policy vault/);
  assert.deepEqual(checkRelease(rel(prog({ authority: pol(pda) })), files(F)), []);
  assert.deepEqual(checkRelease(rel(prog({ authority: pol(ID_A) })), { ...files(F), allowWalletSquads: true }), [], 'rehearsal-only opt-out');
  assert.deepEqual(checkRelease(rel(prog({ authority: pol('UNSET') })), files(F)), []);
  // keep: targets are wallets by design and are not subject to the rule
  assert.deepEqual(checkRelease(rel(prog({ authority: { policy: `keep:${ID_A}`, timelockHours: null } })), files(F)), []);
});
test('pin git state: HEAD must start with coreRev and the tree must be clean', () => {
  const R = { coreRev: 'a653dcf' };
  assert.deepEqual(checkPinGit(R, { head: 'a653dcf4a572b852e09926ff7799e66e598991e2', dirty: false }), []);
  assert.match(checkPinGit(R, { head: 'b653dcf4a572b852e09926ff7799e66e598991e2', dirty: false }).join(), /PIN REV/);
  assert.match(checkPinGit(R, { head: 'a653dcf4a572b852e09926ff7799e66e598991e2', dirty: true }).join(), /PIN DIRTY/);
  assert.match(checkPinGit({}, { head: 'a653dcf4', dirty: false }).join(), /coreRev/);
  assert.match(checkPinGit({ coreRev: 'a' }, { head: 'a653dcf4', dirty: false }).join(), /coreRev/);
  assert.match(checkPinGit(R, { error: 'boom' }).join(), /boom/);
  assert.match(checkPinGit(R, null).join(), /not supplied/);
  // wired into checkRelease: a pin index without git state is refused; with the wrong rev it is refused
  const idx = `def CertifiedTarget.expectedSize : CertifiedTarget → Nat\n  | .core => 12\n\n/-- d -/\ndef CertifiedTarget.expectedDigest : CertifiedTarget → String\n  | .core => "${H1}"\n\ndef CertifiedTarget.elfFile : CertifiedTarget → String\n  | .core => "x.so"\n\ndef CertifiedTarget.entry : CertifiedTarget → String\n  | .core => "E"\n\n`;
  const r = { ...rel(prog({ role: 'addon' })), coreRev: 'a653dcf' };
  assert.match(checkRelease(r, { ...files(F), pinIndexText: idx }).join(), /pin git state not supplied/);
  assert.match(checkRelease(r, { ...files(F), pinIndexText: idx, pinGit: { head: 'ffffffff', dirty: false } }).join(), /PIN REV/);
  assert.match(checkRelease(r, { ...files(F), pinIndexText: idx, pinGit: { head: 'a653dcf0', dirty: true } }).join(), /PIN DIRTY/);
  assert.deepEqual(checkRelease(r, { ...files(F), pinIndexText: idx, pinGit: { head: 'a653dcf0', dirty: false } }), []);
});
test('pinGitState reads a real git checkout: clean, modified, untracked, not a repo', () => {
  const t = mkdtempSync(join(tmpdir(), 'pingit-'));
  try {
    assert.ok(pinGitState(t).error, 'not a git checkout');
    const git = (...a) => spawnSync('git', ['-C', t, '-c', 'user.name=t', '-c', 'user.email=t@t', ...a], { encoding: 'utf8' });
    git('init', '-q'); writeFileSync(join(t, 'f'), 'x'); git('add', 'f'); git('commit', '-q', '-m', 'x');
    const head = git('rev-parse', 'HEAD').stdout.trim();
    assert.deepEqual(pinGitState(t), { head, dirty: false });
    writeFileSync(join(t, 'f'), 'y'); assert.equal(pinGitState(t).dirty, true);
    git('checkout', '-q', 'f'); assert.equal(pinGitState(t).dirty, false);
    writeFileSync(join(t, 'new'), 'z'); assert.equal(pinGitState(t).dirty, true);
  } finally { rmSync(t, { recursive: true }); }
});
test('check-release CLI --pin-dir: refuses a pin that is not a clean checkout of coreRev (exit 1)', () => {
  const t = mkdtempSync(join(tmpdir(), 'pingit-'));
  try {
    mkdirSync(join(t, 'Percolator/Verify'), { recursive: true }); writeFileSync(join(t, 'Percolator/Verify/TypedCertifiedIndex.lean'), '');
    const r = spawnSync('node', [resolve(ROOT, 'deploy/check-release.mjs'), '--pin-dir', t], { encoding: 'utf8' });
    assert.equal(r.status, 1, r.stdout + r.stderr); assert.match(r.stderr, /pin:/);
    assert.equal(spawnSync('node', [resolve(ROOT, 'deploy/check-release.mjs'), '--pin-git-only'], { encoding: 'utf8' }).status, 2);
  } finally { rmSync(t, { recursive: true }); }
});
test('companions/ci/check-elf.sh CORE=1 pins the same Core hash and size as devnet-track.json (track TypedCertifiedIndex)', () => {
  const sh = readFileSync(resolve(ROOT, 'companions/ci/check-elf.sh'), 'utf8');
  const core = JSON.parse(readFileSync(resolve(ROOT, 'deploy/devnet-track.json'), 'utf8')).programs.find((p) => p.name === 'percolator');
  assert.ok(sh.includes(`echo "${core.sha256}  $O" | shasum -a 256 -c`), 'hash line');
  assert.ok(sh.includes(`= ${core.len}`), 'size check');
  assert.ok(!sh.includes('8187a207'), 'the old Toly LEAN_CODE hash is gone');
});
