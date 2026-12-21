import test from 'node:test';
import assert from 'node:assert/strict';
import { resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { readFileSync } from 'node:fs';
import { checkRelease, parseHashFile, parseLeanIndex } from '../check-release.mjs';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..', '..');
const H1 = 'a'.repeat(64), H2 = 'b'.repeat(64);
const prog = (o = {}) => ({ name: 'alpha', role: 'addon', inReleaseSet: true, sha256: H1, len: 100, devnetId: 'H6i59rTwGHj4sSWnSar18K79X2ag5xhD5o6Q9X2sS7bN', hashFile: 'ci/a.txt', hashFileEntry: 'build/alpha.so', authority: { policy: 'UNSET', timelockHours: null }, recommendedAuthority: { policy: 'squads:UNSET', timelockHours: 72 }, maxLenFactor: 1, ...o });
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
test('REAL release.json agrees with the repo hash files (the CI gate)', () => {
  const r = JSON.parse(readFileSync(resolve(ROOT, 'deploy/release.json'), 'utf8'));
  assert.deepEqual(checkRelease(r, { root: ROOT }), []);
  assert.equal(r.programs.filter((p) => p.inReleaseSet).length, 14);
});
test('REAL release.json: flipping one hash nibble is caught', () => {
  const r = JSON.parse(readFileSync(resolve(ROOT, 'deploy/release.json'), 'utf8'));
  r.programs[7].sha256 = (r.programs[7].sha256[0] === '0' ? '1' : '0') + r.programs[7].sha256.slice(1);
  assert.match(checkRelease(r, { root: ROOT }).join(), /HASH DRIFT/);
});
