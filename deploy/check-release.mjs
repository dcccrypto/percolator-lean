#!/usr/bin/env node
// check-release.mjs: refuse a release.json that has drifted from the repo's certified hash files.
//   node deploy/check-release.mjs [--release deploy/release.json] [--root REPO_ROOT]
//        [--stack-manifest FILE] [--pin-dir PERCOLATOR_LEAN_TREE [--pin-git-only]] [--allow-wallet-squads-target]
// --pin-dir also requires the tree's git HEAD to start with release.json coreRev and the tree to be clean (no edits, no untracked files);
// --pin-git-only checks only that (build-certified.sh uses it before a rebuild).
// Exit 0 = consistent, 1 = findings, 2 = usage / unreadable input. Zero dependencies.
import { existsSync, readdirSync, readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { isMain, isHex64, isPubkey, loadJson, AUTHORITY_RE, ELF_NAME_RE, parseAuthority, b58decode, isOnCurve } from './lib/common.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));

/** Parse a hash file ("<sha256>  [size]  <file> [entry]" per line; # comments) into rows. */
export function parseHashFile(text) {
  const rows = [];
  for (const raw of text.split('\n')) {
    const line = raw.trim();
    if (!line || line.startsWith('#')) continue;
    const t = line.split(/\s+/);
    rows.push({ sha256: t[0], size: /^\d+$/.test(t[1] ?? '') ? Number(t[1]) : null, tokens: t.slice(1) });
  }
  return rows;
}

/** sha256 -> byte length of every ELF committed for the scenario harness: the real file, so a wrong `len` in release.json is caught whatever the hash files carry. */
export function committedElfLens(root, dir = resolve(root, 'companions/tools/scenario-harness/elfs')) {
  const out = new Map();
  if (existsSync(dir)) for (const f of readdirSync(dir).filter((x) => x.endsWith('.so'))) { const b = readFileSync(resolve(dir, f)); out.set(createHash('sha256').update(b).digest('hex'), b.length); }
  return out;
}
/** sha256 -> length from deploy/elf-lengths.txt (ELFs that are not committed here and whose hash file has no size). */
export function sidecarLens(root) {
  const f = resolve(root, 'deploy/elf-lengths.txt');
  return new Map(existsSync(f) ? parseHashFile(readFileSync(f, 'utf8')).filter((r) => r.size != null).map((r) => [r.sha256, r.size]) : []);
}
/** The two length tables checkRelease needs, read from the repo at `root`. */
export function repoLens(root) { return { elfLens: committedElfLens(root), lenTable: sidecarLens(root) }; }

/** Parse the Lean TypedCertifiedIndex (size, digest, elf file, entry) for cross-checking Core. */
export function parseLeanIndex(text) {
  const grab = (fn) => {
    const m = text.match(new RegExp(`def CertifiedTarget\\.${fn} : CertifiedTarget → [A-Za-z]+\\n([\\s\\S]*?)\\n\\n`));
    if (!m) throw new Error(`TypedCertifiedIndex: def ${fn} not found`);
    const out = new Map();
    for (const l of m[1].split('\n')) {
      const mm = l.match(/\|\s*\.(\w+)\s*=>\s*("?)([^"\s]+)\2/);
      if (mm) out.set(mm[1], mm[3]);
    }
    return out;
  };
  const sizes = grab('expectedSize'), digests = grab('expectedDigest'), files = grab('elfFile'), entries = grab('entry');
  const rows = [];
  for (const [k, sha] of digests) rows.push({ sha256: sha, size: Number(sizes.get(k)), file: files.get(k), entry: entries.get(k) });
  return rows;
}

/** git state of the Core pin checkout: { head, dirty } or { error }. `git` is injectable for tests. */
export function pinGitState(dir, git = (args) => spawnSync('git', ['-C', dir, ...args], { encoding: 'utf8' })) {
  const h = git(['rev-parse', 'HEAD']);
  if (h.status !== 0) return { error: `git rev-parse HEAD failed in ${dir}: ${(h.stderr ?? '').trim() || 'not a git checkout'}` };
  const st = git(['status', '--porcelain']);
  if (st.status !== 0) return { error: `git status failed in ${dir}` };
  return { head: h.stdout.trim(), dirty: st.stdout.trim().length > 0 };
}
/** The pin must be exactly release.json coreRev and untouched, or its TypedCertifiedIndex says nothing about that rev. */
export function checkPinGit(rel, pinGit) {
  const errs = [];
  if (!pinGit) return ['pin git state not supplied'];
  if (pinGit.error) return [`pin: ${pinGit.error}`];
  if (typeof rel.coreRev !== 'string' || !/^[0-9a-f]{7,40}$/.test(rel.coreRev)) errs.push(`release.json coreRev ${JSON.stringify(rel.coreRev)} is not a 7..40 char hex git rev`);
  else if (!pinGit.head.startsWith(rel.coreRev)) errs.push(`PIN REV: pin HEAD ${pinGit.head} is not release.json coreRev ${rel.coreRev}`);
  if (pinGit.dirty) errs.push('PIN DIRTY: the pin checkout has modified or untracked files; use a clean checkout of coreRev');
  return errs;
}

export function checkRelease(rel, { root, elfLens = null, lenTable = null, stackManifest = null, pinIndexText = null, pinGit = null, allowWalletSquads = false, readFile = (p) => readFileSync(p, 'utf8'), exists = existsSync } = {}) {
  const errs = [];
  const E = (m) => errs.push(m);
  if (rel?.schema !== 'percolator-lean-release/1') E(`schema is ${JSON.stringify(rel?.schema)}, want percolator-lean-release/1`);
  if (!Array.isArray(rel?.programs) || rel.programs.length === 0) { E('programs[] missing or empty'); return errs; }
  const names = new Set(), ids = new Set(), shas = new Map();
  const hashCache = new Map();
  for (const p of rel.programs) {
    const w = `program ${p.name ?? '(unnamed)'}`;
    if (typeof p.name !== 'string' || !/^[a-z0-9_]+$/.test(p.name)) E(`${w}: bad name`);
    if (names.has(p.name)) E(`${w}: duplicate name`);
    names.add(p.name);
    if (p.role !== 'core' && p.role !== 'addon') E(`${w}: role must be core|addon`);
    if (typeof p.elf !== 'string' || !ELF_NAME_RE.test(p.elf)) E(`${w}: elf ${JSON.stringify(p.elf)} is not a plain file name (letters, digits, _ . -, ending .so): it is used unquoted in shell commands`);
    if (typeof p.inReleaseSet !== 'boolean') E(`${w}: inReleaseSet must be boolean`);
    if (!isHex64(p.sha256)) E(`${w}: sha256 is not 64 lowercase hex`);
    if (!Number.isInteger(p.len) || p.len <= 0) E(`${w}: len must be a positive integer`);
    if (p.devnetId != null) {
      if (!isPubkey(p.devnetId)) E(`${w}: devnetId is not a base58 32-byte key`);
      if (ids.has(p.devnetId)) E(`${w}: duplicate devnetId ${p.devnetId}`);
      ids.add(p.devnetId);
    }
    if (!(typeof p.maxLenFactor === 'number' && p.maxLenFactor >= 1) && p.maxLen == null) E(`${w}: need maxLenFactor >= 1 or maxLen`);
    if (p.maxLen != null && (!Number.isInteger(p.maxLen) || p.maxLen < p.len)) E(`${w}: maxLen must be an integer >= len`);
    for (const key of ['authority', 'recommendedAuthority']) {
      const a = p[key];
      if (!a || typeof a.policy !== 'string' || !AUTHORITY_RE.test(a.policy)) { E(`${w}: ${key}.policy invalid`); continue; }
      if (!(a.timelockHours === null || (Number.isInteger(a.timelockHours) && a.timelockHours >= 0))) E(`${w}: ${key}.timelockHours must be null or a non-negative integer`);
      const pa = parseAuthority(a.policy);
      if ((pa.kind === 'squads' || pa.kind === 'keep') && !pa.target) E(`${w}: ${key}.policy has an empty target`);
      if (pa.kind === 'squads' && pa.target !== 'UNSET' && !isPubkey(pa.target)) E(`${w}: ${key}.policy vault ${pa.target} is not a base58 key and not UNSET`);
      if (!allowWalletSquads && pa.kind === 'squads' && pa.target !== 'UNSET' && isPubkey(pa.target) && isOnCurve(b58decode(pa.target))) E(`${w}: ${key}.policy vault ${pa.target} is on the ed25519 curve: a Squads vault is a PDA (off-curve), this looks like a wallet address`);
      if (pa.kind === 'keep' && pa.target !== 'UNSET' && !isPubkey(pa.target)) E(`${w}: ${key}.policy key ${pa.target} is not a base58 key and not UNSET`);
    }
    if (p.inReleaseSet && isHex64(p.sha256)) {
      if (shas.has(p.sha256)) E(`${w}: same sha256 as ${shas.get(p.sha256)} (two programs, one ELF)`);
      shas.set(p.sha256, p.name);
    }
    // hash file cross-check
    if (typeof p.hashFile !== 'string' || typeof p.hashFileEntry !== 'string') { E(`${w}: hashFile / hashFileEntry missing`); continue; }
    const hf = resolve(root, p.hashFile);
    if (!exists(hf)) { E(`${w}: hash file ${p.hashFile} does not exist`); continue; }
    if (!hashCache.has(hf)) hashCache.set(hf, parseHashFile(readFile(hf)));
    const rows = hashCache.get(hf).filter((r) => r.tokens.some((t) => t === p.hashFileEntry || t.endsWith('/' + p.hashFileEntry)));
    if (rows.length === 0) { E(`${w}: ${p.hashFile} has no entry ${p.hashFileEntry}`); continue; }
    if (rows.length > 1) E(`${w}: ${p.hashFile} has ${rows.length} entries for ${p.hashFileEntry}`);
    const row = rows[0];
    if (row.sha256 !== p.sha256) E(`${w}: HASH DRIFT release.json ${p.sha256} != ${p.hashFile} ${row.sha256}`);
    // the length: every program needs at least one independent source, and every source must agree with release.json
    const lens = [];
    if (elfLens?.has(p.sha256)) lens.push(['the committed ELF', elfLens.get(p.sha256)]);
    if (row.size != null) lens.push([p.hashFile, row.size]);
    if (lenTable?.has(p.sha256)) lens.push(['deploy/elf-lengths.txt', lenTable.get(p.sha256)]);
    if (lens.length === 0) E(`${w}: LEN MISSING release.json ${p.len} has nothing to compare with (no committed ELF with this sha256, no size in ${p.hashFile}, no row in deploy/elf-lengths.txt)`);
    for (const [src, n] of lens) if (n !== p.len) E(`${w}: LEN DRIFT release.json ${p.len} != ${src} ${n}`);
  }
  if (stackManifest) {
    for (const p of rel.programs) {
      const m = stackManifest.programs?.[p.name];
      if (!m) continue;
      if (m.sha256 !== p.sha256) E(`program ${p.name}: devnet manifest sha256 ${m.sha256} != release.json ${p.sha256}`);
      if (m.len !== p.len) E(`program ${p.name}: devnet manifest len ${m.len} != release.json ${p.len}`);
      if (p.devnetId && m.id !== p.devnetId) E(`program ${p.name}: devnet manifest id ${m.id} != release.json devnetId ${p.devnetId}`);
    }
  }
  if (pinIndexText || pinGit) for (const e of checkPinGit(rel, pinGit)) E(e);
  if (pinIndexText) {
    let idx;
    try { idx = parseLeanIndex(pinIndexText); } catch (e) { E(`pin index: ${e.message}`); idx = []; }
    for (const p of rel.programs.filter((x) => x.role === 'core')) {
      const r = idx.find((x) => x.file === p.hashFileEntry);
      if (!r) { E(`program ${p.name}: ${p.hashFileEntry} not in the pin's TypedCertifiedIndex`); continue; }
      if (r.sha256 !== p.sha256) E(`program ${p.name}: PIN DRIFT release.json ${p.sha256} != TypedCertifiedIndex ${r.sha256}`);
      if (r.size !== p.len) E(`program ${p.name}: PIN LEN DRIFT release.json ${p.len} != TypedCertifiedIndex ${r.size}`);
    }
    // the repo snapshot file itself must equal the pin index for every row it lists
    for (const p of rel.programs.filter((x) => x.role === 'core')) {
      const hf = resolve(root, p.hashFile);
      if (!exists(hf)) continue;
      const row = parseHashFile(readFile(hf)).find((r) => r.tokens.includes(p.hashFileEntry));
      const r = idx.find((x) => x.file === p.hashFileEntry);
      if (row && r && (row.sha256 !== r.sha256 || row.size !== r.size || !row.tokens.includes(r.entry))) E(`program ${p.name}: snapshot ${p.hashFile} differs from the pin's TypedCertifiedIndex`);
    }
  }
  return errs;
}

function main(argv) {
  const opt = { release: resolve(HERE, 'release.json'), root: resolve(HERE, '..') };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const v = () => { if (i + 1 >= argv.length) { console.error(`missing value for ${a}`); process.exit(2); } return argv[++i]; };
    if (a === '--release') opt.release = resolve(v());
    else if (a === '--root') opt.root = resolve(v());
    else if (a === '--stack-manifest') opt.stack = resolve(v());
    else if (a === '--pin-dir') opt.pin = resolve(v());
    else if (a === '--pin-git-only') opt.pinGitOnly = true;
    else if (a === '--allow-wallet-squads-target') opt.allowWallet = true; // REHEARSAL ONLY: the local stand-in vault is a wallet
    else { console.error(`unknown argument ${a}`); process.exit(2); }
  }
  let rel, stack = null, pinText = null, pinGit = null;
  if (opt.pinGitOnly && !opt.pin) { console.error('--pin-git-only needs --pin-dir'); process.exit(2); }
  try {
    rel = loadJson(opt.release);
    if (opt.stack) stack = loadJson(opt.stack);
    if (opt.pin) pinGit = pinGitState(opt.pin);
    if (opt.pin && !opt.pinGitOnly) pinText = readFileSync(resolve(opt.pin, 'Percolator/Verify/TypedCertifiedIndex.lean'), 'utf8');
  } catch (e) { console.error(e.message); process.exit(2); }
  if (opt.pinGitOnly) {
    const pe = checkPinGit(rel, pinGit);
    if (pe.length) { console.error(`check-release: pin: ${pe.length} finding(s)`); for (const e of pe) console.error(`  FAIL ${e}`); process.exit(1); }
    console.log(`check-release: pin OK (HEAD ${pinGit.head.slice(0, 12)} is coreRev ${rel.coreRev}, tree clean)`);
    return;
  }
  const errs = checkRelease(rel, { root: opt.root, ...repoLens(opt.root), stackManifest: stack, pinIndexText: pinText, pinGit, allowWalletSquads: !!opt.allowWallet });
  if (errs.length) { console.error(`check-release: ${errs.length} finding(s)`); for (const e of errs) console.error(`  FAIL ${e}`); process.exit(1); }
  const n = rel.programs.length, r = rel.programs.filter((p) => p.inReleaseSet).length;
  console.log(`check-release: OK (${n} programs, ${r} in release set; hash files${stack ? ', devnet manifest' : ''}${pinText ? `, pin index, pin HEAD ${pinGit.head.slice(0, 12)} clean = coreRev ${rel.coreRev}` : ''} agree)`);
}
if (isMain(import.meta.url)) main(process.argv.slice(2));
