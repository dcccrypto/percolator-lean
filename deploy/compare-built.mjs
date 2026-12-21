#!/usr/bin/env node
// compare-built.mjs: hash-compare built ELFs against release.json (sha256 + exact byte length). No build, no network.
//   node deploy/compare-built.mjs --dir DIR [--release deploy/release.json] [--only a,b] [--stage-hints] [--emit-build-spec NAME]
// Exit 0 = all selected programs present and identical, 1 = any missing / mismatch, 2 = usage.
// --stage-hints: for each program, copy the first release.json localHints file whose sha256 matches into DIR (never overwrites a different file).
// --emit-build-spec NAME: print "kind<TAB>module|-<TAB>entry|-<TAB>script<TAB>args...<TAB>elf" (companion) or "lean-svm<TAB>module<TAB>entry<TAB>elf" for build-certified.sh.
import { copyFileSync, existsSync, mkdirSync, readFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { loadJson, releaseSet, sha256hex } from './lib/common.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));
const expand = (p) => (p.startsWith('~/') ? join(homedir(), p.slice(2)) : p);

export function compareDir(rel, dir, { only = null, read = (f) => readFileSync(f), exists = existsSync } = {}) {
  let progs = releaseSet(rel);
  if (only) progs = progs.filter((p) => only.includes(p.name));
  return progs.map((p) => {
    const f = join(dir, p.elf);
    if (!exists(f)) return { name: p.name, file: f, status: 'MISSING', want: p.sha256, wantLen: p.len };
    const b = read(f);
    const h = sha256hex(b);
    const ok = h === p.sha256 && b.length === p.len;
    return { name: p.name, file: f, status: ok ? 'OK' : 'MISMATCH', got: h, gotLen: b.length, want: p.sha256, wantLen: p.len };
  });
}
export function renderTable(rows) {
  const L = ['program              status    sha256(want)  sha256(got)   len(want)  len(got)'];
  for (const r of rows) L.push(`${r.name.padEnd(20)} ${r.status.padEnd(9)} ${r.want.slice(0, 12)}  ${(r.got ?? '-').slice(0, 12).padEnd(12)}  ${String(r.wantLen).padEnd(9)}  ${r.gotLen ?? '-'}`);
  return L.join('\n');
}

function main(argv) {
  const o = { release: resolve(HERE, 'release.json'), dir: null, only: null, stage: false, spec: null };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const v = () => { if (i + 1 >= argv.length) { console.error(`missing value for ${a}`); process.exit(2); } return argv[++i]; };
    if (a === '--dir') o.dir = resolve(v()); else if (a === '--release') o.release = resolve(v());
    else if (a === '--only') o.only = v().split(',').filter(Boolean); else if (a === '--stage-hints') o.stage = true;
    else if (a === '--emit-build-spec') o.spec = v(); else { console.error(`unknown argument ${a}`); process.exit(2); }
  }
  const rel = loadJson(o.release);
  if (o.spec) {
    const p = rel.programs.find((x) => x.name === o.spec);
    if (!p) { console.error(`no program ${o.spec}`); process.exit(2); }
    const s = p.source;
    const cols = s.kind === 'lean-svm' ? ['lean-svm', s.module, s.entrypoint, p.elf] : ['companion', '-', '-', ...s.build, p.elf];
    console.log(cols.join('\t'));
    return;
  }
  if (!o.dir) { console.error('usage: compare-built.mjs --dir DIR [--only a,b] [--stage-hints]'); process.exit(2); }
  if (o.stage) {
    mkdirSync(o.dir, { recursive: true });
    for (const p of releaseSet(rel).filter((x) => !o.only || o.only.includes(x.name))) {
      const dst = join(o.dir, p.elf);
      if (existsSync(dst)) continue;
      const hit = (p.localHints ?? []).map(expand).find((f) => existsSync(f) && sha256hex(readFileSync(f)) === p.sha256);
      if (hit) { copyFileSync(hit, dst); console.log(`staged ${p.name} from ${hit}`); } else console.log(`no matching local hint for ${p.name}`);
    }
  }
  const rows = compareDir(rel, o.dir, { only: o.only });
  console.log(renderTable(rows));
  const bad = rows.filter((r) => r.status !== 'OK').length;
  console.log(`\ncompare-built: ${rows.length - bad}/${rows.length} identical to the certified ELF`);
  process.exit(bad ? 1 : 0);
}
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main(process.argv.slice(2));
