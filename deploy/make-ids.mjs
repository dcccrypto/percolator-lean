#!/usr/bin/env node
// make-ids.mjs: write ids.json (name -> program id) from program keypair files via `solana-keygen pubkey` (public keys only).
//   node deploy/make-ids.mjs --out ids.json name=/path/to/program-keypair.json ...
import { execFileSync } from 'node:child_process';
import { writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { isPubkey } from './lib/common.mjs';

const argv = process.argv.slice(2);
let out = null; const pairs = [];
for (let i = 0; i < argv.length; i++) { if (argv[i] === '--out') out = argv[++i]; else pairs.push(argv[i]); }
if (!out || pairs.length === 0) { console.error('usage: make-ids.mjs --out ids.json name=keypair-file ...'); process.exit(2); }
const ids = {};
for (const p of pairs) {
  const i = p.indexOf('='); if (i < 1) { console.error(`bad pair ${p}`); process.exit(2); }
  const name = p.slice(0, i), file = p.slice(i + 1);
  const pub = execFileSync('solana-keygen', ['pubkey', file], { encoding: 'utf8' }).trim();
  if (!isPubkey(pub)) { console.error(`solana-keygen pubkey ${name}: not a key`); process.exit(2); }
  if (Object.values(ids).includes(pub)) { console.error(`duplicate program id for ${name}`); process.exit(1); }
  ids[name] = pub;
}
writeFileSync(resolve(out), JSON.stringify(ids, null, 1) + '\n');
console.log(`wrote ${resolve(out)} (${Object.keys(ids).length} ids)`);
