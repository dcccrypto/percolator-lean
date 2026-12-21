// Compare a plan's tx counts / fees with what a LOCAL validator actually charged. Read-only RPC.
// usage: node measure.mjs --rpc URL --plan plan.json --ids ids.json --buffers buffers.json
//   buffers.json: { name: bufferPubkey }   (the buffer address stays queryable after the buffer is closed)
import { readFileSync } from 'node:fs';
import { makeRpc, b58decode, LOADER_V3, programDataAddress } from '../lib/common.mjs';
const a = process.argv.slice(2); const g = (k) => a[a.indexOf(k) + 1];
const rpc = makeRpc(g('--rpc')); const plan = JSON.parse(readFileSync(g('--plan'))); const ids = JSON.parse(readFileSync(g('--ids'))); const bufs = JSON.parse(readFileSync(g('--buffers')));
const KIND = { 0: 'initBuffer', 1: 'write', 2: 'deploy', 3: 'upgrade', 4: 'setAuthority', 5: 'close' };
const seen = new Map();
async function sigs(addr, tag = null) {
  const r = await rpc.call('getSignaturesForAddress', [addr, { limit: 1000, commitment: 'confirmed' }]);
  for (const s of r) if (!seen.has(s.signature) || tag) seen.set(s.signature, tag ?? seen.get(s.signature) ?? null);
}
const onlyBuf = a.includes('--only-buffer');
for (const q of plan.programs) { await sigs(bufs[q.name], q.name); if (!onlyBuf) { await sigs(ids[q.name]); await sigs(programDataAddress(ids[q.name])); } }
const rows = [];
for (const [sig, tag] of seen) {
  const t = await rpc.call('getTransaction', [sig, { encoding: 'json', maxSupportedTransactionVersion: 0, commitment: 'confirmed' }]);
  const keys = t.transaction.message.accountKeys; const kinds = [];
  for (const ix of t.transaction.message.instructions) {
    if (keys[ix.programIdIndex] !== LOADER_V3) { kinds.push(keys[ix.programIdIndex] === 'ComputeBudget111111111111111111111111111111' ? 'cb' : 'other:' + keys[ix.programIdIndex].slice(0, 6)); continue; }
    kinds.push(KIND[Buffer.from(b58decode(ix.data)).readUInt32LE(0)] ?? 'loader?');
  }
  const main = kinds.filter((k) => k !== 'cb').join('+');
  let offset = null, wlen = null;
  t.transaction.message.instructions.forEach((ix) => { if (keys[ix.programIdIndex] === LOADER_V3) { const d = Buffer.from(b58decode(ix.data)); if (d.readUInt32LE(0) === 1) { offset = d.readUInt32LE(4); wlen = Number(d.readBigUInt64LE(8)); } } });
  rows.push({ tag, offset, wlen, main, fee: BigInt(t.meta.fee), cu: t.meta.computeUnitsConsumed, nsig: t.transaction.signatures.length, size: JSON.stringify(t.transaction).length, slot: t.slot });
}
const by = {};
for (const r of rows) { const b = (by[r.main] ??= { n: 0, fees: new Set(), cu: new Set(), nsig: new Set() }); b.n++; b.fees.add(String(r.fee)); b.cu.add(r.cu); b.nsig.add(r.nsig); }
console.log('kind (loader ix)                     count  sigs  fee-lamports (distinct)   CU consumed (distinct)');
for (const [k, b] of Object.entries(by)) console.log(`${k.padEnd(36)} ${String(b.n).padEnd(6)} ${[...b.nsig].join(',').padEnd(5)} ${[...b.fees].join(',').padEnd(25)} ${[...b.cu].slice(0, 6).join(',')}`);
const writes = rows.filter((r) => r.main === 'write').length;
for (const q of plan.programs) { const sg = await rpc.call('getSignaturesForAddress', [bufs[q.name], { limit: 1000, commitment: 'confirmed' }]); console.log(`  ${q.name}: txs touching the buffer ${sg.length} (plan: 1 create + ${q.costs.writes} writes + 1 deploy = ${q.costs.writes + 2})`); }
const planned = plan.programs.reduce((x, q) => x + q.costs.writes, 0);
const offs = rows.filter((r) => r.main === 'write').map((r) => r.offset); const distinct = new Set(rows.filter((r) => r.main === 'write').map((r) => `${r.tag}:${r.offset}`)).size; const lens = new Set(rows.filter((r) => r.main === 'write').map((r) => r.wlen));
console.log(`\nwrite txs: distinct chunk offsets ${distinct}, duplicate (retried) writes ${offs.length - distinct}, max chunk ${Math.max(...lens)} B (plan chunk ${plan.params.chunkBytes} B)`);
console.log(`write txs: actual ${writes}, plan ${planned}`);
const total = rows.reduce((x, r) => x + r.fee, 0n);
const plannedFees = plan.programs.reduce((x, q) => x + BigInt(q.costs.feeTotal), 0n);
console.log(`sum of tx fees (all txs touching buffer/program addresses): actual ${total} lamports, plan fees ${plannedFees} lamports`);
