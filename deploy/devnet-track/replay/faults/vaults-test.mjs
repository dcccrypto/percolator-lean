// vaults-test.mjs VAULT_MIGRATE.mjs SNAP.json VAULTS.txt : the read-only decisions of the vault script, on the devnet accounts behind a fake RPC
import http from 'node:http'; import fs from 'node:fs'; import { spawn } from 'node:child_process';
const [script, snap, vaults] = process.argv.slice(2); const S = JSON.parse(fs.readFileSync(snap)).accounts;
const PV = Object.values(S).find(x => x.program === 'percolator_vault').owner, AMM = 'ETWjNLCCfc6XNJYHrdbRwZ1Ds43tMdTseA5GkRfbHJjf';
const base = Object.entries(S).filter(([, x]) => x.program === 'percolator_vault').map(([k, x]) => [k, Buffer.from(x.data, 'base64')]);
const isV = d => d.length === 304 && d.subarray(0, 4).toString() === 'PVLT';
const at = (n, use = []) => base.map(([k, d]) => { if (!isV(d)) return [k, d]; const b = Buffer.alloc(n); d.copy(b); if (use.includes(k)) b[304] = 1; return [k, b]; });
const V = base.filter(([, d]) => isV(d)); const other = (n, u) => { const b = Buffer.alloc(n); V[0][1].copy(b); b.fill(7, 72, 104); if (u) b[304] = 1; return ['11111111111111111111111111111112', b]; };
const ctx = (pfl, slot) => { const b = Buffer.alloc(400); pfl.copy(b, 40); b.writeBigUInt64LE(slot, 320); return ['11111111111111111111111111111113', b]; }; const pfl0 = V[0][1].subarray(72, 104);
const cases = [ // name, args, vault accounts, matcher accounts, env, exit code
  ['old sizes confirmed', ['expect', PV, '304'], at(304), [], {}, 0], ['old size asked, new found', ['expect', PV, '304'], at(320), [], {}, 1], ['new sizes confirmed', ['expect', PV, '320'], at(320), [], {}, 0],
  ['empty list from the node', ['expect', PV, '320'], [], [], {}, 4], ['empty list on grow', ['grow', PV], [], [], {}, 4], ['one of ours is missing', ['expect', PV, '320'], at(320).filter(([k]) => k !== V[3][0]), [], {}, 4],
  ['a stranger vault with the wrong size', ['expect', PV, '320'], [...at(320), other(304)], [], {}, 1], ['nothing in use', ['can-shrink', PV], at(320), [], {}, 0],
  ['ours in use', ['can-shrink', PV], at(320, [V[2][0]]), [], {}, 3], ['ours in use, override set', ['can-shrink', PV], at(320, [V[2][0]]), [], { LEAVE_USED: 'yes' }, 3],
  ['a stranger in use', ['can-shrink', PV], [...at(320), other(320, 1)], [], {}, 3], ['a stranger in use, override set', ['can-shrink', PV], [...at(320), other(320, 1)], [], { LEAVE_USED: 'yes' }, 0],
  ['after a rollback that left a stranger', ['expect', PV, '304'], [...at(304), other(320, 1)], [], { LEAVE_USED: 'yes' }, 0], ['the override does not hide an unused vault', ['expect', PV, '304'], [...at(304), other(320, 0)], [], { LEAVE_USED: 'yes' }, 1],
  ['no exit running', ['armed', PV, AMM], at(304), [ctx(pfl0, 0n)], {}, 0], ['exit running in ours', ['armed', PV, AMM], at(304), [ctx(pfl0, 9n)], {}, 5], ['exit running in a stranger vault', ['armed', PV, AMM], [...at(304), other(304)], [ctx(Buffer.alloc(32, 7), 9n)], {}, 0],
];
const run = async ([name, args, pv, amm, env, want]) => { const srv = http.createServer((q, r) => { let b = ''; q.on('data', x => b += x); q.on('end', () => { const j = JSON.parse(b); const l = j.params?.[0] === AMM ? amm : pv;
    r.setHeader('content-type', 'application/json'); r.end(JSON.stringify({ jsonrpc: '2.0', id: j.id, result: l.map(([k, d]) => ({ pubkey: k, account: { data: [d.toString('base64'), 'base64'], executable: false, lamports: 1, owner: PV, rentEpoch: 0, space: d.length } })) })); }); });
  await new Promise(r => srv.listen(0, '127.0.0.1', r)); const p = spawn(process.execPath, [script, ...args], { env: { ...process.env, VAULTS: vaults, KEY: '/nonexistent', RPC_URL: `http://127.0.0.1:${srv.address().port}`, ...env } });
  let o = ''; p.stdout.on('data', x => o += x); p.stderr.on('data', x => o += x); const rc = await new Promise(r => p.on('close', r)); srv.close(); return `${rc === want ? 'PASS' : 'FAIL'} ${name}: rc ${rc} (${o.trim().split('\n').pop().slice(0, 110)})`; };
const out = await Promise.all(cases.map(run)); console.log(out.join('\n')); const f = out.filter(x => x.startsWith('FAIL')).length; console.log(`vault script: ${out.length} cases, ${f} failed`); process.exit(f ? 1 : 0);
