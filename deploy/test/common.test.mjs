import test from 'node:test';
import assert from 'node:assert/strict';
import * as C from '../lib/common.mjs';

test('rent math: historic 6960/byte, devnet 2575/byte (values read from devnet 21 Dec 2026)', () => {
  assert.equal(C.rentExempt(0), 128n * 6960n);
  assert.equal(C.rentExempt(100), 228n * 6960n);
  assert.equal(C.LAMPORTS_PER_BYTE, 6960n);
  assert.equal(C.rentExempt(0, C.RENT_DEVNET_21DEC2026), 329600n); // getMinimumBalanceForRentExemption(0) on devnet
  assert.equal(C.rentExempt(75933, C.RENT_DEVNET_21DEC2026), 195857075n); // launcher programdata, held on devnet
  assert.equal(C.rentExempt(36, C.RENT_DEVNET_21DEC2026), 422300n); // program account held on devnet
  assert.equal(C.rentExempt(10, { lamportsPerByteYear: 3n, exemptionThreshold: 0.5 }), 207n); // floor(138*3*0.5)
});
test('account sizes', () => {
  assert.equal(C.bufferAccountLen(1000), 1037);
  assert.equal(C.programDataAccountLen(1000), 1045);
  assert.equal(C.PROGRAM_ACCT_LEN, 36);
});
test('write chunk size mirrors the CLI (1012 plain, 960 with a priority fee = the measured CLI value)', () => {
  assert.equal(C.writeChunkSize(), 1012);
  assert.equal(C.writeChunkSize({ priority: true }), 960);
  assert.equal(C.writeChunkSize({ separateBufferAuthority: true }), 1232 - (1 + 128) - (3 + 1 + 4 * 32 + 32 + 22) - 1);
  assert.ok(C.writeChunkSize({ priority: true, separateBufferAuthority: true }) < C.writeChunkSize({ priority: true }));
  assert.ok(C.writeChunkSize({ priority: true }) < C.writeChunkSize());
});
test('write tx count: ceiling division, boundaries, bad input', () => {
  assert.equal(C.writeTxCount(1, 1012), 1);
  assert.equal(C.writeTxCount(1012, 1012), 1);
  assert.equal(C.writeTxCount(1013, 1012), 2);
  assert.equal(C.writeTxCount(15664, 1012), 16);
  assert.equal(C.writeTxCount(113664, 960), 119);
  assert.equal(C.writeTxCount(75888, 960), 80); // launcher: matches the 80 writes seen on the local validator
  assert.throws(() => C.writeTxCount(0, 1012));
  assert.throws(() => C.writeTxCount(10, 0));
});
test('base58 round trip and PDA derivation vs known devnet programdata addresses', () => {
  const id = 'H6i59rTwGHj4sSWnSar18K79X2ag5xhD5o6Q9X2sS7bN';
  assert.equal(C.b58encode(C.b58decode(id)), id);
  assert.equal(C.b58decode('11111111111111111111111111111111').length, 32);
  assert.equal(C.programDataAddress(id), 'Ba7EUkHgW35kj3T2E8FWFJqk978hwEdTBgU1sE468HEW');
  assert.equal(C.programDataAddress('ELSn3t5badMariYPY9TLsKzTtEiu65EyvhCBxZNAyeDT'), '7v4SBkhvw7todTKBHkKDTyT6s54B24n5Fjj5Efua76dz');
  assert.throws(() => C.b58decode('0OIl'));
});
test('authority policy parsing', () => {
  assert.deepEqual(C.parseAuthority('burn'), { kind: 'burn', target: null });
  assert.deepEqual(C.parseAuthority('squads:UNSET'), { kind: 'squads', target: 'UNSET' });
  assert.deepEqual(C.parseAuthority('keep:abc'), { kind: 'keep', target: 'abc' });
  assert.equal(C.parseAuthority('UNSET').kind, 'unset');
  for (const bad of ['', 'Burn', 'squads', 'squads:', 'multisig:x', null]) assert.throws(() => C.parseAuthority(bad), /bad authority/);
});
test('program / programdata state parsing', () => {
  const pd = Buffer.alloc(45 + 4); pd.writeUInt32LE(3, 0); pd.writeBigUInt64LE(9n, 4); pd[12] = 0;
  const r = C.parseProgramData(pd); assert.equal(r.ok, true); assert.equal(r.authority, null); assert.equal(r.elf.length, 4);
  pd[12] = 2; assert.equal(C.parseProgramData(pd).ok, false);
  assert.equal(C.parseProgramData(Buffer.alloc(10)).ok, false);
  assert.equal(C.parseProgramAccount(Buffer.alloc(3)).ok, false);
});
test('rpc client retries and surfaces errors (mock fetch)', async () => {
  let n = 0;
  const fetchImpl = async () => { n++; if (n < 3) return { ok: false, status: 429 }; return { ok: true, json: async () => ({ result: { context: { slot: 5 }, value: null } }) }; };
  const rpc = C.makeRpc('http://x', { fetchImpl, retries: 3, backoffMs: 0, sleep: async () => {} });
  const r = await rpc.getAccount('11111111111111111111111111111111'); assert.equal(r.account, null); assert.equal(n, 3);
  const bad = C.makeRpc('http://x', { fetchImpl: async () => ({ ok: true, json: async () => ({ error: { message: 'boom' } }) }), retries: 0, sleep: async () => {} });
  await assert.rejects(bad.call('getHealth'), /boom/);
});

test('makeRpc sends the requested commitment on every account read (finalized default) and the rent reads', async () => {
  const calls = [];
  const fetchImpl = async (url, init) => { const j = JSON.parse(init.body); calls.push(j); return { ok: true, json: async () => ({ result: j.method === 'getAccountInfo' ? { context: { slot: 5 }, value: null } : 7 }) }; };
  const rpc = C.makeRpc('http://127.0.0.1:1', { fetchImpl, retries: 0 });
  await rpc.getAccount('A'); await rpc.getAccount('B', 'confirmed'); await rpc.getMinRent(10, 'confirmed');
  assert.deepEqual(calls.map((c) => c.params.at(-1).commitment), ['finalized', 'confirmed', 'confirmed']);
  assert.ok(calls.slice(0, 2).every((c) => c.params.at(-1).encoding === 'base64'));
});
test('isLoopbackUrl', () => {
  for (const u of ['http://127.0.0.1:8899', 'http://localhost', 'https://LOCALHOST:1', 'http://[::1]:8899', 'http://127.0.0.2']) assert.equal(C.isLoopbackUrl(u), true, u);
  for (const u of ['http://127.0.0.1.evil.com', 'http://localhost.evil.com', 'https://api.mainnet-beta.solana.com', 'http://0.0.0.0:8899', 'http://10.0.0.1', '127.0.0.1:8899', '', 'http://[::2]']) assert.equal(C.isLoopbackUrl(u), false, u);
});
