import { LOADER_V3, b58decode, programDataAddress, sha256hex } from '../lib/common.mjs';

export const ID_A = 'H6i59rTwGHj4sSWnSar18K79X2ag5xhD5o6Q9X2sS7bN'; // arbitrary valid keys (public devnet ids)
export const ID_B = '4DYXnrWiFhCf6Xj85yf94HHXZMc5TxEFbdvGJLLnrtfH';
export const AUTH = 'D7nJbvUtW5hpWkUHY2qf4Xb69WLG72bUkoNjparfeYMm';
export const VAULT = 'Dz4QBmPYAJ3bzF6cXoDrYWobGU8Bp8cbUKTkTbuZcJFL';
export const OTHER = '9WMBu7CpDBv6bAnDjzJPH6p5kEiQTgqffZfDUcrpkuDC';

export const fakeElf = (n, seed = 1) => Buffer.from(Array.from({ length: n }, (_, i) => (i * 31 + seed) & 0xff));

export function programAccountData(programId) {
  const b = Buffer.alloc(36);
  b.writeUInt32LE(2, 0);
  Buffer.from(b58decode(programDataAddress(programId))).copy(b, 4);
  return b;
}
export function programDataData({ slot = 100n, authority = AUTH, elf, tail = 0, tailByte = 0 }) {
  const h = Buffer.alloc(45);
  h.writeUInt32LE(3, 0); h.writeBigUInt64LE(slot, 4);
  if (authority) { h[12] = 1; Buffer.from(b58decode(authority)).copy(h, 13); }
  return Buffer.concat([h, elf, Buffer.alloc(tail, tailByte)]);
}
/** A context-slot source that moves forward on every call (an honest node polled every few seconds). */
export const ticker = (start = 1000, step = 10) => { let s = start - step; return () => (s += step); };
/** In-memory "RPC": addr -> account; getAccount mirrors makeRpc().getAccount. slot: a number, or a function called once per getAccount. */
export function mockRpc(store, slot = 1234) {
  return { async getAccount(addr) { const a = store.get(addr); return { slot: typeof slot === 'function' ? slot() : slot, account: a ?? null }; } };
}
/** Install a healthy deployment of release program p at programId. opts mutate it. */
export function deploy(store, p, programId, elf, o = {}) {
  store.set(programId, { owner: o.programOwner ?? LOADER_V3, executable: o.executable ?? true, lamports: 1n, data: o.programData ?? programAccountData(programId) });
  store.set(programDataAddress(programId), { owner: o.pdOwner ?? LOADER_V3, executable: false, lamports: 1n, data: programDataData({ elf, authority: o.authority === undefined ? AUTH : o.authority, tail: o.tail ?? 0, tailByte: o.tailByte ?? 0 }) });
}
export function fixtureRelease(elfs) {
  const mk = (name, role, elf, id, extra = {}) => ({ name, role, inReleaseSet: true, elf: name + '.so', sha256: sha256hex(elf), len: elf.length, devnetId: id, hashFile: `ci/${name}.txt`, hashFileEntry: `build/${name}.so`, authority: { policy: 'UNSET', timelockHours: null }, recommendedAuthority: { policy: 'squads:UNSET', timelockHours: 72 }, maxLenFactor: 1, source: {}, ...extra });
  return { schema: 'percolator-lean-release/1', loader: LOADER_V3, programs: [mk('alpha', 'core', elfs[0], ID_A), mk('beta', 'addon', elfs[1], ID_B)] };
}

// ---------- mock JSON-RPC server (CLI tests) ----------
import { createServer } from 'node:http';
import { spawn } from 'node:child_process';
import { join } from 'node:path';
/**
 * Mock JSON-RPC over HTTP on 127.0.0.1. store: addr -> account. Answers getAccountInfo (records the commitment of every call in
 * `seen`) and getGenesisHash. Close it in a finally block: an open server keeps the test process alive.
 */
export async function mockServer(store, { genesis = '7'.repeat(43), slot = 1234, noSlot = false, failAfter = Infinity, hangAfter = Infinity } = {}) {
  // noSlot: answers without context.slot; after `failAfter` getAccountInfo calls: HTTP 500; after `hangAfter`: never answers
  const seen = [];
  const srv = createServer((req, res) => {
    let body = ''; req.on('data', (c) => (body += c)).on('end', () => {
      const j = JSON.parse(body);
      res.setHeader('content-type', 'application/json');
      if (j.method === 'getGenesisHash') return res.end(JSON.stringify({ jsonrpc: '2.0', id: j.id, result: genesis }));
      const a = store.get(j.params[0]);
      seen.push(j.params[1]?.commitment);
      if (seen.length > hangAfter) return;
      if (seen.length > failAfter) { res.statusCode = 500; return res.end('{}'); }
      res.end(JSON.stringify({ jsonrpc: '2.0', id: j.id, result: { context: noSlot ? {} : { slot }, value: a ? { owner: a.owner, executable: a.executable, lamports: Number(a.lamports), data: [a.data.toString('base64'), 'base64'] } : null } }));
    });
  });
  await new Promise((r) => srv.listen(0, '127.0.0.1', r));
  return { srv, seen, genesis, url: `http://127.0.0.1:${srv.address().port}`, close: () => new Promise((r) => srv.close(r)) };
}
/** Run `node <script> args` without blocking the event loop (the mock server lives in this process). */
export const runAsync = (dir, script, args) => new Promise((res) => { const c = spawn('node', [join(dir, script), ...args]); let o = ''; c.stdout.on('data', (d) => (o += d)); c.stderr.on('data', (d) => (o += d)); c.on('close', (code) => res({ status: code, out: o })); });
