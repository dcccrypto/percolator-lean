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
/** In-memory "RPC": addr -> account; getAccount mirrors makeRpc().getAccount. */
export function mockRpc(store, slot = 1234) {
  return { async getAccount(addr) { const a = store.get(addr); return { slot, account: a ?? null }; } };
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
