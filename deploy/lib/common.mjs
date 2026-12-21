// Shared helpers for deploy/*.mjs. Node >= 20, zero npm dependencies.
import { createHash } from 'node:crypto';
import { readFileSync, realpathSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

export const LOADER_V3 = 'BPFLoaderUpgradeab1e11111111111111111111111';
export const PROGRAMDATA_HEADER = 45; // u32 tag(3) + u64 slot + Option<Pubkey> (1 + 32)
export const PROGRAM_ACCT_LEN = 36; // u32 tag(2) + Pubkey
export const BUFFER_HEADER = 37; // u32 tag(1) + Option<Pubkey> (1 + 32)
export const LAMPORTS_PER_SOL = 1_000_000_000n;
export const SIG_FEE_LAMPORTS = 5000n;
export const PACKET_DATA_SIZE = 1232;

// ---------- hashing / hex ----------
export const sha256hex = (buf) => createHash('sha256').update(buf).digest('hex');
export const isHex64 = (s) => typeof s === 'string' && /^[0-9a-f]{64}$/.test(s);

// ---------- base58 ----------
const B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
export function b58encode(bytes) {
  let n = 0n;
  for (const b of bytes) n = (n << 8n) | BigInt(b);
  let s = '';
  while (n > 0n) { s = B58[Number(n % 58n)] + s; n /= 58n; }
  for (const b of bytes) { if (b === 0) s = '1' + s; else break; }
  return s;
}
export function b58decode(str) {
  let n = 0n;
  for (const c of str) {
    const i = B58.indexOf(c);
    if (i < 0) throw new Error(`invalid base58 character '${c}'`);
    n = n * 58n + BigInt(i);
  }
  const out = [];
  while (n > 0n) { out.unshift(Number(n & 0xffn)); n >>= 8n; }
  let z = 0;
  for (const c of str) { if (c === '1') z++; else break; }
  return Uint8Array.from([...new Array(z).fill(0), ...out]);
}
export function isPubkey(s) {
  if (typeof s !== 'string') return false;
  try { return b58decode(s).length === 32; } catch { return false; }
}

// ---------- ed25519 on-curve test (for PDA derivation) ----------
const P = (1n << 255n) - 19n;
const D = (-121665n * modInv(121666n)) % P;
function mod(a) { const r = a % P; return r >= 0n ? r : r + P; }
function modPow(b, e, m = P) { let r = 1n; b %= m; while (e > 0n) { if (e & 1n) r = (r * b) % m; b = (b * b) % m; e >>= 1n; } return r; }
function modInv(a) { return modPow(((a % P) + P) % P, P - 2n); }
export function isOnCurve(bytes32) {
  const b = Uint8Array.from(bytes32);
  b[31] &= 0x7f; // clear sign bit; y only
  let y = 0n;
  for (let i = 31; i >= 0; i--) y = (y << 8n) | BigInt(b[i]);
  if (y >= P) return false;
  const y2 = mod(y * y);
  const u = mod(y2 - 1n);
  const v = mod(D * y2 + 1n);
  const x2 = mod(u * modInv(v));
  if (x2 === 0n) return true; // x = 0 (sign bit irrelevant for validity here)
  const x = modPow(x2, (P + 3n) / 8n);
  if (mod(x * x) === x2) return true;
  const SQRT_M1 = modPow(2n, (P - 1n) / 4n);
  return mod(mod(x * SQRT_M1) ** 2n) === x2;
}
export function findProgramAddress(seeds, programId) {
  const pid = b58decode(programId);
  for (let bump = 255; bump >= 0; bump--) {
    const h = createHash('sha256');
    for (const s of seeds) h.update(s);
    h.update(Uint8Array.from([bump])).update(pid).update('ProgramDerivedAddress');
    const d = h.digest();
    if (!isOnCurve(d)) return { address: b58encode(d), bump };
  }
  throw new Error('no viable bump');
}
export const programDataAddress = (programId) => findProgramAddress([b58decode(programId)], LOADER_V3).address;

// ---------- rent / sizes (offline formula, cross-checked against RPC in tests) ----------
export const ACCOUNT_STORAGE_OVERHEAD = 128n;
// Rent parameters are a property of the cluster (Rent sysvar), not a constant. Historic mainnet: 3480 lamports/byte-year,
// threshold 2.0 => 6960 lamports/byte. Devnet (read 21 Dec 2026): 2575, threshold 1.0. The offline default for
// mainnet-beta is the historic value and is only an ASSUMPTION; `--rent-source rpc` reads the real sysvar.
export const RENT_HISTORIC = { lamportsPerByteYear: 3480n, exemptionThreshold: 2.0 };
export const RENT_DEVNET_21DEC2026 = { lamportsPerByteYear: 2575n, exemptionThreshold: 1.0 };
export const LAMPORTS_PER_BYTE = 6960n; // RENT_HISTORIC: 3480 * 2.0
export function rentExempt(dataLen, rent = RENT_HISTORIC) {
  // Rent::minimum_balance: ((128 + len) * lamports_per_byte_year) as f64 * threshold, truncated
  const base = (ACCOUNT_STORAGE_OVERHEAD + BigInt(dataLen)) * rent.lamportsPerByteYear;
  return BigInt(Math.floor(Number(base) * rent.exemptionThreshold));
}
export function parseRentSysvar(data) {
  if (data.length < 17) throw new Error(`Rent sysvar is ${data.length} B, want 17`);
  const b = Buffer.from(data);
  return { lamportsPerByteYear: b.readBigUInt64LE(0), exemptionThreshold: b.readDoubleLE(8) };
}
export const bufferAccountLen = (len) => BUFFER_HEADER + len;
export const programDataAccountLen = (maxLen) => PROGRAMDATA_HEADER + maxLen;

// ---------- transaction sizing (mirrors agave cli calculate_max_chunk_size) ----------
const shortvecLen = (n) => (n < 0x80 ? 1 : n < 0x4000 ? 2 : 3);
/**
 * Bytes of ELF per loader `Write` transaction. Mirrors the CLI: PACKET_DATA_SIZE - serialized(tx with empty data) - 1.
 * baseline tx = sigs + header(3) + keys + blockhash(32) + instructions.
 * Measured on agave 4.4.2 with a priority fee: 960 B per write (rehearsal-localnet.log section 4).
 * Write ix: program idx(1) + accounts(1+2) + data(shortvec(16)=1 + 4 variant + 4 offset + 8 vec-len) = 21.
 */
export function writeChunkSize({ priority = false, separateBufferAuthority = false } = {}) {
  const nSigs = separateBufferAuthority ? 2 : 1;
  let nKeys = separateBufferAuthority ? 4 : 3; // payer, [authority], buffer, loader
  let ixBytes = 1 + (1 + 1 + 2 + 1 + 16); // ix count + write ix
  if (priority) { nKeys += 1; ixBytes += (1 + 1 + 1 + 9) + (1 + 1 + 1 + 5); } // ComputeBudget key; SetComputeUnitPrice ix (idx, 0 accts, len, 1+8 data) + SetComputeUnitLimit ix (1+4 data): the CLI sets both (measured: 960 B chunks, agave 4.4.2)
  const sigBytes = shortvecLen(nSigs) + 64 * nSigs;
  const msgBytes = 3 + shortvecLen(nKeys) + 32 * nKeys + 32 + ixBytes;
  return PACKET_DATA_SIZE - (sigBytes + msgBytes) - 1;
}
export const writeTxCount = (len, chunk) => {
  if (!Number.isInteger(len) || len <= 0) throw new Error('len must be a positive integer');
  if (!Number.isInteger(chunk) || chunk <= 0) throw new Error('chunk must be a positive integer');
  return Math.ceil(len / chunk);
};

// ---------- CLI entry guard ----------
/**
 * True when the module whose `import.meta.url` is passed is the script node was started with. Both sides are resolved with
 * realpath: `import.meta.url` is always the real path, `process.argv[1]` is the path as typed, so a symlinked checkout (macOS
 * /tmp -> /private/tmp) made a plain comparison false and the CLI silently did nothing and exited 0. Never write that comparison by hand.
 */
export function isMain(importMetaUrl, argv1 = process.argv[1]) {
  if (!argv1) return false;
  try { return realpathSync(argv1) === realpathSync(fileURLToPath(importMetaUrl)); } catch { return false; }
}

// ---------- loader state parsing ----------
export function parseProgramAccount(data) {
  if (data.length < PROGRAM_ACCT_LEN) return { ok: false, why: `program account data ${data.length} B < 36` };
  const tag = Buffer.from(data).readUInt32LE(0);
  if (tag !== 2) return { ok: false, why: `program account state tag ${tag} != 2 (Program)` };
  return { ok: true, programDataAddress: b58encode(data.subarray(4, 36)) };
}
export function parseProgramData(data) {
  if (data.length < PROGRAMDATA_HEADER) return { ok: false, why: `programdata ${data.length} B < 45` };
  const b = Buffer.from(data);
  const tag = b.readUInt32LE(0);
  if (tag !== 3) return { ok: false, why: `programdata state tag ${tag} != 3 (ProgramData)` };
  const slot = b.readBigUInt64LE(4);
  const hasAuth = b[12];
  if (hasAuth > 1) return { ok: false, why: `programdata authority option tag ${hasAuth}` };
  const authority = hasAuth === 1 ? b58encode(data.subarray(13, 45)) : null;
  return { ok: true, slot, authority, elf: data.subarray(PROGRAMDATA_HEADER) };
}

// ---------- release.json ----------
export function loadJson(path) {
  try { return JSON.parse(readFileSync(path, 'utf8')); } catch (e) { throw new Error(`cannot read JSON ${path}: ${e.message}`); }
}
export const AUTHORITY_RE = /^(burn|UNSET|squads:\S+|keep:\S+)$/;
/** parse an authority policy string. kind: burn|squads|keep|unset; target may be 'UNSET'. */
export function parseAuthority(policy) {
  if (typeof policy !== 'string' || !AUTHORITY_RE.test(policy)) throw new Error(`bad authority policy ${JSON.stringify(policy)} (want burn | squads:<vault> | keep:<key> | UNSET)`);
  if (policy === 'burn') return { kind: 'burn', target: null };
  if (policy === 'UNSET') return { kind: 'unset', target: null };
  const i = policy.indexOf(':');
  return { kind: policy.slice(0, i), target: policy.slice(i + 1) };
}
export const releaseSet = (release) => release.programs.filter((p) => p.inReleaseSet);
/** A release ELF name must be a plain file name: it goes unquoted into shell commands (plan.mjs) and is joined to a directory. */
export const ELF_NAME_RE = /^[A-Za-z0-9_][A-Za-z0-9_.-]*\.so$/;

// ---------- clusters / endpoints ----------
export const GENESIS_HASH = { 'mainnet-beta': '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d', devnet: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG', testnet: '4uhcVJyU9pJkvQyS88uRDiswHXSCkY3zQawwpjk2NsNY' }; // testnet is only here so `--cluster localnet` refuses it
export const CLUSTER_NAMES = ['mainnet-beta', 'devnet', 'localnet'];
/** True only for a loopback RPC host (127.0.0.0/8, ::1, localhost). Anything unparsable is NOT loopback. */
export function isLoopbackUrl(u) {
  try {
    const h = new URL(u).hostname.replace(/^\[|\]$/g, '').toLowerCase();
    return h === 'localhost' || h === '::1' || /^127\.\d{1,3}\.\d{1,3}\.\d{1,3}$/.test(h);
  } catch { return false; }
}

// ---------- JSON-RPC (read-only) ----------
export const DEFAULT_RPC_TIMEOUT_MS = 15000; // per HTTP call; a node that stops answering must not hang a release step
export function makeRpc(url, { fetchImpl = globalThis.fetch, retries = 6, backoffMs = 1000, timeoutMs = DEFAULT_RPC_TIMEOUT_MS, sleep = (ms) => new Promise((r) => setTimeout(r, ms)) } = {}) {
  let id = 0;
  async function call(method, params = []) {
    let lastErr;
    for (let a = 0; a <= retries; a++) {
      try {
        const res = await fetchImpl(url, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: ++id, method, params }), signal: AbortSignal.timeout(timeoutMs) });
        if (!res.ok) throw new Error(`HTTP ${res.status}`);
        const j = await res.json();
        if (j.error) throw new Error(`${method}: ${j.error.message ?? JSON.stringify(j.error)}`);
        return j.result;
      } catch (e) { lastErr = e; if (a < retries) await sleep(backoffMs * (a + 1)); }
    }
    throw lastErr;
  }
  return {
    call,
    async getAccount(addr, commitment = 'finalized') {
      const r = await call('getAccountInfo', [addr, { encoding: 'base64', commitment }]);
      // a read without an integer context slot cannot be placed in time, so no slot rule can judge it: an RPC error, never a fail-open read
      if (!Number.isInteger(r?.context?.slot)) throw new Error('getAccountInfo: result has no integer context.slot (non-conforming RPC)');
      if (!r.value) return { slot: r.context.slot, account: null };
      const v = r.value;
      return { slot: r.context.slot, account: { owner: v.owner, executable: v.executable, lamports: BigInt(v.lamports), data: Buffer.from(v.data[0], 'base64') } };
    },
    async getMinRent(len, commitment = 'finalized') { return BigInt(await call('getMinimumBalanceForRentExemption', [len, { commitment }])); },
    async getRent(commitment = 'finalized') {
      const { account } = await this.getAccount('SysvarRent111111111111111111111111111111111', commitment);
      if (!account) throw new Error('Rent sysvar not found');
      return parseRentSysvar(account.data);
    },
    async getGenesisHash() { return call('getGenesisHash', []); },
  };
}
