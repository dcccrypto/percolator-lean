// Program-derived addresses without dependencies. createProgramAddress(seeds + bump) is a sha256; findProgramAddress also needs the
// ed25519 "is this 32-byte string a curve point" test (a PDA must be OFF the curve). Verified against `solana find-program-derived-address`.
import crypto from "node:crypto";
import { b58encode, pubkeyBytes } from "./base58.mjs";

const P = (1n << 255n) - 19n;
const D = (P - 121665n * modpow(121666n, P - 2n, P) % P) % P; // d = -121665/121666 mod p
function modpow(b, e, m) { let r = 1n; b %= m; while (e > 0n) { if (e & 1n) r = (r * b) % m; b = (b * b) % m; e >>= 1n; } return r; }

/** True when the 32 bytes decode to a point on ed25519 (same acceptance as curve25519-dalek decompress: y is reduced mod p). */
export function isOnCurve(bytes) {
  const b = Buffer.from(bytes); if (b.length !== 32) return false;
  b[31] &= 0x7f;
  let y = 0n; for (let i = 31; i >= 0; i--) y = (y << 8n) | BigInt(b[i]);
  y %= P;
  const u = (y * y - 1n + P) % P, v = (D * y * y + 1n) % P;
  const r = (u * modpow(v, P - 2n, P)) % P; // x^2 = u / v
  return r === 0n || modpow(r, (P - 1n) / 2n, P) === 1n;
}

const SUFFIX = Buffer.from("ProgramDerivedAddress");
/** seeds: Buffer[] (each <= 32 B). Returns the base58 address for exactly these seeds (the bump, if any, is one of them). */
export function createProgramAddress(seeds, programId) {
  for (const s of seeds) if (s.length > 32) throw new Error("PDA seed longer than 32 bytes");
  return b58encode(crypto.createHash("sha256").update(Buffer.concat([...seeds, pubkeyBytes(programId), SUFFIX])).digest());
}
export function isOffCurveAddress(addr) { return !isOnCurve(pubkeyBytes(addr)); }
/** [address, bump] with the highest bump whose address is off the curve (what Solana's findProgramAddress returns). */
export function findProgramAddress(seeds, programId) {
  for (let bump = 255; bump >= 0; bump--) {
    const a = createProgramAddress([...seeds, Buffer.from([bump])], programId);
    if (!isOnCurve(pubkeyBytes(a))) return [a, bump];
  }
  throw new Error("no viable PDA bump");
}
