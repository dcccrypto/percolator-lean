// Minimal base58 (Bitcoin alphabet) for Solana public keys and signatures.
const A = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const MAP = new Map([...A].map((c, i) => [c, i]));

export function b58encode(buf) {
  const bytes = Buffer.from(buf);
  let zeros = 0;
  while (zeros < bytes.length && bytes[zeros] === 0) zeros++;
  let n = 0n;
  for (const b of bytes) n = (n << 8n) | BigInt(b);
  let s = "";
  while (n > 0n) { s = A[Number(n % 58n)] + s; n /= 58n; }
  return "1".repeat(zeros) + s;
}

export function b58decode(str) {
  let zeros = 0;
  while (zeros < str.length && str[zeros] === "1") zeros++;
  let n = 0n;
  for (const c of str) {
    const v = MAP.get(c);
    if (v === undefined) throw new Error(`invalid base58 character '${c}'`);
    n = n * 58n + BigInt(v);
  }
  const hex = n === 0n ? "" : n.toString(16).padStart(Math.ceil(n.toString(16).length / 2) * 2, "0");
  return Buffer.concat([Buffer.alloc(zeros), Buffer.from(hex, "hex")]);
}

export function pubkeyBytes(s) {
  const b = b58decode(s);
  if (b.length !== 32) throw new Error(`not a 32-byte public key: ${s}`);
  return b;
}
export const isPubkey = (s) => { try { return typeof s === "string" && b58decode(s).length === 32; } catch { return false; } };
