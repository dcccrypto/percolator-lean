// Fills for the tests, signed for real: two keys, a program, one instruction with an order in it. Only the tests use this
import { createHash, createPrivateKey, randomBytes, sign } from "node:crypto"; import { ed25519 } from "@noble/curves/ed25519";
const PKCS8 = Buffer.from("302e020100300506032b657004220420", "hex");
export const pair = () => { const secret = randomBytes(32); return { secret, pub: Buffer.from(ed25519.getPublicKey(secret)), key: createPrivateKey({ key: Buffer.concat([PKCS8, secret]), format: "der", type: "pkcs8" }) }; };
/** `n`: the order's number; `salt`: another block hash, so another transaction for the same order */
export function fill({ seat, n, close = false, by, salt = 0 }) {
  const order = Buffer.alloc(96); order.write("PLORDER1", 0); order.writeUInt32LE(seat, 8); order.writeUInt32LE(n, 40); order[64] = close ? 2 : 1;
  const text = Buffer.concat([Buffer.from([0x80, by.length, 0, 1, by.length + 1]), ...by.map((x) => x.pub), Buffer.alloc(32, 9), Buffer.alloc(32, salt + 1), Buffer.from([1, by.length, 0, order.length]), order, Buffer.from([0])]);
  return Buffer.concat([Buffer.from([by.length]), ...by.map((x) => sign(null, text, x.key)), text]).toString("base64");
}
export const spoil = (raw, k) => { const b = Buffer.from(raw, "base64"); b[1 + 64 * k + 40] ^= 1; return b.toString("base64"); };
/** the same text once more, with another true signature of `who` in place k: whoever has a key can make as many as he likes */
export function again(raw, k, who) {
  const b = Buffer.from(raw, "base64"), text = b.subarray(1 + 64 * b[0]), L = ed25519.Point.Fn.ORDER, le = (x) => BigInt(`0x${Buffer.from(x).reverse().toString("hex")}`), { scalar } = ed25519.utils.getExtendedPublicKey(who.secret), r = le(randomBytes(64)) % L, R = Buffer.from(ed25519.Point.BASE.multiply(r).toBytes()), h = le(createHash("sha512").update(R).update(who.pub).update(text).digest()) % L;
  const S = Buffer.from(((r + h * scalar) % L).toString(16).padStart(64, "0"), "hex").reverse(); Buffer.concat([R, S]).copy(b, 1 + 64 * k); return b.toString("base64");
}
/** a signature in place k that this machine's library takes and the strict check of the validators does not: R is the neutral point */
export function odd(raw, k, who) {
  const b = Buffer.from(raw, "base64"), text = b.subarray(1 + 64 * b[0]), L = ed25519.Point.Fn.ORDER, { scalar } = ed25519.utils.getExtendedPublicKey(who.secret), R = Buffer.alloc(32); R[0] = 1;
  const h = BigInt(`0x${Buffer.from(createHash("sha512").update(R).update(who.pub).update(text).digest()).reverse().toString("hex")}`) % L;
  Buffer.concat([R, Buffer.from(((h * scalar) % L).toString(16).padStart(64, "0"), "hex").reverse()]).copy(b, 1 + 64 * k); return b.toString("base64");
}
