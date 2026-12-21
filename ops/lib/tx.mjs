// Minimal legacy-transaction builder + ed25519 signing with node:crypto. Zero dependencies.
// Used by tools/halt-relay.mjs and the drills. Keys are read from solana-keygen JSON files and are never printed.
import crypto from "node:crypto";
import fs from "node:fs";
import { b58encode, pubkeyBytes } from "./base58.mjs";

const PKCS8_ED25519_PREFIX = Buffer.from("302e020100300506032b657004220420", "hex");

export function compactU16(n) {
  const out = [];
  let v = n;
  for (;;) { const b = v & 0x7f; v >>= 7; if (v === 0) { out.push(b); break; } out.push(b | 0x80); }
  return Buffer.from(out);
}

/** Load a solana-keygen keypair file (JSON array of 64 bytes). Verifies that the public half matches the secret half. */
export function loadKeypair(file) {
  const raw = JSON.parse(fs.readFileSync(file, "utf8"));
  if (!Array.isArray(raw) || raw.length !== 64) throw new Error("keypair file must be a JSON array of 64 bytes");
  const b = Buffer.from(raw), seed = b.subarray(0, 32), pub = b.subarray(32);
  const priv = crypto.createPrivateKey({ key: Buffer.concat([PKCS8_ED25519_PREFIX, seed]), format: "der", type: "pkcs8" });
  const derived = crypto.createPublicKey(priv).export({ format: "der", type: "spki" }).subarray(-32);
  if (!derived.equals(pub)) throw new Error("keypair file: public key does not match the secret key");
  return { publicKey: b58encode(pub), sign: (msg) => crypto.sign(null, msg, priv) };
}

/** ix: { programId, keys: [{pubkey, isSigner, isWritable}], data: Buffer }. Returns the serialized message (legacy). */
export function compileMessage({ payer, blockhash, instructions }) {
  const metas = new Map(); // pubkey -> {signer, writable}
  const touch = (k, signer, writable) => { const m = metas.get(k) ?? { signer: false, writable: false }; m.signer ||= signer; m.writable ||= writable; metas.set(k, m); };
  touch(payer, true, true);
  for (const ix of instructions) { for (const k of ix.keys) touch(k.pubkey, k.isSigner, k.isWritable); touch(ix.programId, false, false); }
  const order = [...metas.entries()].map(([k, m], i) => ({ k, ...m, i })).sort((a, b) => {
    const rank = (x) => (x.k === payer ? 0 : x.signer && x.writable ? 1 : x.signer ? 2 : x.writable ? 3 : 4);
    return rank(a) - rank(b) || a.i - b.i;
  });
  const keys = order.map((o) => o.k), idx = new Map(keys.map((k, i) => [k, i]));
  const numSig = order.filter((o) => o.signer).length;
  const roSigned = order.filter((o) => o.signer && !o.writable).length, roUnsigned = order.filter((o) => !o.signer && !o.writable).length;
  const parts = [Buffer.from([numSig, roSigned, roUnsigned]), compactU16(keys.length), ...keys.map(pubkeyBytes), pubkeyBytes(blockhash), compactU16(instructions.length)];
  for (const ix of instructions) {
    parts.push(Buffer.from([idx.get(ix.programId)]), compactU16(ix.keys.length), Buffer.from(ix.keys.map((k) => idx.get(k.pubkey))), compactU16(ix.data.length), ix.data);
  }
  return { message: Buffer.concat(parts), signers: order.filter((o) => o.signer).map((o) => o.k) };
}

/** signers: map pubkey -> {sign}. Missing signers get a zero signature (use only for simulation with sigVerify:false). */
export function serializeTx(message, signerKeys, signers) {
  const sigs = signerKeys.map((k) => (signers[k] ? signers[k].sign(message) : Buffer.alloc(64)));
  return Buffer.concat([compactU16(sigs.length), ...sigs, message]);
}
