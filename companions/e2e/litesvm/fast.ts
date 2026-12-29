/**
 * The same bytes, sooner. In a long run nearly all the time is JavaScript that the web3 library repeats for every transaction: an address as
 * base58 text, the derivation of the same program addresses, and ed25519 in pure JavaScript. All are pure functions, so the first two are
 * remembered (also the way back from text to bytes) and signing is done by node's own ed25519 (RFC 8032 signatures are deterministic: the same 64 bytes). The programs and the checks
 * are not touched. FAST=0 turns this off; CI sets it
 * for the order servers, whose real code runs inside the suite and is tested with the library as it ships.
 */
import crypto from "node:crypto";
import { createRequire } from "node:module";
import { PublicKey } from "@solana/web3.js";

if (process.env.FAST !== "0") {
  const hex = (b: Uint8Array) => Buffer.from(b.buffer, b.byteOffset, b.byteLength).toString("hex");

  const texts = new Map<string, string>(), toBase58 = PublicKey.prototype.toBase58;
  PublicKey.prototype.toBase58 = function (this: PublicKey) {
    const k = hex(this.toBytes()); let v = texts.get(k);
    if (v === undefined) texts.set(k, (v = toBase58.call(this)));
    return v;
  };

  const found = new Map<string, [PublicKey, number]>(), find = PublicKey.findProgramAddressSync;
  PublicKey.findProgramAddressSync = (seeds: Array<Buffer | Uint8Array>, program: PublicKey) => {
    const k = [program.toBytes(), ...seeds].map(hex).join(","); let v = found.get(k);
    if (!v) found.set(k, (v = find.call(PublicKey, seeds, program)));
    return [v![0], v![1]];
  };

  // the modules that the web3 library itself calls
  const fromWeb3 = createRequire(createRequire(import.meta.url).resolve("@solana/web3.js"));

  // base58 text back to bytes, for addresses (and blockhashes, which come once each: hence the limit). Every caller gets a copy of its own
  const b58 = fromWeb3("bs58"), codec = b58.default ?? b58, decode = codec.decode, raws = new Map<string, Uint8Array>();
  codec.decode = (s: string) => {
    if (typeof s !== "string" || s.length > 44) return decode(s);
    let v = raws.get(s);
    if (!v) { if (raws.size >= 100_000) raws.clear(); raws.set(s, (v = decode(s))); }
    return Buffer.from(v!);
  };

  const { ed25519 } = fromWeb3("@noble/curves/ed25519");
  const keys = new Map<string, crypto.KeyObject>(), sign = ed25519.sign, PKCS8 = Buffer.from("302e020100300506032b657004220420", "hex");
  ed25519.sign = (message: Uint8Array, seed: Uint8Array, ...rest: unknown[]) => {
    if (rest.length || !(message instanceof Uint8Array) || !(seed instanceof Uint8Array) || seed.length !== 32) return sign(message, seed, ...rest);
    const k = hex(seed); let key = keys.get(k);
    if (!key) keys.set(k, (key = crypto.createPrivateKey({ key: Buffer.concat([PKCS8, seed]), format: "der", type: "pkcs8" })));
    return new Uint8Array(crypto.sign(null, message, key));
  };
}
