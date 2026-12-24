// The little of @solana/web3.js PublicKey that the vendored SDK code uses (not generated).
import { b58encode, b58decode } from "../../../lib/base58.mjs";
export class PublicKey {
  constructor(v) {
    this._b = typeof v === "string" ? Buffer.from(b58decode(v)) : Buffer.from(v);
    if (this._b.length !== 32) throw new Error("a public key is 32 bytes");
  }
  toBytes() { return new Uint8Array(this._b); }
  toBase58() { return (this._s ??= b58encode(this._b)); }
  toString() { return this.toBase58(); }
  equals(o) { return this._b.equals(o._b); }
}
