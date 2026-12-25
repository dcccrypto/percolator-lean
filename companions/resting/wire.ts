/** Messages that are not orders: a cancel and a request for the list. All Ed25519 by the wallet or a live trading key of the seat; no fee, no wallet window for a key. */
import { PublicKey } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import { sha256 } from "@noble/hashes/sha256";
import * as ord from "../client/orders.js";
import type { Cancel } from "./types.js";

const u64 = (x: bigint) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(x); return b; };
export const CANCEL_TAG = Buffer.from("PLCANCL1"), LIST_TAG = Buffer.from("PLLIST01"), ALL = (1n << 64n) - 1n;
/** the hash that a cancel names: of the 96 signed bytes of the order */
export const orderHash = (o: ord.Order) => Buffer.from(sha256(ord.orderMessage(o))).subarray(0, 16);
/** 8 tag, 32 seat, 8 number (2^64-1 = all), 16 hash of the order (zeros for all), 8 slot = 72 bytes */
export function cancelMessage(c: Pick<Cancel, "seat" | "number" | "orderHash" | "slot" | "all">): Buffer {
  if (c.all ? !c.orderHash.equals(Buffer.alloc(16)) : c.orderHash.length !== 16) throw new Error("cancel: hash");
  return Buffer.concat([CANCEL_TAG, c.seat.toBuffer(), u64(c.all ? ALL : c.number), c.all ? Buffer.alloc(16) : c.orderHash, u64(c.slot)]);
}
export function parseCancel(msg: Buffer, sig: Uint8Array, key: PublicKey): Cancel {
  if (msg.length !== 72 || !msg.subarray(0, 8).equals(CANCEL_TAG)) throw new Error("cancel: form");
  const number = msg.readBigUInt64LE(40), all = number === ALL;
  return { seat: new PublicKey(msg.subarray(8, 40)), number, orderHash: Buffer.from(msg.subarray(48, 64)), slot: msg.readBigUInt64LE(64), all, key, sig };
}
export const cancelOk = (c: Cancel) => ed25519.verify(c.sig, cancelMessage(c), c.key.toBytes());
export const signCancel = (c: Omit<Cancel, "key" | "sig">, key: { publicKey: PublicKey; secretKey: Uint8Array }): Cancel => ({ ...c, key: key.publicKey, sig: ed25519.sign(cancelMessage(c), key.secretKey.subarray(0, 32)) });
/** the list request: 8 tag, 32 seat, 8 slot; fresh when the server's slot is within `LIST_SLOTS` of it */
export const LIST_SLOTS = 60n;
export const listMessage = (seat: PublicKey, slot: bigint) => Buffer.concat([LIST_TAG, seat.toBuffer(), u64(slot)]);
export const listOk = (seat: PublicKey, slot: bigint, sig: Uint8Array, key: PublicKey, now: bigint) => slot <= now + 2n && now - slot <= LIST_SLOTS && ed25519.verify(sig, listMessage(seat, slot), key.toBytes());
