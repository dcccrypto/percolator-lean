import { generateKeyPairSync, sign } from "node:crypto";
export const pair = () => { const { publicKey, privateKey } = generateKeyPairSync("ed25519"); return { pub: publicKey.export({ format: "der", type: "spki" }).subarray(12), key: privateKey }; };
export function fill({ seat, n, close = false, by, salt = 0 }) {
  const order = Buffer.alloc(96); order.write("PLORDER1", 0); order.writeUInt32LE(seat, 8); order.writeUInt32LE(n, 40); order[64] = close ? 2 : 1;
  const text = Buffer.concat([Buffer.from([0x80, by.length, 0, 1, by.length + 1]), ...by.map((x) => x.pub), Buffer.alloc(32, 9), Buffer.alloc(32, salt + 1), Buffer.from([1, by.length, 0, order.length]), order, Buffer.from([0])]);
  return Buffer.concat([Buffer.from([by.length]), ...by.map((x) => sign(null, text, x.key)), text]).toString("base64");
}
