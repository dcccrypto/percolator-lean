import { Keypair, PublicKey, SystemProgram } from "@solana/web3.js";
import type { World } from "./world.js";
/** an account of `owner` with `size` zero bytes and no lamports, and the transfer that makes it an ordinary one */
export function ghost(w: World, owner: PublicKey, size: number, kp = Keypair.generate()) {
  const key = kp.publicKey;
  return { kp, key, ixs: [SystemProgram.allocate({ accountPubkey: key, space: size }), SystemProgram.assign({ accountPubkey: key, programId: owner })], fund: SystemProgram.transfer({ fromPubkey: w.payer.publicKey, toPubkey: key, lamports: w.rent(size) }) };
}
