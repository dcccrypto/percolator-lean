/**
 * Self-attack (lane lean-custody-fix6), offline, no chain. NEW file.
 *  M: client `marketBacking().covered` vs a line-by-line TS mirror of Core d8dee78 `settleAndRefreshLeg` (gain branch: creditSatGain)
 *     + `realizeWinnerPnl` (Kernels.lean:654-690) on random market states WITH a lazy gain on the leg. Counts disagreements.
 *  F: fee / signer whitelist probes of checkSaleTransaction (precompile signature-fee instruction, gift commit + payment).
 */
import { Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, SYSVAR_INSTRUCTIONS_PUBKEY, ComputeBudgetProgram } from "@solana/web3.js";
import { createTransferInstruction } from "@solana/spl-token";
import * as C from "../client/custody.js";

const M64 = (1n << 64n) - 1n;
let seed = 0x1234567n; const rnd = (bits: bigint) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & M64; return seed >> (64n - bits); };
const mkt = (o: { status?: number; bps: bigint; R: bigint; I: bigint; P: bigint; F: bigint }) => { const m = Buffer.alloc(464);
  m[4] = o.status ?? 0; m.writeUInt16LE(Number(o.bps), 6); m.writeBigUInt64LE(o.R, 176); m.writeBigUInt64LE(o.I, 184); m.writeBigUInt64LE(o.P, 192); m.writeBigUInt64LE(o.F, 360); return m; };
/** Core mirror: does a refresh of a leg with stored posPnl `pp` and lazy raw gain `g` pay the leg's posPnl into capital NOW? */
function corePays(o: { status?: number; bps: bigint; R: bigint; I: bigint; P: bigint; F: bigint }, pp: bigint, g: bigint): boolean | "error" {
  let P = o.P, pos = pp;
  if (g > 0n) { const roomPos = M64 - pos, roomTot = M64 - P; const room = roomPos < roomTot ? roomPos : roomTot; const gain = g < room ? g : room; P += gain; pos += gain; }
  if (pos === 0n) return true;                       // nothing to realise
  if ((o.status ?? 0) !== 0) return false;
  if (o.R >= P && P > 0n) return true;
  if (o.bps > 0n && P > 0n) {
    const nav = o.I > M64 - o.F ? M64 : o.I + o.F;
    const capIns = o.bps === 10000n ? nav : (nav * o.bps) / 10000n;
    const avail = capIns > o.F ? (capIns - o.F < o.I ? capIns - o.F : o.I) : 0n;
    if (o.R + avail > M64) return "error";
    return o.R + avail >= P && pos <= P;
  }
  return false;
}
let n = 0, both = 0, clientYesCoreNo = 0, clientNoCoreYes = 0; const ex: string[] = [];
for (let i = 0; i < 200000; i++) {
  const s = { bps: [0n, 0n, 2000n, 10000n][Number(rnd(2n))], R: rnd(20n), I: rnd(20n), P: rnd(20n), F: rnd(18n) };
  const pp = s.P === 0n ? 0n : rnd(20n) % (s.P + 1n); const g = rnd(1n) ? rnd(19n) : 0n;
  const cl = C.marketBacking(mkt(s)).covered; const co = corePays(s, pp, g); if (co === "error") continue; n++;
  if (cl === co) both++; else if (cl) { clientYesCoreNo++; if (ex.length < 3) ex.push(JSON.stringify({ ...s, pp, lazyGain: g }, (_, v) => typeof v === "bigint" ? v.toString() : v)); } else clientNoCoreYes++;
}
// the canonical real-world case: fresh market, nobody refreshed yet (R = P = 0), fronting off, the leg has a lazy gain of 10 USDC
const fresh = { bps: 0n, R: 0n, I: 1_000_000_000n, P: 0n, F: 0n };
console.log(`M  random states ${n}: agree ${both}; client covered=true but Core does NOT pay ${clientYesCoreNo}; client false but Core pays ${clientNoCoreYes}`);
console.log(`M  examples (client covered, Core pending): ${ex.join(" | ")}`);
console.log(`M  fresh market R=P=0, maxFrontBps 0, I=1000 USDC, lazy gain 10 USDC: client covered=${C.marketBacking(mkt(fresh)).covered}; Core pays=${corePays(fresh, 0n, 10_000_000n)}`);
const nogain = (() => { let d = 0; seed = 99n; for (let i = 0; i < 200000; i++) { const s = { bps: [0n, 2000n, 10000n][Number(rnd(2n)) % 3], R: rnd(20n), I: rnd(20n), P: rnd(20n) + 1n, F: rnd(18n) };
  const pp = rnd(20n) % s.P + 1n; const co = corePays(s, pp, 0n); if (co !== "error" && co !== C.marketBacking(mkt(s)).covered) d++; } return d; })();
console.log(`M  control (no lazy gain, 0 < posPnl <= P): disagreements ${nogain}`);

// ===== F: fee / signer probes
const prog = Keypair.generate().publicKey, rec = Keypair.generate().publicKey, buyer = Keypair.generate().publicKey, seller = Keypair.generate().publicKey;
const destTok = Keypair.generate().publicKey, src = Keypair.generate().publicKey, sellerUsdc = Keypair.generate().publicKey, mint = Keypair.generate().publicKey;
const snap = Buffer.alloc(32, 7); const commit: C.SaleCommit = { snapshot: snap, deadlineSlot: 1000n, maxValueDrop: 0n, maxMarkMove: 0n, legs: [] };
const h: C.Holder = { rec, holder: seller, holderTok: Keypair.generate().publicKey, percolator: Keypair.generate().publicKey, custodyPda: Keypair.generate().publicKey };
const op7 = (c: C.SaleCommit) => C.transfer(prog, h, { portfolio: Keypair.generate().publicKey, nftMint: mint, destTok, destOwner: buyer, commit: c, markets: [] });
const pay = createTransferInstruction(src, sellerUsdc, buyer, 10_000_000n);
const exp = (c = commit) => ({ program: prog, rec, buyer, destTok, commit: c, payment: { kind: "spl" as const, source: src, dest: sellerUsdc, amount: 10_000_000n } });
const tx = (ixs: TransactionInstruction[], payer = buyer) => { const t = new Transaction().add(...ixs); t.feePayer = payer; t.recentBlockhash = Keypair.generate().publicKey.toBase58(); return t; };
const ED25519 = new PublicKey("Ed25519SigVerify111111111111111111111111111"), SECP = new PublicKey("KeccakSecp256k11111111111111111111111111111");
const pre = (p: PublicKey, nsig: number) => new TransactionInstruction({ programId: p, keys: [], data: Buffer.from([nsig, 0]) });
console.log(`F0 clean sale, buyer fee payer -> [${C.checkSaleTransaction(tx([pay, op7(commit)]), exp()).join("; ")}]`);
console.log(`F1 + Ed25519 precompile with 255 signatures (fee 255 x 5000) -> [${C.checkSaleTransaction(tx([pre(ED25519, 255), pay, op7(commit)]), exp()).join("; ")}]`);
console.log(`F2 + Secp256k1 precompile -> [${C.checkSaleTransaction(tx([pre(SECP, 255), pay, op7(commit)]), exp()).join("; ")}]`);
const gc = C.giftCommit(1000n);
console.log(`F3 buyer expectation = giftCommit, seller sends payment + gift Op 7 -> [${C.checkSaleTransaction(tx([pay, op7(gc)], seller), exp(gc)).join("; ")}]`);
console.log(`F4 buyer real commit, seller sends payment + gift Op 7 -> [${C.checkSaleTransaction(tx([pay, op7(gc)], seller), exp()).join("; ")}]`);
const cb = (d: number[]) => new TransactionInstruction({ programId: ComputeBudgetProgram.programId, keys: [], data: Buffer.from(d) });
const price = (p: bigint) => { const b = Buffer.alloc(9); b[0] = 3; b.writeBigUInt64LE(p, 1); return new TransactionInstruction({ programId: ComputeBudgetProgram.programId, keys: [], data: b }); };
console.log(`F5 price 1 micro-lamport, no limit -> [${C.checkSaleTransaction(tx([price(1n), pay, op7(commit)]), exp()).join("; ")}]`);
console.log(`F6 RequestHeapFrame 256KB + SetLoadedAccountsDataSizeLimit, no price -> [${C.checkSaleTransaction(tx([cb([1, 0, 0, 4, 0]), cb([4, 0, 0, 0, 1]), pay, op7(commit)]), exp()).join("; ")}]`);
console.log(`F7 seller fee payer, holder = seller; System transfer seller->seller 0 -> [${C.checkSaleTransaction(tx([SystemProgram.transfer({ fromPubkey: seller, toPubkey: seller, lamports: 0 }), pay, op7(commit)], seller), exp()).join("; ")}]`);
