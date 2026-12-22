/** Offline unit rows, group sale-b (lane checklist-custody, item 4): checkSaleTransaction's own-ATA test, payment matching (SPL and SOL), the
 *  second-custody / buyer-reference / unknown-program flags, the fee text, and the gift filter. No chain. CUSTODY_CLIENT = module under test.
 *  Run: tsx custody-client7-sale-b-unit.ts (from e2e/) */
import { ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { createTransferInstruction, createTransferCheckedInstruction, createAssociatedTokenAccountIdempotentInstruction, createAssociatedTokenAccountInstruction, getAssociatedTokenAddressSync, TOKEN_2022_PROGRAM_ID } from "@solana/spl-token";
import * as H from "../client/custody.js";

const CLIENT = process.env.CUSTODY_CLIENT || "../client/custody.js";
const k = () => Keypair.generate();
const seller = k(), buyer = k(), rec = k().publicKey, pfl = k().publicKey, nft = k().publicKey;
const CP = k().publicKey, P = k().publicKey;
const TOKEN = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), ATA = new PublicKey("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const PDA = H.deriveCustodyPda(CP, rec)[0];
const bobUsdc = k().publicKey, aliceUsdc = k().publicKey, destTok = getAssociatedTokenAddressSync(nft, buyer.publicKey);
const commit: H.SaleCommit = { snapshot: Buffer.alloc(32, 7), deadlineSlot: 1000n, maxValueDrop: 0n, maxMarkMove: 0n, legs: [] };
const h = { rec, holder: seller.publicKey, holderTok: k().publicKey, percolator: P, custodyPda: PDA };
const op7 = (c = commit) => H.transfer(CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, commit: c });
const AMT = 0x0102030405n;   // distinct bytes: an offset slip changes the value
const spl = { kind: "spl" as const, source: bobUsdc, dest: aliceUsdc, amount: AMT };
const solTo = k().publicKey, LAM = 0x0A0B0C0Dn;
const sol = { kind: "sol" as const, to: solTo, lamports: LAM };
const tx = (payer: PublicKey, ixs: TransactionInstruction[]) => { const t = new Transaction().add(...ixs); t.feePayer = payer; t.recentBlockhash = PublicKey.default.toBase58(); return t; };
const meta = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
const raw = (programId: PublicKey, keys: { pubkey: PublicKey; isSigner: boolean; isWritable: boolean }[], data: number[] | Buffer) => new TransactionInstruction({ programId, keys, data: Buffer.from(data) });
const amtBytes = (v: bigint) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return [...b]; };
const b = buyer.publicKey;
let bad = 0; const row = (id: string, ok: boolean, d: string) => { if (!ok) bad++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); return ok; };
const seq = (x: string[]) => `[${x.join("; ")}]`;
const has = (r: string[], s: string) => r.some((x) => x.includes(s));
const PAYFLAG = "the agreed payment is not in the transaction", REFFLAG = "references the buyer's key or token accounts", ATAFLAG = "associated-token-account instruction that names the buyer";

async function main() {
  const C: any = await import(CLIENT);
  const chk = (t: Transaction, extra: any = {}) => C.checkSaleTransaction(t, { program: CP, rec, buyer: b, destTok, commit, ...extra }) as string[];
  const run = (t: Transaction, extra: any = {}) => { try { return chk(t, extra); } catch (e: any) { return [`THROWS ${e?.message ?? e}`]; } };
  const S = seller.publicKey;
  const withPay = (ixs: TransactionInstruction[], extra: any = {}) => run(tx(S, [...ixs, op7()]), extra);

  // ---- SB1: ownAtaIx (line 429-432): the buyer's own idempotent ATA create passes; each single deviation is flagged
  const own = () => createAssociatedTokenAccountIdempotentInstruction(S, destTok, b, nft);
  const ownKeys = () => own().keys.map((x) => ({ ...x }));
  let r = run(tx(S, [own(), op7()]));
  row("SB1.own-ata-create-ok", r.length === 0, seq(r));
  const dev = (id: string, f: (ks: ReturnType<typeof ownKeys>, d: number[]) => { ks: ReturnType<typeof ownKeys>; d: number[] }) => {
    const { ks, d } = f(ownKeys(), [1]); r = run(tx(S, [raw(ATA, ks, d), op7()]));
    row(id, has(r, ATAFLAG) && !has(r, "THROWS"), seq(r)); };
  dev("SB2a.ata-data-two-bytes-flagged", (ks) => ({ ks, d: [1, 0] }));
  dev("SB2b.ata-data-empty-flagged", (ks) => ({ ks, d: [] }));
  dev("SB2c.ata-non-idempotent-create-flagged", (ks) => ({ ks, d: [0] }));
  dev("SB2d.ata-seven-accounts-flagged", (ks, d) => ({ ks: [...ks, meta(k().publicKey)], d }));
  dev("SB2e.ata-five-accounts-flagged", (ks, d) => ({ ks: ks.slice(0, 5), d }));
  dev("SB2f.ata-wallet-not-buyer-flagged", (ks, d) => { ks[2] = meta(k().publicKey); return { ks, d }; });
  dev("SB2g.ata-mint-not-nft-flagged", (ks, d) => { ks[3] = meta(k().publicKey); return { ks, d }; });
  dev("SB2h.ata-system-program-wrong-flagged", (ks, d) => { ks[4] = meta(k().publicKey); return { ks, d }; });
  dev("SB2i.ata-token-program-wrong-flagged", (ks, d) => { ks[5] = meta(TOKEN_2022_PROGRAM_ID); return { ks, d }; });
  dev("SB2j.ata-address-not-derived-flagged", (ks, d) => { ks[1] = meta(aliceUsdc); return { ks, d }; });
  // wallet = buyer but the ATA address is another one; and the mint wrong while everything else is right
  // an Op 7 with at most 6 accounts has no mint to compare: the 6-account ATA instruction cannot be "own"
  { const shortOp7 = raw(CP, [meta(rec), meta(S, true), meta(k().publicKey)], [7]);
    r = run(tx(S, [own(), shortOp7]));
    row("SB3.op7-with-no-mint-account-ata-create-flagged", has(r, ATAFLAG) && !has(r, "THROWS"), seq(r)); }
  // a second own ATA create is flagged as second, not as foreign; a foreign ATA instruction (not naming the buyer) is silent
  r = run(tx(S, [own(), own(), op7()]));
  row("SB4.second-own-ata-flagged-as-second-only", has(r, "instruction 1 is a second ATA create") && !has(r, ATAFLAG), seq(r));
  r = run(tx(S, [createAssociatedTokenAccountIdempotentInstruction(S, getAssociatedTokenAddressSync(nft, S), S, nft), op7()]));
  row("SB4b.foreign-ata-create-silent", r.length === 0, seq(r));
  r = run(tx(S, [createAssociatedTokenAccountInstruction(S, destTok, b, nft), op7()]));
  row("SB4c.buyer-ata-non-idempotent-flagged-not-silent", has(r, ATAFLAG), seq(r));

  // ---- SB5: SPL payment forms (lines 452-458)
  const tr = (src: PublicKey, dst: PublicKey, auth: PublicKey, amt: bigint, prog = TOKEN) => createTransferInstruction(src, dst, auth, amt, [], prog);
  const trc = (prog = TOKEN, amt = AMT, mint = nft) => createTransferCheckedInstruction(bobUsdc, mint, aliceUsdc, b, amt, 6, [], prog);
  r = withPay([tr(bobUsdc, aliceUsdc, b, AMT)], { payment: spl });
  row("SB5a.token-transfer-pays", r.length === 0, seq(r));
  r = withPay([tr(bobUsdc, aliceUsdc, b, AMT, TOKEN_2022_PROGRAM_ID)], { payment: spl });
  row("SB5b.token2022-transfer-pays", r.length === 0, seq(r));
  r = withPay([trc()], { payment: spl });
  row("SB5c.token-transferchecked-pays", r.length === 0, seq(r));
  r = withPay([trc(TOKEN_2022_PROGRAM_ID)], { payment: spl });
  row("SB5d.token2022-transferchecked-pays", r.length === 0, seq(r));
  // wrong field each
  r = withPay([tr(bobUsdc, aliceUsdc, b, AMT + 1n)], { payment: spl });
  row("SB5e.wrong-amount-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([tr(bobUsdc, aliceUsdc, b, 0x0102030405n << 8n)], { payment: spl });
  row("SB5f.amount-shifted-one-byte-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([tr(k().publicKey, aliceUsdc, b, AMT)], { payment: spl });
  row("SB5g.wrong-source-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([tr(bobUsdc, k().publicKey, b, AMT)], { payment: spl });
  row("SB5h.wrong-dest-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([tr(bobUsdc, aliceUsdc, S, AMT)], { payment: spl });
  row("SB5i.wrong-authority-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([trc(TOKEN, AMT + 1n)], { payment: spl });
  row("SB5j.transferchecked-wrong-amount-not-paid", has(r, PAYFLAG), seq(r));
  // transferChecked: a[1] is the mint; the dest at a[1] must not count (mint = alice's account), nor the source at a[1]
  r = withPay([createTransferCheckedInstruction(bobUsdc, aliceUsdc, k().publicKey, b, AMT, 6, [], TOKEN)], { payment: spl });
  row("SB5k.transferchecked-dest-in-mint-slot-not-paid", has(r, PAYFLAG), seq(r));
  // shape: lengths of data and accounts, opcode
  const kt = (srcK = bobUsdc, dstK = aliceUsdc) => [meta(srcK), meta(dstK), meta(b, true)];
  r = withPay([raw(TOKEN, kt(), [3, ...amtBytes(AMT), 0])], { payment: spl });
  row("SB6a.op3-ten-bytes-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, kt(), [3, ...amtBytes(AMT)].slice(0, 8))], { payment: spl });
  row("SB6b.op3-eight-bytes-not-paid-no-throw", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, [meta(bobUsdc), meta(nft), meta(aliceUsdc), meta(b, true)], [12, ...amtBytes(AMT)])], { payment: spl });
  row("SB6c.op12-nine-bytes-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, [meta(bobUsdc), meta(nft), meta(aliceUsdc), meta(b, true)], [12, ...amtBytes(AMT), 6, 0])], { payment: spl });
  row("SB6d.op12-eleven-bytes-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, [meta(bobUsdc), meta(nft), meta(aliceUsdc), meta(b, true)], [12, ...amtBytes(AMT)].slice(0, 8))], { payment: spl });
  row("SB6e.op12-eight-bytes-not-paid-no-throw", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, [...kt(), meta(k().publicKey)], [3, ...amtBytes(AMT)])], { payment: spl });
  row("SB6f.op3-four-accounts-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, kt().slice(0, 2), [3, ...amtBytes(AMT)])], { payment: spl });
  row("SB6g.op3-two-accounts-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, kt(), [12, ...amtBytes(AMT), 6])], { payment: spl });
  row("SB6h.op12-with-three-accounts-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, [meta(bobUsdc), meta(nft), meta(aliceUsdc), meta(b, true)], [3, ...amtBytes(AMT)])], { payment: spl });
  row("SB6i.op3-with-four-accounts-transferchecked-layout-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, [meta(bobUsdc), meta(nft), meta(aliceUsdc), meta(b, true), meta(k().publicKey)], [12, ...amtBytes(AMT), 6])], { payment: spl });
  row("SB6o.op12-five-accounts-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, [meta(bobUsdc), meta(nft), meta(aliceUsdc), meta(b, true)], [11, ...amtBytes(AMT), 6])], { payment: spl });
  row("SB6j.op11-four-accounts-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, kt(), [4, ...amtBytes(AMT), 6])], { payment: spl });
  row("SB6k.op4-three-accounts-ten-bytes-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, kt(), [2, ...amtBytes(AMT)])], { payment: spl });
  row("SB6l.op2-three-accounts-nine-bytes-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, kt(), [3, ...amtBytes(AMT)])], { payment: spl });
  row("SB6m.op3-nine-bytes-exact-pays", r.length === 0, seq(r));
  r = withPay([raw(TOKEN, [meta(bobUsdc), meta(nft), meta(aliceUsdc), meta(b, true)], [12, ...amtBytes(AMT), 0])], { payment: spl });
  row("SB6n.op12-ten-bytes-exact-pays", r.length === 0, seq(r));
  // account 0 of the message (fee payer) is the payment source: index 0 must still count; an op that is neither 3 nor 12 never pays
  { const t = tx(bobUsdc, [tr(bobUsdc, aliceUsdc, b, AMT), op7()]);
    r = run(t, { payment: spl });
    row("SB7a.source-is-message-account-0-pays", !has(r, PAYFLAG) && !has(r, "THROWS"), seq(r));
    const t2 = tx(bobUsdc, [raw(TOKEN, kt(), [4, ...amtBytes(AMT), 6]), op7()]);
    r = run(t2, { payment: spl });
    row("SB7b.other-op-with-source-at-account-0-not-paid-no-throw", has(r, PAYFLAG) && !has(r, "THROWS"), seq(r));
    const t3 = tx(bobUsdc, [raw(TOKEN, [meta(bobUsdc), meta(nft), meta(aliceUsdc), meta(b, true)], [3, ...amtBytes(AMT)]), op7()]);
    r = run(t3, { payment: spl });
    row("SB7c.op3-four-accounts-source-at-0-not-paid-no-throw", has(r, PAYFLAG) && !has(r, "THROWS"), seq(r)); }
  // a non-token program with a transfer-shaped instruction does not pay
  const fake = k().publicKey;
  r = withPay([raw(fake, kt(), [3, ...amtBytes(AMT)])], { payment: spl });
  row("SB8a.unknown-program-transfer-shape-not-paid", has(r, PAYFLAG) && has(r, REFFLAG), seq(r));
  // a second identical payment is not "the payment" again
  r = withPay([tr(bobUsdc, aliceUsdc, b, AMT), tr(bobUsdc, aliceUsdc, b, AMT)], { payment: spl });
  row("SB8b.second-identical-spl-transfer-flagged", has(r, `instruction 1 (${TOKEN.toBase58()}) ${REFFLAG}`) && !has(r, PAYFLAG) && !has(r, "instruction 0 "), seq(r));
  // no payment expected: a payment-shaped transfer is just an instruction naming the buyer
  r = withPay([tr(bobUsdc, aliceUsdc, b, AMT)], {});
  row("SB8c.transfer-without-agreed-payment-flagged", has(r, REFFLAG) && !has(r, PAYFLAG), seq(r));

  // ---- SB9: SOL payment (lines 459-461)
  const sx = (from = b, to = solTo, lam = LAM) => SystemProgram.transfer({ fromPubkey: from, toPubkey: to, lamports: lam });
  r = withPay([sx()], { payment: sol });
  row("SB9a.sol-transfer-pays", r.length === 0, seq(r));
  r = withPay([sx(b, solTo, LAM + 1n)], { payment: sol });
  row("SB9b.sol-wrong-lamports-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([sx(b, solTo, 0x0A0B0C0D00n)], { payment: sol });
  row("SB9c.sol-lamports-shifted-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([sx(b, k().publicKey)], { payment: sol });
  row("SB9d.sol-wrong-recipient-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([sx(S)], { payment: sol });
  row("SB9e.sol-from-other-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(SystemProgram.programId, [meta(b, true), meta(solTo)], [2, 0, 0, 0, ...amtBytes(LAM), 0])], { payment: sol });
  row("SB9f.sol-thirteen-bytes-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(SystemProgram.programId, [meta(b, true), meta(solTo)], [2, 0, 0, 0, ...amtBytes(LAM)].slice(0, 11))], { payment: sol });
  row("SB9g.sol-eleven-bytes-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(SystemProgram.programId, [meta(b, true), meta(solTo)], [3, 0, 0, 0, ...amtBytes(LAM)])], { payment: sol });
  row("SB9h.system-discriminant-3-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(SystemProgram.programId, [meta(b, true), meta(solTo)], [1, 0, 0, 0, ...amtBytes(LAM)])], { payment: sol });
  row("SB9i.system-discriminant-1-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(SystemProgram.programId, [meta(b, true), meta(solTo)], [2, 1, 0, 0, ...amtBytes(LAM)])], { payment: sol });
  row("SB9j.system-discriminant-high-bytes-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(SystemProgram.programId, [meta(b, true), meta(solTo), meta(k().publicKey)], [2, 0, 0, 0, ...amtBytes(LAM)])], { payment: sol });
  row("SB9k.sol-three-accounts-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(SystemProgram.programId, [meta(b, true)], [2, 0, 0, 0, ...amtBytes(LAM)])], { payment: sol });
  row("SB9l.sol-one-account-not-paid-no-throw", has(r, PAYFLAG) && !has(r, "THROWS"), seq(r));
  r = withPay([raw(fake, [meta(b, true), meta(solTo)], [2, 0, 0, 0, ...amtBytes(LAM)])], { payment: sol });
  row("SB9m.sol-shape-from-other-program-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([raw(TOKEN, [meta(b, true), meta(solTo)], [2, 0, 0, 0, ...amtBytes(LAM)])], { payment: sol });
  row("SB9n.sol-shape-from-token-program-not-paid", has(r, PAYFLAG), seq(r));
  r = withPay([sx(), sx()], { payment: sol });
  row("SB9o.second-identical-sol-transfer-flagged", has(r, `instruction 1 (${SystemProgram.programId.toBase58()}) ${REFFLAG}`) && !has(r, PAYFLAG), seq(r));
  // a System transfer that names the buyer when the agreed payment is SPL, or when none is agreed, is not read as SOL payment
  r = withPay([sx()], { payment: spl });
  row("SB9p.sol-transfer-when-spl-agreed-flagged-no-throw", has(r, REFFLAG) && has(r, PAYFLAG) && !has(r, "THROWS"), seq(r));
  r = withPay([sx()], {});
  row("SB9q.sol-transfer-when-nothing-agreed-flagged-no-throw", has(r, REFFLAG) && !has(r, "THROWS"), seq(r));
  r = withPay([tr(bobUsdc, aliceUsdc, b, AMT)], { payment: sol });
  row("SB9r.spl-transfer-when-sol-agreed-not-paid", has(r, PAYFLAG) && has(r, REFFLAG), seq(r));
  // an SPL transfer-shaped instruction when kind is sol (token program) and a sol one for spl never count
  r = withPay([tr(bobUsdc, aliceUsdc, b, AMT), sx()], { payment: spl });
  row("SB9s.spl-agreed-sol-transfer-extra-flagged", has(r, `instruction 1 (${SystemProgram.programId.toBase58()}) ${REFFLAG}`) && !has(r, PAYFLAG), seq(r));

  // ---- SB10: second custody instruction / buyer reference / unknown program (lines 465-468)
  const other = () => raw(CP, [meta(rec), meta(S, true)], [9, 1, 2]);
  r = run(tx(S, [other(), op7()]), {});
  row("SB10a.second-custody-ix-flagged-with-its-op-and-nothing-more", has(r, "instruction 0 is a second custody instruction (op 9)") && !has(r, "unknown program") && !has(r, REFFLAG), seq(r));
  r = run(tx(S, [raw(CP, [meta(rec), meta(S, true), meta(destTok)], [8]), op7()]), {});
  row("SB10b.second-custody-ix-naming-destTok-only-second-flag", has(r, "second custody instruction (op 8)") && !has(r, REFFLAG) && !has(r, "unknown program"), seq(r));
  r = run(tx(S, [raw(fake, [meta(destTok)], [1]), op7()]), {});
  row("SB10c.unknown-program-naming-buyer-token-flag-once-no-unknown", has(r, REFFLAG) && !has(r, "unknown program"), seq(r));
  r = run(tx(S, [raw(fake, [meta(S, true)], [1]), op7()]), {});
  row("SB10d.unknown-program-not-naming-buyer-flagged-unknown-only", has(r, `instruction 0 calls an unknown program ${fake.toBase58()}`) && !has(r, REFFLAG), seq(r));
  r = run(tx(S, [raw(TOKEN_2022_PROGRAM_ID, [meta(S, true)], [1]), op7()]), {});
  row("SB10e.token2022-not-naming-buyer-silent", r.length === 0, seq(r));
  r = run(tx(S, [raw(TOKEN, [meta(S, true)], [1]), op7()]), {});
  row("SB10f.token-not-naming-buyer-silent", r.length === 0, seq(r));
  r = run(tx(S, [raw(SystemProgram.programId, [meta(S, true)], [1]), op7()]), {});
  row("SB10g.system-not-naming-buyer-silent", r.length === 0, seq(r));
  r = run(tx(S, [raw(SystemProgram.programId, [meta(destTok)], [1]), op7()]), {});
  row("SB10h.system-naming-destTok-flagged-referenced", has(r, REFFLAG), seq(r));

  // ---- SB11: the missing-payment flag and the fee text (lines 470-482)
  r = run(tx(S, [op7()]), { payment: spl });
  row("SB11a.payment-agreed-but-absent-flagged", has(r, PAYFLAG), seq(r));
  r = run(tx(S, [op7()]), {});
  row("SB11b.no-payment-agreed-no-flag", !has(r, PAYFLAG), seq(r));
  r = run(tx(b, [op7()]), { maxFeeLamports: 1n });
  row("SB12a.fee-text-without-price-says-0-micro-lamports", has(r, "priority = ceil(0 micro-lamports x 200000 CU / 1e6)") || has(r, "priority = ceil(0 micro-lamports"), seq(r));
  r = run(tx(b, [ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 7n }), op7()]), { maxFeeLamports: 1n });
  row("SB12b.fee-text-with-price-7-says-7-micro-lamports", has(r, "priority = ceil(7 micro-lamports"), seq(r));
  r = run(tx(b, [ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 0n }), op7()]), { maxFeeLamports: 1n });
  row("SB12c.fee-text-with-price-0-says-0-micro-lamports", has(r, "priority = ceil(0 micro-lamports"), seq(r));

  // ---- SB13: gift filter (lines 484-489)
  const g = C.giftCommit(500n);
  const gOp7 = H.transfer(CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: b, commit: g });
  const gchk = (ixs: TransactionInstruction[], extra: any = {}) => run(tx(S, [...ixs, gOp7]), { commit: g, ...extra });
  r = gchk([]);
  row("SB13a.gift-alone-no-flag", r.length === 0, seq(r));
  r = gchk([], { payment: spl });
  row("SB13b.gift-with-payment-agreed-but-no-other-ix-says-pays", has(r, "is a GIFT") && has(r, "also pays:"), seq(r));
  r = gchk([sx()]);
  row("SB13c.gift-with-other-ix-says-runs-instruction-0", has(r, "also runs instruction(s) 0:") && !has(r, "also pays"), seq(r));
  r = gchk([own()]);
  row("SB13d.gift-with-own-ata-create-no-flag", r.length === 0, seq(r));
  r = gchk([createAssociatedTokenAccountIdempotentInstruction(S, getAssociatedTokenAddressSync(nft, S), S, nft)]);
  row("SB13e.gift-with-foreign-ata-create-flagged", has(r, "also runs instruction(s) 0:"), seq(r));
  r = gchk([createAssociatedTokenAccountInstruction(S, destTok, b, nft)]);
  row("SB13f.gift-with-non-idempotent-buyer-ata-flagged", has(r, "also runs instruction(s) 0:"), seq(r));
  { const mimic = own(); const fk = raw(fake, mimic.keys.map((x) => ({ ...x })), [1]);
    r = gchk([fk]);
    row("SB13g.gift-with-own-ata-lookalike-of-other-program-flagged", has(r, "also runs instruction(s) 0:"), seq(r)); }
  r = gchk([ComputeBudgetProgram.setComputeUnitLimit({ units: 300_000 }), sx()]);
  row("SB13h.gift-computebudget-skipped-in-the-list", has(r, "also runs instruction(s) 1:") && !has(r, "0, 1"), seq(r));
  r = gchk([sx(), own(), sx()]);
  row("SB13i.gift-lists-all-others-comma-separated", has(r, "also runs instruction(s) 0, 2:"), seq(r));
  // garbage Op 7 body: parseTransfer fails -> c is null, the result is a list, not a throw
  { const junk = raw(CP, [meta(rec), meta(S, true), ...Array.from({ length: 9 }, () => meta(k().publicKey))], [7, 1, 2, 3]);
    r = run(tx(S, [junk]));
    row("SB13j.unparseable-op7-returns-list-no-throw", r.length > 0 && !has(r, "THROWS"), seq(r)); }

  console.log(`\nCUSTODY CLIENT7 SALE-B UNIT: ${bad === 0 ? "all ok" : bad + " FAILED"}`); process.exit(bad ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log("\nCUSTODY CLIENT7 SALE-B UNIT: FATAL"); process.exit(1); });
