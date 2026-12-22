/** Offline unit rows, group sale-a: checkSaleTransaction lines 379-427 of client/custody.ts (message gate, buyer signer, AdvanceNonce start, custody
 *  instruction count / position, Op 7 account count and accounts, commit comparison, signer list, own-ATA mint lookup). Each row asserts a problem
 *  list or a substring; the rows kill the generated op-mutants listed in ev/groups/sale-a.tsv. CUSTODY_CLIENT selects the module under test.
 *  Run: tsx custody-client7-sale-a-unit.ts */
import { AddressLookupTableAccount, ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { createTransferInstruction, createAssociatedTokenAccountIdempotentInstruction, getAssociatedTokenAddressSync } from "@solana/spl-token";
import * as H6 from "../client/custody.js";

const CLIENT = process.env.CUSTODY_CLIENT || "../client/custody.js";
const k = () => Keypair.generate();
const seller = k(), buyer = k(), other = k(), rec = k().publicKey, pfl = k().publicKey, nft = k().publicKey;
const CP = k().publicKey, P = k().publicKey;
const PDA = H6.deriveCustodyPda(CP, rec)[0];
const bobUsdc = k().publicKey, aliceUsdc = k().publicKey, destTok = getAssociatedTokenAddressSync(nft, buyer.publicKey);
const commit: H6.SaleCommit = { snapshot: Buffer.alloc(32, 7), deadlineSlot: 1000n, maxValueDrop: 0n, maxMarkMove: 0n, legs: [] };
const h = { rec, holder: seller.publicKey, holderTok: k().publicKey, percolator: P, custodyPda: PDA };
const op7x = (c: H6.SaleCommit = commit, o: any = {}) => H6.transfer(CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, commit: c, ...o });
const pay = () => createTransferInstruction(bobUsdc, aliceUsdc, buyer.publicKey, 10n);
const payment = { kind: "spl" as const, source: bobUsdc, dest: aliceUsdc, amount: 10n };
const BH = PublicKey.default.toBase58();
const tx = (payer: PublicKey, ixs: TransactionInstruction[]) => { const t = new Transaction().add(...ixs); t.feePayer = payer; t.recentBlockhash = BH; return t; };
const withKeys = (ix: TransactionInstruction, n: number) => new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: ix.keys.slice(0, n) });
const withData = (ix: TransactionInstruction, d: Buffer) => new TransactionInstruction({ programId: ix.programId, data: d, keys: ix.keys });
const sys = (d: number[]) => new TransactionInstruction({ programId: SystemProgram.programId, keys: [], data: Buffer.from(d) });
let bad = 0; const row = (id: string, ok: boolean, d: string) => { if (!ok) bad++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); return ok; };
const seq = (x: string[]) => `[${x.join("; ")}]`;
const has = (r: string[], s: string) => r.some((x) => x.includes(s));
const M1 = k().publicKey, M2 = k().publicKey;
const leg: H6.LegCommit = { market: M1, k: 5n, status: 1, mark: 7n };

async function main() {
  const C: any = await import(CLIENT);
  const chk = (t: any, extra: any = {}) => C.checkSaleTransaction(t, { program: CP, rec, buyer: buyer.publicKey, destTok, commit, payment, ...extra }) as string[];
  const honest = (c: H6.SaleCommit, want: H6.SaleCommit = commit) => chk(tx(buyer.publicKey, [pay(), op7x(c)]), { commit: want });
  let r: string[];
  row("SA1.honest-baseline-empty", chk(tx(buyer.publicKey, [pay(), op7x()])).length === 0, "pay + op7 by buyer");

  // ---- L379 fee payer / blockhash gate
  const NOFEE = "the transaction has no fee payer / recent blockhash set";
  let t = new Transaction().add(pay(), op7x()); t.recentBlockhash = BH;
  r = chk(t); row("SA2a.no-fee-payer-only-that-problem", r.length === 1 && r[0].startsWith(NOFEE), seq(r));
  t = new Transaction().add(pay(), op7x()); t.feePayer = buyer.publicKey;
  r = chk(t); row("SA2b.no-blockhash-only-that-problem", r.length === 1 && r[0].startsWith(NOFEE), seq(r));
  t = new Transaction().add(pay(), op7x());
  r = chk(t); row("SA2c.neither-set-only-that-problem", r.length === 1 && r[0].startsWith(NOFEE), seq(r));
  t = new Transaction().add(pay(), op7x()); t.feePayer = buyer.publicKey;
  (t as any).nonceInfo = { minContextSlot: 0, nonceInstruction: SystemProgram.nonceAdvance({ noncePubkey: other.publicKey, authorizedPubkey: buyer.publicKey }), nonce: BH };
  r = chk(t); row("SA2d.nonce-without-blockhash-passes-gate-flags-advance", !has(r, "no fee payer") && has(r, "AdvanceNonceAccount"), seq(r));

  // ---- L381 message that does not compile
  class BadTx extends Transaction { compileMessage(): any { throw "boom"; } }
  const bt = new BadTx(); bt.feePayer = buyer.publicKey; bt.recentBlockhash = BH;
  r = chk(bt); row("SA3a.non-Error-throw-text-kept", r.length === 1 && r[0] === "the message did not compile: boom", seq(r));
  r = chk(Buffer.from([0x80, 1, 2, 3]));
  row("SA3b.Error-throw-uses-message-not-Error-prefix", r.length === 1 && r[0].startsWith("the message did not compile: ") && !r[0].includes("Error:") && !r[0].endsWith("undefined"), seq(r));

  // ---- L382 address lookup tables
  const luIx = op7x(); const lutAddr = luIx.keys[3].pubkey;   // some account of Op 7 that a table can hold
  const alt = new AddressLookupTableAccount({ key: k().publicKey, state: { deactivationSlot: 2n ** 64n - 1n, lastExtendedSlot: 0, lastExtendedSlotStartIndex: 0, addresses: [lutAddr] } });
  const v0 = (tbls: AddressLookupTableAccount[]) => new VersionedTransaction(new TransactionMessage({ payerKey: buyer.publicKey, recentBlockhash: BH, instructions: [pay(), op7x()] }).compileToV0Message(tbls));
  const vL = v0([alt]);
  r = chk(vL); row("SA4a.v0-with-lookup-table-single-flag", (vL.message as any).addressTableLookups.length === 1 && r.length === 1 && r[0].startsWith("message uses address lookup tables"), seq(r));
  r = chk(v0([])); row("SA4b.v0-without-tables-checked-normally", r.length === 0, seq(r));
  r = chk(v0([]).message); row("SA4c.v0-message-object-checked-normally", r.length === 0, seq(r));

  // ---- L384 / L387 buyer signer
  r = chk(tx(seller.publicKey, [op7x(commit, { destOwner: other.publicKey })]), { payment: undefined });
  row("SA5a.buyer-absent-flagged", has(r, "the buyer is not a signer of this message"), seq(r));
  // web3.js sorts accounts of one class by key text: draw a buyer key that sorts first among the writable non-signers, so its index == numRequiredSignatures
  let b2 = k(), tN: Transaction, mN: any;
  const mk2 = () => { tN = tx(seller.publicKey, [new TransactionInstruction({ programId: other.publicKey, keys: [{ pubkey: b2.publicKey, isSigner: false, isWritable: true }], data: Buffer.alloc(0) }),
    op7x(commit, { destOwner: b2.publicKey, destOwnerSigns: false })]); mN = tN.compileMessage(); };
  for (mk2(); mN.accountKeys.findIndex((x: PublicKey) => x.equals(b2.publicKey)) !== mN.header.numRequiredSignatures; mk2()) b2 = k();
  r = chk(tN!, { payment: undefined, buyer: b2.publicKey });
  row("SA5b.buyer-nonsigner-first-after-signers-flagged", has(r, "the buyer is not a signer of this message") && has(r, "destOwner is not the buyer (signing)"), `index ${mN.header.numRequiredSignatures} == nSig: ${seq(r)}`);
  r = chk(tx(seller.publicKey, [op7x(commit, { destOwnerSigns: false })]), { payment: undefined });
  row("SA5c.destOwner-buyer-not-signing-flagged-both", has(r, "the buyer is not a signer of this message") && has(r, "destOwner is not the buyer (signing)"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x(commit, { destOwner: other.publicKey })]), { extraSigners: [other.publicKey] });
  row("SA5d.destOwner-other-signing-flagged", has(r, "destOwner is not the buyer (signing)") && !has(r, "the buyer is not a signer"), seq(r));

  // ---- L388 AdvanceNonce at the start
  const ADV = "AdvanceNonceAccount";
  const advIx = SystemProgram.nonceAdvance({ noncePubkey: other.publicKey, authorizedPubkey: buyer.publicKey });
  const noop = new TransactionInstruction({ programId: other.publicKey, keys: [], data: Buffer.from([4, 0, 0, 0]) });
  const tr = SystemProgram.transfer({ fromPubkey: buyer.publicKey, toPubkey: other.publicKey, lamports: 1 });
  const advCases: [string, TransactionInstruction[], boolean][] = [
    ["advance first", [advIx, pay(), op7x()], true],
    ["advance second (transfer first)", [tr, advIx, pay(), op7x()], false],
    ["advance first, non-system second", [advIx, pay(), op7x()], true],
    ["non-system first with data 4,0,0,0, system second", [noop, tr, pay(), op7x()], false],
    ["system first with data 4,0,0,0 exactly (4 bytes)", [sys([4, 0, 0, 0]), pay(), op7x()], true],
    ["system first data 4,0,0,0,0 (5 bytes)", [sys([4, 0, 0, 0, 0]), pay(), op7x()], true],
    ["system first data 0,4,0,0,0 (value at offset 1)", [sys([0, 4, 0, 0, 0]), pay(), op7x()], false],
    ["system first data 3 bytes", [sys([4, 0, 0]), pay(), op7x()], false],
    ["system first value 3", [sys([3, 0, 0, 0]), pay(), op7x()], false],
    ["system first value 5", [sys([5, 0, 0, 0]), pay(), op7x()], false],
    ["system first transfer (value 2)", [tr, pay(), op7x()], false],
    ["system second 4,0,0,0 after transfer", [tr, sys([4, 0, 0, 0]), pay(), op7x()], false],
    ["non-system first then system advance data", [noop, sys([4, 0, 0, 0]), pay(), op7x()], false],
  ];
  for (const [name, ixs, want] of advCases) { let got: any; try { got = has(chk(tx(buyer.publicKey, ixs)), ADV); } catch (e: any) { got = `throws ${e.message}`; }
    row(`SA6.advance-${name.replace(/[^a-z0-9]+/gi, "-")}`, got === want, `${name}: flagged ${got}, want ${want}`); }
  { const te = new Transaction(); te.feePayer = buyer.publicKey; te.recentBlockhash = BH; r = chk(te); }
  row("SA6z.no-instructions-no-throw-no-custody", has(r, "no custody Transfer (Op 7)") && has(r, "expected 1 custody instruction, found 0"), seq(r));

  // ---- L391-L394 custody instruction count / presence / position
  r = chk(tx(buyer.publicKey, [pay(), op7x(), op7x()]));
  row("SA7a.two-custody-instructions-flagged", has(r, "expected 1 custody instruction, found 2"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x()]));
  row("SA7b.one-custody-instruction-not-flagged", !has(r, "custody instruction, found"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), withData(op7x(), Buffer.from([3]))]));
  row("SA7c.custody-without-op7-flagged-returns", has(r, "no custody Transfer (Op 7) in the transaction") && !has(r, "must be the last"), seq(r));
  r = chk(tx(buyer.publicKey, [op7x(), pay()]));
  row("SA7d.op7-not-last-flagged", has(r, "custody Transfer is instruction 0 of 2: it must be the last one"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x()]));
  row("SA7e.op7-last-not-flagged", !has(r, "must be the last"), seq(r));

  // ---- L396 parse failure text; L404 c stays null
  const op7bad = withData(op7x(), Buffer.concat([op7x().data, Buffer.alloc(1)]));
  r = chk(tx(buyer.publicKey, [pay(), op7bad]));
  row("SA8.bad-transfer-data-text-and-no-commit-checks", r.some((x) => x.startsWith("Transfer data is 58 B, want 57 + 17n")) && r.length === 1, seq(r));

  // ---- L397-L398 account count
  const op7L = (c: H6.SaleCommit) => op7x(c);
  const cL: H6.SaleCommit = { ...commit, legs: [leg] };
  r = honest(cL, cL); row("SA9a.one-leg-honest-empty", r.length === 0, seq(r));
  r = chk(tx(buyer.publicKey, [pay(), withKeys(op7L(cL), 11)]), { commit: cL });
  row("SA9b.leg-without-market-account-flagged-exact", r.some((x) => x === "custody Transfer has 11 accounts, want 12 (11 + one per committed leg)"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x(commit, { markets: [M1] })]));
  row("SA9c.extra-account-flagged-exact", r.some((x) => x === "custody Transfer has 12 accounts, want 11 (11 + one per committed leg)"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x(commit, { rec: undefined })]));   // sanity: still honest
  row("SA9d.honest-no-count-flag", !has(r, "accounts, want"), seq(r));
  // k.length 11: the account checks run (>= 11, not > 11)
  r = chk(tx(buyer.publicKey, [pay(), op7x()]), { rec: k().publicKey });
  row("SA10a.eleven-accounts-rec-checked", has(r, "another position record"), seq(r));
  // k.length 10: block skipped, no throw
  let r10: any; try { r10 = chk(tx(buyer.publicKey, [pay(), withKeys(op7x(), 10)])); } catch (e: any) { r10 = [`throws ${e.message}`]; }
  row("SA10b.ten-accounts-flagged-no-throw", has(r10, "custody Transfer has 10 accounts, want 11") && !has(r10, "another position record") && !has(r10, "throws"), seq(r10));
  let r10b: any; try { r10b = chk(tx(buyer.publicKey, [pay(), withKeys(op7x(), 10)]), { rec: k().publicKey, destTok: k().publicKey }); } catch (e: any) { r10b = [`throws ${e.message}`]; }
  row("SA10c.ten-accounts-account-checks-skipped", has(r10b, "10 accounts") && !has(r10b, "another") && !has(r10b, "throws"), seq(r10b));
  // each account check on its own
  r = chk(tx(buyer.publicKey, [pay(), op7x()]), { rec: k().publicKey });
  row("SA11a.other-rec-single-flag", r.length === 1 && has(r, "custody Transfer is for another position record"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x(commit, { destTok: k().publicKey })]), { payment: undefined });
  row("SA11b.other-destTok-flagged", has(r, "custody Transfer sends the NFT to another token account"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x(commit, { ixSysvar: k().publicKey })]));
  row("SA11c.other-sysvar-flagged", has(r, "account 10 is not the Instructions sysvar"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x()]));
  row("SA11d.honest-no-account-flags", !has(r, "another") && !has(r, "destOwner") && !has(r, "sysvar"), seq(r));

  // ---- L405-L413 commit comparison
  r = honest({ ...commit, snapshot: Buffer.alloc(32, 8) });
  row("SA12a.snapshot-differs-flagged", r.length === 1 && has(r, "commits to a different portfolio state"), seq(r));
  const wantD = { ...commit, deadlineSlot: 1000n, maxValueDrop: 5n, maxMarkMove: 5n };
  r = honest({ ...wantD, deadlineSlot: 1001n }, wantD); row("SA12b.deadline-above-flagged", r.length === 1 && r[0] === "deadline slot 1001 > agreed 1000", seq(r));
  r = honest({ ...wantD, deadlineSlot: 999n }, wantD); row("SA12c.deadline-below-not-flagged", r.length === 0, seq(r));
  r = honest({ ...wantD, deadlineSlot: 1000n }, wantD); row("SA12d.deadline-equal-not-flagged", r.length === 0, seq(r));
  r = honest({ ...wantD, maxValueDrop: 6n }, wantD); row("SA12e.maxValueDrop-above-flagged", r.length === 1 && r[0] === "maxValueDrop 6 > agreed 5", seq(r));
  r = honest({ ...wantD, maxValueDrop: 4n }, wantD); row("SA12f.maxValueDrop-below-not-flagged", r.length === 0, seq(r));
  r = honest({ ...wantD, maxMarkMove: 6n }, wantD); row("SA12g.maxMarkMove-above-flagged", r.length === 1 && r[0] === "maxMarkMove 6 > agreed 5", seq(r));
  r = honest({ ...wantD, maxMarkMove: 4n }, wantD); row("SA12h.maxMarkMove-below-not-flagged", r.length === 0, seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x(cL)]), { commit });
  row("SA13a.more-legs-than-priced-flagged-no-throw", has(r, "custody Transfer commits 1 legs, the buyer priced 0"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x(commit)]), { commit: cL });
  row("SA13b.fewer-legs-than-priced-flagged", has(r, "custody Transfer commits 0 legs, the buyer priced 1"), seq(r));
  r = honest({ ...cL, legs: [{ ...leg, k: 6n }] }, cL);
  row("SA14a.leg-K-differs-only", r.length === 1 && r[0] === "leg 0: committed K/status 6/1 != the buyer's 5/1", seq(r));
  r = honest({ ...cL, legs: [{ ...leg, status: 2 }] }, cL);
  row("SA14b.leg-status-differs-only", r.length === 1 && r[0] === "leg 0: committed K/status 5/2 != the buyer's 5/1", seq(r));
  r = honest({ ...cL, legs: [{ ...leg, mark: 8n }] }, cL);
  row("SA14c.leg-mark-differs-only", r.length === 1 && r[0] === "leg 0: committed mark 8 != the buyer's 7", seq(r));
  r = honest({ ...cL, legs: [{ ...leg, market: M2 }] }, cL);
  row("SA14d.leg-market-differs-only", r.length === 1 && r[0] === `leg 0: market account ${M2.toBase58()} != ${M1.toBase58()}`, seq(r));
  r = honest({ ...cL, legs: [{ ...leg, k: 6n, status: 2 }] }, cL);
  row("SA14e.leg-K-and-status-differ-one-flag", r.length === 1 && has(r, "committed K/status 6/2"), seq(r));

  // ---- L417 expected signers from Op 7 account count
  let r1: any; try { r1 = chk(tx(seller.publicKey, [withKeys(op7x(), 1)]), { payment: undefined }); } catch (e: any) { r1 = [`throws ${e.message}`]; }
  row("SA15a.one-account-op7-no-throw", !has(r1, "throws") && has(r1, "signer ") && has(r1, "1 accounts, want 11"), seq(r1));
  r = chk(tx(seller.publicKey, [withKeys(op7x(), 2)]), { payment: undefined });
  row("SA15b.two-accounts-holder-is-expected-signer", !has(r, "is not the holder, the buyer") && has(r, "2 accounts, want 11"), seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7x()]));
  row("SA15c.full-op7-holder-expected-signer", !has(r, "is not the holder, the buyer"), seq(r));

  // ---- L427 own-ATA mint lookup depends on the Op 7 account count
  const own = createAssociatedTokenAccountIdempotentInstruction(buyer.publicKey, destTok, buyer.publicKey, nft);
  for (const n of [6, 7, 11]) {
    let rr: any; try { rr = chk(tx(seller.publicKey, [own, withKeys(op7x(), n)]), { payment: undefined }); } catch (e: any) { rr = [`throws ${e.message}`]; }
    const named = has(rr, "associated-token-account instruction that names the buyer");
    row(`SA16.own-ata-with-${n}-op7-accounts`, !has(rr, "throws") && named === (n <= 6), `${n} accounts: names-the-buyer flag ${named}, want ${n <= 6}: ${seq(rr)}`);
  }
  console.log(bad ? `sale-a unit: ${bad} FAILED` : "sale-a unit: all ok");
  process.exit(bad ? 1 : 0);
}
main().catch((e) => { console.error(e); process.exit(1); });
