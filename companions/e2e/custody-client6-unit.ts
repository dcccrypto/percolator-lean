/** Offline unit rows for the v7 client (council lean-custody-r6, lane lean-custody-fix6): no chain. CUSTODY_CLIENT = module path (default
 *  ../client/custody.js; RED: ./legacy/custody-v6.js = the reviewed client). Each row asserts the exact problem text it expects, so a
 *  client mutant that drops one rule turns its named row RED.
 *  S  signers (r6 #1)   C  backing = Core realizeWinnerPnl (r6 #2)   W  the seven r6-named client sites (r6 #3)   N  gift commit (r6 #4)
 *  Run: tsx custody-client6-unit.ts */
import { ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { createTransferInstruction, createAssociatedTokenAccountIdempotentInstruction, getAssociatedTokenAddressSync } from "@solana/spl-token";
import * as H6 from "../client/custody.js";

const CLIENT = process.env.CUSTODY_CLIENT || "../client/custody.js";
const k = () => Keypair.generate();
const seller = k(), buyer = k(), rec = k().publicKey, pfl = k().publicKey, nft = k().publicKey;
const CP = k().publicKey, P = k().publicKey, DEX = k().publicKey, TOKEN = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const PDA = H6.deriveCustodyPda(CP, rec)[0];
const bobUsdc = k().publicKey, aliceUsdc = k().publicKey, destTok = getAssociatedTokenAddressSync(nft, buyer.publicKey);
const commit: H6.SaleCommit = { snapshot: Buffer.alloc(32, 7), deadlineSlot: 1000n, maxValueDrop: 0n, maxMarkMove: 0n, legs: [] };
const h = { rec, holder: seller.publicKey, holderTok: k().publicKey, percolator: P, custodyPda: PDA };
const op7 = (c = commit) => H6.transfer(CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, commit: c });
const pay = () => createTransferInstruction(bobUsdc, aliceUsdc, buyer.publicKey, 10n);
const payment = { kind: "spl" as const, source: bobUsdc, dest: aliceUsdc, amount: 10n };
const tx = (payer: PublicKey, ixs: TransactionInstruction[]) => { const t = new Transaction().add(...ixs); t.feePayer = payer; t.recentBlockhash = PublicKey.default.toBase58(); return t; };
const cu = (units: number) => ComputeBudgetProgram.setComputeUnitLimit({ units }), price = (m: bigint) => ComputeBudgetProgram.setComputeUnitPrice({ microLamports: m });
const padIx = (p: Keypair) => SystemProgram.transfer({ fromPubkey: p.publicKey, toPubkey: seller.publicKey, lamports: 0 });
let bad = 0; const row = (id: string, ok: boolean, d: string) => { if (!ok) bad++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); };
const seq = (x: string[]) => `[${x.join("; ")}]`;
const has = (r: string[], s: string) => r.some((x) => x.includes(s));

// --- synthetic Core accounts (layouts: Percolator/Layout.lean, pin d8dee78)
const MKT = k().publicKey;
function market(o: { status?: number; bps?: number; R?: bigint; I?: bigint; P?: bigint; F?: bigint }) {
  const m = Buffer.alloc(464); m[4] = o.status ?? 0; m.writeUInt16LE(o.bps ?? 0, 6); m.writeBigUInt64LE(100_000_000n, 80);
  m.writeBigUInt64LE(10n ** 12n, 256); m.writeBigUInt64LE(10n ** 12n, 264);
  m.writeBigUInt64LE(o.R ?? 0n, 176); m.writeBigUInt64LE(o.I ?? 0n, 184); m.writeBigUInt64LE(o.P ?? 0n, 192); m.writeBigUInt64LE(o.F ?? 0n, 360); return m;
}
function portfolio(posPnl: bigint, entryK = 10n ** 12n) {   // one LONG leg (Core side 1 -> kLong @256 = 1e12), rawBasis 2e7
  const d = Buffer.alloc(976); DEX.toBuffer().copy(d, 24); PDA.toBuffer().copy(d, 56); d.writeBigUInt64LE(1_000_000n, 88);
  const o = 144; d[o] = 1; d[o + 1] = 1; MKT.toBuffer().copy(d, o + 16); d.writeBigUInt64LE(20_000_000n, o + 48); d.writeBigUInt64LE(entryK, o + 56); d.writeBigUInt64LE(posPnl, o + 64); return d;
}
function stubConn(mk: Buffer, pf: Buffer) {
  const recB = Buffer.alloc(144); recB.writeUInt32LE(0x53554350, 0); P.toBuffer().copy(recB, 8); DEX.toBuffer().copy(recB, 40); pfl.toBuffer().copy(recB, 72); nft.toBuffer().copy(recB, 104);
  const cfgB = Buffer.alloc(80); cfgB.writeUInt32LE(0x46434350, 0); P.toBuffer().copy(cfgB, 8); DEX.toBuffer().copy(cfgB, 40);
  const mint = Buffer.alloc(82); mint.writeBigUInt64LE(1n, 36); mint.writeUInt32LE(1, 46); PDA.toBuffer().copy(mint, 50);
  const accts = new Map<string, { owner: PublicKey; data: Buffer }>([[rec.toBase58(), { owner: CP, data: recB }], [H6.deriveCfgPda(CP)[0].toBase58(), { owner: CP, data: cfgB }],
    [pfl.toBase58(), { owner: P, data: pf }], [MKT.toBase58(), { owner: P, data: mk }], [nft.toBase58(), { owner: TOKEN, data: mint }]]);
  return { getAccountInfo: async (key: PublicKey) => { const a = accts.get(key.toBase58()); return a ? { ...a, lamports: 1, executable: false, rentEpoch: 0 } : null; } } as any;
}

async function main() {
  const C: any = await import(CLIENT);
  const chk = (t: Transaction, extra: any = {}) => C.checkSaleTransaction(t, { program: CP, rec, buyer: buyer.publicKey, destTok, commit, payment, ...extra }) as string[];
  const pads = [k(), k(), k()];
  let r: string[];
  // ---- S (r6 #1)
  r = chk(tx(buyer.publicKey, [pay(), ...pads.map(padIx), op7()]));
  row("S1.pad-signers-buyer-pays-flag-signer-and-fee", has(r, "not the holder, the buyer") && has(r, "the buyer is the fee payer and the fee can reach"), seq(r));
  r = chk(tx(seller.publicKey, [pay(), padIx(pads[0]), op7()]));
  row("S2.undeclared-signer-seller-pays-flagged", has(r, "not the holder, the buyer"), seq(r));
  const relayer = k();
  r = chk(tx(relayer.publicKey, [pay(), op7()]), { extraSigners: [relayer.publicKey] });
  row("S3.declared-relayer-fee-payer-ok", r.length === 0, seq(r));
  r = chk(tx(buyer.publicKey, [pay(), padIx(pads[0]), op7()]), { extraSigners: [pads[0].publicKey] });
  row("S4.declared-extra-signer-buyer-pays-within-default-cap", r.length === 0, seq(r));
  r = chk(tx(buyer.publicKey, [pay(), op7()]));
  row("S5.honest-two-signers-buyer-pays-ok", r.length === 0, seq(r));
  // ---- C (r6 #2): covered == Core realizeWinnerPnl pays now
  const cov = (o: any) => (C.legViews(portfolio(o.pp ?? 100n), new Map([[MKT.toBase58(), market(o)]]))[0].backing.covered as boolean);
  const cases: [string, any, boolean][] = [
    ["C1.fronting-off-insurance-backs-nothing", { bps: 0, R: 0n, I: 1000n, P: 100n }, false],
    ["C2.full-fronting-insurance-backs", { bps: 10000, R: 0n, I: 1000n, P: 100n }, true],
    ["C3.half-cap-not-enough", { bps: 5000, R: 0n, I: 100n, P: 100n }, false],
    ["C4.half-cap-plus-R-enough", { bps: 5000, R: 60n, I: 100n, P: 100n }, true],
    ["C5.already-fronted-reduces-cap", { bps: 5000, R: 0n, I: 100n, P: 30n, F: 60n }, false],
    ["C6.R-covers-alone", { bps: 0, R: 100n, I: 0n, P: 100n }, true],
    ["C7.no-claims", { bps: 0, R: 0n, I: 0n, P: 0n, pp: 0n }, true],
    ["C8.non-active-market-defers", { status: 1, bps: 10000, R: 1000n, I: 1000n, P: 100n }, false],
  ];
  for (const [id, o, want] of cases) { let got: any; try { got = cov(o); } catch (e: any) { got = `throws ${e.message}`; } row(id, got === want, `market ${JSON.stringify(o, (_, v) => typeof v === "bigint" ? v.toString() : v)}: covered ${got}, Core pays now ${want}`); }
  const lv = C.legViews(portfolio(100n), new Map([[MKT.toBase58(), market({ bps: 0, R: 0n, I: 1000n, P: 100n })]]));
  row("C9.unbackedClaims-counts-fronting-off-claim", C.unbackedClaims(lv) === 100n, `posPnl 100 on a maxFrontBps-0 market with I_m 1000: unbackedClaims ${C.unbackedClaims(lv)}`);
  const vp: string[] = await C.verifyPosition(stubConn(market({ bps: 0, R: 0n, I: 1000n, P: 100n }), portfolio(100n)), CP, rec, { percolator: P, dex: DEX });
  row("C10.verifyPosition-flags-fronting-off-claims", has(vp, "would not pay"), seq(vp));
  const vp2: string[] = await C.verifyPosition(stubConn(market({ bps: 10000, R: 0n, I: 1000n, P: 100n }), portfolio(100n)), CP, rec, { percolator: P, dex: DEX });
  // self-attack run 2 (BROKE-A): a claim Core would pay now but not yet in capital is racy (another winner's refresh can take R_m first)
  row("C11.verifyPosition-covered-claim-not-in-capital-flagged-racy", has(vp2, "not in capital yet") && !has(vp2, "would not pay"), seq(vp2));
  const vp3: string[] = await C.verifyPosition(stubConn(market({ bps: 0, R: 0n, I: 1000n, P: 0n }), portfolio(0n)), CP, rec, { percolator: P, dex: DEX });
  row("C15.verifyPosition-quiet-when-nothing-outside-capital", vp3.length === 0, seq(vp3));
  // self-attack (r6 lane): Core credits the leg's lazy gain to posPnl AND P+ before deciding (settleAndRefreshLeg), burns a lazy loss first
  const covL = (pp: bigint, eK: bigint, o: any) => { const l = C.legViews(portfolio(pp, eK), new Map([[MKT.toBase58(), market(o)]])); return { cov: l[0].backing.covered as boolean, ub: C.unbackedClaims(l) as bigint }; };
  let q = covL(0n, 10n ** 12n - 50_000n, { bps: 0, R: 0n, I: 1000n, P: 0n });
  row("C12.fresh-lazy-gain-fronting-off-not-covered", q.cov === false && q.ub === 100n, `posPnl 0, lazy gain 100, R_m 0, P+ 0, I_m 1000, maxFrontBps 0: covered ${q.cov}, unbacked ${q.ub} (Core: P+ becomes 100, R_m 0 < 100, no fronting -> pending)`);
  q = covL(0n, 10n ** 12n - 50_000n, { bps: 10000, R: 0n, I: 1000n, P: 0n });
  row("C13.fresh-lazy-gain-full-fronting-covered", q.cov === true && q.ub === 0n, `same, maxFrontBps 10000: covered ${q.cov}, unbacked ${q.ub} (Core fronts 100 from I_m)`);
  q = covL(100n, 10n ** 12n + 25_000n, { bps: 0, R: 50n, I: 0n, P: 100n });
  row("C14.lazy-loss-burns-posPnl-first-then-covered", q.cov === true && q.ub === 0n, `posPnl 100, lazy loss 50, R_m 50, P+ 100: covered ${q.cov}, unbacked ${q.ub} (Core: posPnl 50, P+ 50, R_m 50 >= 50 -> paid)`);
  // ---- W: the seven r6-named client sites
  const cbAcc = new TransactionInstruction({ programId: ComputeBudgetProgram.programId, keys: [{ pubkey: seller.publicKey, isSigner: false, isWritable: false }], data: cu(200_000).data });
  r = chk(tx(seller.publicKey, [cbAcc, pay(), op7()])); row("W1.computebudget-with-accounts-flagged", has(r, "ComputeBudget instruction with accounts"), seq(r));
  r = chk(tx(seller.publicKey, [cu(100_000), cu(200_000), pay(), op7()])); row("W2a.second-cu-limit-flagged", has(r, "second SetComputeUnitLimit"), seq(r));
  r = chk(tx(seller.publicKey, [price(1n), price(2n), pay(), op7()])); row("W2b.second-cu-price-flagged", has(r, "second SetComputeUnitPrice"), seq(r));
  const own = createAssociatedTokenAccountIdempotentInstruction(buyer.publicKey, destTok, buyer.publicKey, nft);
  r = chk(tx(seller.publicKey, [pay(), own, own, op7()])); row("W3.second-own-ata-flagged", has(r, "second ATA create"), seq(r));
  r = chk(tx(seller.publicKey, [pay(), createTransferInstruction(k().publicKey, destTok, seller.publicKey, 1n), op7()]));
  row("W4.instruction-naming-destTok-flagged", has(r, "references the buyer's key or token accounts"), seq(r));
  row("W5.backing-flag (= C10)", has(vp, "would not pay"), "verifyPosition coverage flag, see C10");
  row("W6.unbackedClaims (= C9)", C.unbackedClaims(lv) === 100n, "see C9");
  r = chk(tx(buyer.publicKey, [cu(2_000_000), price(1_000_000n), pay(), op7()]), { maxFeeLamports: 10_000n + 1_400_000n });
  row("W7.cu-limit-clamped-to-1.4M", r.length === 0, `limit 2,000,000 x 1 lamport/CU, cap 10000 + 1.4M: ${seq(r)}`);
  // ---- N (r6 #4): gift commit
  const g = C.giftCommit ? C.giftCommit(500n) : null;
  const enc = g ? H6.encodeTransfer(g) : Buffer.alloc(0);
  row("N1.gift-commit-is-57B-zero-snapshot-unbounded", !!g && enc.length === 57 && enc.subarray(1, 33).every((b) => b === 0) && g.maxValueDrop === H6.U64_MAX && g.maxMarkMove === H6.U64_MAX, g ? `${enc.length} B` : "no giftCommit in this client");
  if (g) {
    const gOp7 = H6.transfer(CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, commit: g });
    r = C.checkSaleTransaction(tx(seller.publicKey, [pay(), gOp7]), { program: CP, rec, buyer: buyer.publicKey, destTok, commit: g, payment });
  } else r = [];
  row("N2.gift-transfer-with-payment-flagged", has(r, "is a GIFT"), `[payment, gift Op 7], the buyer's expectation is itself giftCommit: ${seq(r)}`);
  // self-attack run 2 (BROKE-B): the payment comes from a declared extra signer, no expect.payment
  const relay = k();
  if (g) { const gOp7 = H6.transfer(CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, commit: g });
    r = C.checkSaleTransaction(tx(seller.publicKey, [SystemProgram.transfer({ fromPubkey: relay.publicKey, toPubkey: seller.publicKey, lamports: 1_000_000_000 }), gOp7]),
      { program: CP, rec, buyer: buyer.publicKey, destTok, commit: g, extraSigners: [relay.publicKey] });
  } else r = [];
  row("N3.gift-with-extra-signer-payment-flagged", has(r, "is a GIFT"), `[SystemProgram.transfer(extra signer -> seller, 1 SOL), gift Op 7], expectation giftCommit, extraSigners [relayer]: ${seq(r)}`);
  if (g) { const gOp7 = H6.transfer(CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, commit: g });
    r = C.checkSaleTransaction(tx(buyer.publicKey, [cu(200_000), price(1n), createAssociatedTokenAccountIdempotentInstruction(buyer.publicKey, destTok, buyer.publicKey, nft), gOp7]),
      { program: CP, rec, buyer: buyer.publicKey, destTok, commit: g, maxFeeLamports: 20_000n });
  } else r = ["no giftCommit"];
  row("N4.pure-gift-transaction-ok", r.length === 0, `[CU limit, CU price, own NFT ATA create, gift Op 7]: ${seq(r)}`);
  console.log(`\nCUSTODY CLIENT6 UNIT: ${bad === 0 ? "all ok" : bad + " FAILED"}`); process.exit(bad ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log("\nCUSTODY CLIENT6 UNIT: FATAL"); process.exit(1); });
