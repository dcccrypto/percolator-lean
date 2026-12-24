/** Offline unit rows for the v7 client (council lean-custody-r6, lane lean-custody-fix6): no chain. CUSTODY_CLIENT = module path (default
 *  ../client/custody.js; RED: ./legacy/custody-v6.js = the reviewed client). Each row asserts a result (an empty list, a problem substring
 *  or a number), so a client mutant that drops one rule turns its named row RED.
 *  S  signers (r6 #1)   C  backing = Core realizeWinnerPnl (r6 #2)   W  the seven r6-named client sites (r6 #3)   N  gift commit (r6 #4)
 *  Run: tsx custody-client6-unit.ts */
import { ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, TransactionMessage } from "@solana/web3.js";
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
let bad = 0; const row = (id: string, ok: boolean, d: string) => { if (!ok) bad++; console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${d}`); return ok; };
const seq = (x: string[]) => `[${x.join("; ")}]`;
const has = (r: string[], s: string) => r.some((x) => x.includes(s));

// --- synthetic Core accounts (layouts: core2/constants.ts)
const MKT = k().publicKey;
function market(o: { status?: number; bps?: number; R?: bigint; I?: bigint; P?: bigint; F?: bigint }) {
  const m = Buffer.alloc(424); m[4] = o.status ?? 0; m.writeUInt16LE(o.bps ?? 0, 6); m.writeBigUInt64LE(100_000_000n, 280);
  m.writeBigUInt64LE(10n ** 12n, 304); m.writeBigUInt64LE(10n ** 12n, 312);
  m.writeBigUInt64LE(o.R ?? 0n, 360); m.writeBigUInt64LE(o.I ?? 0n, 368); m.writeBigUInt64LE(o.P ?? 0n, 376); m.writeBigUInt64LE(o.F ?? 0n, 384); return m;
}
function portfolio(posPnl: bigint, entryK = 10n ** 12n) {   // one LONG leg (Core side 1 -> kLong @304 = 1e12), rawBasis 2e7
  const d = Buffer.alloc(904); DEX.toBuffer().copy(d, 8); PDA.toBuffer().copy(d, 40); d.writeBigUInt64LE(1_000_000n, 104);
  const o = 136; d[o] = 1; d[o + 1] = 1; MKT.toBuffer().copy(d, o + 16); d.writeBigUInt64LE(20_000_000n, o + 48); d.writeBigUInt64LE(entryK, o + 56); d.writeBigUInt64LE(posPnl, o + 64); return d;
}
function stubConn(mk: Buffer, pf: Buffer) {
  const recB = Buffer.alloc(144); recB.writeUInt32LE(0x53554350, 0); P.toBuffer().copy(recB, 8); DEX.toBuffer().copy(recB, 40); pfl.toBuffer().copy(recB, 72); nft.toBuffer().copy(recB, 104);
  const cfgB = Buffer.alloc(80); cfgB.writeUInt32LE(0x46434350, 0); P.toBuffer().copy(cfgB, 8); DEX.toBuffer().copy(cfgB, 40);
  const mint = Buffer.alloc(82); mint.writeBigUInt64LE(1n, 36); mint.writeUInt32LE(1, 46); PDA.toBuffer().copy(mint, 50);
  const accts = new Map<string, { owner: PublicKey; data: Buffer }>([[rec.toBase58(), { owner: CP, data: recB }], [H6.deriveCfgPda(CP)[0].toBase58(), { owner: CP, data: cfgB }],
    [pfl.toBase58(), { owner: P, data: pf }], [MKT.toBase58(), { owner: P, data: mk }], [nft.toBase58(), { owner: TOKEN, data: mint }]]);
  return { getSlot: async () => 0, getAccountInfo: async (key: PublicKey) => { const a = accts.get(key.toBase58()); return a ? { ...a, lamports: 1, executable: false, rentEpoch: 0 } : null; } } as any;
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
  // C16 (lane addon-custody-pass): R_m + the insurance Core may front passes 2^64-1 -> Core's checkedAdd64 (Kernels.lean:627 at d8dee78) fails the refresh; the
  // flag says so instead of "R_m + insurance < claims" (here R_m 2^64-10, insurance 100 all frontable at maxFrontBps 10000, P+ 2^64-1, leg posPnl 100)
  const vp4: string[] = await C.verifyPosition(stubConn(market({ bps: 10000, R: (1n << 64n) - 10n, I: 100n, P: (1n << 64n) - 1n }), portfolio(100n)), CP, rec, { percolator: P, dex: DEX });
  row("C16.verifyPosition-overflowing-front-sum-says-refresh-fails", has(vp4, "would not pay") && has(vp4, "passes 2^64-1") && !has(vp4, "< claims"), seq(vp4));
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
  // ---- T (r14 #2): verifyPosition with trustedOracleAuths (offline: synthetic market and portfolio, no claim pending: P 0)
  const oa = k().publicKey, other = k().publicKey, ins = k().publicKey;
  const buf = k().publicKey;
  const mkt = (o: { oracle: PublicKey; ins?: PublicKey; buf?: PublicKey }) => { const m = market({ bps: 0, R: 0n, I: 1000n, P: 0n }); o.oracle.toBuffer().copy(m, 48); if (o.ins) o.ins.toBuffer().copy(m, 112); if (o.buf) o.buf.toBuffer().copy(m, 144); return m; };
  const vpT = (m: Buffer, ex: any) => C.verifyPosition(stubConn(m, portfolio(0n)), CP, rec, { percolator: P, dex: DEX, ...ex }) as Promise<string[]>;
  let rT = await vpT(mkt({ oracle: oa }), { trustedOracleAuths: [other] }); const t1: boolean[] = [];
  t1.push(row("T1a.oracle-authority-not-in-trusted-list-flagged", has(rT, `oracle authority ${oa.toBase58()} is not trusted`), seq(rT)));
  rT = await vpT(mkt({ oracle: oa }), { trustedOracleAuths: [other, oa] });
  t1.push(row("T1b.oracle-authority-in-trusted-list-not-flagged", !has(rT, "is not trusted") && !has(rT, "oracle authority"), seq(rT)));
  rT = await vpT(mkt({ oracle: oa, ins }), { trustedOracleAuths: [oa] });
  t1.push(row("T1c.insurance-authority-not-in-trusted-list-flagged", has(rT, `insurance authority ${ins.toBase58()} is not trusted`), seq(rT)));
  rT = await vpT(mkt({ oracle: oa }), {});
  t1.push(row("T1d.no-trustedOracleAuths-no-seller-no-authority-flag", !has(rT, "authority"), seq(rT)));
  // T1e-T1g: the buffer-authority half of the same check (client/custody.ts, the insurance / buffer loop): the buffer key at market offset 144
  rT = await vpT(mkt({ oracle: oa, buf }), { trustedOracleAuths: [oa] });
  t1.push(row("T1e.buffer-authority-not-in-trusted-list-flagged", has(rT, `buffer authority ${buf.toBase58()} is not trusted`) && !has(rT, "insurance authority"), seq(rT)));
  rT = await vpT(mkt({ oracle: oa, buf }), { trustedOracleAuths: [oa, buf] });
  t1.push(row("T1f.buffer-authority-in-trusted-list-not-flagged", !has(rT, "is not trusted") && !has(rT, "buffer authority"), seq(rT)));
  rT = await vpT(mkt({ oracle: oa, buf }), { seller: buf });
  t1.push(row("T1g.buffer-authority-is-seller-flagged", has(rT, `the seller is market ${MKT.toBase58()}'s buffer authority`), seq(rT)));
  row("T1.trustedOracleAuths-flags-untrusted-and-passes-trusted", t1.every((x) => x), `T1a-T1g all ok (oracle, insurance and buffer halves): ${t1.join(",")}`);
  // ---- F (r14 #1): the buyer's fee bound equals what Agave charges. Expected numbers are written out by hand from Agave v4.4.2
  // (compute_budget_instruction_details.rs:69-93, 196-218): with no SetComputeUnitLimit the limit is 3000 CU per builtin instruction
  // (System, ComputeBudget, ...) + 200000 per other instruction, capped at 1.4M; priority = ceil(price x limit / 1e6); base = 5000 x signatures.
  const heap = ComputeBudgetProgram.requestHeapFrame({ bytes: 65_536 });
  const loaded = new TransactionInstruction({ programId: ComputeBudgetProgram.programId, keys: [], data: Buffer.from([4, 0x00, 0x00, 0x10, 0x00]) });   // SetLoadedAccountsDataSizeLimit(1 MiB)
  const gOp7 = g ? H6.transfer(CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, commit: g }) : null;
  const noPay = { payment: undefined as any };
  // exact(): no fee flag at cap == Agave's fee, and a fee flag naming that fee at cap - 1 (other problems in the list are not asserted)
  const exact = (id: string, t: Transaction, agave: bigint, extra: any = {}) => {
    const at = chk(t, { ...extra, maxFeeLamports: agave }), below = chk(t, { ...extra, maxFeeLamports: agave - 1n });
    row(id, !has(at, "the fee can reach") && has(below, `the fee can reach ${agave} lamports`), `Agave charges ${agave}: cap ${agave} -> ${seq(at.filter((x) => x.includes("fee")))}; cap ${agave - 1n} -> ${seq(below.filter((x) => x.includes("fee")))}`);
  };
  // F1: the reviewer's case. [price 1e6, heap, loadedSize, gift Op 7]: 3 x 3000 + 200000 = 209000 CU -> 209000 + 2 signatures x 5000 = 219000 (the c3d5daeb client said 210000)
  if (gOp7) exact("F1.gift-price-heap-loadedsize-op7-1e6-equals-agave-219000", tx(buyer.publicKey, [price(1_000_000n), heap, loaded, gOp7]), 219_000n, { commit: g, ...noPay });
  else row("F1.gift-price-heap-loadedsize-op7-1e6-equals-agave-219000", false, "no giftCommit in this client");
  // F2: [price, SPL pay, Op 7]: 3000 + 2 x 200000 = 403000 CU -> 413000 (client said 410000)
  exact("F2.sale-price-splpay-op7-1e6-equals-agave-413000", tx(buyer.publicKey, [price(1_000_000n), pay(), op7()]), 413_000n);
  // F3: [price, System transfer pay, Op 7]: 3000 + 3000 + 200000 = 206000 CU -> 216000 (the old client over-counted the System transfer as 200000: 410000)
  const solPay = SystemProgram.transfer({ fromPubkey: buyer.publicKey, toPubkey: seller.publicKey, lamports: 5 });
  exact("F3.sale-price-systempay-op7-1e6-equals-agave-216000", tx(buyer.publicKey, [price(1_000_000n), solPay, op7()]), 216_000n, { payment: { kind: "sol", to: seller.publicKey, lamports: 5n } });
  // F4: with SetComputeUnitLimit the limit is the requested one whatever else is in the transaction: 100000 CU x 1e6 = 100000 + 10000
  exact("F4.limit-set-then-limit-not-defaults-110000", tx(buyer.publicKey, [cu(100_000), price(1_000_000n), heap, loaded, pay(), op7()]), 110_000n);
  // F5: price 3 uL/CU on [price, heap, Op 7] (no pay: payment flag aside): 2 x 3000 + 200000 = 206000 CU -> ceil(618000 / 1e6) = 1 lamport, + 10000
  exact("F5.rounding-up-priority-3uL-206000CU-10001", tx(buyer.publicKey, [price(3n), heap, op7()]), 10_001n, noPay);
  // F6: 8 further non-builtin instructions and no limit: 9 x 200000 + 3000 > 1.4M -> capped at 1.4M CU; 3 signatures? the holder + buyer = 2: 10000 + 1.4M
  const ataOthers = Array.from({ length: 8 }, () => createAssociatedTokenAccountIdempotentInstruction(seller.publicKey, getAssociatedTokenAddressSync(nft, k().publicKey), k().publicKey, nft));
  exact("F6.default-limit-capped-at-1.4M", tx(buyer.publicKey, [price(1_000_000n), ...ataOthers, op7()]), 1_410_000n, noPay);
  // F7: a Vote-program instruction without SetComputeUnitLimit: its default cost depends on a feature gate -> flagged, not guessed
  const vote = new TransactionInstruction({ programId: new PublicKey("Vote111111111111111111111111111111111111111"), keys: [], data: Buffer.alloc(4) });
  r = chk(tx(buyer.publicKey, [vote, pay(), op7()]), { maxFeeLamports: 1_000_000_000n });
  row("F7.vote-ix-without-limit-fee-not-known-flagged", has(r, "fee is not known from the message"), seq(r));
  r = chk(tx(buyer.publicKey, [cu(200_000), vote, pay(), op7()]), { maxFeeLamports: 1_000_000_000n });
  row("F8.vote-ix-with-limit-fee-known", !has(r, "fee is not known from the message"), seq(r));
  // ---- G (r15 #1): precompile signatures are in Agave's signature fee (fee/src/lib.rs:42-54; count = data[0] of each ed25519 /
  // secp256k1 / secp256r1 instruction, signature_details.rs:30-52, :71-74; counted whether or not the feature is active). By hand from the source.
  const pre = (id: string, n: number | null) => new TransactionInstruction({ programId: new PublicKey(id), keys: [], data: n === null ? Buffer.alloc(0) : Buffer.from([n, 0, 0, 0]) });
  const ED = "Ed25519SigVerify111111111111111111111111111", K1 = "KeccakSecp256k11111111111111111111111111111", R1 = "Secp256r1SigVerify1111111111111111111111111";
  const fz = { payment: undefined as any, maxFeeLamports: 1_000_000_000_000n };
  const feeOf = (ixs: TransactionInstruction[], lim: bigint | null, pr: bigint | null) => { const m = tx(buyer.publicKey, ixs).compileMessage(); return C.agaveFee(m.compiledInstructions.map((c: any) => m.accountKeys[c.programIdIndex]), lim, pr, m.header.numRequiredSignatures, m.compiledInstructions.map((c: any) => c.data)); };
  // G1: the attacker's case: [ed25519 data[0]=255, Op 7] no limit: 3000 + 3000? ed25519 is a builtin (3000), Op 7 other (200000) = 203000 CU, no price; 2 tx sigs + 255 = 257 x 5000 = 1285000
  exact("G1.ed25519-255-sigs-op7-equals-agave-1285000", tx(buyer.publicKey, [pre(ED, 255), gOp7 ?? op7()]), 1_285_000n, { ...noPay, commit: g ?? commit });
  // G2-G4 (r15 R16-R18 shapes): 3 ed25519 / 2 secp256r1 / 5 secp256k1 signatures, [precompile, Op 7]
  exact("G2.ed25519-3-sigs-op7-equals-agave-25000", tx(buyer.publicKey, [pre(ED, 3), op7()]), 25_000n, noPay);
  exact("G3.secp256r1-2-sigs-op7-equals-agave-20000", tx(buyer.publicKey, [pre(R1, 2), op7()]), 20_000n, noPay);
  exact("G4.secp256k1-5-sigs-op7-equals-agave-35000", tx(buyer.publicKey, [pre(K1, 5), op7()]), 35_000n, noPay);
  // G5: price: [price 1e6, ed25519 2 sigs, Op 7]: 3000 + 3000 + 200000 = 206000 CU -> 206000 + (2 + 2) x 5000 = 226000
  exact("G5.price-ed25519-2-sigs-op7-226000", tx(buyer.publicKey, [price(1_000_000n), pre(ED, 2), op7()]), 226_000n, noPay);
  // G6: empty precompile data counts 0 (get_num_signatures_in_instruction: first() or 0); two precompiles add
  exact("G6.empty-ed25519-data-counts-zero-10000", tx(buyer.publicKey, [pre(ED, null), op7()]), 10_000n, noPay);
  exact("G7.two-precompiles-add-ed2-r1-3-sigs-35000", tx(buyer.publicKey, [pre(ED, 2), pre(R1, 3), op7()]), 35_000n, noPay);
  // G8: fail closed: precompile present but no instruction data supplied -> null ("unsure")
  { const m = tx(buyer.publicKey, [pre(ED, 1), op7()]).compileMessage(); const nul = C.agaveFee(m.compiledInstructions.map((c: any) => m.accountKeys[c.programIdIndex]), null, null, 2);
    row("G8.precompile-without-data-argument-returns-null", nul === null, String(nul)); }
  // G9: total saturates at u64 (price u64::MAX with an explicit 1_400_000 limit, not the default limit)
  { const f = feeOf([cu(1_400_000), price(0xFFFF_FFFF_FFFF_FFFFn), op7()], 1_400_000n, 0xFFFF_FFFF_FFFF_FFFFn); row("G9.total-saturates-at-u64", !!f && f.fee === 0xFFFF_FFFF_FFFF_FFFFn, String(f?.fee)); }
  // ---- G10-G18 (r16 #1): the builtin set, the count width and the priority saturation, each pinned by hand-computed Agave numbers.
  // Kills the survivors mP2 (secp256r1 counted as a builtin), mP5 / kP5 (count read as u16), kK1 (secp256k1 not a builtin), kLD (loaders not builtins),
  // kPSAT (priority not saturated). pre2(): precompile instruction with explicit data bytes.
  const pre2 = (id: string, d: number[]) => new TransactionInstruction({ programId: new PublicKey(id), keys: [], data: Buffer.from(d) });
  // G10: [price 1e6, secp256r1 1 sig, Op 7]: secp256r1 is NOT a builtin: 3000 + 200000 + 200000 = 403000 CU; (2 + 1) x 5000 -> 418000 (mP2 says 221000)
  exact("G10.price-secp256r1-1-sig-op7-default-limit-418000", tx(buyer.publicKey, [price(1_000_000n), pre(R1, 1), op7()]), 418_000n, noPay);
  // G11: [price 1e6, secp256k1 1 sig, Op 7]: secp256k1 IS a builtin: 3000 + 3000 + 200000 = 206000 CU; 206000 + 15000 = 221000 (kK1 says 418000)
  exact("G11.price-secp256k1-1-sig-op7-default-limit-221000", tx(buyer.publicKey, [price(1_000_000n), pre(K1, 1), op7()]), 221_000n, noPay);
  // G12: [price 1e6, ed25519 1 sig, Op 7]: ed25519 IS a builtin: 221000 (kED says 418000)
  exact("G12.price-ed25519-1-sig-op7-default-limit-221000", tx(buyer.publicKey, [price(1_000_000n), pre(ED, 1), op7()]), 221_000n, noPay);
  // G13-G16: each BPF loader and Loader v4 is a builtin: [price 1e6, loader instruction, Op 7] = 206000 CU -> 206000 + 10000 = 216000 (kLD says 413000)
  const loaderRow = (id: string, prog: string, _nm: string) => exact(id, tx(buyer.publicKey, [price(1_000_000n), pre2(prog, [0]), op7()]), 216_000n, noPay);
  loaderRow("G13.loader-upgradeable-is-builtin-206000-cu-216000", "BPFLoaderUpgradeab1e11111111111111111111111", "upgradeable");
  loaderRow("G14.loader-v1-is-builtin-206000-cu-216000", "BPFLoader1111111111111111111111111111111111", "v1");
  loaderRow("G15.loader-v2-is-builtin-206000-cu-216000", "BPFLoader2111111111111111111111111111111111", "v2");
  loaderRow("G16.loader-v4-is-builtin-206000-cu-216000", "LoaderV411111111111111111111111111111111111", "v4");
  // G17: the count is ONE byte: data[1] is not part of it. ed25519 data [1, 1] -> 1 signature: [ed25519, Op 7] = 203000 CU unpriced; (2 + 1) x 5000 = 15000 (mP5 / kP5 say 1295000)
  exact("G17.ed25519-count-is-one-byte-data1-ignored-15000", tx(buyer.publicKey, [pre2(ED, [1, 1]), op7()]), 15_000n, noPay);
  // G17b: secp256k1 with its real layout: data[0] = count 1, data[1..2] = a signature offset (12) -> 1 signature, not 1 + 256 x 12 (kP5, kP5b)
  exact("G17b.secp256k1-real-layout-count1-offset12-15000", tx(buyer.publicKey, [pre2(K1, [1, 12, 0, 0]), op7()]), 15_000n, noPay);
  // G18: the priority part saturates on its own: price u64::MAX x limit 1.4M / 1e6 > u64::MAX -> prio = u64::MAX (kPSAT leaves it larger; the total still saturates)
  { const f = feeOf([cu(1_400_000), price(0xFFFF_FFFF_FFFF_FFFFn), op7()], 1_400_000n, 0xFFFF_FFFF_FFFF_FFFFn);
    row("G18.priority-saturates-at-u64-by-itself", !!f && f.prio === 0xFFFF_FFFF_FFFF_FFFFn && f.limit === 1_400_000n, `prio ${f?.prio}`); }
  // G19: the fee flag counts the precompile signatures: [ed25519 3 sigs, Op 7] with a 10000 cap: "2 transaction signatures + 3 precompile signatures"
  { const r19 = chk(tx(buyer.publicKey, [pre(ED, 3), op7()]), { ...noPay, maxFeeLamports: 10_000n });
    row("G19.fee-flag-names-transaction-and-precompile-signatures", has(r19, "2 transaction signatures + 3 precompile signatures"), seq(r19.filter((x) => x.includes("fee")))); }
  // V1 (r16 #4): agaveFee's docstring holds for legacy / v0 messages; checkSaleTransaction refuses a v1 message (version byte 0x81) instead of judging it
  // (lane addon-custody-pass) the input is a well-formed v0 message of this sale with only the version byte set to 1 (0x81), so the refusal is for
  // the version; V1b: the same bytes with the version byte 0x80 (v0) are judged
  { const m0 = new TransactionMessage({ payerKey: buyer.publicKey, recentBlockhash: PublicKey.default.toBase58(), instructions: [pay(), op7()] }).compileToV0Message();
    const b0 = Buffer.from(m0.serialize()), b1 = Buffer.from(b0); b1[0] = 0x81;
    const r1 = C.checkSaleTransaction(b1, { program: CP, rec, buyer: buyer.publicKey, destTok, commit, payment });
    row("V1.v1-message-bytes-refused-not-judged", b0[0] === 0x80 && r1.length === 1 && has(r1, "the message did not compile") && has(r1, "version 1"), seq(r1));
    const r0 = C.checkSaleTransaction(b0, { program: CP, rec, buyer: buyer.publicKey, destTok, commit, payment });
    row("V1b.same-bytes-as-v0-are-judged", r0.length === 0, seq(r0)); }
  // ---- H (r15 #2): Token-2022 (accepted payment program) is NOT an Agave builtin: 200000 CU; kills "Token-2022 as builtin" (mR1b)
  const T22 = new PublicKey("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
  const pay22 = new TransactionInstruction({ programId: T22, keys: [], data: Buffer.from([0]) });
  { const f = feeOf([price(1_000_000n), pay22, op7()], null, 1_000_000n); row("H1.token2022-counts-200000-cu-limit-403000", !!f && f.limit === 403_000n, String(f?.limit)); }
  { const f = feeOf([pay22, op7()], null, null); row("H2.token2022-plus-op7-default-limit-400000", !!f && f.limit === 400_000n, String(f?.limit)); }
  // real T22 payment through the checker: [price 1e6, T22 TransferChecked-shaped pay, Op 7] = 3000 + 200000 + 200000 CU -> 403000 + 10000 = 413000
  { const t22pay = new TransactionInstruction({ programId: T22, keys: [{ pubkey: bobUsdc, isSigner: false, isWritable: true }, { pubkey: bobUsdc, isSigner: false, isWritable: false }, { pubkey: aliceUsdc, isSigner: false, isWritable: true }, { pubkey: buyer.publicKey, isSigner: true, isWritable: false }], data: Buffer.concat([Buffer.from([12]), Buffer.from(new BigUint64Array([10n]).buffer), Buffer.from([6])]) });
    exact("H3.checked-token2022-pay-counts-200000-413000", tx(buyer.publicKey, [price(1_000_000n), t22pay, op7()]), 413_000n); }
  // ---- J (r15 #2): the round-up also holds on the explicit-limit path (mR3: round-down there survives without this): limit 1 x price 1 = 0.000001 lamport -> 1
  exact("J1.explicit-limit-ceil-limit1-price1-10001", tx(buyer.publicKey, [cu(1), price(1n), op7()]), 10_001n, noPay);
  exact("J2.explicit-limit-ceil-limit999999-price1-10001", tx(buyer.publicKey, [cu(999_999), price(1n), op7()]), 10_001n, noPay);
  exact("J3.explicit-limit-exact-limit1000000-price1-10001", tx(buyer.publicKey, [cu(1_000_000), price(1n), op7()]), 10_001n, noPay);
  exact("J4.explicit-limit-limit1000001-price1-10002", tx(buyer.publicKey, [cu(1_000_001), price(1n), op7()]), 10_002n, noPay);
  // ---- K (r17 #1, r18): the five r17 attacker mutants of the fee code that the rows above let through (each returned [] for a buyer-paid sale above the cap).
  // Numbers by hand from Agave v4.4.2 (compute_budget_limits.rs:56-69: priority = ceil(price x limit / 1e6) saturating; limit = min(requested, 1.4M)). The
  // differential fuzz (custody-fee-fuzz.ts) kills the same five without these rows; the rows name them.
  // K1 (xSIGNLIM: the limit read as i32): limit 0xFFFFFFFF -> min(2^32-1, 1.4M) = 1.4M CU x price 1e9 uL = 1.4e9 lamports + 2 signatures
  exact("K1.limit-u32max-reads-unsigned-1.4M-cu-1400010000", tx(buyer.publicKey, [cu(0xFFFF_FFFF), price(1_000_000_000n), pay(), op7()]), 1_400_010_000n);
  // K2 (xSIGNPRICE: the price read as i64): price 2^63 x limit 1 CU / 1e6 = 9223372036854.775808 -> ceil 9223372036855, + 10000
  exact("K2.price-2pow63-reads-unsigned-9223372046855", tx(buyer.publicKey, [cu(1), price(1n << 63n), pay(), op7()]), 9_223_372_046_855n);
  // K3 (xCAPSLACK: default cap one signature too wide): no maxFeeLamports -> cap = 2 expected signers x 5000 = 10000; [limit 200000, price 25000 uL] = 5000 + 10000 = 15000
  r = chk(tx(buyer.publicKey, [cu(200_000), price(25_000n), pay(), op7()]));
  row("K3.default-cap-is-exactly-signers-x-5000-flags-15000", has(r, "the fee can reach 15000 lamports") && has(r, "more than the 10000 accepted"), seq(r));
  r = chk(tx(buyer.publicKey, [cu(200_000), price(20_000n), pay(), op7()]));
  row("K3b.default-cap-10000-flags-fee-14000", has(r, "the fee can reach 14000 lamports"), seq(r));
  // K4 (xFIRSTBYTE: a builtin matched by its first key byte): a custody program id whose first byte equals a builtin's is NOT a builtin: [price 1e6, SPL pay, Op 7]
  // = 3000 (ComputeBudget) + 200000 (Token) + 200000 (custody) = 403000 CU -> 413000
  { const bFirst = new Set(["11111111111111111111111111111111", "ComputeBudget111111111111111111111111111111", "BPFLoaderUpgradeab1e11111111111111111111111", "BPFLoader1111111111111111111111111111111111",
      "BPFLoader2111111111111111111111111111111111", "LoaderV411111111111111111111111111111111111", "KeccakSecp256k11111111111111111111111111111", "Ed25519SigVerify111111111111111111111111111"].map((x) => new PublicKey(x).toBuffer()[0]));
    let CP2 = k().publicKey; while (!bFirst.has(CP2.toBuffer()[0])) CP2 = k().publicKey;
    const op7b = H6.transfer(CP2, { ...h, custodyPda: H6.deriveCustodyPda(CP2, rec)[0] }, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, commit });
    const t4 = tx(buyer.publicKey, [price(1_000_000n), pay(), op7b]); const ex4 = { program: CP2, rec, buyer: buyer.publicKey, destTok, commit, payment };
    const at = C.checkSaleTransaction(t4, { ...ex4, maxFeeLamports: 413_000n }) as string[], below = C.checkSaleTransaction(t4, { ...ex4, maxFeeLamports: 412_999n }) as string[];
    row("K4.program-with-builtin-first-byte-is-not-builtin-413000", !has(at, "the fee can reach") && has(below, "the fee can reach 413000 lamports"), `${seq(at.filter((x) => x.includes("fee")))}; ${seq(below.filter((x) => x.includes("fee")))}`); }
  // K5 (xLIM0: SetComputeUnitLimit(0) read as "no limit"): an explicit limit 0 is a limit: priority 0, fee = 2 signatures = 10000 at cap 10000 (the mutant falls back to the default 403000 CU)
  exact("K5.explicit-limit-zero-is-a-limit-10000", tx(buyer.publicKey, [cu(0), price(1_000_000n), pay(), op7()]), 10_000n);
  // K6 (xPRE7BIT: count masked to 7 bits): ed25519 data[0] = 128 -> 128 signatures: (2 + 128) x 5000 + 203000 CU unpriced = 650000
  exact("K6.ed25519-128-sigs-counts-all-eight-bits-650000", tx(buyer.publicKey, [pre(ED, 128), op7()]), 650_000n, noPay);
  // K7 (x1B: a one-byte precompile instruction counts 0): ed25519 data [3] is "3 signatures" (data.first(), signature_details.rs:71-74): (2 + 3) x 5000 = 25000 + 203000 CU unpriced
  exact("K7.ed25519-one-byte-data-counts-3-sigs-25000", tx(buyer.publicKey, [pre2(ED, [3]), op7()]), 25_000n, noPay);
  // K8 (nogift): transferNow builds the GIFT Op 7 (57 B, zero snapshot, both bounds u64::MAX, deadline = slot + window), not a commit to the portfolio bytes
  { let ix: any = null, err = ""; try { ix = await C.transferNow({ getSlot: async () => 1000 } as any, CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, window: 50n }); } catch (e: any) { err = String(e?.message ?? e); }
    const dl = ix ? ix.data.readBigUInt64LE(33) : -1n;
    row("K8.transferNow-builds-gift-op7-57B-zero-snapshot-deadline-slot-plus-window", !!ix && ix.data.length === 57 && ix.data.subarray(1, 33).every((b: number) => b === 0) && dl === 1050n, ix ? `len ${ix.data.length} deadline ${dl}` : err); }
  // ---- Q (r17 notes 4 and 5, lane addon-custody-pass): ComputeBudget values are read as Agave reads them (compute_budget_instruction_details.rs:60-98, borsh:
  // trailing bytes allowed), so the fee figure is Agave's even when the instruction itself is flagged; data Agave rejects before charging a fee is flagged
  // ("the sale cannot land") and no fee figure is given for it. Numbers by hand: [price ix, SPL pay, Op 7] = 3000 + 200000 + 200000 CU = 403000 CU.
  const cbRaw = (d: number[], keys: any[] = []) => new TransactionInstruction({ programId: ComputeBudgetProgram.programId, keys, data: Buffer.from(d) });
  const REJ = "Agave rejects this transaction before it charges a fee";
  { const cb10 = cbRaw([3, 1, 0, 0, 0, 0, 0, 0, 0, 0]);   // 10-byte SetComputeUnitPrice: Agave reads price 1 from the first 9 bytes -> priority ceil(403000 / 1e6) = 1
    const rb = chk(tx(buyer.publicKey, [cb10, pay(), op7()]), { maxFeeLamports: 10_000n });
    row("Q1.ten-byte-cu-price-flagged-and-counted-fee-10001-above-cap-10000", has(rb, "is not in its 9-byte form") && has(rb, "the fee can reach 10001 lamports") && !has(rb, REJ), seq(rb));
    const rc = chk(tx(buyer.publicKey, [cb10, pay(), op7()]), { maxFeeLamports: 10_001n });
    row("Q1b.ten-byte-cu-price-at-cap-10001-no-fee-flag-form-flag-only", rc.length === 1 && has(rc, "is not in its 9-byte form"), seq(rc));
    const rx = chk(tx(buyer.publicKey, [cbRaw([3, 1, 0, 0, 0, 0, 0, 0, 0], [{ pubkey: seller.publicKey, isSigner: false, isWritable: false }]), pay(), op7()]), { maxFeeLamports: 10_000n });
    row("Q1c.cu-price-with-an-account-flagged-and-counted-fee-10001", has(rx, "ComputeBudget instruction with accounts") && has(rx, "the fee can reach 10001 lamports"), seq(rx));
    const rl = chk(tx(buyer.publicKey, [cbRaw([2, 0x40, 0x42, 0x0f, 0x00, 9]), price(1_000_000n), pay(), op7()]), { maxFeeLamports: 10_000n });   // 6-byte SetComputeUnitLimit(1000000)
    row("Q1d.six-byte-cu-limit-1000000-counted-fee-1010000", has(rl, "is not in its 5-byte form") && has(rl, "the fee can reach 1010000 lamports"), seq(rl)); }
  { const rd = chk(tx(buyer.publicKey, [price(1n), pay(), op7()]), { maxFeeLamports: 10_000n });
    row("Q2.no-flagged-cb-ix-fee-figure-counts-the-price", has(rd, "the fee can reach 10001 lamports"), seq(rd)); }
  const rejRow = (id: string, ixs: TransactionInstruction[], why: string) => { const r0 = chk(tx(buyer.publicKey, [...ixs, pay(), op7()]), { maxFeeLamports: 10_000_000_000n });
    row(id, has(r0, REJ) && has(r0, why) && !has(r0, "the fee can reach"), seq(r0)); };
  rejRow("Q3.heap-1000-rejected-by-agave-flagged", [ComputeBudgetProgram.requestHeapFrame({ bytes: 1000 })], "RequestHeapFrame 1000 B");
  rejRow("Q3b.heap-263168-257-kib-above-256-kib-flagged", [ComputeBudgetProgram.requestHeapFrame({ bytes: 263_168 })], "RequestHeapFrame 263168 B");   // a multiple of 1024, above the range
  rejRow("Q3c.heap-33000-not-a-multiple-of-1024-flagged", [ComputeBudgetProgram.requestHeapFrame({ bytes: 33_000 })], "RequestHeapFrame 33000 B");
  rejRow("Q3d.loaded-accounts-limit-0-flagged", [cbRaw([4, 0, 0, 0, 0])], "SetLoadedAccountsDataSizeLimit 0");
  rejRow("Q3e.second-heap-frame-flagged", [ComputeBudgetProgram.requestHeapFrame({ bytes: 32_768 }), ComputeBudgetProgram.requestHeapFrame({ bytes: 65_536 })], "a second RequestHeapFrame");
  rejRow("Q3f.second-loaded-accounts-limit-flagged", [cbRaw([4, 1, 0, 0, 0]), cbRaw([4, 2, 0, 0, 0])], "a second SetLoadedAccountsDataSizeLimit");
  rejRow("Q3g.second-cu-price-flagged-as-rejected", [price(1n), price(2n)], "a second SetComputeUnitPrice");
  rejRow("Q3h.short-cu-price-5-bytes-flagged", [cbRaw([3, 1, 0, 0, 0])], "instruction 3 has 5 B, it needs 9");
  rejRow("Q3i.unknown-discriminator-5-flagged", [cbRaw([5, 0, 0, 0, 0])], "instruction 5 is not one of the four known ones");
  rejRow("Q3j.discriminator-0-flagged", [cbRaw([0, 0, 0, 0, 0])], "instruction 0 is not one of the four known ones");
  rejRow("Q3k.empty-computebudget-data-flagged", [cbRaw([])], "instruction with no data");
  // Q4 (control): the edges Agave accepts are not flagged: heap 32 KiB and 256 KiB, loaded-accounts limit 1, no price -> fee 10000 = the default cap -> empty list
  for (const [id, hb] of [["Q4.heap-32768-loaded-1-accepted-empty-list", 32_768], ["Q4b.heap-262144-accepted-empty-list", 262_144]] as [string, number][]) {
    const r4 = chk(tx(buyer.publicKey, [ComputeBudgetProgram.requestHeapFrame({ bytes: hb }), cbRaw([4, 1, 0, 0, 0]), pay(), op7()]));
    row(id, r4.length === 0, seq(r4)); }
  console.log(`\nCUSTODY CLIENT6 UNIT: ${bad === 0 ? "all ok" : bad + " FAILED"}`); process.exit(bad ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e); console.log("\nCUSTODY CLIENT6 UNIT: FATAL"); process.exit(1); });
