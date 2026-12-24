/**
 * Fail-first repro of council lean-custody-r5 findings (PositionCustody ABI v6, lane lean-custody-fix5). The SAME rows run against the
 * reviewed ELF 4243e740 with the reviewed client (CUSTODY_ABI=5: `e2e/legacy/custody-v5.ts` = the client at companions 8ba97962; Op 7
 * `[7, snapshot, deadline, maxValueDrop, n x (kSide, status)]`) where the finding rows go RED, and against the v6 fix (CUSTODY_ABI=6:
 * Op 7 also commits each leg's mark price and a buyer bound maxMarkMove; checkSaleTransaction is a whitelist for fee / ComputeBudget /
 * ATA / payment-source routes). A row is "ok" when its asserted outcome holds; the reviewed build must FAIL the finding rows.
 *  F1 (r5 veto A2, Attacker): the buyer is the fee payer and the seller adds a huge ComputeUnitPrice. F1b-F1d are honest sales; F1e: an
 *      in-memory Transaction without fee payer; F1f: the deprecated RequestUnits fee instruction; F1g: a price without a limit.
 *      F1h-F1j (r14): the client's fee number equals the fee the simnet charged; F1k-F1m (lane addon-custody-pass): the same with ed25519 and
 *      secp256k1 precompile instructions, two signatures in one ed25519 instruction, a 10-byte SetComputeUnitPrice; F1n: an invalid heap size is
 *      flagged as a transaction Agave rejects, and the simnet does not land it.
 *  F2 (r5 veto A1 = R4-7, Attacker + Clerk): buyer-funded ATAs of seller keys. F2b: the buyer's own ATA of the NFT mint; F2c: another
 *      mint; F2e: others' ATAs.
 *  F3 (same class): a delegate of the buyer's payment account spends it without naming the buyer.
 *  K (r5 #2, Risk + Upstream + Clerk): the seller is the oracle authority of a funding market and steps the mark with an exactly offsetting
 *      funding payment: K does not move, the mark does.
 *  B (r5 #3, Risk): insurance / buffer authority = seller, checked by verifyPosition; the snapshot's backing report.
 * Each row asserts its own outcome in its check(); the claims they back are in the spec (Client sale check, Sale value check,
 * Disclosed residuals).
 * Env: as custody-e2e.ts + CUSTODY_ABI (5|6).
 */
import fs from "node:fs";
import { AccountMeta, ComputeBudgetProgram, Connection, Ed25519Program, Keypair, Message, PublicKey, Secp256k1Program, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount, createTransferInstruction,
  createInitializeMint2Instruction, createInitializeAccount3Instruction, getAssociatedTokenAddressSync, createAssociatedTokenAccountIdempotentInstruction, createApproveInstruction, createCloseAccountInstruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, updateOracle } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import * as custody from "../client/custody.js";
import * as legacy from "./legacy/custody-v5.js";
import { CERR, CUSTODY_REC_SIZE, deriveCustodyPda, deriveCfgPda, Holder } from "../client/custody.js";

const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const CP = new PublicKey(process.env.CUSTODY_ID!);
const ABI = Number(process.env.CUSTODY_ABI ?? "6");
const [VAULT] = deriveDexVault(P, DEX); const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const send = (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))!.data as Buffer;
const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`.replace(/\s+/g, " ");
const customCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
const why = (e: any) => e ? `refused ${customCode(e) ?? errText(e).slice(0, 110)}` : "LANDED";
async function newAcct(owner: PublicKey, size: number) { const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rent(size), space: size, programId: owner }) }; }
type Row = { id: string; ok: boolean; detail: string }; const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
async function attempt(ixs: TransactionInstruction[], s: Keypair[]) { try { await send(ixs, s); return null; } catch (e: any) { return e; } }
const nextSlot = async () => { const s0 = await conn.getSlot("confirmed"); for (let i = 0; i < 100; i++) { await new Promise((r) => setTimeout(r, 150)); if ((await conn.getSlot("confirmed")) > s0) return; } };

const [CFG] = deriveCfgPda(CP);
type Pos = { rec: PublicKey; pfl: PublicKey; nft: PublicKey; tok: PublicKey; pda: PublicKey };
async function openPos(opener: Keypair): Promise<Pos> {
  const rec = await newAcct(CP, CUSTODY_REC_SIZE), pfl = await newAcct(P, PORTFOLIO_SIZE), nft = Keypair.generate(), tok = Keypair.generate();
  const [pda, bump] = deriveCustodyPda(CP, rec.kp.publicKey);
  await send([rec.ix, pfl.ix,
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: nft.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeMint2Instruction(nft.publicKey, 0, pda, pda, TOKEN_PROGRAM_ID),
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: tok.publicKey, lamports: await rent(ACCOUNT_SIZE), space: ACCOUNT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeAccount3Instruction(tok.publicKey, nft.publicKey, opener.publicKey, TOKEN_PROGRAM_ID)], [rec.kp, pfl.kp, nft, tok]);
  await send([custody.open(CP, { rec: rec.kp.publicKey, opener: opener.publicKey, percolator: P, custodyPda: pda, dex: DEX, portfolio: pfl.kp.publicKey,
    nftMint: nft.publicKey, openerTok: tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump, cfg: CFG })], [rec.kp, opener]);
  return { rec: rec.kp.publicKey, pfl: pfl.kp.publicKey, nft: nft.publicKey, tok: tok.publicKey, pda };
}
const H = (pos: Pos, holder: PublicKey, t: PublicKey): Holder => ({ rec: pos.rec, holder, holderTok: t, percolator: P, custodyPda: pos.pda });
/** settled book value of a portfolio: free capital + locked MM + stored posPnl (what a holder can get out after a refresh) */
const settled = (d: Buffer) => { const f = parsePortfolio(d); return f.capital + f.totalLockedMm + f.legs.reduce((a: bigint, l: any) => a + BigInt(l.posPnl), 0n); };

type Payment = { kind: "spl"; source: PublicKey; dest: PublicKey; amount: bigint };
type Agreed = { sn: custody.PositionSnapshot; commit: any; op7: (o?: { markets?: PublicKey[]; commit?: any }) => TransactionInstruction;
  clientSays: (tx: Transaction | Buffer, payment?: Payment, extra?: any) => string[] };
/** The buyer's agreed sale: ABI 5 = the reviewed client (snapshot + deadline + K/status + maxValueDrop), ABI 6 = the v6 client (+ marks, maxMarkMove). */
async function agree(pos: Pos, seller: PublicKey, buyer: PublicKey, dest: PublicKey, maxValueDrop = 0n, maxMarkMove = 0n): Promise<Agreed> {
  const h = H(pos, seller, pos.tok);
  if (ABI >= 6) {
    const sn = await custody.snapshotPosition(conn, CP, pos.rec); const commit = custody.saleCommit(sn, { maxValueDrop, maxMarkMove });
    return { sn, commit, op7: (o = {}) => custody.transfer(CP, h, { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: buyer, commit: o.commit ?? commit, markets: o.markets }),
      clientSays: (tx, payment, extra) => custody.checkSaleTransaction(tx, { program: CP, rec: pos.rec, buyer, destTok: dest, commit, payment, ...extra }) };
  }
  const sn = await legacy.snapshotPosition(conn, CP, pos.rec); const commit = legacy.saleCommit(sn, { maxValueDrop });
  return { sn: sn as any, commit, op7: (o = {}) => legacy.transfer(CP, h, { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: buyer, commit: o.commit ?? commit, markets: o.markets }),
    clientSays: (tx, payment) => legacy.checkSaleTransaction(tx, { program: CP, rec: pos.rec, buyer, destTok: dest, commit, payment }) };
}

async function main() {
  console.log(`custody findings5 e2e (ABI v${ABI}): core ${P.toBase58()} custody ${CP.toBase58()}`);
  const alice = Keypair.generate(), bob = Keypair.generate(), mallory = Keypair.generate(), oracle = Keypair.generate(), sink = Keypair.generate();
  for (const k of [alice, bob, mallory]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 500_000_000 })], []);
  await send([custody.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
  const aliceTok = await createTokAccount(conn, funder, MINT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const bobUsdc = await createTokAccount(conn, funder, MINT, bob.publicKey, Keypair.generate(), { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, aliceTok, funder, 40_000_000_000n, [], { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, bobUsdc, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const params = (mv: bigint, extra: any = {}) => ({ initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: mv, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, rewardRecipient: sink.publicKey, ...extra });
  const mkMarket = async (auth: PublicKey, mv: bigint, extra: any = {}) => { const m = await newAcct(P, MARKET_SIZE);
    await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: auth, params: params(mv, extra) })], [m.kp]); return m.kp.publicKey; };
  const puppet = async () => { const a = await newAcct(P, PORTFOLIO_SIZE);
    await send([a.ix, initPortfolio(P, { dex: DEX, portfolio: a.kp.publicKey, owner: mallory.publicKey }),
      depositCollateral(P, V, { portfolio: a.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: 5_000_000_000n })], [a.kp, alice, mallory]); return a.kp.publicKey; };
  const fund = (pos: Pos, amount: bigint) => send([depositCollateral(P, V, { portfolio: pos.pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount })], [alice]);
  const tr = (pos: Pos, mkt: PublicKey, side: 0 | 1, mode: number, qty: bigint, other: PublicKey) => custody.trade(CP, H(pos, alice.publicKey, pos.tok),
    { dex: DEX, market: mkt, custodyPortfolio: pos.pfl, otherPortfolio: other, otherOwner: mallory.publicKey, side, mode, qty });
  const nftDest = (pos: Pos, owner: PublicKey) => createTokAccount(conn, funder, pos.nft, owner, Keypair.generate(), { commitment: "confirmed" });
  /** capital 300 USDC and one custody-SHORT leg of 20 units at $100 on `mkt` (its own puppet counterparty) */
  const legPos = async (mkt: PublicKey) => { const pos = await openPos(alice); await fund(pos, 300_000_000n); await send([tr(pos, mkt, 1, TRADE_MODE.OPEN, 20_000_000n, await puppet())], [alice, mallory]); return pos; };
  const BIG_CU = ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 });
  const bal = (k: PublicKey) => conn.getBalance(k, "confirmed");
  const blockhash = async () => (await conn.getLatestBlockhash("confirmed")).blockhash;
  const txFor = async (payer: PublicKey | null, ixs: TransactionInstruction[]) => { const t = new Transaction().add(...ixs); if (payer) { t.feePayer = payer; t.recentBlockhash = await blockhash(); } return t; };
  const land = async (t: Transaction, signers: Keypair[]) => { try { await sendAndConfirmTransaction(conn, t, signers, { commitment: "confirmed" }); return null; } catch (e: any) { return e; } };
  const pay10 = () => createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n);
  const payment: Payment = { kind: "spl", source: bobUsdc, dest: aliceTok, amount: 10_000_000n };
  const sale = async (usdcPos = true) => { const pos = await openPos(alice); await fund(pos, 200_000_000n); const bobTok = await nftDest(pos, bob.publicKey); return { pos, bobTok, ag: await agree(pos, alice.publicKey, bob.publicKey, bobTok, 0n, 0n) }; };

  // ================= F1 (r5 veto A2): the buyer is the fee payer; the seller adds a huge ComputeUnitPrice
  {
    const { pos, bobTok, ag } = await sale(); const b0 = await bal(bob.publicKey);
    const price = 100_000_000n * 1_000_000n / 1_400_000n;   // priority fee ~ 0.1 SOL at 1.4M CU
    const tx = await txFor(bob.publicKey, [BIG_CU, ComputeBudgetProgram.setComputeUnitPrice({ microLamports: price }), pay10(), ag.op7()]);
    const said = ag.clientSays(tx, payment); const saidWire = ag.clientSays(Buffer.from(tx.serializeMessage()), payment);
    let after = "";
    if (said.length === 0) { const e = await land(tx, [bob, alice]); after = `; co-signed and sent: ${why(e)}, buyer SOL ${b0} -> ${await bal(bob.publicKey)} (-${b0 - (await bal(bob.publicKey))} lamports, agreed 10 USDC + base fee)`; }
    check("F1a.buyer-fee-payer-huge-priority-flagged", said.length > 0 && saidWire.length > 0, `fee payer = buyer, CU price ${price} micro-lamports x 1.4M CU: client -> [${said.join("; ")}], wire bytes -> ${saidWire.length} problem(s)${after}`);
  }
  {
    const { ag } = await sale(); const price = 100_000_000n * 1_000_000n / 1_400_000n;
    const sellerPays = await txFor(alice.publicKey, [BIG_CU, ComputeBudgetProgram.setComputeUnitPrice({ microLamports: price }), pay10(), ag.op7()]);
    check("F1b.seller-fee-payer-priority-ok", ag.clientSays(sellerPays, payment).length === 0, `fee payer = seller, same CU price: client -> [${ag.clientSays(sellerPays, payment).join("; ")}] (the buyer pays no fee)`);
    const baseOnly = await txFor(bob.publicKey, [pay10(), ag.op7()]);
    check("F1c.buyer-base-fee-only-ok", ag.clientSays(baseOnly, payment).length === 0, `fee payer = buyer, no ComputeBudget: client -> [${ag.clientSays(baseOnly, payment).join("; ")}]`);
    if (ABI >= 6) {
      const small = await txFor(bob.publicKey, [ComputeBudgetProgram.setComputeUnitLimit({ units: 200_000 }), ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 10_000n }), pay10(), ag.op7()]);   // 2000 lamports priority
      const flagged = ag.clientSays(small, payment), allowed = ag.clientSays(small, payment, { maxFeeLamports: 12_000n });
      check("F1d.buyer-priority-within-agreed-cap", flagged.length === 1 && allowed.length === 0, `buyer fee payer, 200k CU x 10000 micro-lamports (2000 lamports): default cap -> [${flagged.join("; ")}]; maxFeeLamports 12000 -> [${allowed.join("; ")}]`);
    }
    const noPayer = await txFor(null, [BIG_CU, ComputeBudgetProgram.setComputeUnitPrice({ microLamports: price }), pay10(), ag.op7()]);
    check("F1e.transaction-without-fee-payer-refused", ag.clientSays(noPayer, payment).length > 0, `an in-memory Transaction with no feePayer / blockhash (the seller sets the fee payer to the buyer after the check): client -> [${ag.clientSays(noPayer, payment).join("; ")}]`);
    const dep = new TransactionInstruction({ programId: ComputeBudgetProgram.programId, keys: [], data: Buffer.concat([Buffer.from([0]), Buffer.from([0x40, 0x0d, 0x03, 0x00]), Buffer.from([0x00, 0xe1, 0xf5, 0x05])]) });   // RequestUnitsDeprecated(200000, 100,000,000 additional fee)
    const depTx = await txFor(bob.publicKey, [dep, pay10(), ag.op7()]);
    check("F1f.deprecated-request-units-fee-flagged", ag.clientSays(depTx, payment).length > 0, `ComputeBudget RequestUnitsDeprecated (additional fee 100,000,000 lamports): client -> [${ag.clientSays(depTx, payment).join("; ")}]`);
    const noLimit = await txFor(bob.publicKey, [ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 1_000_000_000n }), pay10(), ag.op7()]);
    check("F1g.price-without-limit-uses-default-limit", ag.clientSays(noLimit, payment).length > 0, `CU price 1e9 micro-lamports and no limit (default 200k CU per instruction): client -> [${ag.clientSays(noLimit, payment).join("; ")}]`);
  }

  // ================= F1h-F1j (r14 #1): the client's fee number equals the fee the validator charges (Agave v4.4.2 default compute budget, builtin 3000 / other 200000 CU)
  {
    const heap = ComputeBudgetProgram.requestHeapFrame({ bytes: 65_536 });
    const loaded = new TransactionInstruction({ programId: ComputeBudgetProgram.programId, keys: [], data: Buffer.from([4, 0x00, 0x00, 0x10, 0x00]) });   // SetLoadedAccountsDataSizeLimit(1 MiB)
    const pr = (m: bigint) => ComputeBudgetProgram.setComputeUnitPrice({ microLamports: m });
    const mixes: [string, string, (ag: any) => TransactionInstruction[]][] = [
      ["F1h.client-fee-equals-validator-fee-A-price-heap-loaded-pay-op7", "A [price 1e6, heap, loadedSize, SPL pay, Op 7] (no limit)", (ag) => [pr(1_000_000n), heap, loaded, pay10(), ag.op7()]],
      ["F1i.client-fee-equals-validator-fee-B-price-7-rounds-up", "B [price 7, SPL pay, Op 7] (no limit; priority rounds up)", (ag) => [pr(7n), pay10(), ag.op7()]],
      ["F1j.client-fee-equals-validator-fee-C-limit-300000", "C [limit 300000, price 1e6, heap, SPL pay, Op 7]", (ag) => [ComputeBudgetProgram.setComputeUnitLimit({ units: 300_000 }), pr(1_000_000n), heap, pay10(), ag.op7()]],
    ];
    for (const [rid, nm, mk] of mixes) {
      const { ag } = await sale(); const t = await txFor(bob.publicKey, mk(ag));
      const said = ag.clientSays(t, payment, { maxFeeLamports: 0n }).find((x) => x.includes("the fee can reach"));
      const claimed = said ? BigInt(/can reach (\d+) lamports/.exec(said)![1]) : -1n;
      let charged = -1n, note = "";
      try { const sig = await sendAndConfirmTransaction(conn, t, [bob, alice], { commitment: "confirmed" }); const info = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }); charged = BigInt(info?.meta?.fee ?? -1); }
      catch (e: any) { note = ` (send: ${errText(e).slice(0, 100)})`; }
      check(rid, claimed > 0n && claimed === charged, `${nm}: client says the fee can reach ${claimed}; the validator charged ${charged}${note}`);
    }
  }

  // ================= F1k-F1n (lane addon-custody-pass; council r16/r17 stated limit "surfpool's fee for precompile mixes ASSUMED", r17 notes 4 and 5): measured on the
  // simnet (live mainnet feature set). The buyer pays the fee; the client's number is read from its fee flag (cap 0) and compared with meta.fee of the landed
  // transaction. Precompile instructions carry valid signatures, so the sale itself lands.
  {
    const msgB = (t: string) => Buffer.from(`custody fee row ${t}`);
    const ed1 = (t: string) => Ed25519Program.createInstructionWithPrivateKey({ privateKey: Keypair.generate().secretKey, message: msgB(t) });
    /** secp256k1's offsets name the instruction that holds the data: `at` = this instruction's index in the transaction */
    const k1 = (t: string, at: number) => Secp256k1Program.createInstructionWithPrivateKey({ privateKey: Uint8Array.from(Keypair.generate().secretKey.subarray(0, 32)), message: msgB(t), instructionIndex: at });
    /** one ed25519 instruction with TWO signatures (data[0] = 2), built from two one-signature instructions (layout: count, pad, 14-byte offsets per signature,
     *  then public key 32 B, signature 64 B, message; instruction index 0xffff = this instruction) */
    const ed2 = () => { const a = ed1("a").data, b = ed1("bb").data; const parts = [a, b].map((d) => ({ pk: d.subarray(16, 48), sig: d.subarray(48, 112), m: d.subarray(112) }));
      const head = Buffer.alloc(2 + 14 * 2); head[0] = 2; let off = head.length; const body: Buffer[] = [];
      parts.forEach((q, i) => { const o = 2 + 14 * i, pk = off, sg = pk + 32, ms = sg + 64;
        head.writeUInt16LE(sg, o); head.writeUInt16LE(0xffff, o + 2); head.writeUInt16LE(pk, o + 4); head.writeUInt16LE(0xffff, o + 6); head.writeUInt16LE(ms, o + 8); head.writeUInt16LE(q.m.length, o + 10); head.writeUInt16LE(0xffff, o + 12);
        body.push(Buffer.from(q.pk), Buffer.from(q.sig), Buffer.from(q.m)); off = ms + q.m.length; });
      return new TransactionInstruction({ programId: Ed25519Program.programId, keys: [], data: Buffer.concat([head, ...body]) }); };
    const pr = (m: bigint) => ComputeBudgetProgram.setComputeUnitPrice({ microLamports: m });
    const pr10 = new TransactionInstruction({ programId: ComputeBudgetProgram.programId, keys: [], data: Buffer.concat([pr(1_000_000n).data, Buffer.from([7])]) });   // 10-byte SetComputeUnitPrice(1e6)
    /** sign with buyer + seller, send without preflight, then read meta.fee / meta.err and the buyer's SOL change */
    const sendRaw = async (t: Transaction) => { t.sign(bob, alice); const b0 = await bal(bob.publicKey);
      try { const sig = await conn.sendRawTransaction(t.serialize(), { skipPreflight: true }); await conn.confirmTransaction(sig, "confirmed").catch(() => null);
        const info = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
        return { fee: info ? BigInt(info.meta?.fee ?? -1) : null, err: info ? JSON.stringify(info.meta?.err ?? null) : "not found", spent: BigInt(b0 - (await bal(bob.publicKey))) }; }
      catch (e: any) { return { fee: null, err: `send refused: ${errText(e).slice(0, 100)}`, spent: BigInt(b0 - (await bal(bob.publicKey))) }; } };
    const mixes: [string, string, (ag: any) => TransactionInstruction[]][] = [
      ["F1k.client-fee-equals-validator-fee-D-ed25519-secp256k1-precompiles", "D [price 1e6, ed25519 1 sig, secp256k1 1 sig, SPL pay, Op 7] (no limit)", (ag) => [pr(1_000_000n), ed1("d"), k1("d", 2), pay10(), ag.op7()]],
      ["F1l.client-fee-equals-validator-fee-E-ed25519-two-signatures-in-one-instruction", "E [price 1e6, ed25519 data[0] = 2, SPL pay, Op 7] (no limit)", (ag) => [pr(1_000_000n), ed2(), pay10(), ag.op7()]],
      ["F1m.client-fee-equals-validator-fee-F-ten-byte-cu-price-counted", "F [10-byte SetComputeUnitPrice 1e6, SPL pay, Op 7] (no limit; the client flags the form and counts its price)", (ag) => [pr10, pay10(), ag.op7()]],
    ];
    for (const [rid, nm, mk] of mixes) {
      const { ag } = await sale(); const t = await txFor(bob.publicKey, mk(ag));
      const said = ag.clientSays(t, payment, { maxFeeLamports: 0n }).find((x) => x.includes("the fee can reach"));
      const claimed = said ? BigInt(/can reach (\d+) lamports/.exec(said)![1]) : -1n;
      const r = await sendRaw(t);
      check(rid, claimed > 0n && r.fee === claimed && r.err === "null", `${nm}: client says the fee can reach ${claimed}; the validator charged ${r.fee} (meta.err ${r.err}; buyer SOL -${r.spent})`);
    }
    // F1n: a RequestHeapFrame of 1000 B (Agave: 32 KiB..256 KiB, multiple of 1 KiB) -> the client says the sale cannot land, gives no fee figure; the simnet does not land it and the buyer pays nothing
    { const { ag } = await sale(); const t = await txFor(bob.publicKey, [ComputeBudgetProgram.requestHeapFrame({ bytes: 1000 }), pr(1_000_000n), pay10(), ag.op7()]);
      const said = ag.clientSays(t, payment, { maxFeeLamports: 0n }); const r = await sendRaw(t);
      check("F1n.invalid-heap-flagged-not-landed-buyer-pays-nothing", said.some((x) => x.includes("Agave rejects this transaction before it charges a fee")) && !said.some((x) => x.includes("the fee can reach")) && r.fee === null && r.spent === 0n,
        `[heap 1000, price 1e6, SPL pay, Op 7]: client -> [${said.join("; ")}]; simnet: fee ${r.fee} (${r.err}), buyer SOL -${r.spent}`); }
  }

  // ================= F2 (r5 veto A1 = R4-7): buyer-funded ATAs of seller keys
  {
    const { pos, bobTok, ag } = await sale();
    const wallets = [Keypair.generate(), Keypair.generate(), Keypair.generate()];
    const atas = wallets.map((w) => getAssociatedTokenAddressSync(MINT, w.publicKey));
    const ataIxs = wallets.map((w, i) => createAssociatedTokenAccountIdempotentInstruction(bob.publicKey, atas[i], w.publicKey, MINT));
    const tx = await txFor(alice.publicKey, [BIG_CU, pay10(), ...ataIxs, ag.op7()]);
    const said = ag.clientSays(tx, payment); const b0 = await bal(bob.publicKey), a0 = await bal(alice.publicKey);
    let after = "";
    if (said.length === 0) { const e = await land(tx, [alice, bob]); const lost = b0 - (await bal(bob.publicKey));
      let reclaimed = 0;
      if (!e) { await send(wallets.map((w, i) => createCloseAccountInstruction(atas[i], alice.publicKey, w.publicKey)), wallets); reclaimed = (await bal(alice.publicKey)) - a0; }
      after = `; co-signed and sent: ${why(e)}, buyer SOL -${lost} lamports (buyer is not the fee payer), seller reclaimed ${reclaimed} by closing the ATAs`; }
    check("F2a.buyer-funded-seller-atas-flagged", said.length > 0, `3 CreateIdempotent ATAs (funder = buyer, wallet = seller-owned keys): client -> [${said.join("; ")}]${after}`);
  }
  {
    const pos = await openPos(alice); await fund(pos, 200_000_000n);
    const nftAta = getAssociatedTokenAddressSync(pos.nft, bob.publicKey);
    const ag = await agree(pos, alice.publicKey, bob.publicKey, nftAta, 0n, 0n);
    const mine = createAssociatedTokenAccountIdempotentInstruction(bob.publicKey, nftAta, bob.publicKey, pos.nft);
    const tx = await txFor(alice.publicKey, [pay10(), mine, ag.op7()]);
    const said = ag.clientSays(tx, payment);
    const e = said.length === 0 ? await land(tx, [alice, bob]) : null;
    check("F2b.buyer-own-nft-ata-sale-lands", said.length === 0 && !e && (await tokBal(nftAta)) === 1n, `[payment, ATA create (funder = wallet = buyer, mint = NFT), Op 7 -> that ATA]: client -> [${said.join("; ")}]; ${said.length === 0 ? why(e) : "not sent"}`);
    const other = createAssociatedTokenAccountIdempotentInstruction(bob.publicKey, getAssociatedTokenAddressSync(MINT, bob.publicKey), bob.publicKey, MINT);
    const sOther = ag.clientSays(await txFor(alice.publicKey, [pay10(), other, ag.op7()]), payment);
    check("F2c.buyer-ata-of-another-mint-flagged", sOther.length > 0, `ATA create for wallet = buyer but mint = USDC (not the NFT mint): client -> [${sOther.join("; ")}]`);
    const sellerOwn = createAssociatedTokenAccountIdempotentInstruction(alice.publicKey, getAssociatedTokenAddressSync(MINT, alice.publicKey), alice.publicKey, MINT);
    const sFine = ag.clientSays(await txFor(alice.publicKey, [pay10(), sellerOwn, mine, ag.op7()]), payment);
    check("F2e.others-own-ata-not-flagged", sFine.length === 0, `the seller's own ATA create (funder = wallet = seller) next to the buyer's own NFT ATA: client -> [${sFine.join("; ")}]`);
  }

  // ================= F3 (same class): a delegate of the buyer's payment account spends it without naming the buyer
  {
    const { pos, bobTok, ag } = await sale();
    await send([createApproveInstruction(bobUsdc, alice.publicKey, bob.publicKey, 500_000_000n)], [bob]);   // an earlier approval (or one inside a signed tx of the buyer)
    const del = createTransferInstruction(bobUsdc, aliceTok, alice.publicKey, 500_000_000n);   // authority = the delegate (the seller): the buyer's key is not in the instruction
    const tx = await txFor(alice.publicKey, [pay10(), del, ag.op7()]);
    const said = ag.clientSays(tx, payment); const u0 = await tokBal(bobUsdc);
    let after = "";
    if (said.length === 0) { const e = await land(tx, [alice, bob]); after = `; sent: ${why(e)}, buyer USDC ${u0} -> ${await tokBal(bobUsdc)} (paid ${u0 - (await tokBal(bobUsdc))} for an agreed 10)`; }
    check("F3a.delegate-spend-of-payment-source-flagged", said.length > 0, `[payment 10, SPL transfer 500 by the seller as delegate of the buyer's account, Op 7]: client -> [${said.join("; ")}]${after}`);
    await send([createApproveInstruction(bobUsdc, alice.publicKey, bob.publicKey, 0n)], [bob]).catch(() => {});
  }

  // ================= K (r5 #2): the mark moves with K unchanged (price step exactly offset by funding)
  const fundingCfg = 1000n << 32n;   // maxFunding8hBps = 1000 (Core cap), no base rate / deadband / decay
  const kneutral = async (bound: bigint, id: string, wantLand: boolean) => {
    const MKTF = await mkMarket(alice.publicKey, 75n, { fundingCfg }); const pos = await legPos(MKTF); const bobTok = await nftDest(pos, bob.publicKey);
    const ag = await agree(pos, alice.publicKey, bob.publicKey, bobTok, 0n, bound);
    const mk0 = await acct(MKTF);
    for (let i = 0; i < 60; i++) await nextSlot();   // let dt grow so the funding cap covers the step
    const p0 = mk0.readBigUInt64LE(80), cap = (p0 * 100_000n * 40n) / (1_000_000n * 72_000n), diff = cap > 5000n ? 5000n : cap;
    const e1 = await attempt([updateOracle(P, { market: MKTF, oracleAuth: alice.publicKey, price: p0 - diff, fundingSign: 1, fundingE6: diff * 10_000n })], [alice]);   // this Core takes the funding of an update in K units (1/10,000 of a price unit)
    const mk1 = await acct(MKTF);
    const kSame = mk1.readBigUInt64LE(264) === mk0.readBigUInt64LE(264) && mk1.readBigUInt64LE(256) === mk0.readBigUInt64LE(256);
    const moved = mk1.readBigUInt64LE(80) !== mk0.readBigUInt64LE(80);
    const e = await attempt([ag.op7()], [alice, bob]); const landed = (await tokBal(bobTok)) === 1n;
    const okStep = e1 === null && kSame && moved;
    check(id, okStep && (wantLand ? landed && e === null : !landed && (ABI < 6 || customCode(e) === CERR.valueDrift)),
      `seller steps mark ${p0} -> ${p0 - diff} with shorts paying funding ${diff} (step ${why(e1)}; K unchanged ${kSame}, mark moved ${moved}); maxValueDrop 0, maxMarkMove ${bound}: committed sale ${why(e)}${wantLand ? "" : ` (want refused ${CERR.valueDrift})`}`);
  };
  await kneutral(1000n, "K1a.k-neutral-mark-step-beyond-bound-refused", false);
  if (ABI >= 6) await kneutral(5000n, "K1b.k-neutral-mark-step-inside-bound-lands", true);
  if (ABI >= 6) {
    const MKT = await mkMarket(oracle.publicKey, 50n); const pos = await legPos(MKT); const bobTok = await nftDest(pos, bob.publicKey);
    const a2 = await agree(pos, alice.publicKey, bob.publicKey, bobTok, 0n, 0n);
    const tx = await txFor(alice.publicKey, [pay10(), a2.op7()]);
    const wrongMark = { ...a2.commit, legs: a2.commit.legs.map((l: any) => ({ ...l, mark: l.mark + 1n })) };
    const biggerBound = { ...a2.commit, maxMarkMove: 1n };
    const sm = a2.clientSays(await txFor(alice.publicKey, [pay10(), a2.op7({ commit: wrongMark })]), payment), sb = a2.clientSays(await txFor(alice.publicKey, [pay10(), a2.op7({ commit: biggerBound })]), payment);
    check("K1c.client-flags-mark-and-bound-mismatch", a2.clientSays(tx, payment).length === 0 && sm.some((x) => x.includes("mark")) && sb.some((x) => x.includes("maxMarkMove")), `honest -> [${a2.clientSays(tx, payment).join("; ")}]; wrong committed mark -> [${sm.join("; ")}]; bigger maxMarkMove -> [${sb.join("; ")}]`);
    const v5 = legacy.encodeTransfer(legacy.saleCommit(await legacy.snapshotPosition(conn, CP, pos.rec), { maxValueDrop: 0n }));
    const ix6 = a2.op7(); const e5 = await attempt([new TransactionInstruction({ programId: CP, keys: ix6.keys, data: Buffer.from(v5) })], [alice, bob]);
    check("K1d.v5-data-form-refused", customCode(e5) === CERR.badParams, `the v5 data (49 + 9n = ${v5.length} B): ${why(e5)} (want ${CERR.badParams})`);
    const v6ok = await attempt([pay10(), a2.op7()], [alice, bob]);
    check("K1e.honest-leg-sale-lands", v6ok === null && (await tokBal(bobTok)) === 1n, `[payment, Op 7] with maxMarkMove 0 and an unmoved mark: ${why(v6ok)}`);
  }

  // ================= B (r5 #3): who can withdraw the backing of the position's PnL
  {
    const MKTI = await mkMarket(oracle.publicKey, 50n, { insuranceAuth: alice.publicKey });
    const pos = await legPos(MKTI);
    const vp = ABI >= 6 ? await custody.verifyPosition(conn, CP, pos.rec, { percolator: P, dex: DEX, sellerTok: pos.tok, seller: alice.publicKey })
      : await legacy.verifyPosition(conn, CP, pos.rec, { percolator: P, dex: DEX, sellerTok: pos.tok, seller: alice.publicKey });
    check("B1.insurance-authority-seller-flagged", vp.some((x: string) => x.includes("insurance authority")), `market with insuranceAuth = the seller: verifyPosition -> [${vp.join("; ")}]`);
    if (ABI >= 6) {
      const sn = await custody.snapshotPosition(conn, CP, pos.rec); const b = sn.legs[0].backing;
      check("B2.snapshot-reports-backing", typeof sn.unbackedClaims === "bigint" && b.insuranceAuth.equals(alice.publicKey), `legs[0].backing R_m ${b.realizedPool} I_m ${b.insurance} P+ ${b.totalPosPnl} covered ${b.covered} insuranceAuth = seller ${b.insuranceAuth.equals(alice.publicKey)}; unbackedClaims ${sn.unbackedClaims}`);
    }
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY FINDINGS5 E2E (ABI v${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY FINDINGS5 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
