/**
 * Self-attack (lane lean-custody-fix6) against the v7 head ELF + head client. NEW file; helpers copied from custody-findings6-e2e.ts.
 * A row is "ok" when the SAFE / promised behaviour holds; a FAIL row is a finding (or a regression).
 *  PX1 (PROP): is `marketBacking().covered` exactly Core's realizeWinnerPnl decision when the leg has a LAZY gain (K moved, not yet
 *       refreshed)? Core adds the gain to P+_m (creditSatGain) BEFORE deciding. Fronting off + insurance present, R_m = 0.
 *  GF  : buyer passes a gift commit as their expectation + a payment: does checkSaleTransaction flag it? then the seller front-runs.
 *  A1o : an outsider (not the holder) sends a gift-mode Op 7 with the holder's token account -> refused.
 *  A3w : outsider StartWindDown on the leg market before a gift lands -> gift still lands.
 *  A4c : a gift Op 7 signed before Close, landed after Close -> refused.
 *  R-*: regressions of O1 (matcher cleared on a gift), O7 (non-signing destOwner), O11 (bare [7]), O3 (plain SPL transfer of NFT),
 *       O10 (custody Withdraw after a gift Op 7 in the same tx).
 *  S2  : a clean priced sale with the buyer as fee payer: the client accepts it and the buyer pays exactly the default cap.
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount, createTransferInstruction,
  createInitializeMint2Instruction, createInitializeAccount3Instruction, createTransferCheckedInstruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, depositInsurance, refreshLeg, updateOracle, startWindDown } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import * as H6 from "../client/custody.js";
import { CERR, CUSTODY_REC_SIZE, deriveCustodyPda, deriveCfgPda, Holder } from "../client/custody.js";

const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const CP = new PublicKey(process.env.CUSTODY_ID!);
const [VAULT] = deriveDexVault(P, DEX); const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const send = (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))!.data as Buffer;
const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`.replace(/\s+/g, " ");
const customCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
const why = (e: any) => e ? `refused ${customCode(e) ?? errText(e).slice(0, 140)}` : "LANDED";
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
  await send([H6.open(CP, { rec: rec.kp.publicKey, opener: opener.publicKey, percolator: P, custodyPda: pda, dex: DEX, portfolio: pfl.kp.publicKey,
    nftMint: nft.publicKey, openerTok: tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump, cfg: CFG })], [rec.kp, opener]);
  return { rec: rec.kp.publicKey, pfl: pfl.kp.publicKey, nft: nft.publicKey, tok: tok.publicKey, pda };
}
const H = (pos: Pos, holder: PublicKey, t: PublicKey): Holder => ({ rec: pos.rec, holder, holderTok: t, percolator: P, custodyPda: pos.pda });

async function main() {
  console.log(`self-attack6 e2e: core ${P.toBase58()} custody ${CP.toBase58()}`);
  const alice = Keypair.generate(), bob = Keypair.generate(), mallory = Keypair.generate(), oracle = Keypair.generate(), sink = Keypair.generate(), griefer = Keypair.generate();
  for (const k of [alice, bob, mallory, griefer]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 500_000_000 })], []);
  await send([H6.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
  const aliceTok = await createTokAccount(conn, funder, MINT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const bobUsdc = await createTokAccount(conn, funder, MINT, bob.publicKey, Keypair.generate(), { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, aliceTok, funder, 3_000_000_000_000n, [], { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, bobUsdc, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const params = (mv: bigint, extra: any = {}) => ({ initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: mv, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, rewardRecipient: sink.publicKey, ...extra });
  const mkMarket = async (auth: PublicKey, mv: bigint, extra: any = {}) => { const m = await newAcct(P, MARKET_SIZE);
    await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: auth, params: params(mv, extra) })], [m.kp]); return m.kp.publicKey; };
  const puppet = async () => { const a = await newAcct(P, PORTFOLIO_SIZE);
    await send([a.ix, initPortfolio(P, { dex: DEX, portfolio: a.kp.publicKey, owner: mallory.publicKey }),
      depositCollateral(P, V, { portfolio: a.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: 5_000_000_000n })], [a.kp, alice, mallory]); return a.kp.publicKey; };
  const fund = (pos: Pos, amount: bigint) => send([depositCollateral(P, V, { portfolio: pos.pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount })], [alice]);
  const tr = (pos: Pos, mkt: PublicKey, side: 0 | 1, mode: number, qty: bigint, other: PublicKey) => H6.trade(CP, H(pos, alice.publicKey, pos.tok),
    { dex: DEX, market: mkt, custodyPortfolio: pos.pfl, otherPortfolio: other, otherOwner: mallory.publicKey, side, mode, qty });
  const nftDest = (pos: Pos, owner: PublicKey) => createTokAccount(conn, funder, pos.nft, owner, Keypair.generate(), { commitment: "confirmed" });
  const legPos = async (mkt: PublicKey) => { const pos = await openPos(alice); await fund(pos, 300_000_000n); await send([tr(pos, mkt, 1, TRADE_MODE.OPEN, 20_000_000n, await puppet())], [alice, mallory]); return pos; };
  const plainPos = async () => { const pos = await openPos(alice); await fund(pos, 100_000_000n); return pos; };
  const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
  const gift = (pos: Pos, dest: PublicKey, deadline: bigint, destOwner = bob.publicKey, destOwnerSigns = true) =>
    H6.transfer(CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner, destOwnerSigns, commit: H6.giftCommit(deadline), markets: [] });
  const wd = (pos: Pos, holder: PublicKey, tok: PublicKey, dest: PublicKey, amount: bigint) =>
    H6.withdraw(CP, H(pos, holder, tok), { dex: DEX, portfolio: pos.pfl, destTok: dest, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount, markets: [] });
  const bal = (k: PublicKey) => conn.getBalance(k, "confirmed");

  // ===== PX1 (PROP): covered vs Core when the leg's gain is still LAZY (not yet in P+_m)
  try {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 0n });
    await send([depositInsurance(P, V, { market: MKT, depositor: alice.publicKey, sourceToken: aliceTok, amount: 1_000_000_000n })], [alice]);
    const pos = await legPos(MKT); const p0 = (await acct(MKT)).readBigUInt64LE(80);
    await nextSlot(); const es = await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: p0 - 500_000n })], [alice]);
    const sn = await H6.snapshotPosition(conn, CP, pos.rec); const l = sn.legs[0]; const b = l.backing;
    const vp: string[] = await H6.verifyPosition(conn, CP, pos.rec, { percolator: P, dex: DEX });
    await nextSlot(); const er = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: pos.pfl })], [griefer]);
    const sn2 = await H6.snapshotPosition(conn, CP, pos.rec); const paid = sn2.capital - sn.capital; const b2 = sn2.legs[0].backing;
    const flagged = vp.some((x) => x.includes("would not pay"));
    const coreWouldPayAll = paid >= l.lazyPnl;
    check("PX1.covered-equals-core-with-lazy-gain", es === null && er === null && l.lazyPnl > 0n && (b.covered === coreWouldPayAll) && (sn.unbackedClaims === (coreWouldPayAll ? 0n : l.posPnl + l.lazyPnl)) && (flagged === !coreWouldPayAll),
      `step ${why(es)}; BEFORE refresh: lazyPnl ${l.lazyPnl}, posPnl ${l.posPnl}, R_m ${b.realizedPool}, I_m ${b.insurance}, P+ ${b.totalPosPnl}, maxFrontBps ${b.maxFrontBps}; client covered ${b.covered}, unbackedClaims ${sn.unbackedClaims}, value ${sn.value}; verifyPosition "would not pay" ${flagged}. ` +
      `Outsider refresh ${why(er)}: Core paid ${paid} into capital, posPnl now ${sn2.legs[0].posPnl} (pending), P+ now ${b2.totalPosPnl}, client covered NOW ${b2.covered}, unbackedClaims NOW ${sn2.unbackedClaims}`);
  } catch (e: any) { check("PX1.covered-equals-core-with-lazy-gain", false, `harness error ${errText(e).slice(0, 200)}`); }

  // ===== GF: buyer uses a GIFT commit as their expectation while paying; seller front-runs a full withdraw
  try {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey); const dl = (await slotNow()) + 150n;
    const t = new Transaction().add(createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n), gift(pos, bobTok, dl));
    t.feePayer = alice.publicKey; t.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
    const said = H6.checkSaleTransaction(t, { program: CP, rec: pos.rec, buyer: bob.publicKey, destTok: bobTok, commit: H6.giftCommit(dl), payment: { kind: "spl", source: bobUsdc, dest: aliceTok, amount: 10_000_000n } });
    t.partialSign(bob); // buyer co-signs after the client check
    const cap0 = (await H6.snapshotPosition(conn, CP, pos.rec)).capital;
    const ew = await attempt([wd(pos, alice.publicKey, pos.tok, aliceTok, cap0)], [alice]);   // seller front-run
    t.partialSign(alice); const b0 = await tokBal(bobUsdc); let el: any = null;
    try { await sendAndConfirmTransaction(conn, t, [alice, bob], { commitment: "confirmed" }); } catch (x) { el = x; }
    const capAfter = (await H6.snapshotPosition(conn, CP, pos.rec)).capital; const bobPaid = b0 - (await tokBal(bobUsdc));
    check("GF.client-flags-payment-with-gift-commit", said.length > 0,
      `client(check with commit = giftCommit + payment 10 USDC) -> [${said.join("; ")}]; seller front-runs withdraw ${cap0}: ${why(ew)}; sale ${why(el)}: buyer paid ${bobPaid} USDC units, holds NFT ${(await tokBal(bobTok)) === 1n}, portfolio capital ${capAfter}`);
  } catch (e: any) { check("GF.client-flags-payment-with-gift-commit", false, `harness error ${errText(e).slice(0, 200)}`); }

  // ===== A1o: an outsider cannot use gift mode on someone else's position
  try {
    const pos = await plainPos(); const malTok = await nftDest(pos, mallory.publicKey);
    const ix = H6.transfer(CP, H(pos, mallory.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: malTok, destOwner: mallory.publicKey, commit: H6.giftCommit((await slotNow()) + 150n), markets: [] });
    const e = await attempt([ix], [mallory]);
    check("A1o.outsider-gift-refused", e !== null && (await tokBal(malTok)) === 0n && (await tokBal(pos.tok)) === 1n, `mallory signs a gift Op 7 naming alice's frozen holderTok, dest = mallory: ${why(e)} (want ${CERR.notHolder})`);
  } catch (e: any) { check("A1o.outsider-gift-refused", false, `harness error ${errText(e).slice(0, 200)}`); }

  // ===== A3w: outsider StartWindDown (permissionless when allowed) on the leg market between signing and landing a gift
  try {
    const MKT = await mkMarket(oracle.publicKey, 50n, { maxStaleness: 1n }); const pos = await openPos(alice); await fund(pos, 300_000_000n); const pp = await puppet();
    await nextSlot(); await send([updateOracle(P, { market: MKT, oracleAuth: oracle.publicKey, price: 100_000_000n }), tr(pos, MKT, 1, TRADE_MODE.OPEN, 20_000_000n, pp)], [alice, mallory, oracle]);
    const bobTok = await nftDest(pos, bob.publicKey);
    const ix = gift(pos, bobTok, (await slotNow()) + 300n); await nextSlot(); await nextSlot(); await nextSlot();
    const st0 = (await acct(MKT))[4]; const ewd = await attempt([startWindDown(P, { market: MKT })], [griefer]); const st1 = (await acct(MKT))[4];
    const e = await attempt([ix], [alice, bob]);
    check("A3w.gift-lands-after-outsider-winddown", e === null && (await tokBal(bobTok)) === 1n, `market status ${st0} -> ${st1} (StartWindDown by outsider ${why(ewd)}); gift: ${why(e)}`);
  } catch (e: any) { check("A3w.gift-lands-after-outsider-winddown", false, `harness error ${errText(e).slice(0, 200)}`); }

  // ===== A4c: a gift signed before Close cannot land after Close
  try {
    const pos = await openPos(alice); const bobTok = await nftDest(pos, bob.publicKey); const ix = gift(pos, bobTok, (await slotNow()) + 300n);
    const ec = await attempt([H6.close(CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, tokenProgram: TOKEN_PROGRAM_ID })], [alice]);
    const e = await attempt([ix], [alice, bob]);
    check("A4c.gift-after-close-refused", ec === null && e !== null, `close ${why(ec)}; old gift Op 7: ${why(e)}`);
  } catch (e: any) { check("A4c.gift-after-close-refused", false, `harness error ${errText(e).slice(0, 200)}`); }

  // ===== R-O1: gift clears the old holder's matcher binding
  try {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey); const ctx = Keypair.generate().publicKey; await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: ctx, lamports: await rent(0) })], []);  // #392: ctx must exist
    const es = await attempt([H6.setMatcher(CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, matcherCtx: ctx })], [alice]);
    const bound = !(await acct(pos.pfl)).subarray(112, 144).every((x) => x === 0);
    const e = await attempt([gift(pos, bobTok, (await slotNow()) + 150n)], [alice, bob]); const cleared = (await acct(pos.pfl)).subarray(112, 144).every((x) => x === 0);
    check("R-O1.gift-clears-matcher", es === null && bound && e === null && cleared, `setMatcher ${why(es)} (bound ${bound}); gift ${why(e)}; matcherCtx cleared ${cleared}`);
  } catch (e: any) { check("R-O1.gift-clears-matcher", false, `harness error ${errText(e).slice(0, 200)}`); }

  // ===== R-O7: a gift to a non-signing destOwner is refused
  try {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const e = await attempt([gift(pos, bobTok, (await slotNow()) + 150n, bob.publicKey, false)], [alice]);
    check("R-O7.gift-to-nonsigner-refused", e !== null && (await tokBal(bobTok)) === 0n, `gift with destOwner not signing: ${why(e)}`);
  } catch (e: any) { check("R-O7.gift-to-nonsigner-refused", false, `harness error ${errText(e).slice(0, 200)}`); }

  // ===== R-O11: bare [7] and 57 B with zero snapshot but only one bound maxed, both refused (987 / 993); 56 B refused
  try {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const g = gift(pos, bobTok, (await slotNow()) + 150n);
    const bare = new TransactionInstruction({ programId: CP, keys: g.keys, data: Buffer.from([7]) });
    const short = new TransactionInstruction({ programId: CP, keys: g.keys, data: g.data.subarray(0, 56) });
    const long = new TransactionInstruction({ programId: CP, keys: g.keys, data: Buffer.concat([g.data, Buffer.alloc(1)]) });
    const e1 = await attempt([bare], [alice, bob]), e2 = await attempt([short], [alice, bob]), e3 = await attempt([long], [alice, bob]);
    check("R-O11.bare-and-off-length-refused", customCode(e1) === CERR.badParams && customCode(e2) === CERR.badParams && customCode(e3) === CERR.badParams && (await tokBal(bobTok)) === 0n,
      `[7]: ${why(e1)}; 56 B: ${why(e2)}; 58 B gift+1: ${why(e3)} (want ${CERR.badParams} x3)`);
  } catch (e: any) { check("R-O11.bare-and-off-length-refused", false, `harness error ${errText(e).slice(0, 200)}`); }

  // ===== R-O3: plain SPL transfer of the frozen NFT is refused
  try {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const e = await attempt([createTransferCheckedInstruction(pos.tok, pos.nft, bobTok, alice.publicKey, 1n, 0)], [alice]);
    check("R-O3.plain-spl-transfer-refused", e !== null && (await tokBal(bobTok)) === 0n, `SPL TransferChecked of the NFT: ${why(e)}`);
  } catch (e: any) { check("R-O3.plain-spl-transfer-refused", false, `harness error ${errText(e).slice(0, 200)}`); }

  // ===== R-O10: [gift Op 7, custody Withdraw by the new holder to the seller] refused 995 (nothing after Op 7)
  try {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const e = await attempt([gift(pos, bobTok, (await slotNow()) + 150n), wd(pos, bob.publicKey, bobTok, aliceTok, 50_000_000n)], [alice, bob]);
    check("R-O10.after-gift-withdraw-refused-995", customCode(e) === CERR.notLastIx && (await tokBal(bobTok)) === 0n, `[gift, withdraw by bob to alice]: ${why(e)} (want ${CERR.notLastIx})`);
  } catch (e: any) { check("R-O10.after-gift-withdraw-refused-995", false, `harness error ${errText(e).slice(0, 200)}`); }

  // ===== S2: clean priced sale, buyer = fee payer, default cap = 2 x 5000; client accepts; measured fee
  try {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const sn = await H6.snapshotPosition(conn, CP, pos.rec); const commit = H6.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n });
    const t = new Transaction().add(createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n),
      H6.transfer(CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: bobTok, destOwner: bob.publicKey, commit }));
    t.feePayer = bob.publicKey; t.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
    const said = H6.checkSaleTransaction(t, { program: CP, rec: pos.rec, buyer: bob.publicKey, destTok: bobTok, commit, payment: { kind: "spl", source: bobUsdc, dest: aliceTok, amount: 10_000_000n } });
    const l0 = await bal(bob.publicKey), u0 = await tokBal(bobUsdc); let e: any = null;
    try { await sendAndConfirmTransaction(conn, t, [bob, alice], { commitment: "confirmed" }); } catch (x) { e = x; }
    const fee = l0 - (await bal(bob.publicKey)), usdc = u0 - (await tokBal(bobUsdc));
    check("S2.clean-sale-buyer-pays-at-most-cap", said.length === 0 && e === null && fee <= 10000 && usdc === 10_000_000n, `client -> [${said.join("; ")}]; sale ${why(e)}; buyer paid ${fee} lamports fee (cap 10000) and ${usdc} USDC units`);
  } catch (e: any) { check("S2.clean-sale-buyer-pays-at-most-cap", false, `harness error ${errText(e).slice(0, 200)}`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nSELF-ATTACK6 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); process.exit(1); });
