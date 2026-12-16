/**
 * Fail-first repro of council lean-custody-r1 findings 1-3 (PositionCustody), runnable against BOTH custody ABIs so the same
 * rows go RED on the reviewed ELF a9e12c23 (CUSTODY_ABI=1) and GREEN on the fix (CUSTODY_ABI=2). Toly's Core is unmodified.
 *  F1 (CRITICAL): the seller binds a matcher ctx she controls (Toly's test EvilMatcher, attackMode 6 = execPrice 2*mark), sells the NFT,
 *     then calls Core Op 23 directly with the buyer's custody portfolio as LP. Want: the sale is only possible through custody, the
 *     binding is gone after it, the drain is refused and the buyer's capital is intact.
 *  F2 (MED): Open against a foreign Dex on the real Core, and against a fake Core (a second deployment of the same Core bytes)
 *     with its own Dex. Want: refused by the v2 pins; and the client-side verifyPosition flags anything not genuine.
 *  F3 (LOW): the holder burns the NFT outside Close (position stranded), and Close leaves the NFT token-account rent behind.
 * Env: as custody-e2e.ts + CUSTODY_ABI (1|2), EVIL_ID (EvilMatcher program), FAKECORE_ID (2nd Core deployment).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount, createMint,
  createInitializeMint2Instruction, createInitializeAccount3Instruction, createTransferInstruction, createBurnInstruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, tradeWithMatcher, withdrawCollateral, initDex } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, DEX_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import * as custody from "../client/custody.js";
import { CERR, CUSTODY_REC_SIZE, deriveCustodyPda, deriveCfgPda, Holder } from "../client/custody.js";

const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const CP = new PublicKey(process.env.CUSTODY_ID!), EVIL = new PublicKey(process.env.EVIL_ID!), FAKE = new PublicKey(process.env.FAKECORE_ID!);
const ABI = Number(process.env.CUSTODY_ABI ?? "2");
const [VAULT] = deriveDexVault(P, DEX); const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const send = (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))!.data as Buffer;
const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const lam = async (k: PublicKey) => BigInt(await conn.getBalance(k, "confirmed"));
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`.replace(/\s+/g, " ");
const customCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
async function newAcct(owner: PublicKey, size: number) { const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rent(size), space: size, programId: owner }) }; }
async function rpc(method: string, params: any[]) { const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) }); return r.json(); }
type Row = { id: string; ok: boolean; detail: string }; const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
/** try a transaction: returns null if it landed, else the error */
async function attempt(ixs: TransactionInstruction[], s: Keypair[]) { try { await send(ixs, s); return null; } catch (e: any) { return e; } }

const [CFG] = deriveCfgPda(CP);
/** Open a custody position for `opener` on (core, dex) with the ABI's account set; returns null on success or the error */
async function openPos(opener: Keypair, core = P, dex = DEX) {
  const rec = await newAcct(CP, CUSTODY_REC_SIZE), pfl = await newAcct(core, PORTFOLIO_SIZE), nft = Keypair.generate(), tok = Keypair.generate();
  const [pda, bump] = deriveCustodyPda(CP, rec.kp.publicKey);
  await send([rec.ix, pfl.ix,
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: nft.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeMint2Instruction(nft.publicKey, 0, pda, ABI >= 2 ? pda : null, TOKEN_PROGRAM_ID),
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: tok.publicKey, lamports: await rent(ACCOUNT_SIZE), space: ACCOUNT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeAccount3Instruction(tok.publicKey, nft.publicKey, opener.publicKey, TOKEN_PROGRAM_ID)], [rec.kp, pfl.kp, nft, tok]);
  const err = await attempt([custody.open(CP, { rec: rec.kp.publicKey, opener: opener.publicKey, percolator: core, custodyPda: pda, dex, portfolio: pfl.kp.publicKey,
    nftMint: nft.publicKey, openerTok: tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump, cfg: ABI >= 2 ? CFG : undefined })], [rec.kp, opener]);
  return { err, rec: rec.kp.publicKey, pfl: pfl.kp.publicKey, nft: nft.publicKey, tok: tok.publicKey, pda };
}
/** Sell: a plain SPL transfer if the ABI allows it (v1), otherwise custody Op 7 (v2). Returns how it was sold. */
async function sell(pos: { rec: PublicKey; pfl: PublicKey; nft: PublicKey; tok: PublicKey; pda: PublicKey }, seller: Keypair, buyerTok: PublicKey, buyer: Keypair) {
  const plain = await attempt([createTransferInstruction(pos.tok, buyerTok, seller.publicKey, 1n)], [seller]);
  if (!plain) return { via: "plain SPL transfer", plainErr: null as any };
  const h: Holder = { rec: pos.rec, holder: seller.publicKey, holderTok: pos.tok, percolator: P, custodyPda: pos.pda };
  await send([await custody.transferPinnedNow(conn, CP, h, { portfolio: pos.pfl, nftMint: pos.nft, destTok: buyerTok, destOwner: buyer.publicKey })], [seller, buyer]);
  return { via: "custody Transfer (Op 7)", plainErr: plain };
}

async function main() {
  console.log(`custody findings e2e (ABI v${ABI}): core ${P.toBase58()} custody ${CP.toBase58()} evil ${EVIL.toBase58()} fakeCore ${FAKE.toBase58()}`);
  const alice = Keypair.generate(), mallory = Keypair.generate() /* alice's 2nd wallet */, bob = Keypair.generate(), oracle = Keypair.generate(), sink = Keypair.generate();
  for (const k of [alice, mallory, bob]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 100_000_000 })], []);
  if (ABI >= 2) await send([custody.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
  const aliceTok = await createTokAccount(conn, funder, MINT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const bobTok = await createTokAccount(conn, funder, MINT, bob.publicKey, Keypair.generate(), { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, aliceTok, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const mkt = await newAcct(P, MARKET_SIZE);
  await send([mkt.ix, createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params: { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, rewardRecipient: sink.publicKey } })], [mkt.kp]);
  const MKT = mkt.kp.publicKey;

  // ================= F1 (CRITICAL): seller keeps control through a matcher binding after selling the NFT
  {
    const ap = await newAcct(P, PORTFOLIO_SIZE); const APF = ap.kp.publicKey;
    await send([ap.ix, initPortfolio(P, { dex: DEX, portfolio: APF, owner: mallory.publicKey }), depositCollateral(P, V, { portfolio: APF, depositor: alice.publicKey, sourceToken: aliceTok, amount: 100_000_000n })], [ap.kp, alice, mallory]);
    const pos = await openPos(alice); if (pos.err) throw new Error(`F1 open failed: ${errText(pos.err)}`);
    const H = (holder: PublicKey, t: PublicKey): Holder => ({ rec: pos.rec, holder, holderTok: t, percolator: P, custodyPda: pos.pda });
    await send([depositCollateral(P, V, { portfolio: pos.pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount: 300_000_000n })], [alice]);
    const QTY = 2_000_000n;
    await send([custody.trade(CP, H(alice.publicKey, pos.tok), { dex: DEX, market: MKT, custodyPortfolio: pos.pfl, otherPortfolio: APF, otherOwner: mallory.publicKey, side: 1, mode: TRADE_MODE.OPEN, qty: QTY })], [alice, mallory]);
    // the attacker's matcher ctx (owned by EvilMatcher; the mode byte is set with surfpool's setAccount, standing in for the attacker matcher's own config ix)
    const ctx = Keypair.generate(); const data = Buffer.alloc(64); data[48] = 6;
    await rpc("surfnet_setAccount", [ctx.publicKey.toBase58(), { lamports: await rent(64), data: data.toString("hex"), owner: EVIL.toBase58(), executable: false }]);
    await send([custody.setMatcher(CP, H(alice.publicKey, pos.tok), { portfolio: pos.pfl, matcherCtx: ctx.publicKey })], [alice]);
    check("F1.0-seller-bound-evil-matcher", parsePortfolio(await acct(pos.pfl)).matcherCtx.equals(ctx.publicKey), `alice (holder) bound an EvilMatcher ctx she controls (allowed: it is her portfolio while she holds the NFT)`);
    const bobNft = await createTokAccount(conn, funder, pos.nft, bob.publicKey, Keypair.generate(), { commitment: "confirmed" });
    const sale = await sell(pos, alice, bobNft, bob);
    check("F1a.sale-only-through-custody", sale.via !== "plain SPL transfer" && customCode(sale.plainErr) === 17,
      `plain SPL transfer of the NFT: ${sale.plainErr ? `refused (SPL ${customCode(sale.plainErr)} AccountFrozen)` : "LANDED (custody never sees the holder change)"}; sold via ${sale.via}`);
    const pf0 = parsePortfolio(await acct(pos.pfl)), ap0 = parsePortfolio(await acct(APF));
    check("F1b.binding-gone-after-sale", pf0.matcherCtx.equals(PublicKey.default), `after the sale bob holds ${await tokBal(bobNft)}; portfolio.matcherCtx = ${pf0.matcherCtx.equals(ctx.publicKey) ? "STILL alice's EvilMatcher ctx" : pf0.matcherCtx.toBase58()}`);
    // ATTACK: alice (no NFT, never touches custody) calls Core Op 23 directly with bob's custody portfolio as the LP
    const twm = tradeWithMatcher(P, { dex: DEX, takerPortfolio: APF, taker: mallory.publicKey, lpPortfolio: pos.pfl, matcherProgram: EVIL, matcherCtx: ctx.publicKey,
      legs: [{ market: MKT, mode: TRADE_MODE.CLOSE, takerIsLong: true, maxQty: QTY, limitPrice: 1n }] });
    const atk = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: pos.pfl }), refreshLeg(P, { dex: DEX, market: MKT, portfolio: APF }), twm], [mallory]);
    const pf1 = parsePortfolio(await acct(pos.pfl)), ap1 = parsePortfolio(await acct(APF));
    check("F1c.seller-op23-drain-refused", customCode(atk) === 131, atk ? `alice's direct Core Op 23 against bob's portfolio refused (${customCode(atk) ?? errText(atk).slice(0, 80)}; Core invalidMatcher = 131: the LP binding is gone)` :
      `LANDED: bob's custody capital ${pf0.capital} -> ${pf1.capital}, alice's portfolio ${ap0.capital} -> ${ap1.capital}`);
    check("F1d.buyer-capital-intact", pf1.capital === pf0.capital && ap1.capital === ap0.capital, `bob's custody capital ${pf0.capital} -> ${pf1.capital}; alice's plain portfolio ${ap0.capital} -> ${ap1.capital}`);
    if (!atk) { const before = await tokBal(aliceTok); await attempt([withdrawCollateral(P, V, { portfolio: APF, owner: mallory.publicKey, destToken: aliceTok, amount: ap1.capital })], [mallory]);
      console.log(`     (repro: alice then withdrew ${(await tokBal(aliceTok)) - before} to her wallet)`); }
    const e1 = await attempt([custody.setMatcher(CP, H(alice.publicKey, pos.tok), { portfolio: pos.pfl, matcherCtx: ctx.publicKey })], [alice]);
    check("F1e.seller-cannot-rebind", customCode(e1) === CERR.notHolder, `alice re-binds through custody after the sale: ${e1 ? `refused ${customCode(e1)}` : "LANDED"} (want ${CERR.notHolder})`);
    const e2 = await attempt([custody.withdraw(CP, H(alice.publicKey, pos.tok), { dex: DEX, portfolio: pos.pfl, destTok: aliceTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount: 1_000_000n, markets: [MKT] })], [alice]);
    check("F1f.seller-cannot-withdraw", customCode(e2) === CERR.notHolder, `alice withdraws through custody after the sale: ${e2 ? `refused ${customCode(e2)}` : "LANDED"} (want ${CERR.notHolder})`);
  }

  // ================= F2 (MED): Open against a foreign Dex / a fake Core; buyer-side verifyPosition
  {
    const junk = await createMint(conn, funder, funder.publicKey, null, 6, Keypair.generate(), { commitment: "confirmed" });
    const fd = await newAcct(P, DEX_SIZE);
    await send([fd.ix, initDex(P, { dex: fd.kp.publicKey, admin: funder.publicKey, mint: junk, decimals: 6 })], [fd.kp]);
    const a = await openPos(alice, P, fd.kp.publicKey);
    check("F2a.foreign-dex-open-refused", customCode(a.err) === CERR.dexMismatch, `Open on the real Core but eve's own Dex (worthless quote mint): ${a.err ? `refused ${customCode(a.err)}` : "LANDED (an NFT of this program now fronts a junk-collateral position)"} (want ${CERR.dexMismatch})`);
    const fdx = await newAcct(FAKE, DEX_SIZE);
    await send([fdx.ix, initDex(FAKE, { dex: fdx.kp.publicKey, admin: funder.publicKey, mint: junk, decimals: 6 })], [fdx.kp]);
    const b = await openPos(alice, FAKE, fdx.kp.publicKey);
    check("F2b.fake-core-open-refused", customCode(b.err) === CERR.progMismatch, `Open on a second deployment of the Core bytes (a "Core" eve controls the upgrade key of): ${b.err ? `refused ${customCode(b.err)}` : "LANDED"} (want ${CERR.progMismatch})`);
    const vb = await custody.verifyPosition(conn, CP, b.rec, { percolator: P, dex: DEX });
    check("F2c.client-flags-fake-core-position", vb.length > 0, `verifyPosition(fake-Core record): ${vb.length ? vb.slice(0, 3).join("; ") : "[] (accepted!)"}`);
    const g = await openPos(alice); if (g.err) throw new Error(`F2 genuine open failed: ${errText(g.err)}`);
    const vg = await custody.verifyPosition(conn, CP, g.rec, { percolator: P, dex: DEX, sellerTok: g.tok });
    check("F2d.client-accepts-genuine-position", vg.length === 0, `verifyPosition(genuine record): ${vg.length ? vg.join("; ") : "[] (genuine)"}`);
    const vw = await custody.verifyPosition(conn, CP, g.rec, { percolator: FAKE, dex: DEX });
    check("F2e.client-rejects-wrong-expectation", vw.length > 0, `verifyPosition(genuine record, buyer expects another Core): ${vw.join("; ")}`);
  }

  // ================= F3 (LOW): burn outside Close strands the position; Close reclaims the NFT token-account rent
  {
    const pos = await openPos(alice); if (pos.err) throw new Error(`F3 open failed: ${errText(pos.err)}`);
    const burn = await attempt([createBurnInstruction(pos.tok, pos.nft, alice.publicKey, 1n)], [alice]);
    check("F3a.burn-outside-close-refused", customCode(burn) === 17, `alice burns the NFT outside Close: ${burn ? `refused (SPL ${customCode(burn)} AccountFrozen)` : "LANDED (supply 0: nobody can ever pass the holder gate; the position is stranded)"}`);
    const H: Holder = { rec: pos.rec, holder: alice.publicKey, holderTok: pos.tok, percolator: P, custodyPda: pos.pda };
    const before = await lam(alice.publicKey), tokLam = await lam(pos.tok).catch(() => 0n);
    const close = await attempt([custody.close(CP, H, { portfolio: pos.pfl, nftMint: pos.nft, tokenProgram: TOKEN_PROGRAM_ID })], [alice]);
    check("F3b.position-closable-after-burn-attempt", close === null, `Close of the same (empty) position by its holder: ${close ? `refused ${customCode(close) ?? errText(close).slice(0, 80)} (stranded)` : "landed"}`);
    const tAfter = await conn.getAccountInfo(pos.tok, "confirmed");
    const gained = (await lam(alice.publicKey)) - before;
    check("F3c.token-account-rent-reclaimed", close === null && !tAfter && tokLam > 0n, `after Close the NFT token account ${tAfter ? `still exists holding ${tAfter.lamports} lamports of rent` : `is closed, its ${tokLam} lamports went to the holder`} (holder +${gained})`);
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY FINDINGS E2E (ABI v${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY FINDINGS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
