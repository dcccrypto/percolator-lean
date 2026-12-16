/**
 * Fail-first repro of council lean-custody-r4 findings (PositionCustody ABI v5, lane lean-custody-fix4). The SAME rows run against the
 * reviewed ELF 9c4fe940 with the reviewed client (CUSTODY_ABI=4: `e2e/legacy/custody-v4.ts` = `git show 50bce6a:client/custody.ts`;
 * Op 7 `[7, snapshot, deadline]`, 11 accounts) where the finding rows go RED, and against the v5 fix (CUSTODY_ABI=5: Op 7 must be the
 * top-level instruction itself, commits leg K/status + maxValueDrop, leg markets as accounts 11..; the client reads the compiled
 * message) where they go GREEN. Toly's Core is unmodified. Every row uses its own fresh position.
 *  W5 (r4 #1, Attacker): a seller "wrapper" program sent as the last top-level instruction CPIs Op 7 and then a custody Withdraw with
 *      the buyer's (now holder's) signature to the seller. Want: refused (995) and nothing moves. (The wrapper is `e2e/relay`, a
 *      test-only pinocchio CPI forwarder, deployed as RELAY_ID.)
 *  M (r4 #2, Risk R1): the seller is a leg market's oracle authority and moves the price against the leg between the buyer's check and
 *      the landing. Want: refused (997) with maxValueDrop 0; lands inside the bound / on a favourable move; a wrong leg-market
 *      account 996; a missing leg commitment 987; the client flags the seller as the leg market's oracle authority.
 *  S (r4 #3, Attacker + Upstream): an in-memory sale tx carries a hidden buyer SPL transfer whose meta does not mark the buyer as a
 *      signer (the message header does, because of Op 7). Want: the client flags it (in memory and as wire bytes).
 *  K (r4 #4, Risk): the valuation helper includes the lazy K-delta PnL since the leg's last refresh: it matches the settled value.
 * Env: as custody-e2e.ts + CUSTODY_ABI (4|5) + RELAY_ID.
 */
import fs from "node:fs";
import { AccountMeta, ComputeBudgetProgram, Connection, Keypair, Message, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount, createTransferInstruction,
  createInitializeMint2Instruction, createInitializeAccount3Instruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, updateOracle } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import * as custody from "../client/custody.js";
import * as legacy from "./legacy/custody-v4.js";
import { CERR, CUSTODY_REC_SIZE, deriveCustodyPda, deriveCfgPda, Holder } from "../client/custody.js";

const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const CP = new PublicKey(process.env.CUSTODY_ID!), RELAY = new PublicKey(process.env.RELAY_ID!);
const ABI = Number(process.env.CUSTODY_ABI ?? "5");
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

/** The buyer's agreed sale in this build: v4 = snapshot + deadline (reviewed client), v5 = snapshot + deadline + leg K/status + maxValueDrop. */
type Agreed = { sn: custody.PositionSnapshot; op7: (o?: { markets?: PublicKey[]; commit?: custody.SaleCommit }) => TransactionInstruction;
  clientSays: (tx: Transaction | Buffer, payment?: Payment) => string[] };
/** an in-memory sale tx the buyer is shown: v6 refuses to judge a Transaction without fee payer / blockhash, so the test sets the seller as fee payer (the honest case) */
const ready = <T,>(tx: T, payer: PublicKey): T => { if (tx instanceof Transaction && !tx.feePayer) { tx.feePayer = payer; tx.recentBlockhash = PublicKey.default.toBase58(); } return tx; };
type Payment = { kind: "spl"; source: PublicKey; dest: PublicKey; amount: bigint };
async function agree(pos: Pos, seller: PublicKey, buyer: PublicKey, dest: PublicKey, maxValueDrop = 0n, maxMarkMove = custody.U64_MAX): Promise<Agreed> {
  const h = H(pos, seller, pos.tok);
  const sn = await custody.snapshotPosition(conn, CP, pos.rec);
  if (ABI >= 5) {
    const commit = custody.saleCommit(sn, { maxValueDrop, maxMarkMove });
    return { sn, op7: (o = {}) => custody.transfer(CP, h, { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: buyer, commit: o.commit ?? commit, markets: o.markets }),
      clientSays: (tx, payment) => custody.checkSaleTransaction(ready(tx, seller), { program: CP, rec: pos.rec, buyer, destTok: dest, commit, payment }) };
  }
  const commit = { snapshot: sn.snapshot, deadlineSlot: sn.slot + 150n };
  return { sn, op7: () => legacy.transfer(CP, h, { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: buyer, commit }),
    clientSays: (tx, payment) => legacy.checkSaleTransaction(tx instanceof Transaction ? tx : Transaction.populate(Message.from(tx)), { program: CP, rec: pos.rec, buyer, destTok: dest, snapshot: sn.snapshot, payment }) };
}

/** The seller's wrapper: ONE top-level instruction of the test relay that forwards each inner instruction as a CPI (signer flags pass through). */
function relayIx(inner: TransactionInstruction[]): TransactionInstruction {
  const order: string[] = []; const meta = new Map<string, AccountMeta>();
  const add = (k: PublicKey, sg: boolean, wr: boolean) => { const b = k.toBase58(); const m = meta.get(b);
    if (!m) { order.push(b); meta.set(b, { pubkey: k, isSigner: sg, isWritable: wr }); } else { m.isSigner ||= sg; m.isWritable ||= wr; } };
  for (const ix of inner) { add(ix.programId, false, false); for (const k of ix.keys) add(k.pubkey, k.isSigner, k.isWritable); }
  const idx = (k: PublicKey) => order.indexOf(k.toBase58());
  const parts: Buffer[] = [Buffer.from([inner.length])];
  for (const ix of inner) { const dl = Buffer.alloc(2); dl.writeUInt16LE(ix.data.length);
    parts.push(Buffer.from([idx(ix.programId), ix.keys.length, ...ix.keys.map((k) => idx(k.pubkey))]), dl, ix.data); }
  return new TransactionInstruction({ programId: RELAY, keys: order.map((b) => meta.get(b)!), data: Buffer.concat(parts) });
}

async function main() {
  console.log(`custody findings4 e2e (ABI v${ABI}): core ${P.toBase58()} custody ${CP.toBase58()} relay ${RELAY.toBase58()}`);
  const alice = Keypair.generate(), bob = Keypair.generate(), mallory = Keypair.generate(), oracle = Keypair.generate(), sink = Keypair.generate();
  for (const k of [alice, bob, mallory]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 300_000_000 })], []);
  await send([custody.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
  const aliceTok = await createTokAccount(conn, funder, MINT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const bobUsdc = await createTokAccount(conn, funder, MINT, bob.publicKey, Keypair.generate(), { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, aliceTok, funder, 20_000_000_000n, [], { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, bobUsdc, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const params = (mv: bigint) => ({ initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: mv, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, rewardRecipient: sink.publicKey });
  const mkMarket = async (auth: PublicKey, mv: bigint) => { const m = await newAcct(P, MARKET_SIZE);
    await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: auth, params: params(mv) })], [m.kp]); return m.kp.publicKey; };
  const MKT = await mkMarket(oracle.publicKey, 50n);       // a neutral oracle authority
  const MKTS = await mkMarket(alice.publicKey, 75n);       // the SELLER (alice) is this market's oracle authority
  const puppet = async () => { const a = await newAcct(P, PORTFOLIO_SIZE);
    await send([a.ix, initPortfolio(P, { dex: DEX, portfolio: a.kp.publicKey, owner: mallory.publicKey }),
      depositCollateral(P, V, { portfolio: a.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: 5_000_000_000n })], [a.kp, alice, mallory]); return a.kp.publicKey; };
  const APF = await puppet();
  const fund = (pos: Pos, amount: bigint) => send([depositCollateral(P, V, { portfolio: pos.pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount })], [alice]);
  const wd = (pos: Pos, amount: bigint, h: Holder, dest: PublicKey, markets: PublicKey[] = []) =>
    custody.withdraw(CP, h, { dex: DEX, portfolio: pos.pfl, destTok: dest, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount, markets });
  const tr = (pos: Pos, mkt: PublicKey, side: 0 | 1, mode: number, qty: bigint, other = APF) => custody.trade(CP, H(pos, alice.publicKey, pos.tok),
    { dex: DEX, market: mkt, custodyPortfolio: pos.pfl, otherPortfolio: other, otherOwner: mallory.publicKey, side, mode, qty });
  const nftDest = (pos: Pos, owner: PublicKey) => createTokAccount(conn, funder, pos.nft, owner, Keypair.generate(), { commitment: "confirmed" });
  /** capital 300 USDC and one custody-SHORT leg of 20 units at $100 on `mkt` */
  const legPos = async (mkt: PublicKey, other = APF) => { const pos = await openPos(alice); await fund(pos, 300_000_000n); await send([tr(pos, mkt, 1, TRADE_MODE.OPEN, 20_000_000n, other)], [alice, mallory]); return pos; };
  const price = async (mkt: PublicKey) => (await acct(mkt)).readBigUInt64LE(80);
  /** `steps` oracle steps on `mkt` by `auth`, each in a new slot, of `bps` each (up = true raises the price) */
  const move = async (mkt: PublicKey, auth: Keypair, steps: number, bps: bigint, up: boolean) => { const out: string[] = [];
    for (let i = 0; i < steps; i++) { await nextSlot(); await nextSlot(); const p0 = await price(mkt); const p1 = up ? p0 + (p0 * bps) / 10_000n : p0 - (p0 * bps) / 10_000n;
      const e = await attempt([updateOracle(P, { market: mkt, oracleAuth: auth.publicKey, price: p1 })], [auth]); out.push(e ? `x${customCode(e)}` : `${p1}`); } return out.join(","); };
  const BIG_CU = ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 });

  // ================= W5 (r4 #1): a seller wrapper CPIs Op 7, then a custody Withdraw with the buyer's signature
  {
    const pos = await openPos(alice); await fund(pos, 200_000_000n); const bobTok = await nftDest(pos, bob.publicKey);
    const ag = await agree(pos, alice.publicKey, bob.publicKey, bobTok);
    const pay = createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n);
    const drain = wd(pos, 200_000_000n, H(pos, bob.publicKey, bobTok), aliceTok);   // holder = bob (the buyer) after Op 7, dest = the seller
    const wrapper = relayIx([ag.op7(), drain]);
    const cap0 = parsePortfolio(await acct(pos.pfl)).capital, a0 = await tokBal(aliceTok), b0 = await tokBal(bobUsdc);
    const ew = await attempt([BIG_CU, pay, wrapper], [alice, bob]);
    const cap1 = parsePortfolio(await acct(pos.pfl)).capital, moved = (await tokBal(bobTok)) === 1n;
    check("W5.wrapper-cpi-op7-then-withdraw-refused", !!ew && !moved && cap1 === cap0 && (ABI < 5 || customCode(ew) === CERR.notLastIx),
      `[ComputeBudget, payment 10, relay{CPI Op 7, CPI Withdraw(holder = buyer, dest = seller)}] (the wrapper IS the last top-level ix): ${why(ew)}` +
      (ew ? `; NFT stays with the seller, capital ${cap1}` : `; bob holds the NFT of a portfolio with capital ${cap0} -> ${cap1}; buyer USDC ${b0} -> ${await tokBal(bobUsdc)}, seller USDC +${(await tokBal(aliceTok)) - a0} (10 paid + ${cap0 - cap1} drained)`));
    if (ABI >= 5) {
      const only = await attempt([BIG_CU, relayIx([ag.op7()])], [alice, bob]);
      check("W5b.wrapper-cpi-op7-alone-refused", customCode(only) === CERR.notLastIx && (await tokBal(bobTok)) === 0n, `relay{CPI Op 7} as the last top-level ix: ${why(only)} (want ${CERR.notLastIx}: Op 7 must be sent directly)`);
      const ok = await attempt([pay, ag.op7()], [alice, bob]);
      check("W5c.direct-op7-lands", ok === null && (await tokBal(bobTok)) === 1n, `the same sale sent directly [payment, Op 7]: ${why(ok)}`);
    }
  }

  // ================= M (r4 #2): the seller is the leg market's oracle authority and moves the price between the check and the landing
  {
    const pos = await legPos(MKTS); const bobTok = await nftDest(pos, bob.publicKey);
    const ag = await agree(pos, alice.publicKey, bob.publicKey, bobTok, 0n);
    const v0 = ag.sn.value, p0 = await price(MKTS);
    const vp = await custody.verifyPosition(conn, CP, pos.rec, { percolator: P, dex: DEX, sellerTok: pos.tok, seller: alice.publicKey });
    const vpLegacy = await legacy.verifyPosition(conn, CP, pos.rec, { percolator: P, dex: DEX, sellerTok: pos.tok });
    const said = ABI >= 5 ? vp : vpLegacy;
    check("M0.client-flags-seller-oracle-authority", said.some((x) => x.includes("oracle authority")), `verifyPosition before agreeing -> [${said.join("; ")}]`);
    const steps = await move(MKTS, alice, 6, 70n, true);   // the custody leg is SHORT: price up = loss
    const snapSame = custody.portfolioSnapshot(pos.pfl, await acct(pos.pfl)).equals(ag.sn.snapshot);
    const es = await attempt([ag.op7()], [alice, bob]);
    const moved = (await tokBal(bobTok)) === 1n;
    let after = "";
    if (moved) { await send([refreshLeg(P, { dex: DEX, market: MKTS, portfolio: pos.pfl })], []); after = `; bob holds it: settled value ${settled(await acct(pos.pfl))} vs ${v0} agreed (lost ${v0 - settled(await acct(pos.pfl))})`; }
    check("M1.seller-oracle-move-refused", !!es && !moved && (ABI < 5 || customCode(es) === CERR.valueDrift),
      `agreed value ${v0} at mark ${p0}; seller (oracle authority) steps ${steps} -> mark ${await price(MKTS)}; portfolio bytes unchanged: ${snapSame}; committed sale: ${why(es)}${after}`);
  }
  if (ABI >= 5) {
    {   // M2: inside the bound lands; M2b: a favourable move with maxValueDrop 0 lands
      const pos = await legPos(MKTS); const bobTok = await nftDest(pos, bob.publicKey);
      const ag = await agree(pos, alice.publicKey, bob.publicKey, bobTok, 50_000_000n);
      const steps = await move(MKTS, alice, 1, 50n, true);
      const lost = ag.sn.value - (await custody.snapshotPosition(conn, CP, pos.rec)).value;
      const e = await attempt([ag.op7()], [alice, bob]);
      check("M2.drop-inside-bound-lands", e === null && (await tokBal(bobTok)) === 1n && lost > 0n && lost <= 50_000_000n, `maxValueDrop 50 USDC, seller step ${steps} costs ${lost}: ${why(e)}`);
      const pos2 = await legPos(MKTS); const bobTok2 = await nftDest(pos2, bob.publicKey);
      const ag2 = await agree(pos2, alice.publicKey, bob.publicKey, bobTok2, 0n);
      const st2 = await move(MKTS, alice, 1, 50n, false);   // price down: the custody short gains
      const e2 = await attempt([ag2.op7()], [alice, bob]);
      check("M2b.favourable-move-lands", e2 === null && (await tokBal(bobTok2)) === 1n, `maxValueDrop 0, price step down ${st2} (short gains): ${why(e2)}`);
    }
    {   // M3: the leg-market account is not the leg's market; M4: no leg commitment / the v4 41 B data
      const pos = await legPos(MKTS); const bobTok = await nftDest(pos, bob.publicKey);
      const ag = await agree(pos, alice.publicKey, bob.publicKey, bobTok, 0n);
      const e3 = await attempt([ag.op7({ markets: [MKT] })], [alice, bob]);
      check("M3.wrong-leg-market-refused", customCode(e3) === CERR.legMarketMismatch, `account 11 = another market: ${why(e3)} (want ${CERR.legMarketMismatch})`);
      const e4 = await attempt([ag.op7({ commit: { ...custody.saleCommit(ag.sn, { maxValueDrop: 0n, maxMarkMove: custody.U64_MAX }), legs: [] }, markets: [] })], [alice, bob]);
      check("M4.missing-leg-commitment-refused", customCode(e4) === CERR.badParams, `1 active leg, 0 commitments (57 B: no leg entries): ${why(e4)} (want ${CERR.badParams})`);
      const v4data = ag.op7().data.subarray(0, 41); const k4 = ag.op7().keys.slice(0, 11);
      const e5 = await attempt([new TransactionInstruction({ programId: CP, keys: k4, data: Buffer.from(v4data) })], [alice, bob]);
      check("M4b.v4-41-byte-data-refused", customCode(e5) === CERR.badParams, `the v4 data [7, snapshot, deadline] (41 B): ${why(e5)} (want ${CERR.badParams})`);
      const st = await acct(MKTS); const wrongStatus = { ...custody.saleCommit(ag.sn, { maxValueDrop: 0n, maxMarkMove: custody.U64_MAX }) }; wrongStatus.legs = wrongStatus.legs.map((l) => ({ ...l, status: (st[4] + 1) & 0xff }));
      const e6 = await attempt([ag.op7({ commit: wrongStatus })], [alice, bob]);
      check("M5.status-changed-refused", customCode(e6) === CERR.valueDrift, `committed status != the market's: ${why(e6)} (want ${CERR.valueDrift})`);
    }
  }

  // ================= S (r4 #3): a hidden buyer-signed SPL transfer whose meta does not mark the buyer as a signer
  {
    const pos = await openPos(alice); await fund(pos, 100_000_000n); const bobTok = await nftDest(pos, bob.publicKey);
    const ag = await agree(pos, alice.publicKey, bob.publicKey, bobTok);
    const pay = createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n);
    const hidden = createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 500_000_000n); hidden.keys[2].isSigner = false;   // the buyer's signature comes from the header
    const op7 = ag.op7();
    const agreedPay: Payment = { kind: "spl", source: bobUsdc, dest: aliceTok, amount: 10_000_000n };
    const tx = new Transaction().add(pay, hidden, op7); tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
    const said = ag.clientSays(tx, agreedPay);
    const wire = Buffer.from(tx.serializeMessage());
    const saidWire = ag.clientSays(wire, agreedPay);   // the reviewed client gets Transaction.populate(Message.from(bytes)) (header signer flags)
    let landed = "";
    if (said.length === 0) { const b0 = await tokBal(bobUsdc); const e = await attempt([pay, hidden, op7], [alice, bob]);
      landed = e ? `; on chain: ${why(e)}` : `; co-signed and sent: LANDED, buyer USDC ${b0} -> ${await tokBal(bobUsdc)} (paid ${b0 - (await tokBal(bobUsdc))} for an agreed 10)`; }
    check("S1.client-flags-hidden-buyer-signer", said.length > 0, `[payment 10, SPL transfer 500 (buyer meta isSigner=false), Op 7]: client -> [${said.join("; ")}]${landed}`);
    check("S2.client-flags-wire-bytes", saidWire.length > 0, `the same message as serialised bytes -> [${saidWire.join("; ")}]`);
    if (ABI >= 5) {
      const okTx = new Transaction().add(pay, op7);
      check("S3.client-accepts-honest-sale", ag.clientSays(okTx, agreedPay).length === 0, `[payment, Op 7] -> [${ag.clientSays(okTx, agreedPay).join("; ")}]`);
    }
  }

  // ================= K (r4 #4): the valuation helper includes the lazy K-delta PnL since the leg's last refresh
  {
    const pos = await legPos(MKT, await puppet());   // its own counterparty (APF's leg on the seller's moved market would be stale, Core 122)
    await move(MKT, oracle, 2, 40n, true);                 // a neutral price move after the leg's last settle (no refresh yet)
    const snNew = await custody.snapshotPosition(conn, CP, pos.rec);
    const snOld = await legacy.snapshotPosition(conn, CP, pos.rec);
    const helper = ABI >= 5 ? snNew.value : snOld.bookCollateral;
    await send([refreshLeg(P, { dex: DEX, market: MKT, portfolio: pos.pfl })], []);
    const truth = settled(await acct(pos.pfl));
    const diff = helper > truth ? helper - truth : truth - helper;
    check("K1.value-includes-lazy-k-delta", diff <= 1n, `helper value before refresh ${helper} (${ABI >= 5 ? "v5 value: capital + locked + posPnl + lazy K-delta" : "v4 bookCollateral: capital + locked"}); settled after refresh ${truth}; |diff| ${diff}` +
      (ABI >= 5 ? `; lazy PnL ${snNew.legs.map((l) => l.lazyPnl).join(",")}` : ""));
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY FINDINGS4 E2E (ABI v${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY FINDINGS4 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
