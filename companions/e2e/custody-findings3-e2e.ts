/**
 * Fail-first repro of council lean-custody-r3 findings (PositionCustody ABI v4, lane lean-custody-fix3). The SAME rows run against the
 * reviewed ELF 6ed5f4dc with the reviewed client (CUSTODY_ABI=3: Op 7 [7] or the 18 B field guard, 10 accounts; `checkSaleTransfer`
 * reads only the Op 7 bytes), where the finding rows go RED, and against the v4 fix (CUSTODY_ABI=4: required [7, snapshot, deadline],
 * Op 7 last, 11 accounts; `checkSaleTransaction` reads the whole tx), where they go GREEN. Toly's Core is unmodified.
 * In each mode the buyer uses the STRONGEST protection that build offers: v3 the exact guard of the agreed state, v4 the snapshot.
 * Every row uses its own fresh position, so a sale that lands on the reviewed ELF does not hide a later row.
 *  V (veto, r3 #1, Attacker A4 / Risk R1): the seller strips the position the buyer agreed on (closes or reduces the leg, withdraws the
 *     freed margin) between the buyer's check and the landing. Want: the protected sale is refused (993) and the NFT does not move.
 *  T (r3 #3): the seller flips the leg's direction at equal IM (and tops capital back up) -> refused (993); the bare [7] -> 987.
 *  W (r3 #2): the seller appends a custody Withdraw (holder = the buyer, destTok = seller's) after Op 7 in the co-signed tx.
 *     Want: the client's sale check flags it (and a durable nonce / an extra buyer-signed transfer), and the program refuses it (995).
 *  E (v4 only, new checks; no reviewed-ELF counterpart): expired deadline 994, a fake Instructions sysvar 995, a keeper refresh after
 *     the snapshot 993 (the disclosed liveness cost) and a re-snapshot that lands; the buyer receives exactly the committed bytes.
 * Env: as custody-e2e.ts + CUSTODY_ABI (3|5). v5 (lane lean-custody-fix4): the ABI-4 branch now uses the v5 client (Op 7 commits leg K/status).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount, createTransferInstruction,
  createInitializeMint2Instruction, createInitializeAccount3Instruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import * as custody from "../client/custody.js";
import * as legacy from "./legacy/custody-v3.js";
import { CERR, CUSTODY_REC_SIZE, deriveCustodyPda, deriveCfgPda, Holder } from "../client/custody.js";

const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const CP = new PublicKey(process.env.CUSTODY_ID!);
const ABI = Number(process.env.CUSTODY_ABI ?? "4");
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
const equity = (d: Buffer) => { const f = parsePortfolio(d); return { capital: f.capital, locked: f.totalLockedMm, equity: f.capital + f.totalLockedMm, legs: f.legs.length,
  sides: f.legs.map((l) => `${l.sideName}:${l.rawBasis}`).join(",") }; };

/** The buyer's view of the agreed state and the strongest on-chain protection this build offers for it. */
type Agreed = { data: Buffer; protect: (pos: Pos, buyer: PublicKey, dest: PublicKey) => TransactionInstruction; clientSays: (ix: TransactionInstruction, tx: Transaction, payment?: Payment) => string[] };
type Payment = { kind: "spl"; source: PublicKey; dest: PublicKey; amount: bigint };
async function agree(pos: Pos, buyer: PublicKey, dest: PublicKey): Promise<Agreed> {
  const h = H(pos, ALICE.publicKey, pos.tok);
  if (ABI >= 4) {
    const sn = await custody.snapshotPosition(conn, CP, pos.rec);
    const commit = custody.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n });   // v5 (lane lean-custody-fix4): + leg K/status, maxValueDrop
    return { data: sn.data, protect: () => custody.transfer(CP, h, { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: buyer, commit }),
      clientSays: (_ix, tx, payment) => custody.checkSaleTransaction(ready(tx, ALICE.publicKey), { program: CP, rec: pos.rec, buyer, destTok: dest, commit, payment }) };
  }
  const st = await legacy.readPositionState(conn, CP, pos.rec);
  const guard = { minCapital: st.capital, maxTotalIm: st.totalIm, maxLegs: st.legCount };
  return { data: await acct(pos.pfl), protect: () => legacy.transfer(CP, h, { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: buyer, guard }),
    clientSays: (ix) => legacy.checkSaleTransfer(ix.data, guard) };
}
let ALICE: Keypair;

/** v6 refuses to judge an in-memory Transaction without fee payer / blockhash: the test sets the seller as fee payer (the honest case) */
const ready = <T,>(tx: T, payer: PublicKey): T => { if (tx instanceof Transaction && !tx.feePayer) { tx.feePayer = payer; tx.recentBlockhash = PublicKey.default.toBase58(); } return tx; };
async function main() {
  console.log(`custody findings3 e2e (ABI v${ABI}): core ${P.toBase58()} custody ${CP.toBase58()}`);
  const alice = Keypair.generate(), bob = Keypair.generate(), mallory = Keypair.generate(), oracle = Keypair.generate(), sink = Keypair.generate(); ALICE = alice;
  for (const k of [alice, bob, mallory]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 300_000_000 })], []);
  await send([custody.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
  const aliceTok = await createTokAccount(conn, funder, MINT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const bobUsdc = await createTokAccount(conn, funder, MINT, bob.publicKey, Keypair.generate(), { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, aliceTok, funder, 20_000_000_000n, [], { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, bobUsdc, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const mkt = await newAcct(P, MARKET_SIZE);
  await send([mkt.ix, createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params: { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, rewardRecipient: sink.publicKey } })], [mkt.kp]);
  const MKT = mkt.kp.publicKey;
  // the seller's sock-puppet counterparty (mallory = the seller's second key)
  const puppet = async () => { const a = await newAcct(P, PORTFOLIO_SIZE);
    await send([a.ix, initPortfolio(P, { dex: DEX, portfolio: a.kp.publicKey, owner: mallory.publicKey }),
      depositCollateral(P, V, { portfolio: a.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: 5_000_000_000n })], [a.kp, alice, mallory]); return a.kp.publicKey; };
  const APF = await puppet();
  const fund = (pos: Pos, amount: bigint) => send([depositCollateral(P, V, { portfolio: pos.pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount })], [alice]);
  const wd = (pos: Pos, amount: bigint, h: Holder = H(pos, alice.publicKey, pos.tok), dest = aliceTok, markets: PublicKey[] = []) =>
    custody.withdraw(CP, h, { dex: DEX, portfolio: pos.pfl, destTok: dest, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount, markets });
  const tr = (pos: Pos, side: 0 | 1, mode: number, qty: bigint, other = APF) => custody.trade(CP, H(pos, alice.publicKey, pos.tok), { dex: DEX, market: MKT, custodyPortfolio: pos.pfl, otherPortfolio: other, otherOwner: mallory.publicKey, side, mode, qty });
  const fresh = (pos: Pos, other = APF) => [refreshLeg(P, { dex: DEX, market: MKT, portfolio: pos.pfl }), refreshLeg(P, { dex: DEX, market: MKT, portfolio: other })];
  const nftDest = (pos: Pos, owner: PublicKey) => createTokAccount(conn, funder, pos.nft, owner, Keypair.generate(), { commitment: "confirmed" });
  /** a position with capital 300 USDC and one custody-SHORT leg of 20 units at $100 (notional 2000; MM 5% = 100 locked) */
  const legPos = async (other = APF) => { const pos = await openPos(alice); await fund(pos, 300_000_000n); await send([tr(pos, 1, TRADE_MODE.OPEN, 20_000_000n, other)], [alice, mallory]); return pos; };
  const stripFreed = async (pos: Pos, floor: bigint) => { const f = parsePortfolio(await acct(pos.pfl)); const mk = f.legs.length ? [MKT] : [];
    return f.capital > floor ? attempt([...(mk.length ? [refreshLeg(P, { dex: DEX, market: MKT, portfolio: pos.pfl })] : []), wd(pos, f.capital - floor, H(pos, alice.publicKey, pos.tok), aliceTok, mk)], [alice]) : null; };

  // ================= V: the veto. The seller strips the agreed position between the buyer's check and the landing.
  {
    const pos = await legPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const ag = await agree(pos, bob.publicKey, bobTok); const e0 = equity(ag.data);
    check("V0.setup", e0.legs === 1 && e0.locked > 0n, `agreed state: free capital ${e0.capital}, totalLockedMm ${e0.locked}, book equity ${e0.equity}, legs ${e0.sides}`);
    const said = ag.clientSays(ag.protect(pos, bob.publicKey, bobTok), new Transaction().add(ag.protect(pos, bob.publicKey, bobTok)));
    const aliceUsdc0 = await tokBal(aliceTok);
    const ec = await attempt([...fresh(pos), tr(pos, 1, TRADE_MODE.CLOSE, 20_000_000n)], [alice, mallory]);
    const ew = await stripFreed(pos, e0.capital);
    const mid = equity(await acct(pos.pfl));
    const es = await attempt([ag.protect(pos, bob.publicKey, bobTok)], [alice, bob]);
    const e1 = equity(await acct(pos.pfl)); const moved = (await tokBal(bobTok)) === 1n;
    check("V1.strip-close-withdraw-refused", !!es && !moved && (ABI < 4 || customCode(es) === CERR.snapshotMismatch),
      `client before co-signing: [${said.join("; ")}]; seller CLOSE ${why(ec)}, withdraw ${why(ew)} -> capital ${mid.capital}, locked ${mid.locked}, legs ${mid.legs}; protected sale: ${why(es)}` +
      (moved ? `; bob holds the NFT: book equity ${e0.equity} -> ${e1.equity} (lost ${e0.equity - e1.equity}), seller USDC +${(await tokBal(aliceTok)) - aliceUsdc0}` : `; NFT stays with the seller`));
  }
  {   // V2: partial reduce (half the leg) + withdraw of the freed margin
    const pos = await legPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const ag = await agree(pos, bob.publicKey, bobTok); const e0 = equity(ag.data);
    const ec = await attempt([...fresh(pos), tr(pos, 1, TRADE_MODE.CLOSE, 10_000_000n)], [alice, mallory]);
    const ew = await stripFreed(pos, e0.capital);
    const mid = equity(await acct(pos.pfl));
    const es = await attempt([ag.protect(pos, bob.publicKey, bobTok)], [alice, bob]);
    const moved = (await tokBal(bobTok)) === 1n; const e1 = equity(await acct(pos.pfl));
    check("V2.strip-partial-reduce-refused", !!es && !moved && (ABI < 4 || customCode(es) === CERR.snapshotMismatch),
      `agreed ${e0.sides} equity ${e0.equity}; seller reduce ${why(ec)}, withdraw ${why(ew)} -> ${mid.sides} capital ${mid.capital} locked ${mid.locked}; protected sale: ${why(es)}${moved ? `; buyer got ${e1.sides} equity ${e1.equity} (lost ${e0.equity - e1.equity})` : ""}`);
  }

  // ================= T (r3 #3): flip at equal IM; the bare [7]
  {
    const OTH = await puppet();   // its own counterparty, so the flip does not change the shared one's side
    const pos = await legPos(OTH); const bobTok = await nftDest(pos, bob.publicKey);
    const ag = await agree(pos, bob.publicKey, bobTok); const e0 = equity(ag.data);
    // NETTED (4): one trade that reduces the custody short 20 and opens a custody long 20 (the shared counterparty nets its own leg)
    const ef = await attempt([...fresh(pos, OTH), tr(pos, 0, TRADE_MODE.NETTED, 40_000_000n, OTH)], [alice, mallory]);
    const after = equity(await acct(pos.pfl)); if (after.capital < e0.capital) await fund(pos, e0.capital - after.capital);   // top the fees back up
    const mid = parsePortfolio(await acct(pos.pfl));
    const es = await attempt([ag.protect(pos, bob.publicKey, bobTok)], [alice, bob]);
    const moved = (await tokBal(bobTok)) === 1n;
    const flipped = ef === null && mid.legs.length === 1 && mid.legs[0].sideName === "long" && mid.totalIm === parsePortfolio(ag.data).totalIm;
    check("T1.flip-at-equal-im-refused", flipped && !!es && !moved && (ABI < 4 || customCode(es) === CERR.snapshotMismatch),
      `agreed ${e0.sides} (totalIm ${parsePortfolio(ag.data).totalIm}); seller flips ${why(ef)} -> ${mid.legs.map((l) => `${l.sideName}:${l.rawBasis}`).join(",")} totalIm ${mid.totalIm} capital ${mid.capital}; protected sale: ${why(es)}${moved ? " (buyer now holds the opposite exposure)" : ""}`);
  }
  {
    const pos = await openPos(alice); await fund(pos, 100_000_000n); const bobTok = await nftDest(pos, bob.publicKey);
    const keys = ABI >= 4 ? (await custody.transferPinnedNow(conn, CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: bobTok, destOwner: bob.publicKey })).keys
      : legacy.transfer(CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: bobTok, destOwner: bob.publicKey }).keys;
    const eb = await attempt([new TransactionInstruction({ programId: CP, data: Buffer.from([7]), keys })], [alice, bob]);
    check("T2.bare-op7-refused", customCode(eb) === CERR.badParams, `Op 7 data [7] (no buyer protection at all): ${why(eb)} (want ${CERR.badParams})`);
  }

  // ================= W (r3 #2): an instruction after Op 7 uses the buyer's new holder rights
  {
    const pos = await openPos(alice); await fund(pos, 200_000_000n); const bobTok = await nftDest(pos, bob.publicKey);
    const ag = await agree(pos, bob.publicKey, bobTok);
    const pay = createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n);
    const drain = wd(pos, 200_000_000n, H(pos, bob.publicKey, bobTok), aliceTok);   // holder = bob (the buyer) after Op 7, dest = the seller
    const op7 = ag.protect(pos, bob.publicKey, bobTok);
    const tx = new Transaction().add(pay, op7, drain);
    const said = ag.clientSays(op7, tx, { kind: "spl", source: bobUsdc, dest: aliceTok, amount: 10_000_000n });
    check("W1.client-flags-appended-withdraw", said.length > 0, `sale tx [payment, Op 7, Withdraw(holder = buyer, dest = seller)]: client -> [${said.join("; ")}]`);
    const nonceTx = new Transaction().add(SystemProgram.nonceAdvance({ noncePubkey: Keypair.generate().publicKey, authorizedPubkey: alice.publicKey }), pay, op7);
    const extraTx = new Transaction().add(pay, createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 500_000_000n), op7);
    const agreedPay: Payment = { kind: "spl", source: bobUsdc, dest: aliceTok, amount: 10_000_000n };
    const s2 = ag.clientSays(op7, nonceTx, agreedPay), s3 = ag.clientSays(op7, extraTx, agreedPay);
    check("W2.client-flags-nonce-and-extra-buyer-transfer", s2.length > 0 && s3.length > 0, `durable-nonce sale -> [${s2.join("; ")}]; an extra buyer-signed transfer -> [${s3.join("; ")}]`);
    const okTx = new Transaction().add(pay, op7);
    const s4 = ag.clientSays(op7, okTx, agreedPay);
    check("W3.client-accepts-honest-sale", s4.length === 0, `[payment, Op 7]: client -> [${s4.join("; ")}]`);
    const cap0 = parsePortfolio(await acct(pos.pfl)).capital, a0 = await tokBal(aliceTok);
    const ed = await attempt([pay, op7, drain], [alice, bob]);
    const cap1 = parsePortfolio(await acct(pos.pfl)).capital;
    check("W4.appended-withdraw-refused-on-chain", !!ed && cap1 === cap0 && (ABI < 4 || customCode(ed) === CERR.notLastIx),
      `co-signed [payment, Op 7, Withdraw(holder = buyer)]: ${why(ed)}${ed ? "" : `; the buyer's portfolio capital ${cap0} -> ${cap1}, seller USDC +${(await tokBal(aliceTok)) - a0} (paid 10 + drained)`}`);
  }

  // ================= E: the new v4 checks (no counterpart on the reviewed ELF)
  if (ABI >= 4) {
    const h = (pos: Pos) => H(pos, alice.publicKey, pos.tok);
    {
      const pos = await openPos(alice); await fund(pos, 50_000_000n); const bobTok = await nftDest(pos, bob.publicKey);
      const sn = await custody.snapshotPosition(conn, CP, pos.rec);
      const e = await attempt([custody.transfer(CP, h(pos), { portfolio: pos.pfl, nftMint: pos.nft, destTok: bobTok, destOwner: bob.publicKey, commit: custody.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n, deadlineSlot: sn.slot - 1n }) })], [alice, bob]);
      check("E1.expired-deadline-refused", customCode(e) === CERR.saleExpired, `deadline = snapshot slot - 1: ${why(e)} (want ${CERR.saleExpired})`);
      const fake = Keypair.generate().publicKey;
      const e2 = await attempt([custody.transfer(CP, h(pos), { portfolio: pos.pfl, nftMint: pos.nft, destTok: bobTok, destOwner: bob.publicKey, commit: custody.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n }), ixSysvar: fake })], [alice, bob]);
      check("E2.fake-instructions-sysvar-refused", customCode(e2) === CERR.notLastIx, `account 10 is not the Instructions sysvar: ${why(e2)} (want ${CERR.notLastIx})`);
      const ok = await attempt([custody.transfer(CP, h(pos), { portfolio: pos.pfl, nftMint: pos.nft, destTok: bobTok, destOwner: bob.publicKey, commit: custody.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n }) })], [alice, bob]);
      const after = await acct(pos.pfl);
      const same = Buffer.compare(Buffer.concat([sn.data.subarray(0, 112), sn.data.subarray(144)]), Buffer.concat([after.subarray(0, 112), after.subarray(144)])) === 0;
      check("E3.buyer-receives-the-committed-bytes", ok === null && (await tokBal(bobTok)) === 1n && same && after.subarray(112, 144).every((x) => x === 0),
        `committed sale: ${why(ok)}; portfolio bytes after == the snapshot except matcherCtx (now 0): ${same}`);
    }
    {
      const pos = await legPos(); const bobTok = await nftDest(pos, bob.publicKey);
      const sn = await custody.snapshotPosition(conn, CP, pos.rec);
      const kr = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: pos.pfl })], []);   // anyone (a keeper) refreshes the leg
      const e = await attempt([custody.transfer(CP, h(pos), { portfolio: pos.pfl, nftMint: pos.nft, destTok: bobTok, destOwner: bob.publicKey, commit: custody.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n }) })], [alice, bob]);
      const changed = !custody.portfolioSnapshot(pos.pfl, await acct(pos.pfl)).equals(sn.snapshot);
      check("E4.refresh-after-snapshot-fails-safe", (changed ? customCode(e) === CERR.snapshotMismatch : e === null), `a keeper refresh (${why(kr)}) after the snapshot; bytes changed: ${changed}; sale: ${why(e)} (the sale reverted, the NFT did not move and the fee payer paid the base fee; re-sign)`);
      const ok = await attempt([await custody.transferPinnedNow(conn, CP, h(pos), { portfolio: pos.pfl, nftMint: pos.nft, destTok: bobTok, destOwner: bob.publicKey })], [alice, bob]);
      check("E5.re-snapshot-lands", ok === null && (await tokBal(bobTok)) === 1n, `re-snapshot and re-sign: ${why(ok)}`);
    }
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY FINDINGS3 E2E (ABI v${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY FINDINGS3 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
