/**
 * Fail-first repro of council lean-custody-r6 findings (PositionCustody v7, lane lean-custody-fix6). Op 7 wire format is unchanged (v6:
 * 57 + 17n B). The SAME rows run against the reviewed ELF dcf1f408 with the reviewed client (CUSTODY_CLIENT=./legacy/custody-v6.js = the
 * client at companions 204675e9), where the finding rows go RED, and against the v7 head (default client ../client/custody.js).
 * A row is "ok" when the SAFE / promised behaviour holds. Raw Op 7 instructions are built with the head encoder (same wire format).
 *  S  (r6 #1): the seller adds pad signers; the buyer is the fee payer -> the client flags the unexpected signers AND the fee above
 *      the expected-signer cap (reviewed: [] and the buyer pays 5000 lamports per pad).
 *  P  (r6 #2): backing vs REAL Core: a market with maxFrontBps 0 and 1000 USDC insurance; the position's gain is refreshed into posPnl
 *      while R_m = 0. Core pays 0 on the next refresh; the client must say "not covered" and count the claim as unbacked.
 *  G  (r6 #4): gift mode: a gift / move to one's own key landed after an outsider's deposit (G1) or refresh (G1b) (reviewed: 993);
 *      a priced sale still can (restated residual, 993 both); each gift-mode conjunct has its own row (G3a/G3b/G4/G5);
 *      deadline (994) and last-instruction (995) still apply to gifts (G6/G7); the buyer's client flagged a gift-mode Op 7 sent in place of the priced sale (G8).
 *  K  (r6 #3): the mark bound in BOTH directions at the boundary: +1001 / -1001 refused 997, +1000 / -1000 land (maxValueDrop huge).
 *  O  (r6 #5): a K-drop cost that does not fit in u64 is refused 997 (reviewed: a generic overflow error); with maxValueDrop = 2^64-1
 *      it lands (the buyer accepted any drop). L: a lazy GAIN (K rose) lands with maxValueDrop 0.
 *  E  exits: Withdraw by the holder lands after an outsider's deposit (no snapshot gate on exits).
 * Env: as custody-e2e.ts + CUSTODY_CLIENT (module path, default ../client/custody.js).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount, createTransferInstruction,
  createInitializeMint2Instruction, createInitializeAccount3Instruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, depositInsurance, refreshLeg, updateOracle } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import * as H6 from "../client/custody.js";
import { CERR, CUSTODY_REC_SIZE, deriveCustodyPda, deriveCfgPda, Holder, U64_MAX } from "../client/custody.js";

const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const CP = new PublicKey(process.env.CUSTODY_ID!);
const CLIENT = process.env.CUSTODY_CLIENT || "../client/custody.js";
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
  await send([H6.open(CP, { rec: rec.kp.publicKey, opener: opener.publicKey, percolator: P, custodyPda: pda, dex: DEX, portfolio: pfl.kp.publicKey,
    nftMint: nft.publicKey, openerTok: tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump, cfg: CFG })], [rec.kp, opener]);
  return { rec: rec.kp.publicKey, pfl: pfl.kp.publicKey, nft: nft.publicKey, tok: tok.publicKey, pda };
}
const H = (pos: Pos, holder: PublicKey, t: PublicKey): Holder => ({ rec: pos.rec, holder, holderTok: t, percolator: P, custodyPda: pos.pda });

async function main() {
  const C: any = await import(CLIENT);
  console.log(`custody findings6 e2e: core ${P.toBase58()} custody ${CP.toBase58()} client ${CLIENT}`);
  const alice = Keypair.generate(), bob = Keypair.generate(), mallory = Keypair.generate(), oracle = Keypair.generate(), sink = Keypair.generate(), griefer = Keypair.generate();
  for (const k of [alice, bob, mallory, griefer]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 500_000_000 })], []);
  await send([H6.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
  const aliceTok = await createTokAccount(conn, funder, MINT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const bobUsdc = await createTokAccount(conn, funder, MINT, bob.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const griefTok = await createTokAccount(conn, funder, MINT, griefer.publicKey, Keypair.generate(), { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, aliceTok, funder, 3_000_000_000_000n, [], { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, bobUsdc, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, griefTok, funder, 1_000_000n, [], { commitment: "confirmed" });
  const params = (mv: bigint, extra: any = {}) => ({ initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: mv, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, rewardRecipient: sink.publicKey, ...extra });
  const mkMarket = async (auth: PublicKey, mv: bigint, extra: any = {}) => { const m = await newAcct(P, MARKET_SIZE);
    await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: auth, params: params(mv, extra) })], [m.kp]); return m.kp.publicKey; };
  const puppet = async () => { const a = await newAcct(P, PORTFOLIO_SIZE);
    await send([a.ix, initPortfolio(P, { dex: DEX, portfolio: a.kp.publicKey, owner: mallory.publicKey }),
      depositCollateral(P, V, { portfolio: a.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: 5_000_000_000n })], [a.kp, alice, mallory]); return a.kp.publicKey; };
  const fund = (pos: Pos, amount: bigint) => send([depositCollateral(P, V, { portfolio: pos.pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount })], [alice]);
  const grief = (pos: Pos) => send([depositCollateral(P, V, { portfolio: pos.pfl, depositor: griefer.publicKey, sourceToken: griefTok, amount: 1n })], [griefer]);
  const tr = (pos: Pos, mkt: PublicKey, side: 0 | 1, mode: number, qty: bigint, other: PublicKey) => H6.trade(CP, H(pos, alice.publicKey, pos.tok),
    { dex: DEX, market: mkt, custodyPortfolio: pos.pfl, otherPortfolio: other, otherOwner: mallory.publicKey, side, mode, qty });
  const nftDest = (pos: Pos, owner: PublicKey) => createTokAccount(conn, funder, pos.nft, owner, Keypair.generate(), { commitment: "confirmed" });
  /** capital 300 USDC and one custody-SHORT leg of 20 units at $100 on `mkt` (its own puppet counterparty) */
  const legPos = async (mkt: PublicKey) => { const pos = await openPos(alice); await fund(pos, 300_000_000n); await send([tr(pos, mkt, 1, TRADE_MODE.OPEN, 20_000_000n, await puppet())], [alice, mallory]); return pos; };
  const legPosP = async (mkt: PublicKey) => { const pos = await openPos(alice); await fund(pos, 300_000_000n); const pup = await puppet();
    await send([tr(pos, mkt, 1, TRADE_MODE.OPEN, 20_000_000n, pup)], [alice, mallory]); return { pos, pup }; };
  const plainPos = async () => { const pos = await openPos(alice); await fund(pos, 100_000_000n); return pos; };
  const op7 = (pos: Pos, dest: PublicKey, commit: any, markets?: PublicKey[]) => H6.transfer(CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: bob.publicKey, commit, markets });
  const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
  const raw = async (o: { snapshot?: Buffer; vd: bigint; mm: bigint; legs?: any[]; deadline?: bigint }) =>
    ({ snapshot: o.snapshot ?? Buffer.alloc(32), deadlineSlot: o.deadline ?? (await slotNow()) + 150n, maxValueDrop: o.vd, maxMarkMove: o.mm, legs: o.legs ?? [] });
  const transferNow = (pos: Pos, dest: PublicKey) => C.transferNow(conn, CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: bob.publicKey });
  const bal = (k: PublicKey) => conn.getBalance(k, "confirmed");

  // ================= G (r6 #4): gifts landed after an outsider's deposit / refresh; priced sales were refused 993 (restated); each gift-mode conjunct
  {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const ix = await transferNow(pos, bobTok); const d0 = await acct(pos.pfl); await grief(pos); const changed = !d0.equals(await acct(pos.pfl));
    const e = await attempt([ix], [alice, bob]);
    check("G1.gift-lands-after-outsider-deposit", changed && e === null && (await tokBal(bobTok)) === 1n, `transferNow (client gift = ${ix.data.length === 57 && ix.data.subarray(1, 33).every((b: number) => b === 0)}), then an outsider deposits 1 unit (portfolio bytes changed ${changed}): ${why(e)}`);
  }
  {
    const MKT = await mkMarket(oracle.publicKey, 50n); const pos = await legPos(MKT); const bobTok = await nftDest(pos, bob.publicKey);
    const ix = await transferNow(pos, bobTok); await nextSlot(); await nextSlot();
    const d0 = await acct(pos.pfl); await send([refreshLeg(P, { dex: DEX, market: MKT, portfolio: pos.pfl })], []); const changed = !d0.equals(await acct(pos.pfl));
    const e = await attempt([ix], [alice, bob]);
    check("G1b.gift-of-leg-position-lands-after-outsider-refresh", changed && e === null && (await tokBal(bobTok)) === 1n, `transferNow on a 1-leg position, then an outsider refreshes the leg (bytes changed ${changed}): ${why(e)}`);
  }
  {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const sn = await H6.snapshotPosition(conn, CP, pos.rec); const commit = H6.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n });
    await grief(pos); const e = await attempt([op7(pos, bobTok, commit)], [alice, bob]);
    check("G2.priced-sale-after-outsider-deposit-refused-993", customCode(e) === CERR.snapshotMismatch && (await tokBal(bobTok)) === 0n, `priced sale (real snapshot, bounds 0), outsider deposits 1 unit first: ${why(e)} (want ${CERR.snapshotMismatch}: the restated residual; the sale reverted, the NFT did not move and the fee payer paid the base fee; re-sign)`);
  }
  {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const ea = await attempt([op7(pos, bobTok, await raw({ vd: U64_MAX, mm: 0n }))], [alice, bob]);
    check("G3a.zero-snapshot-maxMarkMove-0-is-not-a-gift", customCode(ea) === CERR.snapshotMismatch, `zero snapshot, maxValueDrop 2^64-1, maxMarkMove 0: ${why(ea)} (want ${CERR.snapshotMismatch})`);
    const eb = await attempt([op7(pos, bobTok, await raw({ vd: 0n, mm: U64_MAX }))], [alice, bob]);
    check("G3b.zero-snapshot-maxValueDrop-0-is-not-a-gift", customCode(eb) === CERR.snapshotMismatch, `zero snapshot, maxValueDrop 0, maxMarkMove 2^64-1: ${why(eb)} (want ${CERR.snapshotMismatch})`);
    const sn = await H6.snapshotPosition(conn, CP, pos.rec); await grief(pos);
    const e4 = await attempt([op7(pos, bobTok, await raw({ snapshot: sn.snapshot, vd: U64_MAX, mm: U64_MAX }))], [alice, bob]);
    check("G4.real-snapshot-with-unbounded-value-is-not-a-gift", customCode(e4) === CERR.snapshotMismatch && (await tokBal(bobTok)) === 0n, `real snapshot, both bounds 2^64-1, outsider deposit in between: ${why(e4)} (want ${CERR.snapshotMismatch}: only the zero snapshot waives the bytes)`);
  }
  {
    const MKT = await mkMarket(oracle.publicKey, 50n); const pos = await legPos(MKT); const bobTok = await nftDest(pos, bob.publicKey);
    const sn = await H6.snapshotPosition(conn, CP, pos.rec); const leg = { market: MKT, k: sn.legs[0].k, status: sn.legs[0].status, mark: sn.legs[0].markPrice };
    const e5 = await attempt([op7(pos, bobTok, await raw({ vd: U64_MAX, mm: U64_MAX, legs: [leg] }))], [alice, bob]);
    check("G5.zero-snapshot-with-leg-commitments-is-not-a-gift", customCode(e5) === CERR.snapshotMismatch, `zero snapshot, both bounds 2^64-1, one leg commitment (74 B): ${why(e5)} (want ${CERR.snapshotMismatch}: a gift is exactly 57 B)`);
  }
  {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const e6 = await attempt([op7(pos, bobTok, H6.giftCommit((await slotNow()) - 1n))], [alice, bob]);
    check("G6.gift-deadline-still-994", customCode(e6) === CERR.saleExpired, `gift with deadline = slot - 1: ${why(e6)} (want ${CERR.saleExpired})`);
    const after = SystemProgram.transfer({ fromPubkey: alice.publicKey, toPubkey: sink.publicKey, lamports: 1 });
    const e7 = await attempt([op7(pos, bobTok, H6.giftCommit((await slotNow()) + 150n)), after], [alice, bob]);
    check("G7.gift-not-last-still-995", customCode(e7) === CERR.notLastIx && (await tokBal(bobTok)) === 0n, `[gift Op 7, transfer]: ${why(e7)} (want ${CERR.notLastIx})`);
    const sn = await C.snapshotPosition(conn, CP, pos.rec); const want = C.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n });
    const t = new Transaction().add(createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n), op7(pos, bobTok, H6.giftCommit((await slotNow()) + 100n)));
    t.feePayer = alice.publicKey; t.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
    const said: string[] = C.checkSaleTransaction(t, { program: CP, rec: pos.rec, buyer: bob.publicKey, destTok: bobTok, commit: want, payment: { kind: "spl", source: bobUsdc, dest: aliceTok, amount: 10_000_000n } });
    check("G8.client-flags-gift-passed-off-as-sale", said.some((x) => x.includes("different portfolio state")), `buyer priced a real snapshot; seller sends a gift-mode Op 7: client -> [${said.join("; ")}]`);
  }

  // ================= K (r6 #3): the mark bound in both directions, at the boundary (maxValueDrop huge, so only the mark bound decides)
  const markRow = async (id: string, delta: bigint, wantLand: boolean) => {
    const MKT = await mkMarket(alice.publicKey, 75n); const pos = await legPos(MKT); const bobTok = await nftDest(pos, bob.publicKey);
    const sn = await H6.snapshotPosition(conn, CP, pos.rec); const commit = H6.saleCommit(sn, { maxValueDrop: 1n << 62n, maxMarkMove: 1000n });
    const p0 = sn.legs[0].markPrice; await nextSlot();
    const e1 = await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: p0 + delta })], [alice]);
    const p1 = (await acct(MKT)).readBigUInt64LE(80);
    const e = await attempt([op7(pos, bobTok, commit)], [alice, bob]); const landed = (await tokBal(bobTok)) === 1n;
    check(id, e1 === null && p1 === p0 + delta && (wantLand ? e === null && landed : customCode(e) === CERR.valueDrift && !landed),
      `seller moves the mark ${p0} -> ${p1} (${delta > 0n ? "+" : ""}${delta}; step ${why(e1)}); maxMarkMove 1000, maxValueDrop 2^62: ${why(e)}${wantLand ? "" : ` (want ${CERR.valueDrift})`}`);
  };
  await markRow("Ku1.mark-up-1001-refused-997", 1001n, false);
  await markRow("Ku2.mark-up-1000-lands", 1000n, true);
  await markRow("Kd1.mark-down-1001-refused-997", -1001n, false);
  await markRow("Kd2.mark-down-1000-lands", -1000n, true);

  // ================= L (r5-8): a lazy GAIN does not count against maxValueDrop
  {
    const MKT = await mkMarket(alice.publicKey, 75n); const pos = await legPos(MKT); const bobTok = await nftDest(pos, bob.publicKey);
    const sn = await H6.snapshotPosition(conn, CP, pos.rec); const commit = H6.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 1000n });
    await nextSlot(); const e1 = await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: sn.legs[0].markPrice - 1000n })], [alice]);
    const kAfter = (await H6.snapshotPosition(conn, CP, pos.rec)).legs[0].k;   // the leg's own side index (Core side 2 = short -> kShort @264)
    const e = await attempt([op7(pos, bobTok, commit)], [alice, bob]);
    check("L1.lazy-gain-lands-with-maxValueDrop-0", e1 === null && kAfter > sn.legs[0].k && e === null && (await tokBal(bobTok)) === 1n, `short leg, mark -1000 (step ${why(e1)}): leg K ${sn.legs[0].k} -> ${kAfter} (rose = a gain); maxValueDrop 0: ${why(e)}`);
  }

  // ================= O (r6 #5): a K-drop cost beyond u64 is refused 997, not a generic error. Big legs (rawBasis > 1e10) are needed:
  // O1 one 20,000-unit leg (its own cost > 2^64-1: the mulHi64 path); O3 two 10,000-unit legs (each cost < 2^64, the SUM > 2^64-1: satAdd64)
  {
    const bigPuppet = async (amount: bigint) => { const a = await newAcct(P, PORTFOLIO_SIZE);
      await send([a.ix, initPortfolio(P, { dex: DEX, portfolio: a.kp.publicKey, owner: mallory.publicKey }),
        depositCollateral(P, V, { portfolio: a.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount })], [a.kp, alice, mallory]); return a.kp.publicKey; };
    const bigPos = async (qtys: bigint[]) => { const pos = await openPos(alice); await fund(pos, 400_000_000_000n); const mkts: PublicKey[] = [];
      for (const q of qtys) { const m = await mkMarket(oracle.publicKey, 50n, { maxOi: 100_000_000_000n }); mkts.push(m);
        const other = await bigPuppet(400_000_000_000n);
        await send([...mkts.filter((x) => !x.equals(m)).map((x) => refreshLeg(P, { dex: DEX, market: x, portfolio: pos.pfl })), H6.trade(CP, H(pos, alice.publicKey, pos.tok), { dex: DEX, market: m, custodyPortfolio: pos.pfl, otherPortfolio: other, otherOwner: mallory.publicKey,
          side: 1, mode: TRADE_MODE.OPEN, qty: q, markets: mkts.filter((x) => !x.equals(m)) })], [alice, mallory]); }
      return { pos, mkts }; };
    const forged = (sn: any, vd: bigint) => ({ ...H6.saleCommit(sn, { maxValueDrop: vd, maxMarkMove: 0n }), legs: sn.legs.map((l: any) => ({ market: l.market, k: U64_MAX, status: l.status, mark: l.markPrice })) });
    const cost = (l: any) => (l.rawBasis * (U64_MAX - l.k) + H6.POS_SCALE * H6.K_SCALE - 1n) / (H6.POS_SCALE * H6.K_SCALE);
    {
      const { pos } = await bigPos([20_000_000_000n]); const bobTok = await nftDest(pos, bob.publicKey);
      const sn = await H6.snapshotPosition(conn, CP, pos.rec); const c = cost(sn.legs[0]);
      const e1 = await attempt([op7(pos, bobTok, forged(sn, 0n))], [alice, bob]);
      check("O1.leg-cost-beyond-u64-refused-997", c > U64_MAX && customCode(e1) === CERR.valueDrift, `committed K = 2^64-1 on one leg (rawBasis ${sn.legs[0].rawBasis}, K now ${sn.legs[0].k}): leg cost ${c} > 2^64-1 ${c > U64_MAX}; maxValueDrop 0: ${why(e1)} (want ${CERR.valueDrift})`);
      const e2 = await attempt([op7(pos, bobTok, forged(sn, U64_MAX))], [alice, bob]);
      check("O2.leg-cost-beyond-u64-with-unbounded-maxValueDrop-lands", e2 === null && (await tokBal(bobTok)) === 1n, `same commitment, maxValueDrop 2^64-1 (the buyer accepted any drop): ${why(e2)}`);
    }
    {
      const { pos } = await bigPos([10_000_000_000n, 10_000_000_000n]); const bobTok = await nftDest(pos, bob.publicKey);
      const sn = await H6.snapshotPosition(conn, CP, pos.rec); const cs = sn.legs.map(cost); const sum = cs.reduce((a: bigint, b: bigint) => a + b, 0n);
      const e3 = await attempt([op7(pos, bobTok, forged(sn, 0n))], [alice, bob]);
      check("O3.summed-cost-beyond-u64-refused-997", cs.every((x: bigint) => x <= U64_MAX) && sum > U64_MAX && customCode(e3) === CERR.valueDrift, `committed K = 2^64-1 on 2 legs: leg costs ${cs.join(", ")} (each <= 2^64-1), sum ${sum} > 2^64-1; maxValueDrop 0: ${why(e3)} (want ${CERR.valueDrift})`);
      const e4 = await attempt([op7(pos, bobTok, forged(sn, U64_MAX))], [alice, bob]);
      check("O4.summed-cost-beyond-u64-with-unbounded-maxValueDrop-lands", e4 === null && (await tokBal(bobTok)) === 1n, `same 2-leg commitment, maxValueDrop 2^64-1: ${why(e4)}`);
    }
  }

  // ================= P (r6 #2): the client's covered flag vs REAL Core payout, fronting off (maxFrontBps 0) with insurance present
  {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 0n });
    await send([depositInsurance(P, V, { market: MKT, depositor: alice.publicKey, sourceToken: aliceTok, amount: 1_000_000_000n })], [alice]);
    const pos = await legPos(MKT); const p0 = (await acct(MKT)).readBigUInt64LE(80);
    await nextSlot(); const es = await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: p0 - 500_000n })], [alice]);
    await nextSlot(); await send([refreshLeg(P, { dex: DEX, market: MKT, portfolio: pos.pfl })], []);
    const sn = await C.snapshotPosition(conn, CP, pos.rec); const b = sn.legs[0].backing; const cap0 = sn.capital, pnl0 = sn.legs[0].posPnl;
    await nextSlot(); await send([refreshLeg(P, { dex: DEX, market: MKT, portfolio: pos.pfl })], []);
    const sn2 = await H6.snapshotPosition(conn, CP, pos.rec); const paid = sn2.capital - cap0;
    const vp: string[] = await C.verifyPosition(conn, CP, pos.rec, { percolator: P, dex: DEX });
    check("P1.covered-matches-core-with-fronting-off", es === null && pnl0 > 0n && b.insurance >= 1_000_000_000n && paid === 0n && b.covered === false && sn.unbackedClaims === pnl0 && vp.some((x) => x.includes("would not pay")),
      `step ${why(es)}; after refresh: posPnl ${pnl0}, R_m ${b.realizedPool}, I_m ${b.insurance}, P+ ${b.totalPosPnl}, maxFrontBps 0; client covered ${b.covered}, unbackedClaims ${sn.unbackedClaims}; Core on the next refresh paid ${paid} (posPnl ${sn2.legs[0].posPnl}); verifyPosition -> [${vp.join("; ")}]`);
  }

  // ================= P2 (r6 self-attack): a FRESH lazy gain (not refreshed yet, P+ still 0) on a fronting-off market: Core credits it to P+ first
  {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 0n });
    await send([depositInsurance(P, V, { market: MKT, depositor: alice.publicKey, sourceToken: aliceTok, amount: 1_000_000_000n })], [alice]);
    const pos = await legPos(MKT); const p0 = (await acct(MKT)).readBigUInt64LE(80);
    await nextSlot(); const es = await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: p0 - 500_000n })], [alice]);
    const sn = await C.snapshotPosition(conn, CP, pos.rec); const b = sn.legs[0].backing; const eq0 = sn.capital + sn.legs[0].lockedMm;
    const vp: string[] = await C.verifyPosition(conn, CP, pos.rec, { percolator: P, dex: DEX });
    await nextSlot(); await send([refreshLeg(P, { dex: DEX, market: MKT, portfolio: pos.pfl })], []);
    // Core's payout of a PnL claim moves posPnl into capital and zeroes it (realizeWinnerPnl); capital + lockedMm also moves on the
    // refresh's margin sync (syncLegMargins), so "paid" is measured on posPnl: claim before (posPnl + lazy gain) minus posPnl after.
    const sn2 = await H6.snapshotPosition(conn, CP, pos.rec); const claim0 = sn.legs[0].posPnl + sn.legs[0].lazyPnl; const paid = claim0 - sn2.legs[0].posPnl;
    const eqDelta = sn2.capital + sn2.legs[0].lockedMm - eq0;
    check("P2.fresh-gain-covered-matches-core", es === null && sn.legs[0].lazyPnl > 0n && b.totalPosPnl === 0n && paid === 0n && b.covered === false && sn.unbackedClaims === sn2.legs[0].posPnl && vp.some((x) => x.includes("would not pay")),
      `step ${why(es)}; before any refresh: lazy gain ${sn.legs[0].lazyPnl}, posPnl ${sn.legs[0].posPnl}, R_m ${b.realizedPool}, P+ ${b.totalPosPnl}, I_m ${b.insurance}, maxFrontBps 0; client covered ${b.covered}, unbackedClaims ${sn.unbackedClaims}; Core refresh realized ${paid} of the claim ${claim0} (posPnl now ${sn2.legs[0].posPnl}; capital+lockedMm moved ${eqDelta} by the margin sync); verifyPosition -> [${vp.join("; ")}]`);
  }

  // ================= G9 (r6 self-attack): a paid transfer whose buyer expectation is giftCommit (the gift checks nothing on chain)
  {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const g = H6.giftCommit((await slotNow()) + 150n);
    const wd = H6.withdraw(CP, H(pos, alice.publicKey, pos.tok), { dex: DEX, portfolio: pos.pfl, destTok: aliceTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount: 100_000_000n, markets: [] });
    const t = new Transaction().add(wd, createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n), op7(pos, bobTok, g));
    t.feePayer = alice.publicKey; t.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
    const said: string[] = C.checkSaleTransaction(t, { program: CP, rec: pos.rec, buyer: bob.publicKey, destTok: bobTok, commit: g, payment: { kind: "spl", source: bobUsdc, dest: aliceTok, amount: 10_000_000n } });
    let after = "";
    if (said.length === 0) { let e: any = null; try { await sendAndConfirmTransaction(conn, t, [alice, bob], { commitment: "confirmed" }); } catch (x) { e = x; }
      after = `; co-signed and sent: ${why(e)}, buyer got the NFT ${(await tokBal(bobTok)) === 1n} of a position with capital ${(await H6.snapshotPosition(conn, CP, pos.rec)).capital}`; }
    check("G9.paid-gift-transfer-flagged", said.some((x) => x.includes("is a GIFT")), `[seller withdraws 100 USDC, buyer pays 10 USDC, gift Op 7] with the buyer's expectation = giftCommit: client -> [${said.join("; ")}]${after}`);
  }

  // ================= R1 (self-attack run 2, BROKE-A): a claim Core would pay now but is not in capital can be raced for R_m by another
  // winner's refresh (seller's other position X/Y, or a keeper); the client must flag it, and the advised remedy (seller refreshes the
  // leg BEFORE the snapshot) must bind the payout: capital is in the committed bytes.
  {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 0n });
    const X = await legPosP(MKT), Y = await legPosP(MKT); const p0 = (await acct(MKT)).readBigUInt64LE(80);
    await nextSlot(); const es = await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: p0 - 500_000n })], [alice]);
    await nextSlot(); const ep = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: X.pup })], []);   // X's loser settles: R_m = 10 USDC
    const snA = await H6.snapshotPosition(conn, CP, X.pos.rec);
    const vpA: string[] = await C.verifyPosition(conn, CP, X.pos.rec, { percolator: P, dex: DEX });
    // remedy: the seller refreshes X first; then the snapshot binds the payout
    await nextSlot(); const ex = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: X.pos.pfl })], []);
    const snB = await H6.snapshotPosition(conn, CP, X.pos.rec); const xGot = snB.capital - snA.capital;
    const vpB: string[] = await C.verifyPosition(conn, CP, X.pos.rec, { percolator: P, dex: DEX });
    const commit = H6.saleCommit(snB, { maxValueDrop: 0n, maxMarkMove: 0n }); const bobTok = await nftDest(X.pos, bob.publicKey);
    await nextSlot(); const ey = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: Y.pos.pfl })], []);   // the race, now too late
    const t = new Transaction().add(createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n), op7(X.pos, bobTok, commit));
    let e7: any = null; try { await sendAndConfirmTransaction(conn, t, [alice, bob], { commitment: "confirmed" }); } catch (x) { e7 = x; }
    const snC = await H6.snapshotPosition(conn, CP, X.pos.rec);
    const flagA = vpA.some((x) => x.includes("not in capital yet")), flagB = vpB.some((x) => x.includes("not in capital yet") || x.includes("would not pay"));
    check("R1.racy-claim-flagged-and-refresh-first-binds-it", es === null && ep === null && flagA && ex === null && xGot >= snA.legs[0].lazyPnl && snA.legs[0].lazyPnl > 0n && !flagB && e7 === null && (await tokBal(bobTok)) === 1n && snC.capital === snB.capital,
      `step ${why(es)}, X's loser refresh ${why(ep)}: X lazy gain ${snA.legs[0].lazyPnl}, covered ${snA.legs[0].backing.covered}; verifyPosition -> [${vpA.join("; ")}]; ` +
      `seller refreshes X first (${why(ex)}): X capital +${xGot}, verifyPosition -> [${vpB.join("; ")}]; seller's Y refresh (${why(ey)}); sale ${why(e7)}; X capital at landing ${snC.capital} (committed ${snB.capital})`);
  }

  // ================= S (r6 #1): pad signers when the buyer is the fee payer
  {
    const pos = await plainPos(); const bobTok = await nftDest(pos, bob.publicKey);
    const sn = await C.snapshotPosition(conn, CP, pos.rec); const commit = C.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n });
    const pads = [Keypair.generate(), Keypair.generate(), Keypair.generate()];
    const t = new Transaction().add(createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n),
      ...pads.map((p) => SystemProgram.transfer({ fromPubkey: p.publicKey, toPubkey: alice.publicKey, lamports: 0 })), op7(pos, bobTok, commit));
    t.feePayer = bob.publicKey; t.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
    const said: string[] = C.checkSaleTransaction(t, { program: CP, rec: pos.rec, buyer: bob.publicKey, destTok: bobTok, commit, payment: { kind: "spl", source: bobUsdc, dest: aliceTok, amount: 10_000_000n } });
    let after = "";
    if (said.length === 0) { const b0 = await bal(bob.publicKey); let e: any = null; try { await sendAndConfirmTransaction(conn, t, [bob, alice, ...pads], { commitment: "confirmed" }); } catch (x) { e = x; }
      after = `; co-signed and sent: ${why(e)}, buyer paid ${b0 - (await bal(bob.publicKey))} lamports in fees (expected 2 signers = 10000)`; }
    check("S1.pad-signers-flagged-signer-and-fee", said.some((x) => x.includes("not the holder, the buyer")) && said.some((x) => x.includes("the buyer is the fee payer and the fee can reach")),
      `buyer = fee payer, seller adds 3 pad signers: client -> [${said.join("; ")}]${after}`);
  }

  // ================= E: exits have no snapshot gate (outsider writes do not block the holder)
  {
    const pos = await plainPos(); await grief(pos);
    const e = await attempt([H6.withdraw(CP, H(pos, alice.publicKey, pos.tok), { dex: DEX, portfolio: pos.pfl, destTok: aliceTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount: 50_000_000n, markets: [] })], [alice]);
    check("E1.holder-withdraw-lands-after-outsider-deposit", e === null, `outsider deposits 1 unit, holder withdraws 50 USDC: ${why(e)}`);
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ client: CLIENT, custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY FINDINGS6 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY FINDINGS6 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
