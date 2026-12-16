/**
 * Custody findings8 (lane lean-custody-fix8, council lean-custody-r8): the rows that the v7.2 claims cite, on the head ELF (071321fc,
 * unchanged since v7). A row is "ok" when the STATED behaviour holds exactly (griefing / pending rows are ok when the disclosed
 * residual happens exactly as stated). Row ids are unique across all custody suites; cite them as find8:<id>.
 *  RS1-RS6  (adopted verbatim from the r8 Risk seat, seats/risk-evidence/custody-risk8-e2e.ts): on a 2-leg position, rows for the per-leg
 *           checks and the SUMMED K-drop cost: maxValueDrop = the larger leg cost (neither leg alone over it) but the sum over -> 997 (RS1); sum - 1 ->
 *           997 (RS2); a K-drop on leg 2 only -> 997 (RS3); leg 2 committed mark = market mark + 1001 -> 997 (RS4); leg 2 status flipped -> 997 (RS5);
 *           control: maxValueDrop = sum and leg 2 committed mark = market mark + 1000 lands (RS6).
 *  RS4d     (new, the other mark direction of RS4: committed mark = market mark - 1001, i.e. the market mark 1001 above
 *           the committed one, the rising case like find6:Ku1; RS4 is the falling case like find6:Kd1) -> 997; RS6d control:
 *           leg 2 committed mark = market mark - 1000 with maxValueDrop = sum lands.
 *  RS7      (new) a K RISE on leg 2 does not offset leg 1's K-drop: maxValueDrop = leg 1 cost - 1 -> 997.
 *  ATK8a/b  (adopted verbatim from the r8 Attacker seat, seats/attacker-evidence/custody-attacker8-e2e.ts): the holder (fee payer)
 *           pays the fee of every griefed [Withdraw(seen), Close] (3 x 5000 lamports for +3 units); there is no withdraw-all amount
 *           (2^64-1 -> 108, 0 -> 103), so every retry needs an exact amount a griefer can front-run again.
 *  PT1a/b   pending-claim trigger "K rise on the bought leg" (fronting off): a claim Core would pay now (R_m = P+_m after this leg's
 *           refresh) is paid in full by the buyer's first refresh when nothing moves (PT1a); after a K rise on that leg between the
 *           snapshot and the buyer's first refresh, the sale still lands (maxValueDrop 0) and the claim stays pending (PT1b).
 *  PT2a/b   pending-claim trigger "WithdrawInsurance on a fronting-on market" (disclosed R-4): a fresh lazy gain covered only by
 *           insurance Core may front is paid by the buyer's first refresh when nothing moves (PT2a); after the insurance authority
 *           withdraws I_m the sale still lands and the claim stays pending (PT2b).
 *  PT3      pending-claim trigger "another winner's refresh with a fresh lazy gain" (fronting off): X's claim is covered at the
 *           snapshot (X's loser settled, R_m = X's gain); Y, another winner on the same market, refreshes first and is paid from R_m;
 *           the sale lands and the buyer's first refresh of X leaves X's claim pending. Control: PT1a.
 *  TR1-TR3  custody's trailing-account cap: Trade, TradeWithMatcher and Withdraw with 9 trailing accounts -> 987 (badParams);
 *           with 8 the custody cap passes (the result is Core's, not 987). TR1c Core-alone baseline: a plain Core Trade (Op 11) by
 *           an owner with the same 9 trailing accounts lands (Core has no such cap there).
 * Env: as custody-e2e.ts + CUSTODY_CLIENT (module path, default ../client/custody.js).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount,
  createInitializeMint2Instruction, createInitializeAccount3Instruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, depositInsurance, withdrawInsurance, refreshLeg, updateOracle, trade as coreTrade } from "../../work/percolator-cli-local/src/lean/instructions.js";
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
const capitalOf = async (pfl: PublicKey) => (await conn.getAccountInfo(pfl, "confirmed"))!.data.readBigUInt64LE(88);
const ro = (k: PublicKey) => ({ pubkey: k, isSigner: false, isWritable: false });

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
  console.log(`custody findings8 e2e: core ${P.toBase58()} custody ${CP.toBase58()} client ${CLIENT}`);
  const alice = Keypair.generate(), bob = Keypair.generate(), mallory = Keypair.generate(), oracle = Keypair.generate(), sink = Keypair.generate(),
    griefer = Keypair.generate(), insAuth = Keypair.generate();
  for (const k of [alice, bob, mallory, griefer, insAuth]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 500_000_000 })], []);
  await send([H6.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
  const aliceTok = await createTokAccount(conn, funder, MINT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const bobUsdc = await createTokAccount(conn, funder, MINT, bob.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const griefTok = await createTokAccount(conn, funder, MINT, griefer.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const insTok = await createTokAccount(conn, funder, MINT, insAuth.publicKey, Keypair.generate(), { commitment: "confirmed" });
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
  const tr = (pos: Pos, mkt: PublicKey, side: 0 | 1, mode: number, qty: bigint, other: PublicKey, markets: PublicKey[] = []) => H6.trade(CP, H(pos, alice.publicKey, pos.tok),
    { dex: DEX, market: mkt, custodyPortfolio: pos.pfl, otherPortfolio: other, otherOwner: mallory.publicKey, side, mode, qty, markets });
  const nftDest = (pos: Pos, owner: PublicKey) => createTokAccount(conn, funder, pos.nft, owner, Keypair.generate(), { commitment: "confirmed" });
  /** capital 300 USDC and one custody-SHORT leg of 20 units at $100 on `mkt` against its own puppet counterparty */
  const legPosP = async (mkt: PublicKey) => { const pos = await openPos(alice); await fund(pos, 300_000_000n); const pup = await puppet();
    await send([tr(pos, mkt, 1, TRADE_MODE.OPEN, 20_000_000n, pup)], [alice, mallory]); return { pos, pup }; };
  const plainPos = async () => { const pos = await openPos(alice); await fund(pos, 100_000_000n); return pos; };
  const op7 = (pos: Pos, dest: PublicKey, commit: any, markets?: PublicKey[]) => H6.transfer(CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: bob.publicKey, commit, markets });
  const wd = (pos: Pos, amt: bigint, markets: PublicKey[] = []) => C.withdraw(CP, H(pos, alice.publicKey, pos.tok), { dex: DEX, portfolio: pos.pfl, destTok: aliceTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount: amt, markets });
  const cl = (pos: Pos) => C.close(CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, tokenProgram: TOKEN_PROGRAM_ID });
  const recOpen = async (pos: Pos) => (await conn.getAccountInfo(pos.rec, "confirmed")) !== null;
  const priceOf = async (m: PublicKey) => (await acct(m)).readBigUInt64LE(80);

  // ===== RS (r8 Risk seat, verbatim; + RS4d / RS6d: the other mark direction): rows for the per-leg checks and the summed K-drop cost
  const twoLeg = async () => { const pos = await openPos(alice); await fund(pos, 2_000_000_000n); const mkts: PublicKey[] = [];
    for (let i = 0; i < 2; i++) { const m = await mkMarket(oracle.publicKey, 50n); mkts.push(m); const other = await puppet();
      await send([...mkts.filter((x) => !x.equals(m)).map((x) => refreshLeg(P, { dex: DEX, market: x, portfolio: pos.pfl })), H6.trade(CP, H(pos, alice.publicKey, pos.tok), { dex: DEX, market: m, custodyPortfolio: pos.pfl, otherPortfolio: other, otherOwner: mallory.publicKey,
        side: 1, mode: TRADE_MODE.OPEN, qty: 20_000_000n, markets: mkts.filter((x) => !x.equals(m)) })], [alice, mallory]); }
    return pos; };
  const KD = H6.POS_SCALE * H6.K_SCALE;
  const dFor = (rb: bigint, target: bigint) => (KD * target) / rb + 1n;           // K step whose ceil-cost is ~target atoms
  const costOf = (rb: bigint, d: bigint) => (rb * d + KD - 1n) / KD;
  const commitWith = (sn: any, vd: bigint, mm: bigint, f: (l: any, i: number) => any) => ({ ...H6.saleCommit(sn, { maxValueDrop: vd, maxMarkMove: mm }),
    legs: sn.legs.map((l: any, i: number) => ({ market: l.market, k: l.k, status: l.status, mark: l.markPrice, ...f(l, i) })) });
  {
    const pos = await twoLeg(); const bobTok = await nftDest(pos, bob.publicKey); const sn = await H6.snapshotPosition(conn, CP, pos.rec);
    const ds = sn.legs.map((l: any, i: number) => dFor(l.rawBasis, i === 0 ? 1000n : 1500n)); const cs = sn.legs.map((l: any, i: number) => costOf(l.rawBasis, ds[i]));
    const sum = cs[0] + cs[1], mx = cs[0] > cs[1] ? cs[0] : cs[1];
    const kUp = (l: any, i: number) => ({ k: l.k + ds[i] });   // committed K above the current one on BOTH legs = a K-drop on both
    const eA = await attempt([op7(pos, bobTok, commitWith(sn, mx, U64_MAX - 1n, kUp))], [alice, bob]);
    check("RS1.each-leg-under-sum-over-refused-997", sn.legs.length === 2 && cs[0] <= mx && cs[1] <= mx && sum > mx && customCode(eA) === CERR.valueDrift,
      `2 legs, costs ${cs.join(", ")} (each <= maxValueDrop ${mx}), sum ${sum} > ${mx}: ${why(eA)} (want ${CERR.valueDrift})`);
    const eB = await attempt([op7(pos, bobTok, commitWith(sn, sum - 1n, U64_MAX - 1n, kUp))], [alice, bob]);
    check("RS2.sum-minus-1-refused-997", customCode(eB) === CERR.valueDrift, `maxValueDrop = sum - 1 = ${sum - 1n}: ${why(eB)}`);
    const eD = await attempt([op7(pos, bobTok, commitWith(sn, cs[1] - 1n, U64_MAX - 1n, (l: any, i: number) => (i === 1 ? { k: l.k + ds[1] } : {})))], [alice, bob]);
    check("RS3.second-leg-alone-over-refused-997", customCode(eD) === CERR.valueDrift, `K-drop only on leg 2 (cost ${cs[1]}), maxValueDrop ${cs[1] - 1n}: ${why(eD)}`);
    const eM = await attempt([op7(pos, bobTok, commitWith(sn, U64_MAX - 1n, 1000n, (l: any, i: number) => (i === 1 ? { mark: l.markPrice + 1001n } : {})))], [alice, bob]);
    check("RS4.second-leg-mark-1001-refused-997", customCode(eM) === CERR.valueDrift, `leg 2 committed mark = market mark + 1001, maxMarkMove 1000: ${why(eM)}`);
    const eMd = await attempt([op7(pos, bobTok, commitWith(sn, U64_MAX - 1n, 1000n, (l: any, i: number) => (i === 1 ? { mark: l.markPrice - 1001n } : {})))], [alice, bob]);
    check("RS4d.second-leg-mark-minus-1001-refused-997", customCode(eMd) === CERR.valueDrift, `leg 2 committed mark = market mark - 1001, maxMarkMove 1000: ${why(eMd)}`);
    const eS = await attempt([op7(pos, bobTok, commitWith(sn, U64_MAX - 1n, U64_MAX - 1n, (l: any, i: number) => (i === 1 ? { status: l.status ^ 1 } : {})))], [alice, bob]);
    check("RS5.second-leg-status-refused-997", customCode(eS) === CERR.valueDrift, `leg 2 committed status flipped: ${why(eS)}`);
    const eC = await attempt([op7(pos, bobTok, commitWith(sn, sum, 1000n, (l: any, i: number) => ({ k: l.k + ds[i], mark: l.markPrice + (i === 1 ? 1000n : 0n) })))], [alice, bob]);
    check("RS6.control-sum-equal-and-mark-1000-lands", eC === null && (await tokBal(bobTok)) === 1n, `maxValueDrop = sum ${sum}, leg 2 committed mark = market mark + 1000: ${why(eC)}`);
  }
  {
    const pos = await twoLeg(); const bobTok = await nftDest(pos, bob.publicKey); const sn = await H6.snapshotPosition(conn, CP, pos.rec);
    const ds = sn.legs.map((l: any, i: number) => dFor(l.rawBasis, i === 0 ? 1000n : 1500n)); const cs = sn.legs.map((l: any, i: number) => costOf(l.rawBasis, ds[i]));
    const sum = cs[0] + cs[1];
    const rise = 1_000_000_000n;   // committed K below the current one on leg 2 = a K RISE since the commitment (a gain of ~rawBasis/10 atoms)
    const eR = await attempt([op7(pos, bobTok, commitWith(sn, cs[0] - 1n, U64_MAX - 1n, (l: any, i: number) => (i === 0 ? { k: l.k + ds[0] } : { k: l.k - rise })))], [alice, bob]);
    check("RS7.k-rise-on-leg-2-does-not-offset-leg-1-drop-refused-997", customCode(eR) === CERR.valueDrift,
      `leg 1 K-drop cost ${cs[0]}, leg 2 K rise worth ${(sn.legs[1].rawBasis * rise) / KD} atoms, maxValueDrop ${cs[0] - 1n}: ${why(eR)} (want ${CERR.valueDrift})`);
    const eC = await attempt([op7(pos, bobTok, commitWith(sn, sum, 1000n, (l: any, i: number) => ({ k: l.k + ds[i], mark: l.markPrice - (i === 1 ? 1000n : 0n) })))], [alice, bob]);
    check("RS6d.control-sum-equal-and-mark-minus-1000-lands", eC === null && (await tokBal(bobTok)) === 1n, `maxValueDrop = sum ${sum}, leg 2 committed mark = market mark - 1000: ${why(eC)}`);
  }

  // ===== ATK8a / ATK8b (r8 Attacker seat, verbatim): the cost of the Close grief to the holder, and that it can repeat
  const lam = async (k: PublicKey) => BigInt(await conn.getBalance(k, "confirmed"));
  async function sendAsHolder(ixs: TransactionInstruction[]): Promise<{ err: any; fee: bigint }> {
    const tx = new Transaction().add(...ixs); tx.feePayer = alice.publicKey;
    tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash; tx.sign(alice);
    const sig = await conn.sendRawTransaction(tx.serialize(), { skipPreflight: true });
    await conn.confirmTransaction(sig, "confirmed");
    let t: any = null; for (let i = 0; i < 20 && !t; i++) { t = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }); if (!t) await new Promise((r) => setTimeout(r, 300)); }
    return { err: t?.meta?.err ?? "no-meta", fee: BigInt(t?.meta?.fee ?? -1) };
  }
  {
    const pos = await plainPos(); const N = 3;
    const t0 = await tokBal(aliceTok), l0 = await lam(alice.publicKey), gt0 = await tokBal(griefTok);
    const res: string[] = []; let fees = 0n, allFailed = true;
    for (let i = 0; i < N; i++) {
      const seen = await capitalOf(pos.pfl); await grief(pos);
      const r = await sendAsHolder([wd(pos, seen), cl(pos)]); fees += r.fee; allFailed = allFailed && r.err !== null;
      res.push(`${JSON.stringify(r.err)}/fee ${r.fee}`);
    }
    const lMid = await lam(alice.publicKey);
    const cap = await capitalOf(pos.pfl); const r2 = await sendAsHolder([wd(pos, cap), cl(pos)]);
    const l1 = await lam(alice.publicKey), t1 = await tokBal(aliceTok), gt1 = await tokBal(griefTok);
    const holderLostOnFails = l0 - lMid;
    check("ATK8a.holder-pays-fee-per-griefed-close", allFailed && holderLostOnFails === fees && fees === BigInt(N) * H6.LAMPORTS_PER_SIGNATURE && t1 - t0 === 100_000_000n + BigInt(N) && !(await recOpen(pos)),
      `${N} griefed [Withdraw(seen), Close] sent by the holder as fee payer (skipPreflight): ${res.join("; ")}; holder SOL spent on reverted txs ${holderLostOnFails} lamports; griefer spent ${gt0 - gt1} units (+ its own fees); final exact retry ${JSON.stringify(r2.err)} fee ${r2.fee}; holder lamports delta over all (incl. rent refunds) ${l1 - l0}; holder token delta ${t1 - t0} (own 100000000 + griefer's ${N})`);
  }
  {
    const pos = await plainPos();
    const e = await attempt([wd(pos, 0xffffffffffffffffn), cl(pos)], [alice]);
    const e0 = await attempt([wd(pos, 0n), cl(pos)], [alice]);
    check("ATK8b.no-withdraw-all-amount", customCode(e) === 108 && customCode(e0) === 103 && (await recOpen(pos)),
      `[Withdraw(2^64-1), Close]: ${why(e)}; [Withdraw(0), Close]: ${why(e0)}; record open ${await recOpen(pos)} (each retry needs an exact amount a griefer can front-run again)`);
  }

  // ===== PT1 (pending trigger: K rise on the bought leg; fronting off). A claim Core would pay now: X's loser settles first (R_m = X's
  // gain), X is not refreshed. a: nothing moves -> the buyer's first refresh pays it all. b: a K rise on X's leg after the snapshot ->
  // the sale lands (maxValueDrop 0: a gain is not a drop) and the buyer's first refresh leaves the claim pending.
  const pt1 = async (kRise: boolean) => {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 0n });
    const X = await legPosP(MKT); const p0 = await priceOf(MKT);
    await nextSlot(); const es = await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: p0 - 500_000n })], [alice]);
    await nextSlot(); const ep = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: X.pup })], []);
    const snA = await H6.snapshotPosition(conn, CP, X.pos.rec); const lA = snA.legs[0];
    const vpA: string[] = await C.verifyPosition(conn, CP, X.pos.rec, { percolator: P, dex: DEX });
    const commit = H6.saleCommit(snA, { maxValueDrop: 0n, maxMarkMove: 10_000_000n }); const bobTok = await nftDest(X.pos, bob.publicKey);
    let ek: any = null; if (kRise) { await nextSlot(); ek = await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: p0 - 1_000_000n })], [alice]); }
    const e7 = await attempt([op7(X.pos, bobTok, commit)], [alice, bob]);
    await nextSlot(); const er = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: X.pos.pfl })], []);   // the buyer's first refresh
    const snB = await H6.snapshotPosition(conn, CP, X.pos.rec);
    return { es, ep, ek, e7, er, lA, snA, snB, got: snB.capital - snA.capital, pend: snB.legs[0].posPnl, bob: await tokBal(bobTok),
      flag: vpA.some((x) => x.includes("not in capital yet")), bk: lA.backing };
  };
  {
    const a = await pt1(false);
    check("PT1a.covered-claim-paid-by-buyers-first-refresh-when-nothing-moves", a.es === null && a.ep === null && a.lA.lazyPnl > 0n && a.bk.covered && a.flag && a.e7 === null && a.bob === 1n && a.er === null && a.pend === 0n && a.got >= a.lA.lazyPnl,
      `step ${why(a.es)}, loser refresh ${why(a.ep)}: lazy gain ${a.lA.lazyPnl}, covered ${a.bk.covered}, flagged not-in-capital ${a.flag}; sale ${why(a.e7)}; buyer's first refresh ${why(a.er)}: capital +${a.got}, posPnl left ${a.pend}`);
    const b = await pt1(true);
    check("PT1b.k-rise-on-bought-leg-leaves-claim-pending", b.es === null && b.ep === null && b.lA.lazyPnl > 0n && b.bk.covered && b.flag && b.ek === null && b.e7 === null && b.bob === 1n && b.er === null && b.pend > 0n,
      `same setup, covered ${b.bk.covered} at the snapshot (lazy gain ${b.lA.lazyPnl}); K rise on the bought leg (price step ${why(b.ek)}); sale (maxValueDrop 0) ${why(b.e7)}; buyer's first refresh ${why(b.er)}: capital +${b.got}, claim left pending ${b.pend}`);
  }

  // ===== PT2 (pending trigger: WithdrawInsurance on a fronting-on market = disclosed R-4). R_m = 0 (no loser settled), the claim is a
  // fresh lazy gain covered only by insurance Core may front (maxFrontBps 10000). a: nothing moves -> paid. b: the insurance authority
  // withdraws I_m after the snapshot -> the sale lands and the claim stays pending.
  const pt2 = async (withdrawIns: boolean) => {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 10_000n, insuranceAuth: insAuth.publicKey });
    await send([depositInsurance(P, V, { market: MKT, depositor: alice.publicKey, sourceToken: aliceTok, amount: 1_000_000_000n })], [alice]);
    const X = await legPosP(MKT); const p0 = await priceOf(MKT);
    await nextSlot(); const es = await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: p0 - 500_000n })], [alice]);
    const snA = await H6.snapshotPosition(conn, CP, X.pos.rec); const lA = snA.legs[0];
    const vpA: string[] = await C.verifyPosition(conn, CP, X.pos.rec, { percolator: P, dex: DEX });
    const commit = H6.saleCommit(snA, { maxValueDrop: 0n, maxMarkMove: 10_000_000n }); const bobTok = await nftDest(X.pos, bob.publicKey);
    let ew: any = null; if (withdrawIns) ew = await attempt([withdrawInsurance(P, V, { market: MKT, insuranceAuth: insAuth.publicKey, destToken: insTok, amount: lA.backing.insurance })], [insAuth]);
    const e7 = await attempt([op7(X.pos, bobTok, commit)], [alice, bob]);
    await nextSlot(); const er = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: X.pos.pfl })], []);
    const snB = await H6.snapshotPosition(conn, CP, X.pos.rec);
    return { es, ew, e7, er, lA, got: snB.capital - snA.capital, pend: snB.legs[0].posPnl, bob: await tokBal(bobTok),
      flag: vpA.some((x) => x.includes("not in capital yet")), bk: lA.backing };
  };
  {
    const a = await pt2(false);
    check("PT2a.fronted-claim-paid-by-buyers-first-refresh-when-nothing-moves", a.es === null && a.lA.lazyPnl > 0n && a.bk.realizedPool === 0n && a.bk.covered && a.flag && a.e7 === null && a.bob === 1n && a.er === null && a.pend === 0n && a.got >= a.lA.lazyPnl,
      `fronting on (maxFrontBps ${a.bk.maxFrontBps}), I_m ${a.bk.insurance}, R_m ${a.bk.realizedPool}: lazy gain ${a.lA.lazyPnl}, covered ${a.bk.covered}, flagged ${a.flag}; sale ${why(a.e7)}; buyer's first refresh ${why(a.er)}: capital +${a.got}, posPnl left ${a.pend}`);
    const b = await pt2(true);
    check("PT2b.withdraw-insurance-on-fronting-on-market-leaves-claim-pending", b.es === null && b.lA.lazyPnl > 0n && b.bk.realizedPool === 0n && b.bk.covered && b.flag && b.ew === null && b.e7 === null && b.bob === 1n && b.er === null && b.pend > 0n,
      `same setup, covered ${b.bk.covered} at the snapshot; insurance authority withdraws I_m ${b.bk.insurance} (${why(b.ew)}); sale (maxValueDrop 0) ${why(b.e7)}; buyer's first refresh ${why(b.er)}: capital +${b.got}, claim left pending ${b.pend}`);
  }

  // ===== PT3 (pending trigger: another winner's refresh carrying a fresh lazy gain; fronting off)
  {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 0n });
    const X = await legPosP(MKT), Y = await legPosP(MKT); const p0 = await priceOf(MKT);
    await nextSlot(); const es = await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: p0 - 500_000n })], [alice]);
    await nextSlot(); const ep = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: X.pup })], []);   // X's loser settles into R_m
    const snA = await H6.snapshotPosition(conn, CP, X.pos.rec); const lA = snA.legs[0];
    const vpA: string[] = await C.verifyPosition(conn, CP, X.pos.rec, { percolator: P, dex: DEX });
    const commit = H6.saleCommit(snA, { maxValueDrop: 0n, maxMarkMove: 10_000_000n }); const bobTok = await nftDest(X.pos, bob.publicKey);
    await nextSlot(); const ey = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: Y.pos.pfl })], []);   // the other winner first
    const snY = await H6.snapshotPosition(conn, CP, Y.pos.rec);
    const e7 = await attempt([op7(X.pos, bobTok, commit)], [alice, bob]);
    await nextSlot(); const er = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: X.pos.pfl })], []);
    const snB = await H6.snapshotPosition(conn, CP, X.pos.rec); const pend = snB.legs[0].posPnl;
    check("PT3.other-winners-fresh-gain-refresh-leaves-claim-pending", es === null && ep === null && lA.lazyPnl > 0n && lA.backing.covered && vpA.some((x) => x.includes("not in capital yet")) && ey === null && snY.legs[0].posPnl === 0n && e7 === null && (await tokBal(bobTok)) === 1n && er === null && pend > 0n,
      `X covered ${lA.backing.covered} at the snapshot (lazy gain ${lA.lazyPnl}, R_m ${lA.backing.realizedPool}); Y (another winner, fresh lazy gain) refreshes first: ${why(ey)}, Y posPnl left ${snY.legs[0].posPnl}; sale (maxValueDrop 0) ${why(e7)}; buyer's first refresh of X ${why(er)}: capital +${snB.capital - snA.capital}, claim left pending ${pend}`);
  }

  // ===== TR (custody's trailing-account cap, PositionCustody.lean:395 / :432 / :465): 9 trailing accounts -> 987; 8 pass the cap
  {
    const MKT = await mkMarket(oracle.publicKey, 50n); const X = await legPosP(MKT);
    const dummies = Array.from({ length: 9 }, () => Keypair.generate().publicKey);
    const plus9 = (ix: TransactionInstruction) => { ix.keys.push(ro(dummies[8])); return ix; };
    const t9 = await attempt([plus9(tr(X.pos, MKT, 1, TRADE_MODE.OPEN, 1_000_000n, X.pup, dummies.slice(0, 8)))], [alice, mallory]);
    const t8 = await attempt([tr(X.pos, MKT, 1, TRADE_MODE.OPEN, 1_000_000n, X.pup, dummies.slice(0, 8))], [alice, mallory]);
    check("TR1.trade-9-trailing-refused-987", customCode(t9) === CERR.badParams && customCode(t8) !== CERR.badParams,
      `custody Trade with 9 trailing accounts: ${why(t9)} (want ${CERR.badParams}); with 8: ${why(t8)} (custody cap passed; Core decides)`);
    const own = await newAcct(P, PORTFOLIO_SIZE);
    await send([own.ix, initPortfolio(P, { dex: DEX, portfolio: own.kp.publicKey, owner: alice.publicKey }),
      depositCollateral(P, V, { portfolio: own.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: 300_000_000n })], [own.kp, alice]);
    const core9 = coreTrade(P, { dex: DEX, market: MKT, longPortfolio: X.pup, longOwner: mallory.publicKey, shortPortfolio: own.kp.publicKey, shortOwner: alice.publicKey, mode: TRADE_MODE.OPEN, qty: 1_000_000n });
    core9.keys.push(...dummies.map(ro));
    const c9 = await attempt([core9], [alice, mallory]);
    check("TR1c.core-alone-trade-9-trailing-lands", c9 === null && core9.keys.length === 15, `plain Core Trade (Op 11) by the owner with the same 9 trailing accounts: ${why(c9)}`);
    const lp = Keypair.generate().publicKey, mprog = Keypair.generate().publicKey, mctx = Keypair.generate().publicKey;
    const coreTwm = (n: number) => new TransactionInstruction({ programId: P, data: Buffer.concat([Buffer.from([23, 1, 0]), Buffer.alloc(18)]),
      keys: [{ pubkey: DEX, isSigner: false, isWritable: true }, { pubkey: X.pos.pfl, isSigner: false, isWritable: true }, ro(X.pos.pda), { pubkey: lp, isSigner: false, isWritable: true }, ro(mprog), { pubkey: mctx, isSigner: false, isWritable: true }, ...dummies.slice(0, n).map(ro)] });
    const w9 = await attempt([plus9(C.twm(CP, H(X.pos, alice.publicKey, X.pos.tok), coreTwm(8)))], [alice]);
    const w8 = await attempt([C.twm(CP, H(X.pos, alice.publicKey, X.pos.tok), coreTwm(8))], [alice]);
    check("TR2.trade-with-matcher-9-trailing-refused-987", customCode(w9) === CERR.badParams && customCode(w8) !== CERR.badParams,
      `custody TradeWithMatcher with 9 trailing accounts: ${why(w9)} (want ${CERR.badParams}); with 8: ${why(w8)} (custody cap passed; Core decides)`);
    const d9 = await attempt([plus9(wd(X.pos, 1n, dummies.slice(0, 8)))], [alice]);
    const d8 = await attempt([wd(X.pos, 1n, dummies.slice(0, 8))], [alice]);
    check("TR3.withdraw-9-trailing-refused-987", customCode(d9) === CERR.badParams && customCode(d8) !== CERR.badParams,
      `custody Withdraw with 9 trailing accounts: ${why(d9)} (want ${CERR.badParams}); with 8: ${why(d8)} (custody cap passed; Core decides)`);
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ client: CLIENT, custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY FINDINGS8 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY FINDINGS8 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
