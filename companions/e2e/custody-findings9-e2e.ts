/**
 * Custody findings9 (lane lean-custody-fix9, council lean-custody-r9): rows the v7.3 claims cite, on the head ELF (071321fc,
 * unchanged since v7). Cite them as find9:<id>. A row is "ok" when the stated behaviour holds exactly.
 *  LG0-LG7  leg loop beyond slots 0-1 (adopted from the r9 Risk seat, seats/risk-evidence/custody-risk9-e2e.ts Q1-Q3, Q5-Q7, Q9),
 *           on a full 8-leg position (slots 0-7): LG0 setup (8 active legs in slots 0-7); a K-drop on slot 7 alone over the bound
 *           (LG1), slot 7 committed mark = market mark + 1001 (LG2), slot 7 status flipped (LG3), slot 1 committed mark = market
 *           mark - 1001 (LG4), the 8-leg sum - 1 (LG5) -> 997;
 *           7 commitments for 8 active legs -> 987 (LG6); control: bound = the 8-leg sum, slot 7 committed mark = market
 *           mark + 1000, slot 1 committed mark = market mark - 1000 lands (LG7). In LG2/LG4/LG7/GP2 the market marks do not move; the
 *           commitment is offset from them. So LG2 and GP2 (market mark 1001 below the committed one) are the falling case, like
 *           find6:Kd1, and LG4 (market mark 1001 above the committed one) is the rising case, like find6:Ku1.
 *  GP0-GP3  gap layout (Risk's Q0/Q4, with the CLOSE on the leg's own side): 3 legs, then the slot-1 leg is closed, so the active
 *           slots are 0 and 2 (GP0); a K-drop on the leg after the gap alone (GP1) and its committed mark = market mark + 1001 (GP2) -> 997; control:
 *           bound = sum lands (GP3).
 *  W1-W3    saturating vs wrapping K-drop arithmetic at the wrap boundary: 2 legs whose summed cost is > 2^64-1 and whose sum
 *           mod 2^64 is < 2^64-2. maxValueDrop 2^64-2 is refused 997 (W1; a wrapping add would land); maxValueDrop 2^64-1 lands
 *           (W2). One leg whose own cost is > 2^64-1 and whose cost mod 2^64 is < 2^64-2: maxValueDrop 2^64-2 -> 997 (W3).
 *  TR2c     Core-alone baseline for TradeWithMatcher: a plain Core Op 23 by an owner (no custody), against Toly's OracleAmm, with
 *           9 trailing accounts appended, lands (Core has no 8-trailing cap there).
 *  TR4/TR5  custody's trailing caps above 9: 16 trailing accounts on Trade, TradeWithMatcher and Withdraw -> 987 (TR4); 17 ->
 *           the account-count bound refuses first with the builtin InvalidInstructionData, not 987 (TR5).
 * Env: as custody-e2e.ts + CUSTODY_CLIENT (module path, default ../client/custody.js).
 */
import fs from "node:fs";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount,
  createInitializeMint2Instruction, createInitializeAccount3Instruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, depositInsurance, withdrawInsurance, refreshLeg, updateOracle, trade as coreTrade } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { oracleAmmTradeFresh } from "../../work/percolator-cli-local/src/lean/refresh.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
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
  console.log(`custody findings9 e2e: core ${P.toBase58()} custody ${CP.toBase58()} client ${CLIENT}`);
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
  const priceOf = async (m: PublicKey) => (await acct(m)).readBigUInt64LE(80);  await mintTo(conn, funder, MINT, aliceTok, funder, 3_000_000_000_000n, [], { commitment: "confirmed" });
  const KD = H6.POS_SCALE * H6.K_SCALE;
  const dFor = (rb: bigint, target: bigint) => (KD * target) / rb + 1n;           // K step whose ceil-cost is ~target atoms
  const costOf = (rb: bigint, d: bigint) => (rb * d + KD - 1n) / KD;
  const commitWith = (sn: any, vd: bigint, mm: bigint, f: (l: any, i: number) => any) => ({ ...H6.saleCommit(sn, { maxValueDrop: vd, maxMarkMove: mm }),
    legs: sn.legs.map((l: any, i: number) => ({ market: l.market, k: l.k, status: l.status, mark: l.markPrice, ...f(l, i) })) });
  const CB = () => ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 });
  const only = (idx: number, f: (l: any) => any) => (l: any, i: number) => (i === idx ? f(l) : {});
  /** an N-leg position, every leg custody-SHORT 20 units at $100 against its own puppet */
  const nLeg = async (N: number) => { const pos = await openPos(alice); await fund(pos, 3_000_000_000n); const mkts: PublicKey[] = [], pups: PublicKey[] = [];
    for (let i = 0; i < N; i++) { const m = await mkMarket(oracle.publicKey, 50n); const other = await puppet(); const others = mkts.slice();
      await send([CB(), ...others.map((x) => refreshLeg(P, { dex: DEX, market: x, portfolio: pos.pfl })), tr(pos, m, 1, TRADE_MODE.OPEN, 20_000_000n, other, others)], [alice, mallory]);
      mkts.push(m); pups.push(other); }
    return { pos, mkts, pups }; };

  // ===== LG: the leg loop on a full 8-leg position (slots 0-7)
  {
    const { pos } = await nLeg(8); const bobTok = await nftDest(pos, bob.publicKey); const sn = await H6.snapshotPosition(conn, CP, pos.rec);
    const slots = sn.legs.map((l: any) => l.slot); const n = sn.legs.length, last = n - 1;
    check("LG0.setup-8-active-legs-in-slots-0-7", n === 8 && slots.join(",") === "0,1,2,3,4,5,6,7", `active legs ${n}, slots [${slots.join(",")}]`);
    const ds = sn.legs.map((l: any, i: number) => dFor(l.rawBasis, 1000n + 100n * BigInt(i))); const cs = sn.legs.map((l: any, i: number) => costOf(l.rawBasis, ds[i]));
    const sum = cs.reduce((a: bigint, b: bigint) => a + b, 0n);
    const op7cb = (c: any, mk = sn.legs.map((l: any) => l.market)) => attempt([CB(), op7(pos, bobTok, c, mk)], [alice, bob]);
    let e: any;
    e = await op7cb(commitWith(sn, cs[last] - 1n, U64_MAX - 1n, only(last, (l) => ({ k: l.k + ds[last] }))));
    check("LG1.slot7-k-drop-alone-refused-997", customCode(e) === CERR.valueDrift, `slot ${slots[last]} K-drop cost ${cs[last]}, maxValueDrop ${cs[last] - 1n}, other legs at the snapshot: ${why(e)} (want ${CERR.valueDrift})`);
    e = await op7cb(commitWith(sn, U64_MAX - 1n, 1000n, only(last, (l) => ({ mark: l.markPrice + 1001n }))));
    check("LG2.slot7-committed-mark-plus-1001-refused-997", customCode(e) === CERR.valueDrift, `slot ${slots[last]} committed mark = market mark + 1001, maxMarkMove 1000: ${why(e)}`);
    e = await op7cb(commitWith(sn, U64_MAX - 1n, U64_MAX - 1n, only(last, (l) => ({ status: l.status ^ 1 }))));
    check("LG3.slot7-status-refused-997", customCode(e) === CERR.valueDrift, `slot ${slots[last]} committed status flipped: ${why(e)}`);
    e = await op7cb(commitWith(sn, U64_MAX - 1n, 1000n, only(1, (l) => ({ mark: l.markPrice - 1001n }))));
    check("LG4.slot1-committed-mark-minus-1001-refused-997", customCode(e) === CERR.valueDrift, `slot ${slots[1]} committed mark = market mark - 1001, maxMarkMove 1000: ${why(e)}`);
    e = await op7cb(commitWith(sn, sum - 1n, U64_MAX - 1n, (l: any, i: number) => ({ k: l.k + ds[i] })));
    check("LG5.eight-leg-sum-minus-1-refused-997", customCode(e) === CERR.valueDrift && cs.every((c: bigint) => c < sum - 1n), `8 legs, K-drop costs ${cs.join(",")}, sum ${sum}, maxValueDrop sum - 1: ${why(e)}`);
    { const c = commitWith(sn, U64_MAX - 1n, U64_MAX - 1n, () => ({})); c.legs = c.legs.slice(0, n - 1);
      e = await op7cb(c, sn.legs.slice(0, n - 1).map((l: any) => l.market));
      check("LG6.seven-commitments-for-eight-legs-refused-987", customCode(e) === CERR.badParams && (await tokBal(bobTok)) === 0n, `${n - 1} commitments and markets for ${n} active legs: ${why(e)} (want ${CERR.badParams})`); }
    e = await op7cb(commitWith(sn, sum, 1000n, (l: any, i: number) => ({ k: l.k + ds[i], mark: l.markPrice + (i === last ? 1000n : i === 1 ? -1000n : 0n) })));
    check("LG7.control-eight-leg-sum-equal-committed-marks-1000-off-lands", e === null && (await tokBal(bobTok)) === 1n, `8 legs, maxValueDrop = sum ${sum}, slot 7 committed mark = market mark + 1000, slot 1 committed mark = market mark - 1000: ${why(e)}`);
  }

  // ===== GP: a gap in the leg slots (slot 1 freed by a CLOSE on the leg's own side)
  {
    const { pos, mkts, pups } = await nLeg(3); const others = mkts.filter((_, j) => j !== 1);
    const eClose = await attempt([CB(), ...others.map((x) => refreshLeg(P, { dex: DEX, market: x, portfolio: pos.pfl })), tr(pos, mkts[1], 1, TRADE_MODE.CLOSE, 20_000_000n, pups[1], others)], [alice, mallory]);
    const bobTok = await nftDest(pos, bob.publicKey); const sn = await H6.snapshotPosition(conn, CP, pos.rec);
    const slots = sn.legs.map((l: any) => l.slot);
    check("GP0.setup-active-slots-0-and-2", eClose === null && slots.join(",") === "0,2", `3 legs opened; CLOSE of the slot-1 leg ${why(eClose)}; active slots now [${slots.join(",")}]`);
    const ds = sn.legs.map((l: any, i: number) => dFor(l.rawBasis, 1000n + 500n * BigInt(i))); const cs = sn.legs.map((l: any, i: number) => costOf(l.rawBasis, ds[i]));
    const sum = cs.reduce((a: bigint, b: bigint) => a + b, 0n);
    const op7cb = (c: any) => attempt([CB(), op7(pos, bobTok, c, sn.legs.map((l: any) => l.market))], [alice, bob]);
    let e: any;
    e = await op7cb(commitWith(sn, cs[1] - 1n, U64_MAX - 1n, only(1, (l) => ({ k: l.k + ds[1] }))));
    check("GP1.after-gap-leg-k-drop-alone-refused-997", customCode(e) === CERR.valueDrift, `slot ${slots[1]} (after the freed slot 1) K-drop cost ${cs[1]}, maxValueDrop ${cs[1] - 1n}: ${why(e)}`);
    e = await op7cb(commitWith(sn, U64_MAX - 1n, 1000n, only(1, (l) => ({ mark: l.markPrice + 1001n }))));
    check("GP2.after-gap-leg-committed-mark-plus-1001-refused-997", customCode(e) === CERR.valueDrift, `slot ${slots[1]} committed mark = market mark + 1001: ${why(e)}`);
    e = await op7cb(commitWith(sn, sum, U64_MAX - 1n, (l: any, i: number) => ({ k: l.k + ds[i] })));
    check("GP3.control-gap-sum-equal-lands", e === null && (await tokBal(bobTok)) === 1n, `slots [${slots.join(",")}], costs ${cs.join(",")}, maxValueDrop = sum ${sum}: ${why(e)}`);
  }

  // ===== W: saturating vs wrapping at the wrap boundary (find6:O1-O4 run at bounds 0 and 2^64-1, where both land the same way)
  {
    const bigPuppet = async (amount: bigint) => { const a = await newAcct(P, PORTFOLIO_SIZE);
      await send([a.ix, initPortfolio(P, { dex: DEX, portfolio: a.kp.publicKey, owner: mallory.publicKey }),
        depositCollateral(P, V, { portfolio: a.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount })], [a.kp, alice, mallory]); return a.kp.publicKey; };
    const bigPos = async (qtys: bigint[]) => { const pos = await openPos(alice); await fund(pos, 400_000_000_000n); const mkts: PublicKey[] = [];
      for (const q of qtys) { const m = await mkMarket(oracle.publicKey, 50n, { maxOi: 100_000_000_000n }); mkts.push(m);
        const other = await bigPuppet(400_000_000_000n);
        await send([...mkts.filter((x) => !x.equals(m)).map((x) => refreshLeg(P, { dex: DEX, market: x, portfolio: pos.pfl })), tr(pos, m, 1, TRADE_MODE.OPEN, q, other, mkts.filter((x) => !x.equals(m)))], [alice, mallory]); }
      return { pos, mkts }; };
    const forged = (sn: any, vd: bigint) => ({ ...H6.saleCommit(sn, { maxValueDrop: vd, maxMarkMove: 0n }), legs: sn.legs.map((l: any) => ({ market: l.market, k: U64_MAX, status: l.status, mark: l.markPrice })) });
    const cost = (l: any) => (l.rawBasis * (U64_MAX - l.k) + KD - 1n) / KD;
    const M64 = 1n << 64n;
    {
      const { pos } = await bigPos([10_000_000_000n, 10_000_000_000n]); const bobTok = await nftDest(pos, bob.publicKey);
      const sn = await H6.snapshotPosition(conn, CP, pos.rec); const cs = sn.legs.map(cost); const sum = cs.reduce((a: bigint, b: bigint) => a + b, 0n);
      const wrapped = sum % M64;
      const e1 = await attempt([op7(pos, bobTok, forged(sn, U64_MAX - 1n))], [alice, bob]);
      check("W1.summed-cost-past-u64-saturates-refused-at-u64max-minus-1", cs.every((x: bigint) => x <= U64_MAX) && sum > U64_MAX && wrapped < U64_MAX - 1n && customCode(e1) === CERR.valueDrift,
        `committed K = 2^64-1 on 2 legs: costs ${cs.join(", ")} (each <= 2^64-1), sum ${sum} > 2^64-1, sum mod 2^64 = ${wrapped} <= bound; maxValueDrop 2^64-2: ${why(e1)} (want ${CERR.valueDrift}; a wrapping add would land)`);
      const e2 = await attempt([op7(pos, bobTok, forged(sn, U64_MAX))], [alice, bob]);
      check("W2.control-same-commitment-at-u64max-lands", e2 === null && (await tokBal(bobTok)) === 1n, `same commitment, maxValueDrop 2^64-1: ${why(e2)}`);
    }
    {
      const { pos } = await bigPos([20_000_000_000n]); const bobTok = await nftDest(pos, bob.publicKey);
      const sn = await H6.snapshotPosition(conn, CP, pos.rec); const c = cost(sn.legs[0]);
      const e3 = await attempt([op7(pos, bobTok, forged(sn, U64_MAX - 1n))], [alice, bob]);
      check("W3.leg-cost-past-u64-saturates-refused-at-u64max-minus-1", c > U64_MAX && c % M64 < U64_MAX - 1n && customCode(e3) === CERR.valueDrift,
        `committed K = 2^64-1 on one leg: cost ${c} > 2^64-1, cost mod 2^64 = ${c % M64}; maxValueDrop 2^64-2: ${why(e3)} (want ${CERR.valueDrift})`);
    }
  }

  // ===== TR2c / TR4 / TR5: trailing accounts (custody caps at PositionCustody.lean cpiWithdraw / cpiTrade / cpiTwm; count bounds in the handlers)
  {
    const BTC = new PublicKey(mani.markets.BTC.market), CTX = new PublicKey(mani.ammVault.ctx), LPP = new PublicKey(mani.ammVault.lpPortfolio), MP = new PublicKey(mani.ammVault.matcherProgram);
    const dummies = Array.from({ length: 17 }, () => Keypair.generate().publicKey);
    const own = await newAcct(P, PORTFOLIO_SIZE);
    await send([own.ix, initPortfolio(P, { dex: DEX, portfolio: own.kp.publicKey, owner: alice.publicKey }),
      depositCollateral(P, V, { portfolio: own.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: 100_000_000n })], [own.kp, alice]);
    const ammIxs = async (n: number) => { const mk = parseMarket(await acct(BTC)).markPrice;
      const ixs = await oracleAmmTradeFresh(conn, P, { dex: DEX, takerPortfolio: own.kp.publicKey, taker: alice.publicKey, lpPortfolio: LPP, matcherProgram: MP, matcherCtx: CTX,
        leg: { market: BTC, mode: TRADE_MODE.NETTED, takerIsLong: false, maxQty: 6_000n, limitPrice: mk - (mk * 50n) / 10_000n } });
      const lastIx = ixs[ixs.length - 1]; const base = lastIx.keys.length; lastIx.keys.push(...dummies.slice(0, n).map(ro)); return { ixs, base, op: lastIx.data[0] }; };
    const c0 = await ammIxs(0); const e0 = await attempt(c0.ixs, [alice]);
    const c9 = await ammIxs(9); const e9 = await attempt(c9.ixs, [alice]);
    check("TR2c.core-alone-twm-9-trailing-lands", c9.op === 23 && e0 === null && e9 === null, `plain Core Op ${c9.op} by the owner against Toly's OracleAmm: with its own ${c0.base} accounts ${why(e0)}; with 9 more trailing accounts (${c9.base + 9} keys) ${why(e9)}`);

    const MKT = await mkMarket(oracle.publicKey, 50n); const X = await legPosP(MKT);
    const lp = Keypair.generate().publicKey, mprog = Keypair.generate().publicKey, mctx = Keypair.generate().publicKey;
    const coreTwm = (n: number) => new TransactionInstruction({ programId: P, data: Buffer.concat([Buffer.from([23, 1, 0]), Buffer.alloc(18)]),
      keys: [{ pubkey: DEX, isSigner: false, isWritable: true }, { pubkey: X.pos.pfl, isSigner: false, isWritable: true }, ro(X.pos.pda), { pubkey: lp, isSigner: false, isWritable: true }, ro(mprog), { pubkey: mctx, isSigner: false, isWritable: true }, ...dummies.slice(0, n).map(ro)] });
    const isIID = (e: any) => e !== null && customCode(e) === null && /invalid instruction data/i.test(errText(e));
    const res: Record<number, any[]> = {};
    // the client refuses more than 8 trailing accounts, so each ix is built with 8 and the rest are appended (as find8:TR1-TR3 do)
    const plus = (ix: TransactionInstruction, n: number) => { ix.keys.push(...dummies.slice(8, n).map(ro)); return ix; };
    for (const n of [16, 17]) res[n] = [
      await attempt([plus(tr(X.pos, MKT, 1, TRADE_MODE.OPEN, 1_000_000n, X.pup, dummies.slice(0, 8)), n)], [alice, mallory]),
      await attempt([plus(C.twm(CP, H(X.pos, alice.publicKey, X.pos.tok), coreTwm(8)), n)], [alice]),
      await attempt([plus(wd(X.pos, 1n, dummies.slice(0, 8)), n)], [alice]) ];
    check("TR4.sixteen-trailing-refused-987", res[16].every((e) => customCode(e) === CERR.badParams),
      `custody Trade / TradeWithMatcher / Withdraw with 16 trailing accounts: ${res[16].map(why).join(" / ")} (want ${CERR.badParams} each)`);
    check("TR5.seventeen-trailing-refused-invalid-instruction-data", res[17].every(isIID),
      `with 17 trailing accounts: ${res[17].map((e) => (isIID(e) ? "InvalidInstructionData" : why(e))).join(" / ")} (want the builtin InvalidInstructionData each, not ${CERR.badParams})`);
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ client: CLIENT, custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY FINDINGS9 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY FINDINGS9 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
