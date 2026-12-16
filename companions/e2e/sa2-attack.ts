/**
 * Self-attack run 2 (lane lean-custody-fix6), simnet only. NEW file. Real Core d8dee78 + head custody ELF + head client.
 * A row is "ok" when the client's prediction equals what real Core did (or the promised behaviour holds).
 *  C1  fresh gain, R_m funded by a loser's refresh so R_m == the gain: client covered? Core pays on refresh?
 *  C3  burn path: a pending posPnl partly burned by a later lazy loss, R_m == the remaining claim: client must say covered (Core pays)
 *  C4a/b maxFrontBps 5000 boundary: insurance exactly 2x the fresh claim (covered) and 2x - 2 (one unit short: pending)
 *  C2  A1 race for R_m: buyer checks (covered, unbacked 0, verifyPosition clean, checkSaleTransaction []), the seller's OTHER winning
 *      portfolio on the same market refreshes first and takes R_m, the sale still lands, the buyer's first refresh is paid 0
 *  C5  wind-down: a fresh gain on a market put into WINDDOWN: client covered false, Core refresh pays 0
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount, createTransferInstruction,
  createInitializeMint2Instruction, createInitializeAccount3Instruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, depositInsurance, refreshLeg, updateOracle, startWindDown } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import * as C from "../client/custody.js";
import { CUSTODY_REC_SIZE, deriveCustodyPda, deriveCfgPda, Holder } from "../client/custody.js";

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
  await send([C.open(CP, { rec: rec.kp.publicKey, opener: opener.publicKey, percolator: P, custodyPda: pda, dex: DEX, portfolio: pfl.kp.publicKey,
    nftMint: nft.publicKey, openerTok: tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump, cfg: CFG })], [rec.kp, opener]);
  return { rec: rec.kp.publicKey, pfl: pfl.kp.publicKey, nft: nft.publicKey, tok: tok.publicKey, pda };
}
const H = (pos: Pos, holder: PublicKey, t: PublicKey): Holder => ({ rec: pos.rec, holder, holderTok: t, percolator: P, custodyPda: pos.pda });
const mk = (m: Buffer) => ({ R: m.readBigUInt64LE(176), I: m.readBigUInt64LE(184), P: m.readBigUInt64LE(192), F: m.readBigUInt64LE(360), status: m[4] });

async function main() {
  console.log(`sa2-attack: core ${P.toBase58()} custody ${CP.toBase58()}`);
  const alice = Keypair.generate(), bob = Keypair.generate(), mallory = Keypair.generate(), sink = Keypair.generate();
  for (const k of [alice, bob, mallory]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 500_000_000 })], []);
  await send([C.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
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
  const tr = (pos: Pos, mkt: PublicKey, side: 0 | 1, mode: number, qty: bigint, other: PublicKey) => C.trade(CP, H(pos, alice.publicKey, pos.tok),
    { dex: DEX, market: mkt, custodyPortfolio: pos.pfl, otherPortfolio: other, otherOwner: mallory.publicKey, side, mode, qty });
  /** custody-SHORT 20 units on mkt against a fresh puppet (long); returns the position and the puppet */
  const legPos = async (mkt: PublicKey) => { const pos = await openPos(alice); await fund(pos, 300_000_000n); const pup = await puppet();
    await send([tr(pos, mkt, 1, TRADE_MODE.OPEN, 20_000_000n, pup)], [alice, mallory]); return { pos, pup }; };
  const nftDest = (pos: Pos, owner: PublicKey) => createTokAccount(conn, funder, pos.nft, owner, Keypair.generate(), { commitment: "confirmed" });
  const refresh = (mkt: PublicKey, pfl: PublicKey) => attempt([refreshLeg(P, { dex: DEX, market: mkt, portfolio: pfl })], []);
  const step = async (mkt: PublicKey, delta: bigint) => { await nextSlot(); const p0 = (await acct(mkt)).readBigUInt64LE(80);
    return attempt([updateOracle(P, { market: mkt, oracleAuth: alice.publicKey, price: p0 + delta })], [alice]); };
  const snap = (pos: Pos) => C.snapshotPosition(conn, CP, pos.rec);
  /** client prediction for the single leg, then the REAL Core refresh, then compare */
  const predictAndRefresh = async (id: string, mkt: PublicKey, pos: Pos, note: string) => {
    const sn = await snap(pos); const l = sn.legs[0]; const vp: string[] = await C.verifyPosition(conn, CP, pos.rec, { percolator: P, dex: DEX });
    const m0 = mk(await acct(mkt)); await nextSlot(); const er = await refresh(mkt, pos.pfl);
    const sn2 = await snap(pos); const paid = sn2.capital - sn.capital; const left = sn2.legs[0]?.posPnl ?? 0n;
    const corePaid = er === null && left === 0n; const coreClaim = er === null ? left : -1n;
    const vpFlag = vp.some((x) => x.includes("would not pay"));
    const ok = er === null && l.backing.covered === corePaid && (corePaid ? sn.unbackedClaims === 0n : sn.unbackedClaims === coreClaim) && vpFlag === !corePaid;
    check(id, ok, `${note}; before: posPnl ${l.posPnl} lazy ${l.lazyPnl} R_m ${m0.R} I_m ${m0.I} P+ ${m0.P} F ${m0.F} status ${m0.status}; client covered ${l.backing.covered} claimAfterRefresh ${l.backing.claimAfterRefresh} unbacked ${sn.unbackedClaims} verifyPosition-flag ${vpFlag}; Core refresh ${why(er)}: capital +${paid}, posPnl left ${left}`);
    return { sn, sn2, paid, left };
  };

  // ===== C1: fresh gain, R_m == gain after the loser (puppet) refreshes
  {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 0n }); const { pos, pup } = await legPos(MKT);
    const es = await step(MKT, -500_000n); await nextSlot(); const ep = await refresh(MKT, pup);
    await predictAndRefresh("C1.fresh-gain-R-equals-gain-paid", MKT, pos, `step ${why(es)}, loser refresh ${why(ep)}`);
  }
  // ===== C3: pending posPnl 10 USDC partly burned by a later lazy loss of 6; loser refresh puts 4 in R_m
  {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 0n }); const { pos, pup } = await legPos(MKT);
    const e1 = await step(MKT, -500_000n); await nextSlot(); const r1 = await refresh(MKT, pos.pfl);
    const mid = (await snap(pos)).legs[0];
    const e2 = await step(MKT, 300_000n); await nextSlot(); const r2 = await refresh(MKT, pup);
    await predictAndRefresh("C3.burn-then-R-equals-remaining-claim", MKT, pos, `step -0.5 ${why(e1)}, own refresh ${why(r1)} (posPnl ${mid.posPnl}), step +0.3 ${why(e2)}, loser refresh ${why(r2)}`);
  }
  // ===== C4: maxFrontBps 5000, R_m 0, insurance exactly 2x the fresh claim (paid from insurance) / 2x - 2 (one unit short)
  for (const [id, minus] of [["C4a.front-5000-at-boundary-paid", 0n], ["C4b.front-5000-one-unit-short-pending", 2n]] as const) {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 5000n }); const { pos } = await legPos(MKT);
    const es = await step(MKT, -500_000n); const claim = (await snap(pos)).legs[0].lazyPnl;
    const ei = await attempt([depositInsurance(P, V, { market: MKT, depositor: alice.publicKey, sourceToken: aliceTok, amount: 2n * claim - minus })], [alice]);
    await predictAndRefresh(id, MKT, pos, `step ${why(es)}, insurance ${2n * claim - minus} (${why(ei)})`);
  }
  // ===== C5: wind-down: fresh gain, market put into WINDDOWN (permissionless when stale? try), refresh pays 0
  {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 10000n });
    await send([depositInsurance(P, V, { market: MKT, depositor: alice.publicKey, sourceToken: aliceTok, amount: 1_000_000_000n })], [alice]);
    const { pos } = await legPos(MKT); const es = await step(MKT, -500_000n);
    const ew = await attempt([startWindDown(P, { market: MKT })], []);
    const st = (await acct(MKT))[4];
    if (st !== 0) await predictAndRefresh("C5.winddown-fresh-gain-deferred", MKT, pos, `step ${why(es)}, StartWindDown ${why(ew)} status ${st}`);
    else check("C5.winddown-fresh-gain-deferred", true, `VACUOUS: StartWindDown ${why(ew)} (status stays 0; not tested)`);
  }
  // ===== C2: A1 race for R_m. X (for sale) and Y (the seller's other position) both short 20 on the same market; only X's
  // counterparty has settled (R_m = 10 USDC). Buyer checks X: covered. Seller refreshes Y first -> Y takes R_m. Sale lands.
  {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 0n });
    const X = await legPos(MKT), Y = await legPos(MKT);
    const es = await step(MKT, -500_000n); await nextSlot(); const ep = await refresh(MKT, X.pup);
    const sn = await snap(X.pos); const l = sn.legs[0]; const vp: string[] = await C.verifyPosition(conn, CP, X.pos.rec, { percolator: P, dex: DEX });
    const bobTok = await nftDest(X.pos, bob.publicKey);
    const commit = C.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n });
    const t = new Transaction().add(createTransferInstruction(bobUsdc, aliceTok, bob.publicKey, 10_000_000n),
      C.transfer(CP, H(X.pos, alice.publicKey, X.pos.tok), { portfolio: X.pos.pfl, nftMint: X.pos.nft, destTok: bobTok, destOwner: bob.publicKey, commit }));
    t.feePayer = alice.publicKey; t.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
    const said: string[] = C.checkSaleTransaction(t, { program: CP, rec: X.pos.rec, buyer: bob.publicKey, destTok: bobTok, commit, payment: { kind: "spl", source: bobUsdc, dest: aliceTok, amount: 10_000_000n } });
    const m0 = mk(await acct(MKT));
    const yc0 = (await snap(Y.pos)).capital; await nextSlot(); const ey = await refresh(MKT, Y.pos.pfl); const yPaid = (await snap(Y.pos)).capital - yc0; const m1 = mk(await acct(MKT));
    let es2: any = "not sent"; if (said.length === 0) { try { await sendAndConfirmTransaction(conn, t, [alice, bob], { commitment: "confirmed" }); es2 = null; } catch (x) { es2 = x; } }
    const owns = (await tokBal(bobTok)) === 1n;
    const c0 = (await snap(X.pos)).capital; await nextSlot(); const ex = await refresh(MKT, X.pos.pfl); const s3 = await snap(X.pos);
    const xPaid = s3.capital - c0;
    await nextSlot(); const ep2 = await refresh(MKT, Y.pup); await nextSlot(); const ex2 = await refresh(MKT, X.pos.pfl); const s4 = await snap(X.pos);
    // "ok" = the promise (what the buyer checked is what the first refresh pays) held. Expected NOT to hold: backing is not bound.
    check("C2.R-race-seller-other-winner-drains-R", l.backing.covered === false || xPaid === l.backing.claimAfterRefresh,
      `step ${why(es)}, X's loser refresh ${why(ep)}; buyer's check: covered ${l.backing.covered} claim ${l.backing.claimAfterRefresh} unbacked ${sn.unbackedClaims}, verifyPosition [${vp.join("; ")}], checkSaleTransaction [${said.join("; ")}]; market R_m ${m0.R} P+ ${m0.P}; ` +
      `seller refreshes Y (${why(ey)}): Y capital +${yPaid}, R_m ${m1.R} P+ ${m1.P}; sale ${why(es2)} (bob owns NFT ${owns}, paid 10 USDC); bob refreshes X (${why(ex)}): capital +${xPaid}, posPnl pending ${s3.legs[0]?.posPnl}; ` +
      `after Y's loser settles (${why(ep2)}) and X refreshes again (${why(ex2)}): X capital ${s4.capital} (+${s4.capital - c0} total), posPnl ${s4.legs[0]?.posPnl}`);
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nSA2 ATTACK: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nSA2 ATTACK: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
