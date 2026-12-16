/**
 * Custody findings10 (lane lean-custody-fix11, council lean-custody-r11 veto): what Core pays for a PnL claim that
 * `snapshotPosition().unbackedClaims` counts, when the market resolves with R_m < P+_m. Row ids are unique across all custody suites;
 * cite them as find10:<id>. Core rules exercised (pin d8dee78): while ACTIVE a refresh pays a leg's whole posPnl only if
 * R_m >= P+_m (or R_m + the insurance Core may front covers P+_m), else leaves it pending (Kernels.lean:625-628, :654-687); a bankrupt loser's shortfall
 * that leaves the buffer at 0 flips an ACTIVE market to WINDDOWN (Kernels.lean:810-813); in WINDDOWN a refresh pays 0
 * (Kernels.lean:660-661); ResolveMarket sets resolvedNum = min(R_m, P+_m), resolvedDen = P+_m (SimpleOps.lean:299-303); ClaimResolved
 * pays floor(posPnl * resolvedNum / resolvedDen) and zeroes the rest (TradeAndLiqOps.lean:448-460).
 *  RZ1  a custody SHORT X (20 @ $100) and its loser, a long with $210 capital. The price falls about 13% in 40 steps of 0.35%, so the
 *       long's loss exceeds its capital, but it is not settled. X refreshes first: its gain is pending (R_m 0 < P+_m, covered false)
 *       and unbackedClaims counts it at face, above the long's capital + locked margin. The sale to the buyer lands. Liquidate(long, mode 0)
 *       settles the long with a shortfall; the buffer is 0, so the market goes WINDDOWN (the row prints R_m and P+_m). ClearDeadLeg(X), ResolveMarket, ClaimResolved(X):
 *       the buyer's portfolio is paid floor(posPnl * resolvedNum / resolvedDen), below the face unbackedClaims showed.
 * Env: as custody-e2e.ts + CUSTODY_CLIENT (module path, default ../client/custody.js).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount,
  createInitializeMint2Instruction, createInitializeAccount3Instruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, updateOracle, liquidate, clearDeadLeg, resolveMarket, claimResolved } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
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
  console.log(`custody findings10 e2e: core ${P.toBase58()} custody ${CP.toBase58()} client ${CLIENT}`);
  const alice = Keypair.generate(), bob = Keypair.generate(), mallory = Keypair.generate(), sink = Keypair.generate();
  for (const k of [alice, bob, mallory]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 500_000_000 })], []);
  await send([H6.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
  const aliceTok = await createTokAccount(conn, funder, MINT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const liqTok = await createTokAccount(conn, funder, MINT, sink.publicKey, Keypair.generate(), { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, aliceTok, funder, 3_000_000_000_000n, [], { commitment: "confirmed" });
  const params = (mv: bigint, extra: any = {}) => ({ initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: mv, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, rewardRecipient: sink.publicKey, ...extra });
  const mkMarket = async (auth: PublicKey, mv: bigint, extra: any = {}) => { const m = await newAcct(P, MARKET_SIZE);
    await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: auth, params: params(mv, extra) })], [m.kp]); return m.kp.publicKey; };
  const puppet = async (capital: bigint) => { const a = await newAcct(P, PORTFOLIO_SIZE);
    await send([a.ix, initPortfolio(P, { dex: DEX, portfolio: a.kp.publicKey, owner: mallory.publicKey }),
      depositCollateral(P, V, { portfolio: a.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: capital })], [a.kp, alice, mallory]); return a.kp.publicKey; };
  const fund = (pos: Pos, amount: bigint) => send([depositCollateral(P, V, { portfolio: pos.pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount })], [alice]);
  const nftDest = (pos: Pos, owner: PublicKey) => createTokAccount(conn, funder, pos.nft, owner, Keypair.generate(), { commitment: "confirmed" });
  const op7 = (pos: Pos, dest: PublicKey, commit: any) => H6.transfer(CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: bob.publicKey, commit });
  const mk = async (m: PublicKey) => parseMarket(await acct(m));
  const book = async (pfl: PublicKey) => { const d = await acct(pfl); return d.readBigUInt64LE(88) + d.readBigUInt64LE(16); };   // capital + totalLockedMm
  const legPnl = async (pfl: PublicKey) => { const ls = parsePortfolio(await acct(pfl)).legs; return ls.length ? ls[0].posPnl : -1n; };

  // ===== RZ1: an unbacked claim counted at face by unbackedClaims is paid below that face at resolution
  {
    const MKT = await mkMarket(alice.publicKey, 75n, { maxFrontBps: 0n });
    const X = await openPos(alice); await fund(X, 300_000_000n); const pup = await puppet(210_000_000n);
    const eo = await attempt([H6.trade(CP, H(X, alice.publicKey, X.tok), { dex: DEX, market: MKT, custodyPortfolio: X.pfl, otherPortfolio: pup, otherOwner: mallory.publicKey,
      side: 1, mode: TRADE_MODE.OPEN, qty: 20_000_000n, markets: [] })], [alice, mallory]);
    const capL = await book(pup);   // the long's capital + locked margin
    // 0.35% steps one slot apart (UpdateOracle allows maxMoveBps / 2 = 37 bps one slot after the last update, SimpleOps.lean:211-215)
    let p = (await mk(MKT)).markPrice; const es: any[] = [];
    for (let i = 0; i < 40; i++) { await nextSlot(); p = (p * 9_965n) / 10_000n; es.push(await attempt([updateOracle(P, { market: MKT, oracleAuth: alice.publicKey, price: p })], [alice])); }
    // the long's loss now exceeds its capital, but nobody has settled it: X refreshes first (R_m 0 < P+_m, so its gain stays pending)
    await nextSlot(); const ex = await attempt([refreshLeg(P, { dex: DEX, market: MKT, portfolio: X.pfl })], []);
    const sn = await H6.snapshotPosition(conn, CP, X.rec); const l0 = sn.legs[0]; const face = sn.unbackedClaims;
    const commit = H6.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n }); const bobTok = await nftDest(X, bob.publicKey);
    const e7 = await attempt([op7(X, bobTok, commit)], [alice, bob]); const bobHas = await tokBal(bobTok);
    const m0 = await mk(MKT);
    const el = await attempt([liquidate(P, V, { market: MKT, portfolio: pup, liquidatorToken: liqTok, mode: 0 })], []);
    const m1 = await mk(MKT);
    const cap0 = await book(X.pfl);
    const ec = await attempt([clearDeadLeg(P, { dex: DEX, market: MKT, portfolio: X.pfl })], []);
    const cap1 = await book(X.pfl); const claim = await legPnl(X.pfl);
    const er = await attempt([resolveMarket(P, { dex: DEX, market: MKT })], []); const m2 = await mk(MKT);
    const eq = await attempt([claimResolved(P, { dex: DEX, market: MKT, portfolio: X.pfl })], []); const cap2 = await book(X.pfl);
    const paid = cap2 - cap1, want = m2.resolvedDen > 0n ? (claim * m2.resolvedNum) / m2.resolvedDen : -1n;
    check("RZ1.unbacked-claim-paid-below-face-at-resolution",
      eo === null && es.every((e) => e === null) && ex === null && l0.posPnl > 0n && !l0.backing.covered && face === l0.backing.claimAfterRefresh && face > capL &&
      e7 === null && bobHas === 1n && el === null && m1.status === 1 && ec === null && cap1 === cap0 && claim > 0n &&
      er === null && m2.status === 2 && m2.resolvedNum < m2.resolvedDen && eq === null && paid === want && paid < face,
      `long's capital + locked margin ${capL}; mark ${m0.markPrice} after 40 steps (${es.filter((e) => e !== null).length} refused); X refresh ${why(ex)}: posPnl ${l0.posPnl}, covered ${l0.backing.covered} ` +
      `(R_m ${l0.backing.realizedPool}, P+ ${l0.backing.totalPosPnl}), unbackedClaims (face) ${face}; sale (maxValueDrop 0) ${why(e7)}, buyer holds ${bobHas}; ` +
      `Liquidate(long, mode 0) ${why(el)}: status ${m0.status} -> ${m1.status}, buffer ${m0.buffer} -> ${m1.buffer}, R_m ${m1.realizedPool}, P+ ${m1.totalPosPnl}; ` +
      `ClearDeadLeg(X) ${why(ec)}: capital + locked margin +${cap1 - cap0} (WINDDOWN: no PnL paid), posPnl ${claim}; ResolveMarket ${why(er)}: ${m2.resolvedNum}/${m2.resolvedDen}; ` +
      `ClaimResolved(X) ${why(eq)}: capital + locked margin +${paid} = floor(${claim} * ${m2.resolvedNum} / ${m2.resolvedDen}) ${paid === want}; face ${face} - paid = ${face - paid}`);
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ client: CLIENT, custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY FINDINGS10 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY FINDINGS10 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
