/**
 * Fail-first repro of council lean-custody-r2 findings (PositionCustody ABI v3). The SAME rows run against the reviewed ELF bacb2828
 * (CUSTODY_ABI=2: Op 7 has 9 accounts and no guard, the cfg is any program-owned PCCF account) where they go RED, and against the v3 fix
 * (CUSTODY_ABI=3) where they go GREEN. Toly's Core is unmodified. v4 (lane lean-custody-fix3): run with CUSTODY_ABI=4; G rows now exercise the required sale commitment.
 *  G (LOW, Attacker A5): a P2P sale can be front-run: the seller withdraws after the buyer's check and Op 7 still lands.
 *     Want (v4, lane lean-custody-fix3; the v3 field guard is gone): Op 7's required commitment [7, snapshot, deadline] fails the sale
 *     with 993 when the portfolio bytes moved; other data lengths (incl. the bare [7]) 987.
 *  D (LOW, Risk R4 / Attacker A6): on the reviewed ELF, Op 7 to a destTok owned by the custody PDA or the program id (no key the buyer
 *     holds) left the collateral behind a holder no wallet signs for.
 *     Want: destOwner (the destTok token owner) must sign Op 7; a destTok with a delegate / close authority is still refused (986).
 *  C (LOW, Attacker A7): the cfg is not a singleton. Want: InitConfig only at the canonical PDA + canonical bump, and Open accepts only
 *     the canonical cfg address (a program-owned PCCF look-alike is refused); wrong magic / size / owner are refused (991).
 *  S (regression, Attacker A1-A3): SPL side doors on the frozen NFT account (re-own, delegate, close authority) are refused (17).
 * Env: as custody-e2e.ts + CUSTODY_ABI (5; the client is v5 only since lane lean-custody-fix4: Op 7 commits leg K/status too).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount, createApproveInstruction,
  createSetAuthorityInstruction, AuthorityType, createInitializeMint2Instruction, createInitializeAccount3Instruction } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, withdrawCollateral } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import * as custody from "../client/custody.js";
import { CERR, CUSTODY_REC_SIZE, deriveCustodyPda, deriveCfgPda, Holder, CFG_SEED } from "../client/custody.js";

const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const CP = new PublicKey(process.env.CUSTODY_ID!);
const ABI = Number(process.env.CUSTODY_ABI ?? "5");
const [VAULT] = deriveDexVault(P, DEX); const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const send = (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))!.data as Buffer;
const rent = (n: number) => conn.getMinimumBalanceForRentExemption(n);
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`.replace(/\s+/g, " ");
const customCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
async function newAcct(owner: PublicKey, size: number) { const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rent(size), space: size, programId: owner }) }; }
async function rpc(method: string, params: any[]) { const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) }); return r.json(); }
type Row = { id: string; ok: boolean; detail: string }; const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
async function attempt(ixs: TransactionInstruction[], s: Keypair[]) { try { await send(ixs, s); return null; } catch (e: any) { return e; } }
const state = async (rec: PublicKey) => custody.readPositionState(conn, CP, rec);
const snap = async (rec: PublicKey) => custody.snapshotPosition(conn, CP, rec);
const commitOf = (sn: custody.PositionSnapshot): custody.SaleCommit => custody.saleCommit(sn, { maxValueDrop: 0n, maxMarkMove: 0n });   // v5: + leg K/status, maxValueDrop
const MISSING_SIG = "missing required signature for instruction";

const [CFG] = deriveCfgPda(CP);
type Pos = { err: any; rec: PublicKey; pfl: PublicKey; nft: PublicKey; tok: PublicKey; pda: PublicKey };
/** Open a custody position for `opener` through `cfg` (default: the canonical one); `openerTokPatch` runs on the fresh token account first. */
async function openPos(opener: Keypair, cfg: PublicKey = CFG, patch: (tok: PublicKey, nft: PublicKey) => TransactionInstruction[] = () => []): Promise<Pos> {
  const rec = await newAcct(CP, CUSTODY_REC_SIZE), pfl = await newAcct(P, PORTFOLIO_SIZE), nft = Keypair.generate(), tok = Keypair.generate();
  const [pda, bump] = deriveCustodyPda(CP, rec.kp.publicKey);
  await send([rec.ix, pfl.ix,
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: nft.publicKey, lamports: await rent(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeMint2Instruction(nft.publicKey, 0, pda, pda, TOKEN_PROGRAM_ID),
    SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: tok.publicKey, lamports: await rent(ACCOUNT_SIZE), space: ACCOUNT_SIZE, programId: TOKEN_PROGRAM_ID }),
    createInitializeAccount3Instruction(tok.publicKey, nft.publicKey, opener.publicKey, TOKEN_PROGRAM_ID), ...patch(tok.publicKey, nft.publicKey)], [rec.kp, pfl.kp, nft, tok, ...(patch(tok.publicKey, nft.publicKey).length ? [opener] : [])]);
  const err = await attempt([custody.open(CP, { rec: rec.kp.publicKey, opener: opener.publicKey, percolator: P, custodyPda: pda, dex: DEX, portfolio: pfl.kp.publicKey,
    nftMint: nft.publicKey, openerTok: tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump, cfg })], [rec.kp, opener]);
  return { err, rec: rec.kp.publicKey, pfl: pfl.kp.publicKey, nft: nft.publicKey, tok: tok.publicKey, pda };
}
/** a fresh NFT-mint token account for `owner`, optionally with a delegate or a close authority */
async function destAcct(nft: PublicKey, owner: PublicKey, o: { delegate?: PublicKey; closeAuth?: PublicKey } = {}, ownerKp?: Keypair) {
  const t = await createTokAccount(conn, funder, nft, owner, Keypair.generate(), { commitment: "confirmed" });
  if (o.delegate && ownerKp) await send([createApproveInstruction(t, o.delegate, owner, 1n)], [ownerKp]);
  if (o.closeAuth && ownerKp) await send([createSetAuthorityInstruction(t, owner, AuthorityType.CloseAccount, o.closeAuth)], [ownerKp]);
  return t;
}
const H = (pos: Pos, holder: PublicKey, t: PublicKey): Holder => ({ rec: pos.rec, holder, holderTok: t, percolator: P, custodyPda: pos.pda });
const pcfgData = (core: PublicKey, dex: PublicKey, o: { magic?: number; size?: number } = {}) => { const d = Buffer.alloc(o.size ?? 80); d.writeUInt32LE(o.magic ?? 0x46434350, 0); d[4] = 255;
  if (d.length >= 72) { core.toBuffer().copy(d, 8); dex.toBuffer().copy(d, 40); } return d; };
async function fakeCfg(owner: PublicKey, data: Buffer) { const k = Keypair.generate().publicKey;
  await rpc("surfnet_setAccount", [k.toBase58(), { lamports: await rent(data.length), data: data.toString("hex"), owner: owner.toBase58(), executable: false }]); return k; }

async function main() {
  console.log(`custody findings2 e2e (ABI v${ABI}): core ${P.toBase58()} custody ${CP.toBase58()}`);
  const alice = Keypair.generate(), bob = Keypair.generate(), carol = Keypair.generate(), mallory = Keypair.generate(), oracle = Keypair.generate(), sink = Keypair.generate();
  for (const k of [alice, bob, carol, mallory]) await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 200_000_000 })], []);
  await send([custody.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
  const aliceTok = await createTokAccount(conn, funder, MINT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, aliceTok, funder, 8_000_000_000n, [], { commitment: "confirmed" });
  const mkt = await newAcct(P, MARKET_SIZE);
  await send([mkt.ix, createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params: { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, rewardRecipient: sink.publicKey } })], [mkt.kp]);
  const MKT = mkt.kp.publicKey;
  const fund = async (pos: Pos, amount: bigint) => send([depositCollateral(P, V, { portfolio: pos.pfl, depositor: alice.publicKey, sourceToken: aliceTok, amount })], [alice]);
  const wd = (pos: Pos, amount: bigint) => custody.withdraw(CP, H(pos, alice.publicKey, pos.tok), { dex: DEX, portfolio: pos.pfl, destTok: aliceTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount, markets: [] });
  /** the sale Op 7: committed to `commit` (the buyer's snapshot), or to the bytes as they are now */
  const sale = async (pos: Pos, buyer: Keypair, dest: PublicKey, commit?: custody.SaleCommit) => commit
    ? custody.transfer(CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: buyer.publicKey, commit })
    : custody.transferPinnedNow(conn, CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: dest, destOwner: buyer.publicKey });
  const mk = async (capital: bigint) => { const p = await openPos(alice); if (p.err) throw new Error(`open failed: ${errText(p.err)}`); await fund(p, capital); return p; };

  // ================= G (A5): the OTC sale front-run (v4: byte-exact sale commitment)
  {
    const pos = await mk(300_000_000n); const sn0 = await snap(pos.rec);
    const bobTok = await destAcct(pos.nft, bob.publicKey);
    // the buyer checked the bytes (capital 300) and agreed; the seller withdraws BEFORE the sale lands, then the committed sale is submitted
    await send([wd(pos, 299_000_000n)], [alice]);
    const agreed = commitOf(sn0);
    const txOf = async (c: custody.SaleCommit) => { const t = new Transaction().add(await sale(pos, bob, bobTok, c)); t.feePayer = alice.publicKey; t.recentBlockhash = PublicKey.default.toBase58(); return t; };   // v6: the check needs the fee payer / blockhash set
    const okc = custody.checkSaleTransaction(await txOf(agreed), { program: CP, rec: pos.rec, buyer: bob.publicKey, destTok: bobTok, commit: agreed });
    const other = custody.checkSaleTransaction(await txOf({ ...agreed, snapshot: (await snap(pos.rec)).snapshot }), { program: CP, rec: pos.rec, buyer: bob.publicKey, destTok: bobTok, commit: agreed });
    check("G0.client-flags-other-snapshot", okc.length === 0 && other.length === 1, `checkSaleTransaction: agreed snapshot -> [${okc.join("; ")}]; a snapshot of the stripped state -> [${other.join("; ")}]`);
    const e = await attempt([await sale(pos, bob, bobTok, agreed)], [alice, bob]);
    const st1 = await state(pos.rec);
    check("G1.frontrun-sale-refused-by-snapshot", customCode(e) === CERR.snapshotMismatch, e ? `committed Op 7 after the seller withdrew (capital ${sn0.capital} -> ${st1.capital}): refused ${customCode(e) ?? errText(e).slice(0, 100)} (want ${CERR.snapshotMismatch})`
      : `LANDED: bob holds the NFT of a portfolio with capital ${st1.capital} (was ${sn0.capital} when he checked)`);
    check("G1b.nft-not-moved", !!e && (await tokBal(pos.tok).catch(() => 0n)) === 1n, `after the refused sale alice still holds the NFT (${await tokBal(pos.tok).catch(() => "account gone")})`);
  }
  {
    const pos = await mk(300_000_000n);
    const bobTok = await destAcct(pos.nft, bob.publicKey);
    const sn = await snap(pos.rec); const d = Buffer.from(sn.data); d.writeBigUInt64LE(sn.capital + 1n, 88);   // a state with capital + 1
    const e0 = await attempt([await sale(pos, bob, bobTok, { ...commitOf(sn), snapshot: custody.portfolioSnapshot(pos.pfl, d) })], [alice, bob]);
    check("G2.snapshot-of-other-state-refused", customCode(e0) === CERR.snapshotMismatch, `commitment to the same bytes with capital + 1: ${e0 ? `refused ${customCode(e0)}` : "LANDED"} (want ${CERR.snapshotMismatch})`);
    const pos2 = await mk(300_000_000n), bobTok2 = await destAcct(pos2.nft, bob.publicKey);
    const bare = new TransactionInstruction({ programId: CP, data: Buffer.from([7]), keys: (await sale(pos2, bob, bobTok2)).keys });
    const eb = await attempt([bare], [alice, bob]);
    check("G2b.uncommitted-transfer-refused", customCode(eb) === CERR.badParams, `the bare [7] (no commitment): ${eb ? `refused ${customCode(eb)}` : "LANDED"} (want ${CERR.badParams}; v4: the commitment is required, r3 finding 3)`);
  }
  {
    const pos = await mk(300_000_000n); const bobTok = await destAcct(pos.nft, bob.publicKey);
    const ok = await attempt([await sale(pos, bob, bobTok, commitOf(await snap(pos.rec)))], [alice, bob]);
    check("G3.exact-snapshot-lands", ok === null && (await tokBal(bobTok)) === 1n, `commitment == the state (capital 300, no legs): ${ok ? `refused ${customCode(ok) ?? errText(ok).slice(0, 100)}` : "landed, bob holds 1"}`);
    const pos2 = await mk(300_000_000n); const bobTok2 = await destAcct(pos2.nft, bob.publicKey);
    const bad = new TransactionInstruction({ programId: CP, data: Buffer.from([7, 1, 2, 3, 4]), keys: (await sale(pos2, bob, bobTok2)).keys });
    const eb = await attempt([bad], [alice, bob]);
    check("G4.bad-data-length-refused", customCode(eb) === CERR.badParams, `Op 7 data of 5 bytes: ${eb ? `refused ${customCode(eb)}` : "LANDED (the bytes were silently ignored)"} (want ${CERR.badParams})`);
  }
  {   // legs / margin: positions with an open leg (a fresh one per row, so a sale that lands does not hide the next row)
    const apf = await newAcct(P, PORTFOLIO_SIZE);
    await send([apf.ix, initPortfolio(P, { dex: DEX, portfolio: apf.kp.publicKey, owner: mallory.publicKey }),
      depositCollateral(P, V, { portfolio: apf.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: 1_000_000_000n })], [apf.kp, alice, mallory]);
    let seq = 0n;
    const tr = (pos: Pos, qty: bigint) => custody.trade(CP, H(pos, alice.publicKey, pos.tok), { dex: DEX, market: MKT, custodyPortfolio: pos.pfl, otherPortfolio: apf.kp.publicKey, otherOwner: mallory.publicKey, side: 1, mode: TRADE_MODE.OPEN, qty });
    const legPos = async () => { const pos = await mk(300_000_000n);
      await send([tr(pos, 2_000_000n + seq++)], [alice, mallory]);
      return { pos, st: await state(pos.rec), bobTok: await destAcct(pos.nft, bob.publicKey) }; };
    const L0 = await legPos();
    check("G5.position-has-a-leg", L0.st.legCount === 1 && L0.st.totalIm > 0n, `setup: active legs ${L0.st.legCount}, totalIm ${L0.st.totalIm}, capital ${L0.st.capital}, locked ${L0.st.totalLockedMm}`);
    // G5a: the buyer agreed on a FLAT position; the seller opens a leg before the sale lands
    const F = await mk(300_000_000n); const fTok = await destAcct(F.nft, bob.publicKey); const fc = commitOf(await snap(F.rec));
    await send([tr(F, 2_000_000n + seq++)], [alice, mallory]);
    const eL = await attempt([await sale(F, bob, fTok, fc)], [alice, bob]);
    check("G5a.leg-added-after-check-refused", customCode(eL) === CERR.snapshotMismatch, `buyer checked a flat position, seller opened a leg: ${eL ? `refused ${customCode(eL)}` : "LANDED"} (want ${CERR.snapshotMismatch})`);
    // G5b: the buyer agreed on one leg; the seller grows it (more IM) before the sale lands
    const L1 = await legPos(); const c1 = commitOf(await snap(L1.pos.rec));
    await send([tr(L1.pos, 1_000_000n)], [alice, mallory]);
    const eI = await attempt([await sale(L1.pos, bob, L1.bobTok, c1)], [alice, bob]);
    check("G5b.leg-grown-after-check-refused", customCode(eI) === CERR.snapshotMismatch, `seller grew the leg after the check (totalIm ${L1.st.totalIm} -> ${(await state(L1.pos.rec)).totalIm}): ${eI ? `refused ${customCode(eI)}` : "LANDED"} (want ${CERR.snapshotMismatch})`);
    const L2 = await legPos(); const s2 = await snap(L2.pos.rec);
    const vp0 = await custody.verifyPosition(conn, CP, L2.pos.rec, { percolator: P, dex: DEX, sellerTok: L2.pos.tok, snapshot: s2.snapshot });
    const vp1 = await custody.verifyPosition(conn, CP, L2.pos.rec, { percolator: P, dex: DEX, sellerTok: L2.pos.tok, snapshot: c1.snapshot });
    check("G5c.verifyPosition-snapshot", vp0.length === 0 && vp1.length === 1 && vp1[0].includes("changed"), `verifyPosition(own snapshot) -> [${vp0.join("; ")}]; (another state's snapshot) -> [${vp1.join("; ")}]`);
    const okx = await attempt([await sale(L2.pos, bob, L2.bobTok, commitOf(s2))], [alice, bob]);
    check("G5d.exact-snapshot-with-a-leg-lands", okx === null, `commitment == state (capital ${s2.capital}, locked ${s2.totalLockedMm}, totalIm ${s2.totalIm}, legs ${s2.activeLegs}): ${okx ? `refused ${customCode(okx) ?? errText(okx).slice(0, 100)}` : "landed"}`);
  }

  // ================= D (R4 / A6): a destination owner with no wallet key (custody PDA, program id)
  {
    const pos = await mk(50_000_000n);
    const lockTok = await destAcct(pos.nft, pos.pda);   // token account owned by the custody PDA itself
    const e = await attempt([await custody.transferPinnedNow(conn, CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: lockTok, destOwner: pos.pda, destOwnerSigns: false })], [alice]);
    check("D0.transfer-to-custody-pda-refused", e !== null, e ? `Op 7 into a destTok owned by the custody PDA: refused (${customCode(e) ?? errText(e).slice(0, 90)})`
      : `LANDED: the NFT is held by an account custPda owns; ${(await state(pos.rec)).capital} USDC units are behind a holder no wallet signs for`);
    const holds = (await tokBal(pos.tok).catch(() => 0n)) === 1n;
    check("D0b.collateral-still-withdrawable", holds && (await attempt([wd(pos, 1_000_000n)], [alice])) === null, `after the refused Op 7 alice still holds the NFT and withdraws 1 USDC`);
  }
  {   // (a fresh position per row: on the reviewed ELF a landed Op 7 above would otherwise hide the later rows)
    const pos = await mk(50_000_000n);
    const progTok = await destAcct(pos.nft, CP);
    const e2 = await attempt([await custody.transferPinnedNow(conn, CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: progTok, destOwner: CP, destOwnerSigns: false })], [alice]);
    check("D1.transfer-to-program-id-owner-refused", e2 !== null && (ABI < 3 || errText(e2).includes(MISSING_SIG)), e2 ? `destTok owned by the custody program id (destOwner does not sign): refused (${errText(e2).slice(-90)})` : "LANDED (with a program id as destOwner)");
  }
  {
    const pos = await mk(50_000_000n); const bobTok = await destAcct(pos.nft, bob.publicKey);
    const e3 = await attempt([await custody.transferPinnedNow(conn, CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: bobTok, destOwner: bob.publicKey, destOwnerSigns: false })], [alice]);
    check("D2.new-owner-must-sign", e3 !== null && errText(e3).includes(MISSING_SIG), e3 ? `bob does not sign: refused (${errText(e3).slice(-90)})` : "LANDED without the new holder's signature (gift/lock to a key that may not exist)");
  }
  {
    const pos = await mk(50_000_000n); const bobTok = await destAcct(pos.nft, bob.publicKey);
    const e4 = await attempt([await custody.transferPinnedNow(conn, CP, H(pos, alice.publicKey, pos.tok), { portfolio: pos.pfl, nftMint: pos.nft, destTok: bobTok, destOwner: carol.publicKey })], [alice, carol]);
    check("D3.destOwner-must-be-the-token-owner", customCode(e4) === CERR.badTokenAcct, `destOwner = carol (signs) but destTok is bob's: ${e4 ? `refused ${customCode(e4)}` : "LANDED"} (want ${CERR.badTokenAcct})`);
  }
  {
    const pos = await mk(50_000_000n); const bobTok = await destAcct(pos.nft, bob.publicKey);
    const eo = await openPos(alice, CFG, (t) => [createApproveInstruction(t, mallory.publicKey, alice.publicKey, 1n)]);
    check("D6.open-with-delegate-refused", customCode(eo.err) === CERR.badTokenAcct, `Open with an openerTok that has a delegate: ${eo.err ? `refused ${customCode(eo.err)}` : "LANDED"} (want ${CERR.badTokenAcct})`);
    const dTok = await destAcct(pos.nft, bob.publicKey, { delegate: mallory.publicKey }, bob);
    const e5 = await attempt([await sale(pos, bob, dTok)], [alice, bob]);
    check("D4.dest-with-delegate-refused", customCode(e5) === CERR.badTokenAcct, `destTok with a delegate: ${e5 ? `refused ${customCode(e5)}` : "LANDED"} (want ${CERR.badTokenAcct})`);
    const cTok = await destAcct(pos.nft, bob.publicKey, { closeAuth: mallory.publicKey }, bob);
    const e6 = await attempt([await sale(pos, bob, cTok)], [alice, bob]);
    check("D5.dest-with-close-authority-refused", customCode(e6) === CERR.badTokenAcct, `destTok with a close authority: ${e6 ? `refused ${customCode(e6)}` : "LANDED"} (want ${CERR.badTokenAcct})`);
    const good = await attempt([await sale(pos, bob, bobTok)], [alice, bob]);
    check("D7.normal-sale-lands", good === null && (await tokBal(bobTok)) === 1n, `a clean destTok with its owner signing: ${good ? `refused ${customCode(good) ?? errText(good).slice(0, 100)}` : "landed, bob holds 1"}`);
  }

  // ================= C (A7): one cfg, at the canonical address
  {
    let b = -1; const canon = deriveCfgPda(CP)[1];
    for (let k = canon - 1; k >= 1; k--) { try { PublicKey.createProgramAddressSync([CFG_SEED, Buffer.from([k])], CP); b = k; break; } catch { /* on curve */ } }
    if (b < 0) throw new Error("no non-canonical bump found");
    const nc = PublicKey.createProgramAddressSync([CFG_SEED, Buffer.from([b])], CP);
    const e = await attempt([custody.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX, cfg: nc, bump: b })], []);
    check("C0.second-cfg-noncanonical-bump-refused", customCode(e) === CERR.badCfg, `InitConfig at bump ${b} (canonical ${canon}) with the same pins: ${e ? `refused ${customCode(e) ?? errText(e).slice(0, 90)}` : "LANDED (a second cfg exists)"} (want ${CERR.badCfg})`);
    const lookalike = await fakeCfg(CP, pcfgData(P, DEX));
    const o1 = await openPos(alice, lookalike);
    check("C1.open-via-lookalike-cfg-refused", customCode(o1.err) === CERR.badCfg, `Open through a program-owned PCCF account that is not the canonical cfg PDA: ${o1.err ? `refused ${customCode(o1.err) ?? errText(o1.err).slice(0, 90)}` : "LANDED"} (want ${CERR.badCfg})`);
    const o2 = await openPos(alice, await fakeCfg(CP, pcfgData(P, DEX, { magic: 0x41414141 })));
    check("C2.cfg-wrong-magic-refused", customCode(o2.err) === CERR.badCfg, `cfg with a wrong magic: ${o2.err ? `refused ${customCode(o2.err)}` : "LANDED"} (want ${CERR.badCfg})`);
    const o3 = await openPos(alice, await fakeCfg(CP, pcfgData(P, DEX, { size: 72 })));
    check("C3.cfg-wrong-size-refused", customCode(o3.err) === CERR.badCfg, `cfg of 72 bytes: ${o3.err ? `refused ${customCode(o3.err)}` : "LANDED"} (want ${CERR.badCfg})`);
    const o4 = await openPos(alice, await fakeCfg(SystemProgram.programId, pcfgData(P, DEX)));
    check("C4.cfg-wrong-owner-refused", customCode(o4.err) === CERR.badCfg, `a system-owned PCCF-looking account as cfg: ${o4.err ? `refused ${customCode(o4.err)}` : "LANDED"} (want ${CERR.badCfg})`);
    // the canonical cfg ADDRESS holding a corrupted account (simnet setAccount): Open must still check owner / size / magic itself
    const ci = (await conn.getAccountInfo(CFG, "confirmed"))!; const orig = { lamports: ci.lamports, data: Buffer.from(ci.data), owner: ci.owner };
    const setCfg = (o: { lamports: number; data: Buffer; owner: PublicKey }) => rpc("surfnet_setAccount", [CFG.toBase58(), { lamports: o.lamports, data: o.data.toString("hex"), owner: o.owner.toBase58(), executable: false }]);
    const bad = Buffer.from(orig.data); bad.writeUInt32LE(0x41414141, 0);
    await setCfg({ ...orig, data: bad });
    const k1 = await openPos(alice);
    check("C6.canonical-cfg-wrong-magic-refused", customCode(k1.err) === CERR.badCfg, `the canonical cfg address holding a wrong magic: ${k1.err ? `refused ${customCode(k1.err)}` : "LANDED"} (want ${CERR.badCfg})`);
    await setCfg({ ...orig, data: orig.data.subarray(0, 72) });
    const k2 = await openPos(alice);
    check("C7.canonical-cfg-wrong-size-refused", customCode(k2.err) === CERR.badCfg, `the canonical cfg address holding 72 bytes: ${k2.err ? `refused ${customCode(k2.err)}` : "LANDED"} (want ${CERR.badCfg})`);
    await setCfg({ ...orig, owner: SystemProgram.programId });
    const k3 = await openPos(alice);
    check("C8.canonical-cfg-wrong-owner-refused", customCode(k3.err) === CERR.badCfg, `the canonical cfg address owned by the System program: ${k3.err ? `refused ${customCode(k3.err)}` : "LANDED"} (want ${CERR.badCfg})`);
    await setCfg(orig);
    const g = await openPos(alice);
    check("C5.canonical-cfg-opens", g.err === null, `Open through the canonical cfg ${CFG.toBase58().slice(0, 8)}…: ${g.err ? `refused ${customCode(g.err) ?? errText(g.err).slice(0, 90)}` : "landed"}`);
  }

  // ================= S: SPL side doors on the frozen NFT account (attacker regression rows A1-A3)
  {
    const pos = await mk(10_000_000n);
    const a1 = await attempt([createSetAuthorityInstruction(pos.tok, alice.publicKey, AuthorityType.AccountOwner, bob.publicKey)], [alice]);
    check("S1.reown-frozen-account-refused", customCode(a1) === 17, `SetAuthority(AccountOwner) on the frozen NFT account: ${a1 ? `refused (SPL ${customCode(a1)})` : "LANDED"} (want 17)`);
    const a2 = await attempt([createApproveInstruction(pos.tok, bob.publicKey, alice.publicKey, 1n)], [alice]);
    check("S2.approve-frozen-account-refused", customCode(a2) === 17, `Approve(delegate) on the frozen NFT account: ${a2 ? `refused (SPL ${customCode(a2)})` : "LANDED"} (want 17)`);
    const a3 = await attempt([createSetAuthorityInstruction(pos.tok, alice.publicKey, AuthorityType.CloseAccount, bob.publicKey)], [alice]);
    check("S3.close-authority-frozen-account-refused", customCode(a3) === 17, `SetAuthority(CloseAccount) on the frozen NFT account: ${a3 ? `refused (SPL ${customCode(a3)})` : "LANDED"} (want 17)`);
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, custody: CP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nCUSTODY FINDINGS2 E2E (ABI v${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY FINDINGS2 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
