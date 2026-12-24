/**
 * L2 e2e (PositionCustody): our position-NFT custody companion next to Toly's deployed Lean stack (UNMODIFIED Core d8dee78) on a local
 * surfpool simnet. Uses Toly's percolator-cli builders/parsers for every Core instruction.
 *
 * Env: SOLANA_RPC_URL, V2_MANIFEST (Toly deploy manifest), CUSTODY_ID, CUSTODY_SO (the ELF that was deployed), HOME (isolated; funder =
 *      $HOME/.config/solana/id.json, the test-USDC mint authority), OUT_JSON (results file).
 * Exit 1 on any failed assertion.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction,
} from "@solana/web3.js";
import {
  TOKEN_PROGRAM_ID, MINT_SIZE, ACCOUNT_SIZE, createAccount as createTokAccount, mintTo, getAccount, getMint, transfer as splTransfer,
  createInitializeMint2Instruction, createInitializeAccount3Instruction, createMintToInstruction, createSetAuthorityInstruction, AuthorityType,
  createTransferInstruction, createBurnInstruction, createApproveInstruction, createCloseAccountInstruction, createMint,
} from "@solana/spl-token";
import {
  deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, initDex,
} from "../../work/percolator-cli-local/src/lean/instructions.js";
import { oracleAmmTradeFresh, realizeFlatLegs } from "../../work/percolator-cli-local/src/lean/refresh.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, DEX_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import * as custody from "../client/custody.js";
import { CERR, CUSTODY_REC_SIZE, deriveCustodyPda, parseCustodyRec, Holder, deriveCfgPda, parseCustodyCfg, deriveProgramData } from "../client/custody.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const CP = new PublicKey(process.env.CUSTODY_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const lamports = async (k: PublicKey) => BigInt(await conn.getBalance(k, "confirmed"));
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
/** expect the transaction to fail with custom program error `code` (from the top-level program or a CPI'd one). */
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  try {
    await send(ixs, signers);
    check(id, false, `${why}: LANDED, expected error ${code}`);
  } catch (e: any) {
    const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e));
    const got = m ? parseInt(m[1], 16) : null;
    check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + errText(e).slice(0, 160)} (want ${code})`);
  }
}
/** expect the transaction to be refused with an exact BUILTIN error at instruction `ixIndex` (text of the runtime's
 *  InstructionError, e.g. "missing required signature for instruction"), not just any error. */
async function expectBuiltin(id: string, ixs: TransactionInstruction[], signers: Keypair[], ixIndex: number, text: string, why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected "${text}"`); }
  catch (e: any) { const t = errText(e).replace(/\s+/g, " "); const want = `Error processing Instruction ${ixIndex}: ${text}`;
    check(id, t.includes(want), `${why}: ${t.includes(want) ? `refused with "${want}"` : `got: ${t.slice(0, 200)}`}`); }
}
/** SPL Token error codes used below (spl-token TokenError): 4 OwnerMismatch, 5 FixedSupply, 17 AccountFrozen. */
const SPL = { ownerMismatch: 4, fixedSupply: 5, accountFrozen: 17 } as const;
/** expect the transaction to be refused (any error, e.g. a builtin ProgramError or a token-program error). */
async function expectRefused(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED`); }
  catch (e: any) { check(id, true, `${why}: refused (${errText(e).replace(/\s+/g, " ").slice(0, 110)})`); }
}
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
/** Dex-level 5-bucket conservation (Toly's invariant): SPL vault == V and V == C + I + R + F + B. */
async function conservation(id: string) {
  const d = parseDex(await acct(DEX)); const spl = await tokBal(VAULT);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum} (C=${d.totalCapital} F=${d.totalRewards})`);
  return d;
}

async function main() {
  console.log(`custody e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} custody ${CP.toBase58()}`);

  // ---------------- C0: Core ELF on chain == Toly's certified mainnet bytes (no Core change); custody ELF on chain == the file we built
  {
    const prog = await acct(P); const pd = new PublicKey(prog.subarray(4, 36)); const pdd = await acct(pd);
    const want = LEAN_CODE.percolator; const elf = pdd.subarray(45, 45 + want.len);
    const sha = crypto.createHash("sha256").update(elf).digest("hex");
    const tailZero = pdd.subarray(45 + want.len).every((x) => x === 0);
    check("C0a.core-hash", sha === want.sha256 && tailZero, `on-chain Core programdata sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (abi.ts LEAN_CODE, rev d8dee78); tail zero ${tailZero}`);
    const cprog = await acct(CP); const cpd = await acct(new PublicKey(cprog.subarray(4, 36)));
    const local = fs.readFileSync(process.env.CUSTODY_SO!); const onchain = cpd.subarray(45, 45 + local.length);
    const csha = crypto.createHash("sha256").update(onchain).digest("hex");
    check("C0b.custody-hash", csha === crypto.createHash("sha256").update(local).digest("hex"), `on-chain custody programdata sha256(${local.length} B) ${csha.slice(0, 16)}… == local build`);
  }
  await conservation("C1.conservation-start");

  // ---------------- CF: v2 config: the custody upgrade authority (funder deployed it) pins Toly's Core + our Dex, once
  const [CFG] = deriveCfgPda(CP);
  {
    const eveA = Keypair.generate();
    await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: eveA.publicKey, lamports: 50_000_000 })], []);
    await expectFail("CF0a.non-upgrade-authority-cannot-pin", [custody.initConfig(CP, { authority: eveA.publicKey, percolator: P, dex: DEX })], [eveA], CERR.notUpgradeAuth,
      "eve (not the custody upgrade authority) tries to pin a Core/Dex of her choice");
    await expectFail("CF0b.foreign-programdata", [custody.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX, programData: deriveProgramData(P) })], [], CERR.notUpgradeAuth,
      "the Core program's ProgramData passed instead of custody's");
    await send([custody.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], []);
    const cfg = parseCustodyCfg(await acct(CFG));
    check("CF1.config-pinned", cfg.percolator.equals(P) && cfg.dex.equals(DEX), `cfg ${CFG.toBase58().slice(0, 8)}… pins Core ${cfg.percolator.toBase58().slice(0, 8)}… and Dex ${cfg.dex.toBase58().slice(0, 8)}…`);
    await expectBuiltin("CF2.config-one-shot", [custody.initConfig(CP, { authority: funder.publicKey, percolator: P, dex: DEX })], [], 0, "instruction requires an uninitialized account",
      "a second InitConfig (even by the upgrade authority)");
  }

  const alice = Keypair.generate(), bob = Keypair.generate(), carol = Keypair.generate(), eve = Keypair.generate();
  const feeSink = Keypair.generate(), oracle = Keypair.generate();
  const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const aliceTok = await tokFor(alice.publicKey), bobTok = await tokFor(bob.publicKey), carolTok = await tokFor(carol.publicKey), eveTok = await tokFor(eve.publicKey);
  for (const t of [aliceTok, carolTok, eveTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });

  // ---------------- M: a Core market (oracle key = ours, not pushed here: price stays at initPrice) and a plain counterparty (carol)
  const params = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1000n, rewardRecipient: feeSink.publicKey };
  const mkt = await newAcct(P, MARKET_SIZE);
  await send([mkt.ix, createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params })], [mkt.kp]);
  const MKT = mkt.kp.publicKey;
  const pC = await newAcct(P, PORTFOLIO_SIZE);
  await send([pC.ix, initPortfolio(P, { dex: DEX, portfolio: pC.kp.publicKey, owner: carol.publicKey }),
    depositCollateral(P, V, { portfolio: pC.kp.publicKey, depositor: carol.publicKey, sourceToken: carolTok, amount: 500_000_000n })], [pC.kp, carol]);
  const PC = pC.kp.publicKey;

  // ---------------- O: Open (portfolio owner = custody PDA, NFT minted to alice, supply locked at 1)
  type OOpts = { mintAuth?: (pda: PublicKey) => PublicKey; freeze?: PublicKey | null; decimals?: number; tokOwner?: PublicKey; pdaOverride?: PublicKey; pdaSigner?: Keypair;
    preinitOwner?: Keypair; opener?: Keypair; openerSigns?: boolean; pdaSigns?: boolean; core?: PublicKey; dex?: PublicKey };
  const mkOpen = async (o: OOpts = {}) => {
    const opener = o.opener ?? alice;
    const rec = await newAcct(CP, CUSTODY_REC_SIZE), pfl = await newAcct(o.core ?? P, PORTFOLIO_SIZE), nft = Keypair.generate(), tok = Keypair.generate();
    const [pda, bump] = deriveCustodyPda(CP, rec.kp.publicKey);
    const mintIxs = [
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: nft.publicKey, lamports: await rentFor(MINT_SIZE), space: MINT_SIZE, programId: TOKEN_PROGRAM_ID }),
      createInitializeMint2Instruction(nft.publicKey, o.decimals ?? 0, (o.mintAuth ?? ((p) => p))(pda), o.freeze === undefined ? pda : o.freeze, TOKEN_PROGRAM_ID),
      SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: tok.publicKey, lamports: await rentFor(ACCOUNT_SIZE), space: ACCOUNT_SIZE, programId: TOKEN_PROGRAM_ID }),
      createInitializeAccount3Instruction(tok.publicKey, nft.publicKey, o.tokOwner ?? opener.publicKey, TOKEN_PROGRAM_ID),
    ];
    const pre = o.preinitOwner ? [initPortfolio(P, { dex: DEX, portfolio: pfl.kp.publicKey, owner: o.preinitOwner.publicKey })] : [];
    const openIx = custody.open(CP, { rec: rec.kp.publicKey, opener: opener.publicKey, percolator: o.core ?? P, custodyPda: o.pdaOverride ?? pda, dex: o.dex ?? DEX, portfolio: pfl.kp.publicKey,
      nftMint: nft.publicKey, openerTok: tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump, cfg: CFG, openerSigns: o.openerSigns, custodyPdaSigns: o.pdaSigns });
    // v2 Open has 10 accounts: the fresh accounts go in their own (first) transaction, Open in the second (1232 B limit)
    const openSigners = [rec.kp, ...(o.openerSigns === false ? [] : [opener]), ...(o.pdaSigner ? [o.pdaSigner] : []), ...(o.preinitOwner ? [o.preinitOwner] : [])];
    const run = async () => { await send([rec.ix, pfl.ix, ...mintIxs], [rec.kp, pfl.kp, nft, tok]); return send([...pre, openIx], openSigners); };
    return { rec, pfl, nft, tok, pda, bump, setup: [rec.ix, pfl.ix, ...mintIxs], openIx, openTail: [...pre, openIx], openSigners, run, setupSigners: [rec.kp, pfl.kp, nft, tok], opener };
  };
  /** create the fresh accounts, then expect the Open transaction to fail with custom `code` */
  const openFail = async (id: string, t: Awaited<ReturnType<typeof mkOpen>>, code: number, why: string) => {
    await send(t.setup, t.setupSigners); await expectFail(id, t.openTail, t.openSigners, code, why); };
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: eve.publicKey, lamports: 50_000_000 })], []);
  await openFail("O0a.mint-authority-not-custody-pda", await mkOpen({ mintAuth: () => alice.publicKey }), CERR.badMint, "NFT mint authority is alice, not the custody PDA (she could mint more)");
  await openFail("O0b.mint-has-freeze-authority", await mkOpen({ freeze: eve.publicKey }), CERR.badMint, "NFT mint freeze authority is eve, not the custody PDA (eve could freeze/thaw the holder)");
  await openFail("O0c.mint-without-freeze-authority", await mkOpen({ freeze: null }), CERR.badMint, "v2: NFT mint without a freeze authority (custody could not lock the NFT account; plain transfers/burns would bypass it)");
  await openFail("O0d.mint-decimals-6", await mkOpen({ decimals: 6 }), CERR.badMint, "NFT mint with 6 decimals");
  await openFail("O0e.opener-token-not-openers", await mkOpen({ tokOwner: eve.publicKey }), CERR.badTokenAcct, "the token account to mint into is eve's, not the opener's");
  { const other = await newAcct(CP, CUSTODY_REC_SIZE);
    await openFail("O0f.pda-of-another-record", await mkOpen({ pdaOverride: deriveCustodyPda(CP, other.kp.publicKey)[0] }), CERR.badPda, "custody PDA derived from a different record"); }
  await openFail("O0g.pda-is-a-wallet-that-signs", await mkOpen({ mintAuth: () => eve.publicKey, pdaOverride: eve.publicKey, pdaSigner: eve, pdaSigns: true }), CERR.badPda,
    "portfolio owner = eve's own key (she signs): she would keep control after selling the NFT");
  // v2 pins (finding 2): a Dex that is not the pinned one, and a "Core" that is not the pinned one
  { const fakeUsdc = await createMint(conn, funder, funder.publicKey, null, 6, Keypair.generate(), { commitment: "confirmed" });
    const fd = await newAcct(P, DEX_SIZE);
    await send([fd.ix, initDex(P, { dex: fd.kp.publicKey, admin: funder.publicKey, mint: fakeUsdc, decimals: 6 })], [fd.kp]);
    await openFail("O0h.foreign-dex-refused", await mkOpen({ dex: fd.kp.publicKey }), CERR.dexMismatch, "a genuine Dex on the real Core but not the pinned one (eve's own Dex with a worthless quote mint)"); }
  { const vaultProg = new PublicKey(mani.percolatorVault);
    await openFail("O0i.unpinned-core-refused", await mkOpen({ core: vaultProg }), CERR.progMismatch, "percProg = another executable program (not the pinned Core)"); }
  { const t = await mkOpen(); await send(t.setup, t.setupSigners);               // accounts created in their own transaction ...
    await send([initPortfolio(P, { dex: DEX, portfolio: t.pfl.kp.publicKey, owner: eve.publicKey })], [eve]); // ... eve initialises the portfolio first
    await expectBuiltin("O0j.portfolio-front-run", [t.openIx], [t.rec.kp, alice], 0, "instruction requires an uninitialized account", "Open on a portfolio eve already initialised for herself: Core's InitPortfolio refuses (inside custody Open)"); }
  { const t = await mkOpen({ openerSigns: false }); await send(t.setup, t.setupSigners);
    await expectBuiltin("O0k.opener-must-sign", t.openTail, t.openSigners, 0, "missing required signature for instruction", "the opener account is not flagged as a signer"); }

  const O1 = await mkOpen();
  await O1.run();
  const REC = O1.rec.kp.publicKey, PFL = O1.pfl.kp.publicKey, NFT = O1.nft.publicKey, ATOK = O1.tok.publicKey, PDA = O1.pda;
  {
    const rec = parseCustodyRec(await acct(REC)), pf = parsePortfolio(await acct(PFL)), mint = await getMint(conn, NFT, "confirmed"), a = await getAccount(conn, ATOK, "confirmed");
    check("O1a.open-birth", pf.owner.equals(PDA) && pf.dex.equals(DEX) && rec.portfolio.equals(PFL) && rec.nftMint.equals(NFT) && rec.percolator.equals(P) && rec.dex.equals(DEX) && rec.bump === O1.bump,
      `portfolio ${PFL.toBase58().slice(0, 8)}… owner = custody PDA ${PDA.toBase58().slice(0, 8)}… (not alice); record binds (core, dex, portfolio, nft mint), bump ${rec.bump}`);
    check("O1b.nft-supply-locked", mint.supply === 1n && mint.decimals === 0 && mint.mintAuthority === null && !!mint.freezeAuthority?.equals(PDA) && a.amount === 1n && a.owner.equals(alice.publicKey) && a.isFrozen,
      `NFT mint ${NFT.toBase58().slice(0, 8)}…: supply ${mint.supply}, decimals ${mint.decimals}, mintAuthority ${mint.mintAuthority}, freezeAuthority = custody PDA ${!!mint.freezeAuthority?.equals(PDA)}; alice holds ${a.amount}, frozen ${a.isFrozen}`);
  }
  // O2: exact SPL errors. FixedSupply (5) is what SPL returns ONLY when the mint authority is None; a kept authority
  // (the nolock mutant) gives OwnerMismatch (4) instead, so these rows discriminate it (council finding 4).
  const aliceSpare = await createTokAccount(conn, funder, NFT, alice.publicKey, Keypair.generate(), { commitment: "confirmed" }); // not frozen, so SPL reaches the authority check
  await expectFail("O2a.second-mint-refused", [createMintToInstruction(NFT, aliceSpare, alice.publicKey, 1n)], [alice], SPL.fixedSupply, "MintTo 1 more NFT into a fresh (unfrozen) account: SPL FixedSupply (no mint authority exists)");
  await expectFail("O2b.mint-authority-cannot-be-reset", [createSetAuthorityInstruction(NFT, alice.publicKey, AuthorityType.MintTokens, alice.publicKey)], [alice], SPL.fixedSupply, "SetAuthority(MintTokens) on the NFT mint: SPL FixedSupply");
  { const m = await getMint(conn, NFT, "confirmed"); check("O2c.supply-still-1", m.supply === 1n && m.mintAuthority === null, `supply ${m.supply}, mint authority ${m.mintAuthority}`); }
  { const t = await mkOpen(); await send(t.setup, t.setupSigners); // Open again on the SAME record (it signs): new portfolio/NFT accounts are fine, the record is not fresh
    const again = custody.open(CP, { rec: REC, opener: alice.publicKey, percolator: P, custodyPda: PDA, dex: DEX, portfolio: t.pfl.kp.publicKey, nftMint: t.nft.publicKey, openerTok: t.tok.publicKey, tokenProgram: TOKEN_PROGRAM_ID, bump: O1.bump, cfg: CFG });
    await expectBuiltin("O2d.reopen-same-record", [again], [O1.rec.kp, alice], 0, "instruction requires an uninitialized account", "Open on an already-initialised record"); }

  // a second, unrelated position of alice (used for the cross-position refusals)
  const O2 = await mkOpen();
  await O2.run();
  const H1 = (holder: PublicKey, tok: PublicKey): Holder => ({ rec: REC, holder, holderTok: tok, percolator: P, custodyPda: PDA });

  // ---------------- D: deposits are permissionless (Core Op 6, no proxy): alice funds, eve gifts 1 USDC
  await send([depositCollateral(P, V, { portfolio: PFL, depositor: alice.publicKey, sourceToken: aliceTok, amount: 300_000_000n })], [alice]);
  await send([depositCollateral(P, V, { portfolio: PFL, depositor: eve.publicKey, sourceToken: eveTok, amount: 1_000_000n })], [eve]);
  check("D1.deposits", parsePortfolio(await acct(PFL)).capital === 301_000_000n, `custody portfolio capital ${parsePortfolio(await acct(PFL)).capital} (alice 300 + eve 1 USDC, no custody call)`);
  await conservation("D2.conservation-after-deposits");

  // ---------------- T: the holder (alice) trades through custody: custody long, carol short
  const QTY = 10_000_000n;
  const tradeIx = (h: Holder, o: Partial<{ pfl: PublicKey; other: PublicKey; side: 0 | 1; mode: number; qty: bigint }> = {}) => custody.trade(CP, h, {
    dex: DEX, market: MKT, custodyPortfolio: o.pfl ?? PFL, otherPortfolio: o.other ?? PC, otherOwner: carol.publicKey, side: o.side ?? 0, mode: o.mode ?? TRADE_MODE.OPEN, qty: o.qty ?? QTY });
  const eqOf = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return f.capital + f.totalLockedMm; };
  const eqBefore = (await eqOf(PFL)) + (await eqOf(PC));
  await send([tradeIx(H1(alice.publicKey, ATOK))], [alice, carol]);
  {
    const f = parsePortfolio(await acct(PFL)), c = parsePortfolio(await acct(PC)), m = parseMarket(await acct(MKT));
    const eqAfter = (await eqOf(PFL)) + (await eqOf(PC));
    check("T1.custody-trade", f.legs.length === 1 && f.legs[0].sideName === "long" && c.legs.length === 1 && c.legs[0].sideName === "short" && m.oiLong === QTY && m.oiShort === QTY && eqBefore - eqAfter === m.rewardAccrued && m.rewardAccrued > 0n,
      `custody portfolio LONG ${f.legs[0]?.rawBasis} / carol SHORT, OI ${m.oiLong}/${m.oiShort}; fees ${m.rewardAccrued} left both portfolios' equity (${eqBefore - eqAfter})`);
  }
  await conservation("T2.conservation-after-trade");
  // RED rows (N1 and N2)
  const eveNoNft = await createTokAccount(conn, funder, NFT, eve.publicKey, Keypair.generate(), { commitment: "confirmed" });
  const eveOtherMint = await tokFor(eve.publicKey); await mintTo(conn, funder, MINT, eveOtherMint, funder, 1n, [], { commitment: "confirmed" });
  await expectFail("T3a.eve-with-alices-token", [tradeIx(H1(eve.publicKey, ATOK))], [eve, carol], CERR.notHolder, "eve signs as holder but the token account belongs to alice");
  await expectFail("T3b.eve-empty-account-of-right-mint", [tradeIx(H1(eve.publicKey, eveNoNft))], [eve, carol], CERR.notHolder, "eve's own NFT-mint token account with amount 0");
  await expectFail("T3c.eve-amount-1-of-wrong-mint", [tradeIx(H1(eve.publicKey, eveOtherMint))], [eve, carol], CERR.notHolder, "eve's token account holds amount 1 of ANOTHER mint (USDC)");
  await expectFail("T3d.other-positions-nft", [tradeIx(H1(alice.publicKey, O2.tok.publicKey))], [alice, carol], CERR.notHolder, "alice holds NFT #2 but passes it for position #1");
  await expectFail("T3e.portfolio-not-the-records", [tradeIx(H1(alice.publicKey, ATOK), { pfl: PC, other: O2.pfl.kp.publicKey })], [alice, carol], CERR.pflMismatch, "holder passes carol's portfolio in the custody slot (CPI with another portfolio)");
  { const recOf2 = O2.rec.kp.publicKey; const h2: Holder = { rec: recOf2, holder: alice.publicKey, holderTok: O2.tok.publicKey, percolator: P, custodyPda: O2.pda };
    await expectFail("T3f.record-2-with-portfolio-1", [tradeIx(h2, { pfl: PFL })], [alice, carol], CERR.pflMismatch, "alice's valid NFT #2 + record #2, but position #1's portfolio"); }
  await expectFail("T3g.wrong-custody-pda", [tradeIx({ ...H1(alice.publicKey, ATOK), custodyPda: O2.pda })], [alice, carol], CERR.badPda, "custody PDA of record #2 used with record #1");

  // ---------------- X: sell the NFT to bob. v2: the NFT account is frozen, so ONLY custody Op 7 moves it, and Op 7 clears the
  // matcher binding alice made while she held it (council finding 1: the binding used to survive the sale)
  const bobNft = await createTokAccount(conn, funder, NFT, bob.publicKey, Keypair.generate(), { commitment: "confirmed" });
  await expectFail("X0a.plain-spl-transfer-refused", [createTransferInstruction(ATOK, bobNft, alice.publicKey, 1n)], [alice], SPL.accountFrozen, "alice sends the NFT with a plain SPL Transfer (custody would not see the holder change)");
  await expectFail("X0b.burn-outside-close-refused", [createBurnInstruction(ATOK, NFT, alice.publicKey, 1n)], [alice], SPL.accountFrozen, "alice burns the NFT outside Close (supply 0 would leave no NFT for the holder gate)");
  await expectFail("X0c.approve-refused", [createApproveInstruction(ATOK, eve.publicKey, alice.publicKey, 1n)], [alice], SPL.accountFrozen, "alice approves a delegate on the NFT account");
  await expectFail("X0d.owner-change-refused", [createSetAuthorityInstruction(ATOK, alice.publicKey, AuthorityType.AccountOwner, bob.publicKey)], [alice], SPL.accountFrozen, "alice hands the token ACCOUNT itself to bob (SetAuthority AccountOwner)");
  const ctxSeller = Keypair.generate().publicKey; await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: ctxSeller, lamports: await rentFor(0) })], []);  // #392: Core's matcher ctx must exist (SetMatcher refuses a 0-lamport ctx)
  await send([custody.setMatcher(CP, H1(alice.publicKey, ATOK), { portfolio: PFL, matcherCtx: ctxSeller })], [alice]);
  check("X0e.seller-bound-a-matcher", parsePortfolio(await acct(PFL)).matcherCtx.equals(ctxSeller), `alice (holder) bound matcher ctx ${ctxSeller.toBase58().slice(0, 8)}… to the custody portfolio before selling`);
  // v4: Op 7 carries the required sale commitment (the portfolio bytes as they are now) and must be the last instruction
  const xfer = (h: Holder, dest: PublicKey, destOwner: PublicKey) => custody.transferPinnedNow(conn, CP, h, { portfolio: PFL, nftMint: NFT, destTok: dest, destOwner });
  await expectFail("X0f.non-holder-transfer-refused", [await xfer(H1(eve.publicKey, ATOK), bobNft, bob.publicKey)], [eve, bob], CERR.notHolder, "eve moves alice's NFT through custody");
  { const usdcAcct = await tokFor(bob.publicKey);
    await expectFail("X0g.dest-not-an-nft-account", [await xfer(H1(alice.publicKey, ATOK), usdcAcct, bob.publicKey)], [alice, bob], CERR.badTokenAcct, "destination is a USDC token account"); }
  await send([await xfer(H1(alice.publicKey, ATOK), bobNft, bob.publicKey)], [alice, bob]);
  { const b = await getAccount(conn, bobNft, "confirmed"), a = await getAccount(conn, ATOK, "confirmed"); const ownerPda = parsePortfolio(await acct(PFL)).owner.equals(PDA);
    check("X0h.nft-moved", b.amount === 1n && b.isFrozen && a.amount === 0n && !a.isFrozen && ownerPda, `custody Transfer: bob ${b.amount} (frozen ${b.isFrozen}), alice ${a.amount} (thawed, closable); portfolio owner read after the sale = the PDA: ${ownerPda}`);
    check("X0i.binding-cleared-on-sale", parsePortfolio(await acct(PFL)).matcherCtx.equals(PublicKey.default), `portfolio.matcherCtx after the sale: ${parsePortfolio(await acct(PFL)).matcherCtx.toBase58()} (alice's binding is gone)`); }
  await expectFail("X0j.old-holder-cannot-rebind", [custody.setMatcher(CP, H1(alice.publicKey, ATOK), { portfolio: PFL, matcherCtx: ctxSeller })], [alice], CERR.notHolder, "alice re-binds her matcher after the sale");
  const aliceTokAfterSale = ATOK;
  const wd = (h: Holder, dest: PublicKey, amount: bigint, markets: PublicKey[] = [MKT]) => custody.withdraw(CP, h, { dex: DEX, portfolio: PFL, destTok: dest, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount, markets });
  const refreshCustody = () => refreshLeg(P, { dex: DEX, market: MKT, portfolio: PFL });
  await expectFail("X1a.alice-withdraw-refused", [refreshCustody(), wd(H1(alice.publicKey, ATOK), aliceTok, 10_000_000n)], [alice], CERR.notHolder, "alice (no longer holds the NFT; her token account has 0) withdraws");
  await expectFail("X1b.alice-with-bobs-token", [refreshCustody(), wd(H1(alice.publicKey, bobNft), aliceTok, 10_000_000n)], [alice], CERR.notHolder, "alice passes bob's NFT account (owner is bob, she is the signer)");
  await expectFail("X1c.alice-trade-refused", [tradeIx(H1(alice.publicKey, ATOK), { mode: TRADE_MODE.CLOSE })], [alice, carol], CERR.notHolder, "alice tries to close the position she sold");
  { const before = await lamports(alice.publicKey); await send([createCloseAccountInstruction(aliceTokAfterSale, alice.publicKey, alice.publicKey)], [alice]);
    check("X1d.seller-reclaims-empty-account", (await lamports(alice.publicKey)) > before && !(await conn.getAccountInfo(aliceTokAfterSale, "confirmed")), `alice closed her empty (thawed) NFT account after the sale: +${(await lamports(alice.publicKey)) - before} lamports`); }
  const bobBefore = await tokBal(bobTok), capBefore = parsePortfolio(await acct(PFL)).capital;
  await expectFail("X2.stale-leg-refused-by-core", [wd(H1(bob.publicKey, bobNft), bobTok, 50_000_000n)], [bob], 122, "bob withdraws without a same-slot RefreshLeg: Core's freshness rule still applies through custody");
  await send([refreshCustody(), wd(H1(bob.publicKey, bobNft), bobTok, 50_000_000n)], [bob]);
  check("X3.bob-withdraws", (await tokBal(bobTok)) - bobBefore === 50_000_000n && capBefore - parsePortfolio(await acct(PFL)).capital === 50_000_000n,
    `bob (new holder) withdrew 50 USDC from the custody portfolio to his own token account: bobTok +${(await tokBal(bobTok)) - bobBefore}, capital -${capBefore - parsePortfolio(await acct(PFL)).capital}`);
  await conservation("X4.conservation-after-withdraw");
  await expectFail("X5.core-margin-still-applies", [refreshCustody(), wd(H1(bob.publicKey, bobNft), bobTok, 250_000_000n)], [bob], 108, "withdraw more than the free capital: Core insufficientFunds through custody");
  await expectFail("X6.eve-cannot-withdraw", [refreshCustody(), wd(H1(eve.publicKey, bobNft), eveTok, 1_000_000n)], [eve], CERR.notHolder, "eve passes bob's NFT account as if it were hers");
  // the holder picks the destination: any token account of the quote mint
  { const before = await tokBal(carolTok); await send([refreshCustody(), wd(H1(bob.publicKey, bobNft), carolTok, 1_000_000n)], [bob]);
    check("X7.any-destination", (await tokBal(carolTok)) - before === 1_000_000n, `bob sent 1 USDC to carol's token account (the holder chooses destTok)`); }

  // ---------------- S: SetMatcher bind/clear (LP-type NFT plumbing); the matcher context is only a key to Core
  const ctxKey = Keypair.generate().publicKey; await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: ctxKey, lamports: await rentFor(0) })], []);  // #392: funded, so S0 reaches the holder gate and S1 binds
  await expectFail("S0.non-holder-cannot-bind", [custody.setMatcher(CP, H1(eve.publicKey, bobNft), { portfolio: PFL, matcherCtx: ctxKey })], [eve], CERR.notHolder, "eve binds a matcher context to bob's portfolio");
  await send([custody.setMatcher(CP, H1(bob.publicKey, bobNft), { portfolio: PFL, matcherCtx: ctxKey })], [bob]);
  check("S1.bound", parsePortfolio(await acct(PFL)).matcherCtx.equals(ctxKey), `portfolio.matcherCtx = ${ctxKey.toBase58().slice(0, 8)}… (bound by the holder through custody)`);
  await send([custody.setMatcher(CP, H1(bob.publicKey, bobNft), { portfolio: PFL })], [bob]);
  check("S2.cleared", parsePortfolio(await acct(PFL)).matcherCtx.equals(PublicKey.default), `portfolio.matcherCtx cleared`);

  // ---------------- K: close needs a flat, empty portfolio (Core N4); then the NFT is burned and rent goes to the holder
  const bobSol0 = await lamports(bob.publicKey);
  const closeIx = (h: Holder, tok: PublicKey) => custody.close(CP, h, { portfolio: PFL, nftMint: NFT, tokenProgram: TOKEN_PROGRAM_ID });
  await expectFail("K0.close-with-open-position-refused", [closeIx(H1(bob.publicKey, bobNft), bobNft)], [bob], 119, "Close while the custody portfolio has capital and an open leg: Core nonzeroState");
  check("K0b.nft-intact", (await tokBal(bobNft)) === 1n, `the failed Close left the NFT with bob (atomic)`);
  await expectFail("K1.non-holder-cannot-close", [closeIx(H1(eve.publicKey, bobNft), bobNft)], [eve], CERR.notHolder, "eve tries to close bob's position");
  // unwind: refresh both legs, close the trade (custody still the long side), settle, withdraw everything
  await send([refreshLeg(P, { dex: DEX, market: MKT, portfolio: PFL }), refreshLeg(P, { dex: DEX, market: MKT, portfolio: PC }),
    tradeIx(H1(bob.publicKey, bobNft), { mode: TRADE_MODE.CLOSE })], [bob, carol]);
  {
    const f = parsePortfolio(await acct(PFL)), m = parseMarket(await acct(MKT));
    check("K2.flat", f.legs.every((l) => l.sideName === "flat") && m.oiLong === 0n && m.oiShort === 0n, `after bob's CLOSE trade: custody legs ${f.legs.map((l) => l.sideName).join(",") || "none"}, market OI ${m.oiLong}/${m.oiShort}`);
  }
  const cap = parsePortfolio(await acct(PFL)).capital;
  const preWd = await tokBal(bobTok);
  await send([wd(H1(bob.publicKey, bobNft), bobTok, cap, [])], [bob]);
  check("K3.all-capital-out", (await tokBal(bobTok)) - preWd === cap && parsePortfolio(await acct(PFL)).capital === 0n, `bob withdrew the remaining ${cap}; custody capital ${parsePortfolio(await acct(PFL)).capital}`);
  await conservation("K4.conservation-before-close");
  const pflLam = await lamports(PFL), recLam = await lamports(REC), tokLam = await lamports(bobNft);
  await send([closeIx(H1(bob.publicKey, bobNft), bobNft)], [bob]);
  {
    const mint = await getMint(conn, NFT, "confirmed"), bobSol1 = await lamports(bob.publicKey);
    const pAfter = await conn.getAccountInfo(PFL, "confirmed"), rAfter = await conn.getAccountInfo(REC, "confirmed"), tAfter = await conn.getAccountInfo(bobNft, "confirmed");
    check("K5.closed-and-burned", mint.supply === 0n && !tAfter && !pAfter && !rAfter, `NFT burned (supply ${mint.supply}); bob's NFT token account, the portfolio and the record are gone`);
    check("K6.rent-to-holder", bobSol1 - bobSol0 === pflLam + recLam + tokLam, `bob received portfolio rent ${pflLam} + record rent ${recLam} + NFT token-account rent ${tokLam} = ${pflLam + recLam + tokLam} lamports (delta ${bobSol1 - bobSol0}); the mint's rent stays (classic SPL Token has no instruction that closes a mint)`);
  }
  await expectBuiltin("K7.closed-position-unusable", [wd(H1(bob.publicKey, bobNft), bobTok, 1n, [])], [bob], 0, "Provided owner is not allowed", "Withdraw through the closed record (the record account is gone: owner = System)");
  // ---------------- M: position #2 as a TAKER against Toly's OracleAmm LP (Core Op 23 through custody; his matcher, his quoting)
  {
    const H2: Holder = { rec: O2.rec.kp.publicKey, holder: alice.publicKey, holderTok: O2.tok.publicKey, percolator: P, custodyPda: O2.pda };
    const PFL2 = O2.pfl.kp.publicKey, BTC = new PublicKey(mani.markets.BTC.market), CTX = new PublicKey(mani.ammVault.ctx), LPP = new PublicKey(mani.ammVault.lpPortfolio), MP = new PublicKey(mani.ammVault.matcherProgram);
    await send([depositCollateral(P, V, { portfolio: PFL2, depositor: alice.publicKey, sourceToken: aliceTok, amount: 100_000_000n })], [alice]);
    const lp0 = parsePortfolio(await acct(LPP)), lpLeg0 = lp0.legs.find((l) => l.market.equals(BTC));
    const amm = async (takerIsLong: boolean, qty: bigint, h: Holder = H2) => {
      const mk = parseMarket(await acct(BTC)).markPrice, limit = takerIsLong ? mk + (mk * 50n) / 10_000n : mk - (mk * 50n) / 10_000n; // Toly's own fill helper: mark -/+ 0.5%
      const ixs = await oracleAmmTradeFresh(conn, P, { dex: DEX, takerPortfolio: PFL2, taker: alice.publicKey, lpPortfolio: LPP, matcherProgram: MP, matcherCtx: CTX,
        leg: { market: BTC, mode: TRADE_MODE.NETTED, takerIsLong, maxQty: qty, limitPrice: limit } });
      const last = ixs.length - 1; return [...ixs.slice(0, last), custody.twm(CP, h, ixs[last])];
    };
    { // control: the same quote request from a plain portfolio (carol), no custody involved
      const ixs = await oracleAmmTradeFresh(conn, P, { dex: DEX, takerPortfolio: PC, taker: carol.publicKey, lpPortfolio: LPP, matcherProgram: MP, matcherCtx: CTX, leg: { market: BTC, mode: TRADE_MODE.NETTED, takerIsLong: false, maxQty: 6_000n, limitPrice: parseMarket(await acct(BTC)).markPrice * 995n / 1000n } });
      try { await send(ixs, [carol]); check("M-1.control-plain-taker", true, "plain portfolio shorts BTC against the same OracleAmm: accepted"); }
      catch (e: any) { check("M-1.control-plain-taker", false, errText(e).replace(/\s+/g, " ").slice(0, 300)); }
    }
    await expectFail("M0.non-holder-amm-trade-refused", (await amm(false, 6_000n, { ...H2, holder: eve.publicKey })), [eve], CERR.notHolder, "eve (signing as holder of #2 with alice's NFT account) shorts BTC through custody");
    await send(await amm(false, 6_000n), [alice]);
    const f = parsePortfolio(await acct(PFL2)), leg = f.legs.find((l) => l.market.equals(BTC)), lp1 = parsePortfolio(await acct(LPP)), lpLeg1 = lp1.legs.find((l) => l.market.equals(BTC));
    check("M1.amm-short-through-custody", !!leg && leg.sideName === "short" && leg.rawBasis > 0n && leg.rawBasis <= 6_000n, `custody #2 is SHORT BTC (rawBasis ${leg?.rawBasis}) after one Core Op 23 against Toly's OracleAmm; the AMM LP inventory ${lpLeg0?.rawBasis} -> ${lpLeg1?.rawBasis}`);
    await conservation("M2.conservation-after-amm-trade");
    await send(await amm(true, leg!.rawBasis), [alice]);
    const f2 = parsePortfolio(await acct(PFL2));
    check("M3.amm-closed", f2.legs.every((l) => l.sideName === "flat"), `custody #2 legs after the CLOSE: ${f2.legs.map((l) => l.sideName).join(",") || "none"}`);
    await send([...(await realizeFlatLegs(conn, PFL2)).map((i) => i)], []).catch(() => undefined);
    const cap2 = parsePortfolio(await acct(PFL2)).capital;
    await send([custody.withdraw(CP, H2, { dex: DEX, portfolio: PFL2, destTok: aliceTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, amount: cap2, markets: [] })], [alice]);
    check("M4.drained", parsePortfolio(await acct(PFL2)).capital === 0n, `custody #2 capital ${cap2} withdrawn by its holder (round trip cost ${100_000_000n - cap2} atoms of spread/fees)`);
    await conservation("M5.conservation-after-amm-round-trip");
  }

  // position #2 (not traded): Close by another NFT's holder refused (K8), by its holder lands
  { const h2: Holder = { rec: O2.rec.kp.publicKey, holder: alice.publicKey, holderTok: O2.tok.publicKey, percolator: P, custodyPda: O2.pda };
    await expectFail("K8.position2-other-nft-cannot-close", [custody.close(CP, { ...h2, holderTok: bobNft }, { portfolio: O2.pfl.kp.publicKey, nftMint: O2.nft.publicKey, tokenProgram: TOKEN_PROGRAM_ID })], [alice], CERR.notHolder, "closing position #2 with a different NFT's token account");
    await send([custody.close(CP, h2, { portfolio: O2.pfl.kp.publicKey, nftMint: O2.nft.publicKey, tokenProgram: TOKEN_PROGRAM_ID })], [alice]);
    check("K9.position2-closed", (await getMint(conn, O2.nft.publicKey, "confirmed")).supply === 0n && !(await conn.getAccountInfo(O2.rec.kp.publicKey, "confirmed")), `position #2 closed by its holder: NFT burned, record gone`); }
  await conservation("Z.conservation-end");

  const failed = rows.filter((x) => !x.ok).length;
  const res = { custody: CP.toBase58(), record: REC.toBase58(), portfolio: PFL.toBase58(), nftMint: NFT.toBase58(), custodyPda: PDA.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nCUSTODY E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nCUSTODY E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
