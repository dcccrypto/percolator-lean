/**
 * Council lean-launcher-r3 finding rows (launcher v7 fixes), runnable on the r3-reviewed v6 ELF (803e4ea9, LAUNCHER_V=6: v6 ABI, expected
 * RED) and on v7 (default: GREEN). Every row asserts the SAFE behaviour, so a row that fails on v6 is the finding reproduced on chain.
 *   F1 (r3 #1, veto): a creator-made Chainlink / Switchboard feed under an allowlisted owner program cannot make a market "verified".
 *   F2 (r3 #2): a creator-posted keypair PriceUpdateV2 (Pyth owner + pinned feed id) cannot make a market verified, and cannot be registered.
 *   F3 (r3 #3): Core mark terms (maxStaleness, maxMoveBps, funding cap) and the adapter fundingBpsPerStep are bounded at Activate.
 *   F4 (r3 #4): a vault whose dead shares exceed 1,000 (a donation before the seed deposit) cannot be bound, so no drip lands in dead shares.
 *   F5 (r3 #5): after an idle gap >= lpDripSlots, one deposit + Distribute takes at most 1/8 of the LP bucket.
 *   F6 (r3 #6): a RESOLVED market whose bound vault has no live LP releases its LP bucket (to the protocol): rewardAccrued reaches 0.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON) + LAUNCHER_V=6|7 (default 7).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, initPortfolio, depositCollateral, trade, deriveOracleAuth, adapterInit, adapterCrank, startWindDown, resolveMarket } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { pvInitVault, pvDeposit, pvWithdraw, parsePvVault, parsePvReceipt, deriveVaultAuthority, PV_VAULT_SIZE, PV_RECEIPT_SIZE, PV_PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/percolator-vault.js";
import { deriveInsPool, insInitPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import {
  LAUNCHER_CFG_SIZE_V7, LAUNCHER_CFG_SIZE_V6, MARKET_RECORD_SIZE, LERR, deriveSplitPda, initLauncher, launchMarket, distribute, activate, bindVault,
  parseMarketRecord, LaunchParams, FEED_REGISTRY_SIZE, derivePushFeed, registerFeed,
} from "../client/launcher.js";
import { mockPythBytes, localSetFeed, readMockFeed } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

const V7 = process.env.LAUNCHER_V !== "6";
/** v8 (council r4): Chainlink / Switchboard legs are refused as not pinnable (1131), and a positive Activate needs the mark on the feed
 *  (the honest flow cranks the empty market in the same tx). LAUNCHER_V=7 keeps the v7 expectations. */
const V8 = !["6", "7"].includes(process.env.LAUNCHER_V ?? "");
const NOT_REG = V8 ? LERR.notPinnable : LERR.feedNotRegistered;
const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault), OAM = new PublicKey(mani.oracleAmmMatcher);
const TOLY_BTC_ADP = new PublicKey(mani.markets.BTC.adapterCfg);
const BUF_COOLDOWN = 0n, BUF_DELAY = 300n;
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errCode = (msg: string) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg); return m ? parseInt(m[1], 16) : null; };
async function trySend(ixs: TransactionInstruction[], signers: Keypair[]): Promise<string | null> {
  try { await send(ixs, signers); return null; } catch (e: any) {
    let logs: string[] = e?.logs ?? e?.transactionLogs ?? [];
    if (!logs.length) { try { const sim = await conn.simulateTransaction(new Transaction().add(...ixs), [funder, ...signers.filter((k) => !k.publicKey.equals(funder.publicKey))]);
      logs = sim.value.logs ?? []; if (sim.value.err && (sim.value.err as any).InstructionError?.[1]?.Custom !== undefined) logs.push(`custom program error: 0x${(sim.value.err as any).InstructionError[1].Custom.toString(16)}`); } catch { /* ignore */ } }
    return `${`${e?.message ?? e}`.slice(0, 160)} ${logs.filter((l) => /error|failed/i.test(l)).slice(-2).join(" | ")}`.slice(0, 500); }
}
/** the row passes iff the tx is refused with `code` (a v6 ELF that lands it, or refuses for another reason, fails the row) */
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  const err = await trySend(ixs, signers);
  if (err === null) { check(id, false, `${why}: LANDED, expected error ${code}`); return false; }
  const got = errCode(err); check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + err.slice(0, 160)} (want ${code})`); return true;
}
async function rentFor(n: number) { return conn.getMinimumBalanceForRentExemption(n); }
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
async function clockNow() { const c = await acct(SYSVAR_CLOCK_PUBKEY); return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; }
async function setRawAccount(key: PublicKey, owner: PublicKey, data: Buffer) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports: 30_000_000, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
async function waitSlot(target: bigint) { for (let i = 0; i < 3000 && BigInt(await conn.getSlot("confirmed")) < target; i++) await new Promise((r) => setTimeout(r, 400)); }
const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
const fund = async (k: PublicKey, lamports = 50_000_000) => sendAndConfirmTransaction(conn, new Transaction().add(SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k, lamports })), [funder], { commitment: "confirmed" });

async function main() {
  console.log(`launcher r3 findings e2e (ABI v${V7 ? 7 : 6}): RPC ${RPC} core ${P.toBase58()} launcher ${LP.toBase58()}`);
  const protocolOwner = Keypair.generate(), creator = Keypair.generate(), stranger = Keypair.generate();
  for (const k of [protocolOwner, creator, stranger]) await fund(k.publicKey);
  const PROTOCOL_BPS = 2000n, BUFFER_BPS = 1200n, LP_BPS = 3200n, MIN_FEE = 5n, LP_LOCKUP = 150n, LP_DRIP = 1200n;
  const tb = await acct(TOLY_BTC_ADP);
  const FEED = new PublicKey(tb.subarray(72, 104)), MOCK_PYTH = new PublicKey(tb.subarray(128, 160)), FEED_ID = Buffer.from(tb.subarray(160, 192));
  const MOCK_PUSH = Keypair.generate().publicKey, FAKE_STORE = Keypair.generate().publicKey, FAKE_SB = Keypair.generate().publicKey;
  const [PFEED, PBUMP] = derivePushFeed(MOCK_PUSH, 0, FEED_ID);
  const px0 = readMockFeed(await acct(FEED)).priceE6;
  const pyth = async (k: PublicKey, authority: PublicKey) => { const { slot, ts } = await clockNow();
    await localSetFeed(conn, k, mockPythBytes({ authority, feedId: FEED_ID.toString("hex"), priceE6: px0, confE6: (px0 * 4n) / 10_000n, publishTime: ts, postedSlot: slot - 1n })); };
  await pyth(PFEED, PFEED);
  const clBytes = (owner: PublicKey, writer: PublicKey) => { const d = Buffer.alloc(248); d.writeBigUInt64LE(0x754981804245b360n, 0); d[8] = 2; owner.toBuffer().copy(d, 10); writer.toBuffer().copy(d, 74); d[138] = 8; return d; };
  const sbBytes = (authority: PublicKey, feedHash: Buffer) => { const d = Buffer.alloc(2392); d.writeBigUInt64LE(0x28dbd70ac46c1bc4n, 0); authority.toBuffer().copy(d, 2056); feedHash.copy(d, 2120); return d; };

  // ---------------- cfg: allowlist [Pyth receiver (mock), Chainlink store (stand-in), Switchboard (stand-in)], as the r3 spec (launcher-fee-splitter.md:35)
  const cfg = await newProgAcct(LP, V7 ? LAUNCHER_CFG_SIZE_V7 : LAUNCHER_CFG_SIZE_V6), reg = await newProgAcct(LP, FEED_REGISTRY_SIZE);
  const REG = reg.kp.publicKey, CFG = cfg.kp.publicKey;
  await send([cfg.ix, ...(V7 ? [reg.ix] : []), initLauncher(LP, { cfg: CFG, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: PROTOCOL_BPS, bufferBps: BUFFER_BPS, lpBps: LP_BPS, minTradeFeeBps: MIN_FEE, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY, feedOwners: [MOCK_PYTH, FAKE_STORE, FAKE_SB],
    authority: funder.publicKey, minLpLockup: LP_LOCKUP, lpDripSlots: LP_DRIP, ...(V7 ? { registry: REG, pythPushProg: MOCK_PUSH } : {}) })], V7 ? [cfg.kp, reg.kp] : [cfg.kp]);
  if (V7) await send([registerFeed(LP, { cfg: CFG, registry: REG, protocolOwner: protocolOwner.publicKey, feed: PFEED, feedType: 1, shard: 0, bump: PBUMP })], [protocolOwner]);
  console.log(`cfg ${CFG.toBase58()} (v${V7 ? 7 : 6}); push feed ${PFEED.toBase58()} ${V7 ? "registered as entry 0" : "(v6: no registry)"}`);

  const params: LaunchParams = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 1500n, minMm: 1000n };
  const mkLaunch = async (p: LaunchParams) => {
    const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [splitPda, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
    const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
    await send([rec.ix, mkt.ix, launchMarket(LP, { cfg: CFG, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda, bump, bufBump, params: { ...p, bufferAuth: bufPool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
    return { REC: rec.kp.publicKey, MKT: mkt.kp.publicKey, adp, split: splitPda, bufPool };
  };
  type AdpOpts = { feed?: PublicKey; feedType?: number; feedId?: Buffer | null; maxFeedAge?: bigint; fundStep?: bigint; quote?: { feed: PublicKey; type: number; id?: Buffer } };
  const setupOracle = async (T: Awaited<ReturnType<typeof mkLaunch>>, o: AdpOpts = {}) => {
    const ftype = o.feedType ?? 1;
    await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: T.adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
      adapterInit(OA, { cfg: T.adp.publicKey, payer: funder.publicKey, percolator: P, market: T.MKT, feed: o.feed ?? PFEED, feedType: ftype, maxFeedAge: o.maxFeedAge ?? (ftype === 1 ? 60n : 150n),
        maxConfBps: 50n, fundingBpsPerStep: o.fundStep ?? 0n, feedId: ftype !== 1 || o.feedId === null ? undefined : (o.feedId ?? FEED_ID), quoteFeed: o.quote?.feed, quoteFeedType: o.quote?.type, quoteFeedId: o.quote?.id }),
      insInitPool(IM, { payer: funder.publicKey, market: T.MKT, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: BUF_COOLDOWN, withdrawDelaySlots: BUF_DELAY, poolKind: 1 })], [T.adp]);
  };
  /** v7: registry + leg accounts (index 0 = PFEED; an unregistered feed is passed with index 0, which names another account) */
  const actIx = (T: Awaited<ReturnType<typeof mkLaunch>>, legs: PublicKey[]) => activate(LP, { cfg: CFG, record: T.REC, market: T.MKT, adapterCfg: T.adp.publicKey, bufPool: T.bufPool,
    ...(V7 ? { registry: REG, legs: legs.map((feed) => ({ feed, idx: 0 })) } : {}) });
  /** launch + oracle + Activate; the row passes iff Activate is refused with `code` (null: must land and verify) */
  const actRow = async (id: string, p: LaunchParams, o: AdpOpts, code: number | null, why: string) => {
    // r12 (council r12 #4): the adapter-class maxStaleness floor (THEOREM 41a) is checked at LaunchMarket (markTerms), before Activate
    let T; try { T = await mkLaunch(p); await setupOracle(T, o); } catch (e: any) { const msg = `${e?.message ?? e} ${(e?.logs ?? []).join(" ")}`;
      if (code !== null && errCode(msg) === code) { check(id, true, `${why}: refused at LaunchMarket ${code}`); return; }
      check(id, false, `${why}: setup failed (${msg.slice(0, 160)})`); return; }
    const legs = [o.feed ?? PFEED, ...(o.quote ? [o.quote.feed] : [])];
    if (code !== null) { await expectFail(id, [actIx(T, legs)], [], code, why); return; }
    if (V8) await pyth(PFEED, PFEED);
    const crank = adapterCrank(OA, { cfg: T.adp.publicKey, market: T.MKT, feed: o.feed ?? PFEED, percolator: P, ...(o.quote ? { quoteFeed: o.quote.feed } : {}) });
    const err = await trySend([...(V8 ? [crank] : []), actIx(T, legs)], []); const r = parseMarketRecord(await acct(T.REC));
    check(id, err === null && r.verified === 1, err ? `${why}: Activate refused: ${err}` : `${why}: verified ${r.verified}`);
  };

  // ---------------- F5 setup first (its idle gap of lpDripSlots runs while F1-F4/F6 execute)
  const alice = Keypair.generate(), bob = Keypair.generate(), dave = Keypair.generate(), mal = Keypair.generate();
  const [aliceTok, bobTok, daveTok, malTok] = [await tokFor(alice.publicKey), await tokFor(bob.publicKey), await tokFor(dave.publicKey), await tokFor(mal.publicKey)];
  for (const t of [aliceTok, bobTok, daveTok]) await mintTo(conn, funder, MINT, t, funder, 2_000_000_000n, [], { commitment: "confirmed" });
  await mintTo(conn, funder, MINT, malTok, funder, 4_000_000_000n, [], { commitment: "confirmed" });
  const protoTok = await tokFor(protocolOwner.publicKey), creatorTok = await tokFor(creator.publicKey);
  const mkPv = async (marketId: bigint) => {
    const vault = await newProgAcct(PVP, PV_VAULT_SIZE), pfl = await newProgAcct(P, PV_PORTFOLIO_SIZE);
    const [auth] = deriveVaultAuthority(PVP, vault.kp.publicKey); const feeTok = await tokFor(auth);
    await send([vault.ix, pfl.ix, pvInitVault(PVP, { vault: vault.kp.publicKey, payer: funder.publicKey, dex: DEX, vaultPortfolio: pfl.kp.publicKey, vaultFeeTok: feeTok,
      percolatorProgram: P, matcherProgram: OAM, lockupSlots: LP_LOCKUP, depositCap: 0n, minDeposit: 1_000_000n, allowedMarketIds: [marketId], withdrawDelaySlots: 0n })], [vault.kp, pfl.kp]);
    return { vault: vault.kp.publicKey, pfl: pfl.kp.publicKey };
  };
  const pvDep = async (pv: { vault: PublicKey; pfl: PublicKey }, owner: Keypair, src: PublicKey, amount: bigint) => {
    const rc = await newProgAcct(PVP, PV_RECEIPT_SIZE);
    await send([rc.ix, pvDeposit(PVP, V, { vault: pv.vault, receipt: rc.kp.publicKey, owner: owner.publicKey, vaultPortfolio: pv.pfl, percolatorProgram: P, sourceToken: src, amount, receiptSigner: true })], [rc.kp, owner]);
    return rc.kp.publicKey; };
  const bvIx = (T: { REC: PublicKey; MKT: PublicKey }, pv: { vault: PublicKey; pfl: PublicKey }, seed: PublicKey) =>
    bindVault(LP, { cfg: CFG, record: T.REC, market: T.MKT, vault: pv.vault, vaultPortfolio: pv.pfl, protocolOwner: protocolOwner.publicKey, ...(V7 ? { seedReceipt: seed } : {}) });
  const NB = Keypair.generate().publicKey, NBV = Keypair.generate().publicKey;
  const dIx = (T: { REC: PublicKey; MKT: PublicKey; split: PublicKey }, bufTok: PublicKey, lp: PublicKey = NB, lv: PublicKey = NBV) => distribute(LP, { cfg: CFG, record: T.REC, percolator: P, dex: DEX, market: T.MKT, splitPda: T.split,
    mint: MINT, dexVault: VAULT, protocolTok: protoTok, creatorTok, tokenProgram: TOKEN_PROGRAM_ID, bufTok, lpPortfolio: lp, lpVault: lv });
  const portfolios = async (a: Keypair, aTok: PublicKey, b: Keypair, bTok: PublicKey) => {
    const pA = await newProgAcct(P, PORTFOLIO_SIZE), pB = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([pA.ix, initPortfolio(P, { dex: DEX, portfolio: pA.kp.publicKey, owner: a.publicKey }), pB.ix, initPortfolio(P, { dex: DEX, portfolio: pB.kp.publicKey, owner: b.publicKey }),
      depositCollateral(P, V, { portfolio: pA.kp.publicKey, depositor: a.publicKey, sourceToken: aTok, amount: 500_000_000n }), depositCollateral(P, V, { portfolio: pB.kp.publicKey, depositor: b.publicKey, sourceToken: bTok, amount: 500_000_000n })], [pA.kp, a, pB.kp, b]);
    return [pA.kp.publicKey, pB.kp.publicKey]; };
  const openClose = (mkt: PublicKey, pA: PublicKey, pB: PublicKey, qty: bigint) => [
    trade(P, { dex: DEX, market: mkt, longPortfolio: pA, longOwner: alice.publicKey, shortPortfolio: pB, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty }),
    trade(P, { dex: DEX, market: mkt, longPortfolio: pA, longOwner: alice.publicKey, shortPortfolio: pB, shortOwner: bob.publicKey, mode: TRADE_MODE.CLOSE, qty })];
  const [pA, pB] = await portfolios(alice, aliceTok, bob, bobTok);

  const M5 = await mkLaunch(params); const m5 = parseMarket(await acct(M5.MKT)); const bufTok5 = await tokFor(M5.split);
  const PV5 = await mkPv(m5.marketId); const seed5 = await pvDep(PV5, dave, daveTok, 20_000_000n);
  const f5err = await trySend(openClose(M5.MKT, pA, pB, 10_000_000n), [alice, bob]);
  const d5err = await trySend([dIx(M5, bufTok5)], []);
  const b5err = await trySend([bvIx(M5, PV5, seed5)], [protocolOwner]);
  const r5 = parseMarketRecord(await acct(M5.REC));
  check("F5.setup", f5err === null && d5err === null && b5err === null && r5.heldLp > LP_DRIP, `M5: fees + Distribute before the bind hold an LP bucket of ${r5.heldLp}; vault bound at slot ${r5.lastLpSlot} with a 20,000,000 seed LP ${[f5err, d5err, b5err].filter(Boolean).join(" | ")}`);

  // ---------------- F1 (r3 #1, veto): creator-made Chainlink / Switchboard feeds under an allowlisted owner program
  { const CLc = Keypair.generate().publicKey, SBc = Keypair.generate().publicKey;
    await setRawAccount(CLc, FAKE_STORE, clBytes(creator.publicKey, creator.publicKey));        // create_feed + set_writer(self): owner = writer = creator
    await setRawAccount(SBc, FAKE_SB, sbBytes(creator.publicKey, crypto.randomBytes(32)));     // pullFeedInit: authority = creator, own jobs
    await actRow("F1.chainlink-creator-feed", params, { feed: CLc, feedType: 2 }, NOT_REG, "base = a Chainlink store feed the creator created and writes (owner = Chainlink store, allowlisted)");
    await actRow("F1.switchboard-creator-feed", params, { feed: SBc, feedType: 3 }, NOT_REG, "base = a Switchboard pull feed the creator configured (owner = Switchboard program, allowlisted)");
    await actRow("F1.chainlink-creator-quote-leg", params, { quote: { feed: CLc, type: 2 } }, NOT_REG, "base = registered Pyth push feed, quote = the creator's Chainlink feed"); }

  // ---------------- F2 (r3 #2): a creator-posted keypair PriceUpdateV2 (receiver owner, Full, the BTC feed id; write_authority = creator)
  { const K = Keypair.generate().publicKey; await pyth(K, creator.publicKey);
    await actRow("F2.pyth-keypair-feed", params, { feed: K }, LERR.feedNotRegistered, "base = a keypair PriceUpdateV2 the creator posts and alone refreshes (owner + pinned feed id pass)");
    await expectFail("F2.register-keypair-refused", [registerFeed(LP, { cfg: CFG, registry: REG, protocolOwner: protocolOwner.publicKey, feed: K, feedType: 1, shard: 0, bump: 255 })], [protocolOwner],
      LERR.notPushFeed, "protocolOwner tries to register that keypair account (not the push-oracle PDA of its feed id)");
    await actRow("F2.push-feed-ok", params, {}, null, "base = the push-oracle PDA for the BTC feed id (positive control)"); }

  // ---------------- F3 (r3 #3): creator-chosen Core mark terms of a verified market
  await actRow("F3.staleness-9000", { ...params, maxStaleness: 9000n }, {}, LERR.markTerms, "maxStaleness 9000 slots (~1 h of trading on an old mark) > 1500");
  await actRow("F3.staleness-100", { ...params, maxStaleness: 100n }, {}, LERR.markTerms, "maxStaleness 100 slots (a 40 s keeper stall lets anyone wind the market down) < 300");
  await actRow("F3.max-move-0", { ...params, maxMoveBps: 0n }, {}, LERR.markTerms, "maxMoveBps 0: the mark is frozen once OI is open");
  await actRow("F3.max-move-101", { ...params, imBps: 2000n, mmBps: 1000n, maxMoveBps: 101n }, {}, LERR.markTerms, "maxMoveBps 101 > 100");
  await actRow("F3.funding-cap-101", { ...params, fundingCfg: 101n << 32n }, {}, LERR.markTerms, "Core funding cap 101 bps / 8 h > 100");
  await actRow("F3.fund-step-6", params, { fundStep: 6n }, LERR.markTerms, "adapter fundingBpsPerStep 6 > 5");
  await actRow("F3.canonical-edges-ok", { ...params, maxStaleness: 316n, maxMoveBps: 2n, fundingCfg: 100n << 32n }, { fundStep: 5n }, null, "maxStaleness 316 (r12: the adapter-class minimum), maxMoveBps 2, funding cap 100, step 5 (positive control)");

  // ---------------- F4 (r3 #4): 1 atom donated into the vault portfolio before the seed deposit -> 1,001 dead shares
  { const M4 = await mkLaunch(params); const m4 = parseMarket(await acct(M4.MKT)); const bufTok4 = await tokFor(M4.split);
    const PV4 = await mkPv(m4.marketId);
    const donor = Keypair.generate(); const donorTok = await tokFor(donor.publicKey); await mintTo(conn, funder, MINT, donorTok, funder, 10n, [], { commitment: "confirmed" });
    await send([depositCollateral(P, V, { portfolio: PV4.pfl, depositor: donor.publicKey, sourceToken: donorTok, amount: 1n })], [donor]);
    const seed4 = await pvDep(PV4, dave, daveTok, 20_000_000n);
    const v4 = parsePvVault(await acct(PV4.vault)), s4 = parsePvReceipt(await acct(seed4)).shares;
    console.log(`F4: vault totalShares ${v4.totalShares}, seed receipt ${s4} -> dead ${v4.totalShares - s4}`);
    await send(openClose(M4.MKT, pA, pB, 10_000_000n), [alice, bob]);
    await send([dIx(M4, bufTok4)], []);
    const refused = await expectFail("F4.bind-after-donation", [bvIx(M4, PV4, seed4)], [protocolOwner], LERR.deadShares, `bind a vault with ${v4.totalShares - s4} dead shares (1 atom donated before the seed deposit)`);
    if (refused) check("F4.no-drip-into-dead-shares", true, "the vault cannot be bound, so no LP drip can land in its dead shares");
    else { // v6: bound; the seed LP leaves after its lockup, the vault still looks live (totalShares 1001 > 1000), the drip lands in dead shares
      const rc = parsePvReceipt(await acct(seed4)); await waitSlot(rc.lastDepositSlot + LP_LOCKUP + 2n);
      const we = await trySend([pvWithdraw(PVP, V, { vault: PV4.vault, receipt: seed4, owner: dave.publicKey, vaultPortfolio: PV4.pfl, percolatorProgram: P, destToken: daveTok, burnShares: rc.shares })], [dave]);
      const cap0 = parsePortfolio(await acct(PV4.pfl)).capital; const de = await trySend([dIx(M4, bufTok4, PV4.pfl, PV4.vault)], []); const cap1 = parsePortfolio(await acct(PV4.pfl)).capital;
      check("F4.no-drip-into-dead-shares", we === null && de === null && cap1 === cap0, `seed LP withdrew all (${we ?? "ok"}); vault totalShares ${parsePvVault(await acct(PV4.vault)).totalShares} (dead only); Distribute donated ${cap1 - cap0} into dead shares (want 0) ${de ?? ""}`); } }

  // ---------------- F6 (r3 #6): RESOLVED market, vault bound, the only LP left: the LP bucket must not stay held forever
  { const STALE = 316n /* r12: adapter-class launch minimum (was 60) */; const M6 = await mkLaunch({ ...params, maxStaleness: STALE }); const m6 = parseMarket(await acct(M6.MKT)); const bufTok6 = await tokFor(M6.split);
    const PV6 = await mkPv(m6.marketId); const seed6 = await pvDep(PV6, dave, daveTok, 20_000_000n);
    const te = await trySend(openClose(M6.MKT, pA, pB, 10_000_000n), [alice, bob]);
    const de = await trySend([dIx(M6, bufTok6)], []);
    const be = await trySend([bvIx(M6, PV6, seed6)], [protocolOwner]);
    const rc = parsePvReceipt(await acct(seed6)); await waitSlot(rc.lastDepositSlot + LP_LOCKUP + 2n);
    const we = await trySend([pvWithdraw(PVP, V, { vault: PV6.vault, receipt: seed6, owner: dave.publicKey, vaultPortfolio: PV6.pfl, percolatorProgram: P, destToken: daveTok, burnShares: rc.shares })], [dave]);
    await waitSlot(parseMarket(await acct(M6.MKT)).lastOracleSlot + STALE + 2n); // r12: STALE 60 -> 316 (adapter-class launch minimum); LP_LOCKUP no longer covers it
    const re = await trySend([startWindDown(P, { market: M6.MKT }), resolveMarket(P, { dex: DEX, market: M6.MKT })], []);
    const b = { p: await tokBal(protoTok), held: parseMarketRecord(await acct(M6.REC)).heldLp, acc: parseMarket(await acct(M6.MKT)).rewardAccrued };
    const fe = await trySend([dIx(M6, bufTok6, PV6.pfl, PV6.vault)], []);
    const a = { p: await tokBal(protoTok), held: parseMarketRecord(await acct(M6.REC)).heldLp, acc: parseMarket(await acct(M6.MKT)).rewardAccrued, st: parseMarket(await acct(M6.MKT)).statusName };
    check("F6.terminal-dead-vault-releases-lp", [te, de, be, we, re, fe].every((x) => x === null) && b.held > 0n && a.held === 0n && a.acc === 0n && a.p - b.p >= b.held,
      `${a.st}, bound vault with dead shares only: held ${b.held} of rewardAccrued ${b.acc} -> protocol +${a.p - b.p} (want >= held), held ${a.held}, rewardAccrued ${a.acc} (want 0: Core can close the market) ${[te, de, be, we, re, fe].filter(Boolean).join(" | ").slice(0, 300)}`); }

  // ---------------- F5 (r3 #5): after an idle gap >= lpDripSlots, mal deposits 10x the vault and runs Distribute in the same tx
  { await waitSlot(r5.lastLpSlot + LP_DRIP + 10n);
    const b = { rec: parseMarketRecord(await acct(M5.REC)), cap: parsePortfolio(await acct(PV5.pfl)).capital };
    const rc = await newProgAcct(PVP, PV_RECEIPT_SIZE), MAL = 200_000_000n;
    const err = await trySend([rc.ix, pvDeposit(PVP, V, { vault: PV5.vault, receipt: rc.kp.publicKey, owner: mal.publicKey, vaultPortfolio: PV5.pfl, percolatorProgram: P, sourceToken: malTok, amount: MAL, receiptSigner: true }),
      dIx(M5, bufTok5, PV5.pfl, PV5.vault)], [rc.kp, mal]);
    const a = { rec: parseMarketRecord(await acct(M5.REC)), cap: parsePortfolio(await acct(PV5.pfl)).capital };
    const paid = a.cap - b.cap - MAL, bucket = b.rec.heldLp, gap = a.rec.lastLpSlot - b.rec.lastLpSlot;
    check("F5.gap-skim-bounded", err === null && gap >= LP_DRIP && bucket > LP_DRIP && paid * 8n <= bucket,
      err ? `deposit + Distribute refused: ${err}` : `idle gap ${gap} >= ${LP_DRIP} slots, bucket ${bucket}: one deposit + Distribute paid the vault ${paid} (${(paid * 10_000n) / bucket} bps of the bucket; want <= 1250); mal holds ${(MAL * 100n) / (MAL + 20_000_000n)}% of the shares`);
    check("F5.rest-streams-later", err === null && a.rec.heldLp === bucket - paid && a.rec.heldLp * 8n >= bucket * 7n, `held after ${a.rec.heldLp} (want >= 7/8 of ${bucket}): the rest drips to whoever holds shares over the next calls`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: V7 ? 7 : 6, launcher: LP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER R3 FINDINGS E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER R3 FINDINGS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
