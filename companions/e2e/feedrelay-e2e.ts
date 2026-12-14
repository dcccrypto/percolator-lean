/**
 * L2 e2e: our FeedRelay companion next to Toly's deployed Lean stack (UNMODIFIED Core d8dee78) on a local surfpool simnet.
 * Spec: ~/orch-lab/kb/lean/specs/feed-relay.md (test plan + premium funding table).
 * Uses Toly's percolator-cli builders/parsers for every Core / OracleAdapter instruction.
 *
 * Env: SOLANA_RPC_URL, V2_MANIFEST (Toly deploy manifest), FEED_RELAY_ID, HOME (isolated; funder = $HOME/.config/solana/id.json),
 *      OUT_JSON (results file), LEAN_LOCAL_OK=1 (local simnet: the mock Pyth source account is written with surfnet_setAccount).
 * Exit 1 on any failed assertion.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction,
} from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import {
  deriveDexVault, initPortfolio, depositCollateral, trade, refreshLeg, createMarket, deriveOracleAuth, adapterInit, adapterCrank, startWindDown,
} from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { oracleFundingNetE6, oracleFundingCapE6 } from "../../work/percolator-cli-local/src/lean/abi.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import {
  RELAY_CFG_SIZE, FEED_SIZE, RERR, OERR, SOURCE_PYTH_V2, initRelay, push, setHalt, crank, deriveRelayPda, parseRelayCfg, parseFeed,
} from "../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc), OA = new PublicKey(mani.oracleAdapter);
const RP = new PublicKey(process.env.FEED_RELAY_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
/** expect the transaction to be refused; `code` = custom program error (from the top-level program or a CPI'd one), null = any refusal. */
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number | null, why: string) {
  try {
    await send(ixs, signers);
    check(id, false, `${why}: LANDED, expected ${code ?? "a refusal"}`);
  } catch (e: any) {
    const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
    const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg);
    const got = m ? parseInt(m[1], 16) : null;
    check(id, code === null ? true : got === code, `${why}: refused with ${got ?? "non-custom error: " + msg.slice(0, 140)} (want ${code ?? "any"})`);
  }
}
async function rentFor(n: number) { return conn.getMinimumBalanceForRentExemption(n); }
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
/** Dex-level 5-bucket conservation (Toly's invariant): SPL vault == V and V == C + I + R + F + B. */
async function conservation(id: string) {
  const d = parseDex(await acct(DEX)); const spl = await tokBal(VAULT);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum}`);
  return d;
}
const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
async function waitUntilSlot(target: bigint) { while ((await slotNow()) < target) await sleep(150); }

// ------------------------------------------------------------------ mock Pyth sources (local simnet: surfnet_setAccount)
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
async function newSource() { return Keypair.generate(); }
/** (re)write the source with `priceE6` published "now" on the cluster clock. conf = 4 bps. */
async function writeSource(src: PublicKey, priceE6: bigint, confE6?: bigint, feedId: Buffer = FEED_ID) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, src, mockPythBytes({ authority: funder.publicKey, feedId: feedId.toString("hex"), priceE6, confE6: confE6 ?? (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}

async function main() {
  console.log(`feedrelay e2e: RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} adapter ${OA.toBase58()} relay ${RP.toBase58()}`);
  const guardian = Keypair.generate(), stranger = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate();
  await sendAndConfirmTransaction(conn, new Transaction().add(
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: guardian.publicKey, lamports: 50_000_000 }),
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: stranger.publicKey, lamports: 50_000_000 })), [funder], { commitment: "confirmed" });

  // ---------------- C0: Core ELF on chain == Toly's certified mainnet bytes (no Core change)
  {
    const prog = await acct(P); const pd = new PublicKey(prog.subarray(4, 36)); const pdd = await acct(pd);
    const want = LEAN_CODE.percolator; const elf = pdd.subarray(45, 45 + want.len);
    const sha = crypto.createHash("sha256").update(elf).digest("hex");
    const tailZero = pdd.subarray(45 + want.len).every((x) => x === 0);
    check("C0.core-hash", sha === want.sha256 && tailZero, `on-chain Core programdata sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (abi.ts LEAN_CODE, rev d8dee78); tail zero ${tailZero}`);
  }
  await conservation("C1.conservation-start");

  // ---------------- F0/F1: InitRelay (mode 0) + RED rows
  const SRC_AGE = 60n, ADAPTER_FEED_AGE = 25n; // Pyth: seconds; adapter Custom feed age: slots
  const src = await newSource(), spoof = await newSource();
  await writeSource(src.publicKey, 100_040_000n);
  await writeSource(spoof.publicKey, 150_000_000n); // a spoofed "BTC" account of the same owner, different key
  const mkRelay = async (opts: { sourceType?: number; guardianKey?: PublicKey; feedId?: Buffer | null; srcKey?: PublicKey; feedOwner?: PublicKey } = {}) => {
    const cfg = await newProgAcct(RP, RELAY_CFG_SIZE), feed = await newProgAcct(opts.feedOwner ?? RP, FEED_SIZE);
    const ixs = [cfg.ix, feed.ix, initRelay(RP, { cfg: cfg.kp.publicKey, percolator: P, source: opts.srcKey ?? src.publicKey, guardian: opts.guardianKey ?? guardian.publicKey, feedOrMarket: feed.kp.publicKey,
      params: { sourceType: opts.sourceType ?? SOURCE_PYTH_V2, mode: 0, maxSourceAge: SRC_AGE, maxConfBps: 50n, feedId: opts.feedId === null ? undefined : (opts.feedId ?? FEED_ID) } })];
    return { cfg, feed, ixs, signers: [cfg.kp, feed.kp] };
  };
  { const t = await mkRelay({ sourceType: 2 }); await expectFail("F1.bad-source-type", t.ixs, t.signers, RERR.badParams, "sourceType 2 (Chainlink) is not shipped"); }
  { const t = await mkRelay({ feedId: null }); await expectFail("F1.pyth-needs-feed-id", t.ixs, t.signers, RERR.badParams, "a Pyth relay without a pinned feed id would accept any Pyth account"); }
  { const t = await mkRelay({ guardianKey: PublicKey.default }); await expectFail("F1.zero-guardian", t.ixs, t.signers, RERR.badParams, "zero guardian"); }
  { const t = await mkRelay({ feedOwner: SystemProgram.programId }); await expectFail("F1.feed-not-ours", t.ixs, t.signers, null, "FEED owned by the System program: relay could never write it"); }
  const R = await mkRelay();
  await send(R.ixs, R.signers);
  const CFG = R.cfg.kp.publicKey, FEED = R.feed.kp.publicKey;
  const c0 = parseRelayCfg(await acct(CFG)), f0 = parseFeed(await acct(FEED));
  check("F2.init", c0.mode === 0 && c0.halt === 0 && c0.feed.equals(FEED) && c0.sourceAccount.equals(src.publicKey) && c0.sourceOwner.equals(MOCK_PYTH) && c0.guardian.equals(guardian.publicKey) && c0.maxSourceAge === SRC_AGE && Buffer.from(c0.sourceFeedId).equals(FEED_ID) && f0.price === 0n && f0.publishSlot === 0n,
    `cfg ${CFG.toBase58()} feed ${FEED.toBase58()}: mode 0, halt 0, source pinned (key+owner+feedId), guardian pinned; FEED magic ok, price 0`);
  { let landed = true; try { await send([initRelay(RP, { cfg: CFG, percolator: P, source: spoof.publicKey, guardian: stranger.publicKey, feedOrMarket: FEED, params: { sourceType: SOURCE_PYTH_V2, mode: 0, maxSourceAge: SRC_AGE, maxConfBps: 50n, feedId: FEED_ID } })], [R.cfg.kp, R.feed.kp]); } catch { landed = false; }
    const c1 = parseRelayCfg(await acct(CFG));
    check("F2.reinit-refused", !landed && c1.guardian.equals(guardian.publicKey) && c1.sourceAccount.equals(src.publicKey), `second InitRelay ${landed ? "LANDED" : "refused"}; cfg unchanged`); }

  // ---------------- F3: Toly's OracleAdapter (Custom FEED = ours, EWMA ON) + market, same tx
  const MARKET_PARAMS = { initPrice: 100_000_000n, imBps: 500n, mmBps: 250n, liqFeeBps: 50n, tradeFeeBps: 0n, maxMoveBps: 5n, maxOi: 10_000_000_000n, maxStaleness: 60n, minMm: 1000n };
  const mkMarket = async (feedKey: PublicKey, maxStaleness: bigint) => {
    const adp = await newProgAcct(OA, ADAPTER_CFG_SIZE), mkt = await newProgAcct(P, MARKET_SIZE);
    const [oracAuth] = deriveOracleAuth(OA, adp.kp.publicKey);
    const ai = adapterInit(OA, { cfg: adp.kp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: feedKey, feedType: 0, maxFeedAge: ADAPTER_FEED_AGE, maxConfBps: 500n, fundingBpsPerStep: 0n, feedId: Buffer.alloc(32) });
    // birth-only EWMA config (OracleAdapter.lean:593-607): [hybridAh u8 @92, alphaBps u64 @93, maxDevBps u64 @101, initEwma u64 @109]
    const d = Buffer.alloc(117); ai.data.copy(d); d.writeUInt8(0, 92); d.writeBigUInt64LE(5000n, 93); d.writeBigUInt64LE(500n, 101); d.writeBigUInt64LE(0n, 109); ai.data = d;
    const cm = createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: oracAuth, params: { ...MARKET_PARAMS, maxStaleness } });
    return { adp, mkt, ixs: [adp.ix, mkt.ix, cm, ai], signers: [adp.kp, mkt.kp] };
  };
  const M1 = await mkMarket(FEED, 60n);
  await send(M1.ixs, M1.signers);
  const ADP = M1.adp.kp.publicKey, MKT = M1.mkt.kp.publicKey;
  const adpData = await acct(ADP);
  check("F3.adapter-pins-our-feed", new PublicKey(adpData.subarray(72, 104)).equals(FEED) && new PublicKey(adpData.subarray(128, 160)).equals(RP) && adpData[5] === 0 && adpData.readBigUInt64LE(288) === 5000n,
    `adapter ${ADP.toBase58()}: feedAccount = our FEED, feedOwner = relay program, feedType Custom(0), ewmaAlphaBps ${adpData.readBigUInt64LE(288)} (Toly's smoothing ON)`);
  const crankIx = (adp: PublicKey, mkt: PublicKey, feed: PublicKey) => adapterCrank(OA, { cfg: adp, market: mkt, feed, percolator: P });
  const pushIx = (cfg = CFG, feed = FEED, source = src.publicKey) => push(RP, { cfg, feed, source });
  // before any Push the adapter refuses (price 0 / stale)
  await expectFail("F3.crank-before-push", [crankIx(ADP, MKT, FEED)], [], null, "adapter crank on a FEED nobody has pushed yet");

  // ---------------- P: Push + Crank (R2)
  await writeSource(src.publicKey, 100_040_000n);
  await send([pushIx()], []);
  const f1 = parseFeed(await acct(FEED)), cc1 = parseRelayCfg(await acct(CFG)), slot1 = await slotNow();
  const srcConf = (100_040_000n * 4n) / 10_000n;
  check("P1.push-writes-source-exactly", f1.price === 100_040_000n && f1.conf === srcConf && f1.publishSlot > 0n && f1.publishSlot <= slot1 && cc1.pushCount === 1n && cc1.lastPushSlot === f1.publishSlot,
    `FEED price ${f1.price} (source 100040000), conf ${f1.conf} (source ${srcConf}), publishSlot ${f1.publishSlot}; pushCount ${cc1.pushCount}`);
  await send([pushIx(), crankIx(ADP, MKT, FEED)], []);
  const m1 = parseMarket(await acct(MKT));
  check("P2.adapter-crank-reads-our-feed", m1.markPrice === 100_040_000n && m1.lastOracleSlot > 0n, `Core mark ${m1.markPrice} == FEED price (first EWMA sample = spot; empty market snaps); lastOracleSlot ${m1.lastOracleSlot}`);

  // ---------------- RED rows
  await expectFail("P3.wrong-source-account", [pushIx(CFG, FEED, spoof.publicKey)], [], OERR.feedMismatch, "Push with a different Pyth account (price 150): Toly's parseOracleFeed pins the account key");
  { const o = await mkRelay(); await send(o.ixs, o.signers);
    await expectFail("P3.wrong-feed-account", [pushIx(CFG, o.feed.kp.publicKey, src.publicKey)], [], RERR.feedMismatch, "Push writing another relay's FEED through this cfg"); }
  { await writeSource(spoof.publicKey, 100_040_000n, undefined, Buffer.from(PYTH_FEED_IDS.ETH, "hex")); const t = await mkRelay({ srcKey: spoof.publicKey, feedId: FEED_ID });
    await expectFail("P3.init-wrong-feed-id", t.ixs, t.signers, OERR.badFeedId, "InitRelay pinning the BTC feed id on an account that carries the ETH feed id"); }
  { await writeSource(src.publicKey, 100_040_000n, undefined, Buffer.from(PYTH_FEED_IDS.ETH, "hex"));
    await expectFail("P3.push-wrong-feed-id", [pushIx()], [], OERR.badFeedId, "pinned source account now carries the ETH feed id (Toly's parser pins the id on every read)");
    await writeSource(src.publicKey, 100_040_000n); }
  await writeSource(src.publicKey, 100_040_000n, 100_040_000n / 20n); // conf 500 bps > maxConfBps 50
  await expectFail("P3.wide-confidence", [pushIx()], [], RERR.wideConf, "source confidence 500 bps > relay maxConfBps 50");
  await writeSource(src.publicKey, 100_040_000n);

  // ---------------- T: users trade through the relay-fed market
  const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const aliceTok = await tokFor(alice.publicKey), bobTok = await tokFor(bob.publicKey);
  for (const t of [aliceTok, bobTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const pA = await newProgAcct(P, PORTFOLIO_SIZE), pB = await newProgAcct(P, PORTFOLIO_SIZE);
  await send([pA.ix, initPortfolio(P, { dex: DEX, portfolio: pA.kp.publicKey, owner: alice.publicKey }), pB.ix, initPortfolio(P, { dex: DEX, portfolio: pB.kp.publicKey, owner: bob.publicKey })], [pA.kp, alice, pB.kp, bob]);
  const DEP = 500_000_000n;
  await send([depositCollateral(P, V, { portfolio: pA.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: DEP }), depositCollateral(P, V, { portfolio: pB.kp.publicKey, depositor: bob.publicKey, sourceToken: bobTok, amount: DEP })], [alice, bob]);
  const tradeIx = (mode: number, qty: bigint, mkt = MKT) => trade(P, { dex: DEX, market: mkt, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode, qty });
  const QTY = 10_000_000n;
  await writeSource(src.publicKey, 100_040_000n);
  await send([pushIx(), crankIx(ADP, MKT, FEED), tradeIx(TRADE_MODE.OPEN, QTY)], [alice, bob]);
  let mo = parseMarket(await acct(MKT));
  check("T1.open-through-relay", mo.oiLong === QTY && mo.oiShort === QTY, `alice long / bob short ${QTY} at mark ${mo.markPrice} (bundle: Push + adapter Crank + Trade)`);
  await conservation("T2.conservation-after-open");
  // price follows the source within Core's clamp: source +0.30% (60 bps > maxMoveBps 5 per slot): mark climbs in clamped steps
  const markPath: bigint[] = [mo.markPrice];
  await writeSource(src.publicKey, 100_340_000n);
  for (let i = 0; i < 4; i++) { await send([pushIx(), crankIx(ADP, MKT, FEED)], []); markPath.push(parseMarket(await acct(MKT)).markPrice); await sleep(450); }
  const steps = markPath.slice(1).map((p, i) => p - markPath[i]);
  const clampOk = steps.every((s, i) => s >= 0n && s <= (markPath[i] * 5n) / 10_000n);
  check("T3.mark-follows-source-within-clamp", clampOk && markPath[markPath.length - 1] > markPath[0] && markPath[markPath.length - 1] <= 100_340_000n,
    `source 100.34: mark path ${markPath.join(" -> ")}; every step in [0, floor(mark*5/1e4)] (Core clamp SimpleOps.lean:213-215 + Toly's EWMA)`);
  await conservation("T4.conservation-after-moves");

  // ---------------- H: guardian halt
  const before = { f: await acct(FEED), c: parseRelayCfg(await acct(CFG)) };
  await expectFail("H1.non-guardian-sethalt", [setHalt(RP, { cfg: CFG, guardian: stranger.publicKey, halt: true })], [stranger], RERR.notGuardian, "a stranger tries to halt");
  { const ix = setHalt(RP, { cfg: CFG, guardian: guardian.publicKey, halt: true }); ix.keys[1].isSigner = false;
    await expectFail("H1.guardian-must-sign", [ix], [], null, "guardian key passed but not signing"); }
  check("H1.nothing-changed", Buffer.compare(await acct(FEED), before.f) === 0 && parseRelayCfg(await acct(CFG)).halt === 0, "refused SetHalts changed neither FEED bytes nor cfg.halt");
  await send([setHalt(RP, { cfg: CFG, guardian: guardian.publicKey, halt: true })], [guardian]);
  const afterHalt = { f: await acct(FEED), c: parseRelayCfg(await acct(CFG)) };
  check("H2.sethalt-by-guardian", afterHalt.c.halt === 1 && Buffer.compare(afterHalt.f, before.f) === 0 && afterHalt.c.pushCount === before.c.pushCount && afterHalt.c.lastPushSlot === before.c.lastPushSlot,
    `halt=1; FEED bytes identical (R3: SetHalt writes no price); pushCount ${afterHalt.c.pushCount}`);
  await writeSource(src.publicKey, 100_340_000n);
  await expectFail("H3.push-while-halted", [pushIx()], [], RERR.halted, "Push while halted (R1)");
  check("H3.feed-untouched", Buffer.compare(await acct(FEED), before.f) === 0, "FEED bytes unchanged after the refused Push");
  const haltSlot = await slotNow(), lastPub = parseFeed(await acct(FEED)).publishSlot;
  // adapter crank still works while the FEED is within maxFeedAge (25 slots), then fails stale
  await waitUntilSlot(lastPub + ADAPTER_FEED_AGE + 2n);
  await expectFail("H4.crank-fails-stale", [crankIx(ADP, MKT, FEED)], [], OERR.feedStale, `adapter Crank once FEED is older than maxFeedAge ${ADAPTER_FEED_AGE} slots (OracleAdapter.lean:263-271)`);
  const mkAtHalt = parseMarket(await acct(MKT));
  // age past Core's maxStaleness (60): opens refused (106), reduce-only close works, wind-down startable (op 14)
  const lastOr = mkAtHalt.lastOracleSlot;
  await expectFail("H5.wind-down-not-yet", [startWindDown(P, { market: MKT })], [], 105, "StartWindDown before the oracle is maxStaleness old (Core 105)");
  await waitUntilSlot(lastOr + 60n + 3n);
  await expectFail("H5.open-refused-stale", [tradeIx(TRADE_MODE.OPEN, 1_000_000n)], [alice, bob], 106, "open trade after the mark is older than maxStaleness 60 (Core oracleStale 106)");
  await send([tradeIx(TRADE_MODE.CLOSE, 4_000_000n)], [alice, bob]);
  mo = parseMarket(await acct(MKT));
  check("H6.reduce-only-close-works", mo.oiLong === QTY - 4_000_000n && mo.oiShort === QTY - 4_000_000n, `mode-1 close of 4_000_000 on the stale market landed (Kernels.lean:1018-1022): OI ${mo.oiLong}/${mo.oiShort}`);
  await send([startWindDown(P, { market: MKT })], []);
  check("H7.wind-down-permissionless", parseMarket(await acct(MKT)).statusName === "WindDown", `Op 14 landed once age > maxStaleness: status ${parseMarket(await acct(MKT)).statusName}`);
  await conservation("H8.conservation-after-wind-down-start");

  // ---------------- U: resume before the oracle goes stale past maxStaleness (second market, same relay program)
  const src2 = await newSource(); await writeSource(src2.publicKey, 100_000_000n);
  const R2 = await mkRelay({ srcKey: src2.publicKey }); await send(R2.ixs, R2.signers);
  const CFG2 = R2.cfg.kp.publicKey, FEED2 = R2.feed.kp.publicKey;
  const M2 = await mkMarket(FEED2, 300n); await send(M2.ixs, M2.signers);
  const ADP2 = M2.adp.kp.publicKey, MKT2 = M2.mkt.kp.publicKey;
  const push2 = () => push(RP, { cfg: CFG2, feed: FEED2, source: src2.publicKey });
  // fresh traders for M2 (alice/bob still hold a leg on the wound-down M1, whose oracle can no longer be refreshed)
  const carol = Keypair.generate(), dave = Keypair.generate();
  const carolTok = await tokFor(carol.publicKey), daveTok = await tokFor(dave.publicKey);
  for (const t of [carolTok, daveTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const pC = await newProgAcct(P, PORTFOLIO_SIZE), pD = await newProgAcct(P, PORTFOLIO_SIZE);
  await send([pC.ix, initPortfolio(P, { dex: DEX, portfolio: pC.kp.publicKey, owner: carol.publicKey }), pD.ix, initPortfolio(P, { dex: DEX, portfolio: pD.kp.publicKey, owner: dave.publicKey })], [pC.kp, carol, pD.kp, dave]);
  await send([depositCollateral(P, V, { portfolio: pC.kp.publicKey, depositor: carol.publicKey, sourceToken: carolTok, amount: DEP }), depositCollateral(P, V, { portfolio: pD.kp.publicKey, depositor: dave.publicKey, sourceToken: daveTok, amount: DEP })], [carol, dave]);
  const trade2 = (mode: number, qty: bigint) => trade(P, { dex: DEX, market: MKT2, longPortfolio: pC.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: pD.kp.publicKey, shortOwner: dave.publicKey, mode, qty });
  await writeSource(src2.publicKey, 100_000_000n);
  await send([push2(), crankIx(ADP2, MKT2, FEED2), trade2(TRADE_MODE.OPEN, QTY)], [carol, dave]);
  await send([setHalt(RP, { cfg: CFG2, guardian: guardian.publicKey, halt: true })], [guardian]);
  const pub2 = parseFeed(await acct(FEED2)).publishSlot;
  await waitUntilSlot(pub2 + ADAPTER_FEED_AGE + 2n);
  await expectFail("U1.halted-crank-stale", [crankIx(ADP2, MKT2, FEED2)], [], OERR.feedStale, "M2 halted: adapter crank stale");
  const stale2 = (await slotNow()) - parseMarket(await acct(MKT2)).lastOracleSlot;
  await send([setHalt(RP, { cfg: CFG2, guardian: guardian.publicKey, halt: false })], [guardian]);
  await writeSource(src2.publicKey, 100_200_000n);
  await send([push2(), crankIx(ADP2, MKT2, FEED2)], []);
  const mk2a = parseMarket(await acct(MKT2));
  check("U2.unhalt-resumes-oracle", stale2 < 300n && mk2a.markPrice > 100_000_000n && mk2a.markPrice <= 100_200_000n && parseRelayCfg(await acct(CFG2)).halt === 0,
    `unhalt after ${stale2} stale slots (< maxStaleness 300): Push + Crank landed, mark 100000000 -> ${mk2a.markPrice} (catching up to 100.20 within the clamp)`);
  await sleep(500);
  await send([refreshLeg(P, { dex: DEX, market: MKT2, portfolio: pC.kp.publicKey }), refreshLeg(P, { dex: DEX, market: MKT2, portfolio: pD.kp.publicKey }), push2(), crankIx(ADP2, MKT2, FEED2), trade2(TRADE_MODE.OPEN, 1_000_000n)], [carol, dave]);
  check("U3.open-after-unhalt", parseMarket(await acct(MKT2)).oiLong === QTY + 1_000_000n, `open trade after unhalt landed: OI ${parseMarket(await acct(MKT2)).oiLong}`);
  await conservation("U4.conservation-end");


  // =========================================================================================================
  // FR: mode 1 (relay = the market's oracleAuth): price clamp + premium funding from Core's own premiumEwma
  // =========================================================================================================
  const PREM_ZERO = 1n << 62n;
  const packFund = (dead: bigint, base: bigint, cap: bigint, decay = 0n) => base | (dead << 16n) | (cap << 32n) | (decay << 48n);
  const premOf = (b: Buffer) => b.readBigUInt64LE(352); // Market.premiumEwma @352 (Layout.lean:168)
  /** independent TS re-implementation of the spec formula (specs/feed-relay.md "Lean design"): returns [sign, fundE6, rate] */
  function expectFund(a: { oldP: bigint; prem: bigint; fundingCfg: bigint; mult: bigint; dt: bigint; maxMove: bigint; diff: bigint; empty: boolean }): [number, bigint, bigint] {
    const stored = a.prem === 0n ? PREM_ZERO : a.prem, dead = (a.fundingCfg >> 16n) & 0xffffn, base = a.fundingCfg & 0xffffn, cap = ((a.fundingCfg >> 32n) & 0xffffn) * 100n;
    const pos = stored >= PREM_ZERO, abs = pos ? stored - PREM_ZERO : PREM_ZERO - stored;
    const mag = ((abs > dead ? abs - dead : 0n) * a.mult) / 10_000n;
    let sign = 0, rate: bigint;
    if (pos) rate = mag + base; else if (base >= mag) rate = base - mag; else { rate = mag - base; sign = 1; }
    if (rate > cap) rate = cap;
    const eff = a.dt === 1n && a.maxMove > 1n ? a.maxMove >> 1n : a.maxMove, maxAllowed = (a.oldP * eff) / 10_000n;
    const rem = maxAllowed > a.diff ? maxAllowed - a.diff : 0n, dtCap = a.dt < 720_000n ? a.dt : 720_000n;
    const byCfg = dtCap === 0n || rem === 0n ? 0n : (a.oldP * (cap * dtCap)) / (1_000_000n * 72_000n);
    const fundCap = byCfg < rem ? byCfg : rem;
    const raw = a.empty || a.fundingCfg === 0n || rate === 0n || dtCap === 0n ? 0n : (a.oldP * (rate * dtCap)) / (1_000_000n * 72_000n);
    const f = raw < fundCap ? raw : fundCap;
    return [f === 0n ? 0 : sign, f, rate];
  }
  const eqOfP = async (k: PublicKey) => { const f = parsePortfolio(await acct(k)); return f.capital + f.totalLockedMm + f.legs.reduce((a, l) => a + l.posPnl, 0n); };
  /** settle both legs to the current K index (funding is applied lazily) and return both equities */
  const settledEq = async (mkt: PublicKey, pr: { pa: PublicKey; pb: PublicKey }) => { await send([refreshLeg(P, { dex: DEX, market: mkt, portfolio: pr.pa }), refreshLeg(P, { dex: DEX, market: mkt, portfolio: pr.pb })], []); return { l: await eqOfP(pr.pa), s: await eqOfP(pr.pb) }; };
  async function newPair() {
    const a = Keypair.generate(), b = Keypair.generate();
    const at = await tokFor(a.publicKey), bt = await tokFor(b.publicKey);
    for (const t of [at, bt]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
    const pa = await newProgAcct(P, PORTFOLIO_SIZE), pb = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([pa.ix, initPortfolio(P, { dex: DEX, portfolio: pa.kp.publicKey, owner: a.publicKey }), pb.ix, initPortfolio(P, { dex: DEX, portfolio: pb.kp.publicKey, owner: b.publicKey })], [pa.kp, a, pb.kp, b]);
    await send([depositCollateral(P, V, { portfolio: pa.kp.publicKey, depositor: a.publicKey, sourceToken: at, amount: DEP }), depositCollateral(P, V, { portfolio: pb.kp.publicKey, depositor: b.publicKey, sourceToken: bt, amount: DEP })], [a, b]);
    return { a, b, pa: pa.kp.publicKey, pb: pb.kp.publicKey };
  }
  async function relay1Market(o: { fundingCfg: bigint; mult: bigint; minFundDt?: bigint; alpha?: bigint; srcPrice?: bigint; oracleAuthOverride?: PublicKey; maxStaleness?: bigint }) {
    const cfg = await newProgAcct(RP, RELAY_CFG_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), srcK = await newSource();
    const [pda, bump] = deriveRelayPda(RP, cfg.kp.publicKey);
    await writeSource(srcK.publicKey, o.srcPrice ?? 100_000_000n);
    const cm = createMarket(P, { dex: DEX, market: mkt.kp.publicKey, mint: MINT, oracleAuth: o.oracleAuthOverride ?? pda, params: { ...MARKET_PARAMS, maxStaleness: o.maxStaleness ?? 600n, fundingCfg: o.fundingCfg, tradeFeeBps: 2n, rewardRecipient: stranger.publicKey } });
    const ini = initRelay(RP, { cfg: cfg.kp.publicKey, percolator: P, source: srcK.publicKey, guardian: guardian.publicKey, feedOrMarket: mkt.kp.publicKey,
      params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: SRC_AGE, maxConfBps: 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: o.alpha ?? 0n, ewmaMaxDevBps: 500n, multBps: o.mult, minFundDt: o.minFundDt ?? 0n } });
    return { cfg, mkt, srcK, pda, bump, ixs: [cfg.ix, mkt.ix, cm, ini], signers: [cfg.kp, mkt.kp], CFG: cfg.kp.publicKey, MKT: mkt.kp.publicKey };
  }
  const crankR = (m: { CFG: PublicKey; MKT: PublicKey; srcK: Keypair; pda: PublicKey }) => crank(RP, { cfg: m.CFG, market: m.MKT, source: m.srcK.publicKey, relayPda: m.pda, percolator: P });
  const fundNet = async (mkt: PublicKey, initPrice = 100_000_000n) => oracleFundingNetE6(parseMarket(await acct(mkt)), initPrice);
  const SEND_FUND_Q = 10_000_000n;

  /** one funding scenario: empty-market crank, open at exec = mark*(1+execBps/1e4), wait, crank (price unchanged), compare with the formula and Core's K-index */
  async function scenario(id: string, o: { fundingCfg: bigint; mult: bigint; execBps: bigint; qty?: bigint; waitSlots?: bigint; expectSign: number | "zero"; note: string }) {
    const m = await relay1Market({ fundingCfg: o.fundingCfg, mult: o.mult });
    await send(m.ixs, m.signers);
    const c0 = parseRelayCfg(await acct(m.CFG)), mk0 = parseMarket(await acct(m.MKT));
    check(`${id}.init-mode1`, c0.mode === 1 && c0.market.equals(m.MKT) && c0.marketId === mk0.marketId && mk0.oracleAuth.equals(m.pda) && c0.pdaBump === m.bump && c0.multBps === o.mult,
      `relay cfg ${m.CFG.toBase58().slice(0, 8)}… mode 1 bound to market ${m.MKT.toBase58().slice(0, 8)}… (id ${mk0.marketId}); market.oracleAuth == PDA["frly", cfg] ${m.pda.toBase58().slice(0, 8)}…`);
    // FR-Z1: empty market: crank lands with (fundSign, fundE6) = (0, 0)
    await send([crankR(m)], []);
    const z = parseRelayCfg(await acct(m.CFG)), zm = parseMarket(await acct(m.MKT));
    check(`${id}.Z1-empty-no-funding`, z.crankCount === 1n && z.cumFundE6 === 0n && zm.lastOracleSlot > mk0.lastOracleSlot, `empty market crank landed, cumFundE6 ${z.cumFundE6} (Core would reject any funding here: SimpleOps.lean:209-212)`);
    const pr = await newPair(), Q = o.qty ?? SEND_FUND_Q;
    const execP = (100_000_000n * (10_000n + o.execBps)) / 10_000n;
    // 4 equal fills at exec != mark: Core's premiumEwma moves by min(qty/oiAfter, 25%) of the (clamped) exec-vs-mark gap per fill, only on fee-charging opens (Kernels.lean:995-1003)
    for (let i = 0; i < 4; i++) await send([crankR(m), trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: Q / 4n, execPrice: execP })], [pr.a, pr.b]).catch(async () => { await sleep(600); await send([crankR(m), trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: Q / 4n, execPrice: execP })], [pr.a, pr.b]); });
    const m1 = await acct(m.MKT), mk1 = parseMarket(m1);
    check(`${id}.premium-built`, mk1.oiLong === Q && (o.expectSign === "zero" || (o.expectSign === 0 ? premOf(m1) > PREM_ZERO : premOf(m1) < PREM_ZERO)), `open ${Q} at exec ${execP} vs mark ${mk1.markPrice}: Core premiumEwma ${premOf(m1) - PREM_ZERO} (E6, 100 = 1 bps)`);
    await waitUntilSlot((await slotNow()) + (o.waitSlots ?? 40n));
    const eq0 = await settledEq(m.MKT, pr), F0 = await fundNet(m.MKT), cfgB = parseRelayCfg(await acct(m.CFG));
    const pre = await acct(m.MKT), pm = parseMarket(pre);
    await send([crankR(m)], []);
    const post = parseMarket(await acct(m.MKT)), cfgA = parseRelayCfg(await acct(m.CFG)), F1 = await fundNet(m.MKT);
    const dt = post.lastOracleSlot - pm.lastOracleSlot;
    const [wantSign, wantF, rate] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: o.fundingCfg, mult: o.mult, dt, maxMove: pm.maxMoveBps, diff: post.markPrice - pm.markPrice, empty: false });
    const sent = cfgA.cumFundE6 - cfgB.cumFundE6, eq1 = await settledEq(m.MKT, pr);
    check(`${id}.M1-size-exact`, sent === wantF && post.markPrice === pm.markPrice, `dt ${dt} slots: relay sent fundE6 ${sent} == formula ${wantF} (rate ${rate} E6/8h from premium ${premOf(pre) - PREM_ZERO}, mult ${o.mult}); price unchanged ${post.markPrice}`);
    const dF = F1! - F0!;
    if (o.expectSign === "zero") {
      check(`${id}.D1-no-funding`, sent === 0n && dF === 0n && eq1.l === eq0.l && eq1.s === eq0.s, `fundE6 0; Core net funding unchanged (${F0} -> ${F1}); long/short equity unchanged`);
    } else {
      const want = wantSign === 0 ? -wantF : wantF;
      const longDelta = eq1.l - eq0.l, shortDelta = eq1.s - eq0.s, atoms = (Q * wantF) / 1_000_000n;
      const near = (x: bigint, y: bigint) => x >= y - 2n && x <= y + 2n;
      const signOk = o.expectSign === wantSign && sent > 0n;
      check(`${id}.S-sign-and-money`, signOk && dF === want && (wantSign === 0 ? near(longDelta, -atoms) && near(shortDelta, atoms) : near(longDelta, atoms) && near(shortDelta, -atoms)),
        `${wantSign === 0 ? "longs pay" : "shorts pay"}: Core K-index net funding ${F0} -> ${F1} (Δ ${dF}, want ${want}); long equity ${longDelta >= 0n ? "+" : ""}${longDelta}, short equity ${shortDelta >= 0n ? "+" : ""}${shortDelta} (qty ${Q}: want ∓${atoms} = qty·fundE6/1e6)`);
      check(`${id}.conserved-between-sides`, longDelta + shortDelta >= -2n && longDelta + shortDelta <= 2n, `long Δ + short Δ = ${longDelta + shortDelta} (ADL/rounding dust ≤ 2 atoms); funding moved money, did not create it`);
    }
    await conservation(`${id}.conservation`);
    return { ...m, rate, sent };
  }
  const FC = packFund(100n, 0n, 100n);           // deadband 1 bps, base 0, cap 1%/8h, no decay
  await scenario("FR-S1", { fundingCfg: FC, mult: 10_000n, execBps: 4n, expectSign: 0, note: "mark above index" });
  await scenario("FR-S2", { fundingCfg: FC, mult: 10_000n, execBps: -4n, expectSign: 1, note: "mark below index" });
  await scenario("FR-D1", { fundingCfg: packFund(500n, 0n, 100n), mult: 10_000n, execBps: 1n, expectSign: "zero", note: "|premium| <= deadband" });
  // FR-B1: base interest with zero premium (exec == mark): longs pay `base`
  {
    const m = await relay1Market({ fundingCfg: packFund(0n, 50n, 100n), mult: 10_000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair();
    await send([crankR(m), trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]);
    await waitUntilSlot((await slotNow()) + 40n);
    const pre = await acct(m.MKT), pm = parseMarket(pre), F0 = await fundNet(m.MKT), cB = parseRelayCfg(await acct(m.CFG));
    await send([crankR(m)], []);
    const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG)), F1 = await fundNet(m.MKT), dt = post.lastOracleSlot - pm.lastOracleSlot;
    const [ws, wf] = expectFund({ oldP: pm.markPrice, prem: premOf(pre), fundingCfg: packFund(0n, 50n, 100n), mult: 10_000n, dt, maxMove: pm.maxMoveBps, diff: 0n, empty: false });
    check("FR-B1.base-interest", wf > 0n && ws === 0 && cA.cumFundE6 - cB.cumFundE6 === wf && F1! - F0! === -wf, `premium 0, baseIntE6 50: dt ${dt}, fundE6 ${cA.cumFundE6 - cB.cumFundE6} == formula ${wf}; longs paid (net funding Δ ${F1! - F0!})`);
    // FR-H1: halt blocks Crank for the oracleAuth class; Core's mark ages; unhalt resumes
    await send([setHalt(RP, { cfg: m.CFG, guardian: guardian.publicKey, halt: true })], [guardian]);
    await expectFail("FR-H1.crank-halted", [crankR(m)], [], RERR.halted, "Crank while halted: no CPI, Core's mark is not touched");
    check("FR-H1.core-untouched", parseMarket(await acct(m.MKT)).lastOracleSlot === post.lastOracleSlot, `lastOracleSlot still ${post.lastOracleSlot}`);
    await send([setHalt(RP, { cfg: m.CFG, guardian: guardian.publicKey, halt: false })], [guardian]);
    await send([crankR(m)], []);
    check("FR-H1.unhalt-resumes", parseMarket(await acct(m.MKT)).lastOracleSlot > post.lastOracleSlot, "after unhalt Crank lands again");
    // RED rows on this mode-1 relay
    await expectFail("FR-R1.push-on-mode1", [push(RP, { cfg: m.CFG, feed: FEED, source: m.srcK.publicKey })], [], RERR.wrongMode, "Push (mode-0 op) on a mode-1 cfg");
    await expectFail("FR-R2.crank-on-mode0", [crank(RP, { cfg: CFG, market: MKT, source: src.publicKey, relayPda: m.pda, percolator: P })], [], RERR.wrongMode, "Crank on a mode-0 cfg");
    { const bad = deriveRelayPda(RP, Keypair.generate().publicKey)[0];
      await expectFail("FR-R3.wrong-relay-pda", [crank(RP, { cfg: m.CFG, market: m.MKT, source: m.srcK.publicKey, relayPda: bad, percolator: P })], [], RERR.badPda, "Crank with a PDA derived from another cfg"); }
    await expectFail("FR-R4.wrong-market", [crank(RP, { cfg: m.CFG, market: MKT2, source: m.srcK.publicKey, relayPda: m.pda, percolator: P })], [], RERR.marketMismatch, "Crank pointed at another market");
    await expectFail("FR-R5.non-guardian-halt-mode1", [setHalt(RP, { cfg: m.CFG, guardian: stranger.publicKey, halt: true })], [stranger], RERR.notGuardian, "stranger halts the mode-1 relay");
  }
  // FR-I1: InitRelay mode 1 refuses a market whose oracleAuth is not this relay's PDA
  {
    const m = await relay1Market({ fundingCfg: FC, mult: 10_000n, oracleAuthOverride: stranger.publicKey });
    await expectFail("FR-I1.market-not-bound-to-pda", m.ixs, m.signers, RERR.badPda, "market.oracleAuth is a foreign key, not PDA[\"frly\", cfg]");
  }
  // FR-C1: premium saturates the cap (huge multiplier): rate == maxFund8hBps*100; amount == formula == Core's maxFundDelta, accepted
  {
    const cap1 = packFund(0n, 0n, 1n);
    const m = await scenario("FR-C1", { fundingCfg: cap1, mult: 1_000_000n, execBps: 4n, expectSign: 0, note: "cap" });
    check("FR-C1.cap-binds", m.rate === 100n && m.sent > 0n, `premium x100 saturates the rate at maxFund8hBps 1 -> ${m.rate} E6/8h (F4); sent ${m.sent} atoms/unit; Core accepted it (relay never exceeds fundCap, F1)`);
  }
  // FR-C2: price move uses the whole move budget: funding is starved to 0 (lost, not deferred), the crank still lands
  {
    const m = await relay1Market({ fundingCfg: packFund(0n, 0n, 100n), mult: 10_000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const pr = await newPair();
    await send([crankR(m), trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q, execPrice: 100_040_000n })], [pr.a, pr.b]);
    await waitUntilSlot((await slotNow()) + 12n);
    await writeSource(m.srcK.publicKey, 101_000_000n); // +100 bps: far beyond the 5 bps clamp
    const pm = parseMarket(await acct(m.MKT)), cB = parseRelayCfg(await acct(m.CFG));
    await send([crankR(m)], []);
    const post = parseMarket(await acct(m.MKT)), cA = parseRelayCfg(await acct(m.CFG));
    const maxA = (pm.markPrice * 5n) / 10_000n;
    const [, unstarved] = expectFund({ oldP: pm.markPrice, prem: premOf(await acct(m.MKT)), fundingCfg: packFund(0n, 0n, 100n), mult: 10_000n, dt: post.lastOracleSlot - pm.lastOracleSlot, maxMove: pm.maxMoveBps, diff: 0n, empty: false });
    check("FR-C2.funding-was-due", unstarved > 0n, `without the price move the formula would have sent fundE6 ${unstarved} (so the 0 above is the budget, not a zero rate)`);
    check("FR-C2.budget-starved", post.markPrice - pm.markPrice === maxA && cA.cumFundE6 === cB.cumFundE6 && cA.crankCount === cB.crankCount + 1n,
      `source +100 bps: mark ${pm.markPrice} -> ${post.markPrice} (full clamp ${maxA}); fundE6 sent ${cA.cumFundE6 - cB.cumFundE6} (no budget left, Crank did not revert)`);
    // FR-U1: min dt between price-unchanged cranks (default birth param 10 slots) -- fresh relay with minFundDt 10
    const m2 = await relay1Market({ fundingCfg: FC, mult: 10_000n, minFundDt: 400n, srcPrice: 100_040_000n });
    await send(m2.ixs, m2.signers); await send([crankR(m2)], []); // first crank moves the price (empty-market snap), so it is allowed
    await expectFail("FR-U1.too-soon", [crankR(m2)], [], RERR.tooSoon, "price-unchanged Crank 1-2 slots after the last update with minFundDt 400 (funding would round to 0 and be lost)");
  }
  // FR-U1m: under-collection (spec "Price-move budget interaction"): base interest 1 bps/8h, price unchanged. A crank every slot floors
  // fundE6 to 0 each time (oldP*rate*1/7.2e10 < 1); one chunked crank over the same slots collects the floor of the sum.
  {
    const mk = async () => { const m = await relay1Market({ fundingCfg: packFund(0n, 100n, 100n), mult: 10_000n }); await send(m.ixs, m.signers); await send([crankR(m)], []);
      const pr = await newPair(); await send([crankR(m), trade(P, { dex: DEX, market: m.MKT, longPortfolio: pr.pa, longOwner: pr.a.publicKey, shortPortfolio: pr.pb, shortOwner: pr.b.publicKey, mode: TRADE_MODE.OPEN, qty: SEND_FUND_Q })], [pr.a, pr.b]); return m; };
    const A = await mk(); const aStart = parseMarket(await acct(A.MKT)).lastOracleSlot;
    for (let i = 0; i < 12; i++) { await waitUntilSlot(parseMarket(await acct(A.MKT)).lastOracleSlot + 1n); await send([crankR(A)], []); }
    const aEnd = parseMarket(await acct(A.MKT)).lastOracleSlot, paidA = parseRelayCfg(await acct(A.CFG)).cumFundE6, span = aEnd - aStart;
    const B = await mk(); const bStart = parseMarket(await acct(B.MKT)).lastOracleSlot;
    await waitUntilSlot(bStart + span); await send([crankR(B)], []);
    const bEnd = parseMarket(await acct(B.MKT)).lastOracleSlot, paidB = parseRelayCfg(await acct(B.CFG)).cumFundE6, spanB = bEnd - bStart;
    const idealA = Number(100_000_000n * 100n * span) / 72_000 / 1e6, idealB = Number(100_000_000n * 100n * spanB) / 72_000 / 1e6;
    check("FR-U1m.per-slot-cranks-under-collect", paidA <= BigInt(Math.floor(idealA)) && Number(paidA) < idealA, `${span} slots of 1-slot cranks at 100 E6/8h: collected ${paidA} atoms/unit vs ideal ${idealA.toFixed(2)} (each crank floors to 0)`);
    check("FR-U1m.chunked-collects-floor-of-sum", paidB >= paidA && Number(paidB) <= idealB && paidB === BigInt(Math.floor(idealB + 1e-9)), `one crank after ${spanB} slots: collected ${paidB} vs ideal ${idealB.toFixed(2)}; chunked >= per-slot (floor of the sum >= sum of floors)`);
  }
  // FR-E1: Toly's EWMA in mode 1 (alpha 50%, maxDev 5%): a spike source moves the target by half, then Core's clamp bounds the step
  {
    const m = await relay1Market({ fundingCfg: FC, mult: 10_000n, alpha: 5000n });
    await send(m.ixs, m.signers); await send([crankR(m)], []);
    const e0 = parseRelayCfg(await acct(m.CFG)).ewmaPrice;
    await writeSource(m.srcK.publicKey, 104_000_000n); await sleep(450);
    await send([crankR(m)], []);
    const e1 = parseRelayCfg(await acct(m.CFG)).ewmaPrice, mk = parseMarket(await acct(m.MKT));
    check("FR-E1.ewma-smooths-source", e0 === 100_000_000n && e1 === 102_000_000n && mk.markPrice === 102_000_000n, `source 104.00 -> EWMA ${e0} -> ${e1} (50% of the gap, Toly's ewmaBlendU64); empty market: Core snaps the mark to ${mk.markPrice}`);
    await writeSource(m.srcK.publicKey, 130_000_000n); await sleep(450);
    await send([crankR(m)], []);
    const e2 = parseRelayCfg(await acct(m.CFG)).ewmaPrice;
    check("FR-E1.outlier-clamp", e2 === 104_550_000n, `source 130.00 (+27%): spike clamped by ewmaMaxDevBps 500 around the EWMA (102 -> 107.10), then blended 50%: EWMA ${e2} (want 104550000)`);
  }

  const failed = rows.filter((x) => !x.ok).length;
  const res = { relay: RP.toBase58(), cfg: CFG.toBase58(), feed: FEED.toBase58(), market: MKT.toBase58(), market2: MKT2.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nFEEDRELAY E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nFEEDRELAY E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
