/**
 * Council lean-launcher-r4 finding rows (launcher v8 fixes), on REAL Pyth devnet push feeds, runnable on the r4-reviewed v7 ELF
 * (25030cc4, LAUNCHER_V=7: expected RED on the finding rows) and on v8 (default: GREEN). Every row asserts the SAFE behaviour.
 * Feeds (FEED_SRC=devnet, default): the Pyth sponsored shard-0 push feeds SOL/USD and ETH/USD. Their bytes are fetched live from devnet
 * (DEVNET_RPC, default api.devnet.solana.com) and written to the SAME address with the SAME owner (the Pyth receiver) on this simnet; the
 * cfg pins the real push program id. Every Pyth-signed field (feed id, price, conf, expo, publish time, verification level) is the real
 * one; only `posted_slot` is rebased to the simnet slot (simnet slots differ from devnet). Each refresh re-fetches. FEED_SRC=mock (the
 * fallback) writes mock bytes at the same real addresses instead. Rows:
 *   P  (r4 #2 + Upstream LOW): the real push PDA registers; a keypair copy of it does not; Chainlink / Switchboard are not registrable.
 *   A / R / V (r4 #1, veto; seat rows A1, A2, R1, V3): a market whose mark is not the registered feed's price cannot become verified,
 *        whether OI holds the creator's price (A1, A2, R1) or the market is empty (V3); M0-M2 are the positive controls and the band edge.
 *   E  (r4 #1 + #4): a creator-seeded EWMA cannot stand; an EWMA market re-activates after Unverify + RefreshFeed.
 *   RF (r4 #4): RefreshFeed (op 8) is protocolOwner-only, re-checks the account and revives a retired entry.
 *   C  (r4 #3, #5): client isOurMarket: never ours unless verified, and not ours once a leg's entry is retired (before Unverify).
 *   LS (r4 #5): a vault with under LP_MIN_LIVE_SHARES live shares cannot be bound, and a bound vault that drops below it gets no drip.
 * FEED_SRC=live: run ON devnet (SOLANA_RPC_URL = devnet): the feeds are read as Pyth last pushed them (waiting for a push <= 20 s old),
 *   nothing is written; the cheatcode rows (P2, P3, P4, W1) are skipped and printed SKIP; M1/M2 use 25 / 80 bps (live drift).
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON) + LAUNCHER_V=7|8|9 (default 9), FEED_SRC, DEVNET_RPC.
 * v9: EWMA rows use v9-canonical terms (alpha 5000 / maxDev 100 at maxMoveBps 50) and isOurMarket gets the market account data.
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, initPortfolio, depositCollateral, trade, deriveOracleAuth, adapterInit, adapterCrank } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { pvInitVault, pvDeposit, pvWithdraw, parsePvVault, parsePvReceipt, deriveVaultAuthority, PV_VAULT_SIZE, PV_RECEIPT_SIZE, PV_PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/percolator-vault.js";
import { deriveInsPool, insInitPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import {
  LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, LERR, deriveSplitPda, initLauncher, launchMarket, distribute, activate, bindVault, unverify, retireFeed,
  parseMarketRecord, parseFeedRegistry, LaunchParams, FEED_REGISTRY_SIZE, derivePushFeed, registerFeed, refreshFeed, PYTH_PUSH_PROGRAM, PYTH_RECEIVER, PYTH_DEVNET_FEEDS,
} from "../client/launcher.js";
import * as clientV9 from "../client/launcher.js";
import * as clientV8 from "./legacy/launcher-client-v8.js";
import * as clientV7 from "./legacy/launcher-client-v7.js";
import * as clientR11 from "./legacy/launcher-client-r11.js"; // r12: F12_REVIEWED=1 runs the r12-reviewed pair (7be44d61 + its client)
import { oracleLegKeys } from "../client/launcher.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

const LV = process.env.LAUNCHER_V === "7" ? 7 : process.env.LAUNCHER_V === "8" ? 8 : 9;
const CL: any = process.env.F12_REVIEWED === "1" ? clientR11 : LV === 9 ? clientV9 : LV === 8 ? clientV8 : clientV7; // the client reviewed with each ELF (isOurMarket rows)
/** v9 (council r5 #3): EWMA rows use terms v9 accepts (alpha >= 5000, alpha * maxDev >= maxMoveBps * 1e4); v7/v8 keep the r4 terms */
const EW = LV === 9 ? { alpha: 5_000n, maxDev: 100n } : { alpha: 500n, maxDev: 100n };
const FEED_SRC = process.env.FEED_SRC === "mock" ? "mock" : process.env.FEED_SRC === "live" ? "live" : "devnet";
const DEVNET = process.env.DEVNET_RPC ?? "https://api.devnet.solana.com";
const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const dconn = new Connection(DEVNET, "confirmed");
const DEVNET_HOST = (() => { try { return new URL(DEVNET).host; } catch { return "devnet"; } })(); // never print a keyed RPC url
/** devnet reads retried with backoff (public devnet RPCs rate-limit concurrent runs with 429) */
async function devnetAccount(k: PublicKey) {
  for (let i = 0; ; i++) { try { const ai = await dconn.getAccountInfo(k, "confirmed"); if (ai) return ai; throw new Error(`devnet account ${k.toBase58()} missing`); }
    catch (e: any) { if (i >= 12) throw e; await new Promise((r) => setTimeout(r, 1000 * Math.min(2 ** i, 20) + Math.floor(Math.random() * 1000))); } }
}
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault), OAM = new PublicKey(mani.oracleAmmMatcher);
const BUF_COOLDOWN = 0n, BUF_DELAY = 300n;
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const feedsOfCfg = async (cfgKey: PublicKey): Promise<Buffer[] | undefined> => { const d = await acct(cfgKey); return d && d.length > 192 ? Promise.all(oracleLegKeys(0, d).map((k) => acct(k))) : undefined; }; // v10 r7: live leg accounts for isOurMarket
const feedInfoOf = async (cfgKey: PublicKey): Promise<{ feedAccounts?: { key: PublicKey; owner: PublicKey; data: Buffer }[]; curTs?: bigint }> => { // v10 r8: legs as the chain reads them + cluster time
  const d = await acct(cfgKey); if (!d || d.length <= 192) return {}; const keys = oracleLegKeys(0, d); const infos = await Promise.all(keys.map((k) => conn.getAccountInfo(k, "confirmed")));
  const c = (await conn.getAccountInfo(new PublicKey("SysvarC1ock11111111111111111111111111111111"), "confirmed"))!.data as Buffer;
  return { feedAccounts: infos.map((i, j) => ({ key: keys[j], owner: i!.owner, data: i!.data as Buffer })), curTs: c.readBigInt64LE(32) }; };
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

/** PriceUpdateV2 price in E6 (i64 price @73, i32 expo @89), as Toly's parser scales it (floor) */
function pythE6(b: Buffer): bigint {
  const price = b.readBigInt64LE(73), expo = b.readInt32LE(89);
  return expo < 0 ? (price * 1_000_000n) / 10n ** BigInt(-expo) : price * 1_000_000n * 10n ** BigInt(expo);
}

const REBASED: Record<string, number> = { SOL: 0, ETH: 0 };
type Feed = { sym: "SOL" | "ETH"; key: PublicKey; bump: number; feedId: Buffer; last?: Buffer };
/** fetch the live devnet account and write it at the same address on the simnet (posted_slot rebased); mock fallback keeps the address */
async function refresh(f: Feed): Promise<bigint> {
  const { slot, ts } = await clockNow();
  let b: Buffer;
  if (FEED_SRC === "live") { // on devnet itself: the account as Pyth last pushed it (no write); wait for a push <= 20 s old (maxFeedAge 60 s)
    for (let i = 0; ; i++) { const ai = await conn.getAccountInfo(f.key, "confirmed"); b = Buffer.from(ai!.data);
      if (!ai!.owner.equals(PYTH_RECEIVER)) throw new Error(`${f.sym} feed not receiver-owned on this cluster`);
      const now = BigInt(Math.floor(Date.now() / 1000)); if (now - b.readBigInt64LE(93) <= 20n || i >= 90) break; await new Promise((r) => setTimeout(r, 2000)); }
    f.last = b; return pythE6(b);
  }
  if (FEED_SRC === "devnet") {
    const ai = await devnetAccount(f.key);
    if (!ai || !ai.owner.equals(PYTH_RECEIVER)) throw new Error(`devnet ${f.sym} push feed ${f.key.toBase58()} missing or not receiver-owned`);
    b = Buffer.from(ai.data); b.writeBigUInt64LE(slot - 1n, 125);
    // a sponsored feed is pushed on deviation or heartbeat, so a flat market can leave it minutes old; keep the real price / conf /
    // feed id / verification level and move only publish_time to the simnet clock when it is older than 30 s (counted in REBASED)
    if (ts - b.readBigInt64LE(93) > 30n) { b.writeBigInt64LE(ts - 1n, 93); b.writeBigInt64LE(ts - 1n, 101); REBASED[f.sym]++; }
  } else {
    const px = f.last ? pythE6(f.last) : (f.sym === "SOL" ? 55_000_000n : 1_400_000_000n);
    b = mockPythBytes({ authority: f.key, feedId: f.feedId.toString("hex"), priceE6: px, confE6: (px * 4n) / 10_000n, publishTime: ts, postedSlot: slot - 1n });
  }
  f.last = b; await setRawAccount(f.key, PYTH_RECEIVER, b); return pythE6(b);
}

async function main() {
  console.log(`launcher r4 findings e2e (launcher v${LV}, feeds ${FEED_SRC}${FEED_SRC === "devnet" ? " " + DEVNET_HOST : ""}): RPC ${(() => { try { return new URL(RPC).host; } catch { return "?"; } })()} core ${P.toBase58()} launcher ${LP.toBase58()}`);
  const protocolOwner = Keypair.generate(), creator = Keypair.generate(), stranger = Keypair.generate();
  for (const k of [protocolOwner, creator, stranger]) await fund(k.publicKey);
  const PROTOCOL_BPS = 2000n, BUFFER_BPS = 1200n, LP_BPS = 3200n, MIN_FEE = 5n, LP_LOCKUP = 150n, LP_DRIP = 1200n;
  const FAKE_STORE = Keypair.generate().publicKey, FAKE_SB = Keypair.generate().publicKey;
  const SOL: Feed = { sym: "SOL", key: new PublicKey(PYTH_DEVNET_FEEDS.SOL.pda), bump: PYTH_DEVNET_FEEDS.SOL.bump, feedId: Buffer.from(PYTH_DEVNET_FEEDS.SOL.feedId, "hex") };
  const ETH: Feed = { sym: "ETH", key: new PublicKey(PYTH_DEVNET_FEEDS.ETH.pda), bump: PYTH_DEVNET_FEEDS.ETH.bump, feedId: Buffer.from(PYTH_DEVNET_FEEDS.ETH.feedId, "hex") };

  // ---------------- P0: the devnet accounts are the real Pyth push feeds (address = push PDA [0, feed id], receiver-owned, Full, live)
  for (const f of [SOL, ETH]) {
    const [pda, bump] = derivePushFeed(PYTH_PUSH_PROGRAM, 0, f.feedId);
    let live = "mock fallback";
    if (FEED_SRC !== "mock") { const ai = await devnetAccount(f.key); const d = ai!.data as Buffer; const now = BigInt(Math.floor(Date.now() / 1000));
      const age = now - d.readBigInt64LE(93);
      live = `devnet owner ${ai!.owner.toBase58().slice(0, 8)}…, ver ${d[40]}, feed id ${d.subarray(41, 73).equals(f.feedId) ? "==" : "!="}, publish age ${age} s, price ${pythE6(d)} E6`;
      check(`P0.devnet-${f.sym}-push-feed`, pda.equals(f.key) && bump === f.bump && ai!.owner.equals(PYTH_RECEIVER) && d[40] === 1 && d.subarray(41, 73).equals(f.feedId) && age <= 3600n,
        `${f.sym}/USD ${f.key.toBase58()} = push PDA [0, feed id] under ${PYTH_PUSH_PROGRAM.toBase58().slice(0, 8)}… (bump ${bump}); ${live}`); }
    else check(`P0.devnet-${f.sym}-push-feed`, pda.equals(f.key), `${f.sym}/USD address = push PDA (${live})`);
    await refresh(f);
  }

  // ---------------- cfg: allowlist [Pyth receiver (real id), Chainlink store (stand-in), Switchboard (stand-in)], real push program pinned
  const cfg = await newProgAcct(LP, LAUNCHER_CFG_SIZE_V7), reg = await newProgAcct(LP, FEED_REGISTRY_SIZE);
  const REG = reg.kp.publicKey, CFG = cfg.kp.publicKey;
  await send([cfg.ix, reg.ix, initLauncher(LP, { cfg: CFG, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: PROTOCOL_BPS, bufferBps: BUFFER_BPS, lpBps: LP_BPS, minTradeFeeBps: MIN_FEE, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY, feedOwners: [PYTH_RECEIVER, FAKE_STORE, FAKE_SB],
    authority: funder.publicKey, minLpLockup: LP_LOCKUP, lpDripSlots: LP_DRIP, registry: REG, pythPushProg: PYTH_PUSH_PROGRAM })], [cfg.kp, reg.kp]);
  const regIx = (feed: PublicKey, feedType: number, bump = 0) => registerFeed(LP, { cfg: CFG, registry: REG, protocolOwner: protocolOwner.publicKey, feed, feedType, shard: 0, bump });
  { const e = await trySend([regIx(SOL.key, 1, SOL.bump), regIx(ETH.key, 1, ETH.bump)], [protocolOwner]); const g = parseFeedRegistry(await acct(REG));
    check("P1.real-push-feeds-register", e === null && g.count === 2 && g.entries[0].feed.equals(SOL.key) && g.entries[0].owner.equals(PYTH_RECEIVER) && g.entries[1].feed.equals(ETH.key),
      e ? `RegisterFeed refused: ${e}` : `entry 0 = SOL/USD push PDA, entry 1 = ETH/USD push PDA, owner = Pyth receiver, push program = ${PYTH_PUSH_PROGRAM.toBase58().slice(0, 8)}…`); }
  const LIVE = FEED_SRC === "live"; const skip = (id: string) => console.log(`SKIP ${id}: needs the simnet account cheatcode (FEED_SRC=live)`);
  if (LIVE) skip("P2.keypair-copy-not-registrable"); else { const K = Keypair.generate().publicKey; await setRawAccount(K, PYTH_RECEIVER, SOL.last!);
    await expectFail("P2.keypair-copy-not-registrable", [regIx(K, 1, 255)], [protocolOwner], LERR.notPushFeed, "a receiver-owned keypair account holding the same real SOL/USD PriceUpdateV2 bytes (control)"); }
  const clBytes = (owner: PublicKey, writer: PublicKey) => { const d = Buffer.alloc(248); d.writeBigUInt64LE(0x754981804245b360n, 0); d[8] = 2; owner.toBuffer().copy(d, 10); writer.toBuffer().copy(d, 74); d[138] = 8; return d; };
  const sbBytes = (authority: PublicKey) => { const d = Buffer.alloc(2392); d.writeBigUInt64LE(0x28dbd70ac46c1bc4n, 0); authority.toBuffer().copy(d, 2056); return d; };
  if (LIVE) { skip("P3.chainlink-not-registrable"); skip("P4.switchboard-not-registrable"); } else { const C = Keypair.generate().publicKey, S = Keypair.generate().publicKey;
    await setRawAccount(C, FAKE_STORE, clBytes(protocolOwner.publicKey, protocolOwner.publicKey)); await setRawAccount(S, FAKE_SB, sbBytes(protocolOwner.publicKey));
    await expectFail("P3.chainlink-not-registrable", [regIx(C, 2)], [protocolOwner], LERR.notPinnable, "Chainlink store feed: its price is controlled by the store owner (transferable, no feed byte changes) and a swappable writer");
    await expectFail("P4.switchboard-not-registrable", [regIx(S, 3)], [protocolOwner], LERR.notPinnable, "Switchboard pull feed: queue / variance / sample config not pinned by the snapshot"); }

  // ---------------- markets on the registered SOL feed
  const base: LaunchParams = { initPrice: 1n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 1n, maxStaleness: 1500n, minMm: 1000n };
  const withPrice = (p: LaunchParams, initPrice: bigint): LaunchParams => ({ ...p, initPrice, maxOi: 10n ** 18n / initPrice });
  const mkLaunch = async (p: LaunchParams) => {
    const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [splitPda, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
    const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
    await send([rec.ix, mkt.ix, launchMarket(LP, { cfg: CFG, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda, bump, bufBump, params: { ...p, bufferAuth: bufPool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
    return { REC: rec.kp.publicKey, MKT: mkt.kp.publicKey, adp, split: splitPda, bufPool };
  };
  type Mk = Awaited<ReturnType<typeof mkLaunch>>;
  type Ewma = { alpha: bigint; maxDev: bigint; init: bigint };
  const setupOracle = async (T: Mk, ewma?: Ewma) => {
    const ix = adapterInit(OA, { cfg: T.adp.publicKey, payer: funder.publicKey, percolator: P, market: T.MKT, feed: SOL.key, feedType: 1, maxFeedAge: 60n, maxConfBps: 50n, fundingBpsPerStep: 0n, feedId: SOL.feedId });
    if (ewma) { const d = Buffer.alloc(117); ix.data.copy(d, 0, 0, Math.min(ix.data.length, 92)); d.writeUInt8(0, 92); d.writeBigUInt64LE(ewma.alpha, 93); d.writeBigUInt64LE(ewma.maxDev, 101); d.writeBigUInt64LE(ewma.init, 109); ix.data = d; }
    await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: T.adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }), ix,
      insInitPool(IM, { payer: funder.publicKey, market: T.MKT, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: BUF_COOLDOWN, withdrawDelaySlots: BUF_DELAY, poolKind: 1 })], [T.adp]);
  };
  const crankIx = (T: Mk) => adapterCrank(OA, { cfg: T.adp.publicKey, market: T.MKT, feed: SOL.key, percolator: P });
  const actIx = (T: Mk) => activate(LP, { cfg: CFG, record: T.REC, market: T.MKT, adapterCfg: T.adp.publicKey, bufPool: T.bufPool, registry: REG, legs: [{ feed: SOL.key, idx: 0 }] });
  const uvIx = (T: Mk) => unverify(LP, { cfg: CFG, record: T.REC, oracleCfg: T.adp.publicKey, registry: REG, legs: [{ feed: SOL.key, idx: 0 }] });
  const verifiedOf = async (T: Mk) => parseMarketRecord(await acct(T.REC)).verified;
  const alice = Keypair.generate(), bob = Keypair.generate(), dave = Keypair.generate();
  const [aliceTok, bobTok, daveTok] = [await tokFor(alice.publicKey), await tokFor(bob.publicKey), await tokFor(dave.publicKey)];
  for (const t of [aliceTok, bobTok, daveTok]) await mintTo(conn, funder, MINT, t, funder, 40_000_000_000n, [], { commitment: "confirmed" });
  const pfl2 = async (amt = 2_000_000_000n) => { const pA = await newProgAcct(P, PORTFOLIO_SIZE), pB = await newProgAcct(P, PORTFOLIO_SIZE);
    await send([pA.ix, initPortfolio(P, { dex: DEX, portfolio: pA.kp.publicKey, owner: alice.publicKey }), pB.ix, initPortfolio(P, { dex: DEX, portfolio: pB.kp.publicKey, owner: bob.publicKey }),
      depositCollateral(P, V, { portfolio: pA.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: amt }), depositCollateral(P, V, { portfolio: pB.kp.publicKey, depositor: bob.publicKey, sourceToken: bobTok, amount: amt })], [pA.kp, alice, pB.kp, bob]);
    return [pA.kp.publicKey, pB.kp.publicKey]; };
  const [pA, pB] = await pfl2();
  /** the creator's two wallets (alice long / bob short) open ~$1,000 of OI at the current mark */
  /** (fresh portfolios per market: Core refuses a trade while another leg of the portfolio is stale, 122) */
  const selfTrade = async (T: Mk) => { const m = parseMarket(await acct(T.MKT)); const qty = 10n ** 15n / m.markPrice; const [sA, sB] = await pfl2(500_000_000n);
    return trySend([trade(P, { dex: DEX, market: T.MKT, longPortfolio: sA, longOwner: alice.publicKey, shortPortfolio: sB, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty })], [alice, bob]); };
  const offBps = (mark: bigint, px: bigint) => ((mark > px ? mark - px : px - mark) * 10_000n) / px;

  // ---------------- A1 / A2 / R1 (r4 #1 veto, seat rows): creator initPrice off the feed + OI before the first crank, then Activate
  for (const [id, mult, move, im, mm] of [["A1.mark-3x-move2", 30_000n, 2n, 1000n, 500n], ["A2.mark-3x-move100", 30_000n, 100n, 2000n, 1000n], ["R1.mark-2x-move50", 20_000n, 50n, 1000n, 500n]] as [string, bigint, bigint, bigint, bigint][]) {
    const px = await refresh(SOL);
    const T = await mkLaunch(withPrice({ ...base, maxMoveBps: move, imBps: im, mmBps: mm }, (px * mult) / 10_000n));
    const te = await selfTrade(T); await setupOracle(T); await refresh(SOL);
    const ae = await trySend([actIx(T)], []); const m = parseMarket(await acct(T.MKT)); const v = await verifiedOf(T);
    const ok = ae !== null && errCode(ae) === LERR.markOffFeed && v === 0;
    check(id, ok && te === null, `trade before the first crank ${te ?? "ok"} (OI ${m.oiLong}); Activate ${ae ? `refused ${errCode(ae)}` : "LANDED"} -> verified ${v}; mark ${m.markPrice} vs registered SOL/USD ${px} (${offBps(m.markPrice, px)} bps off, maxMoveBps ${move}) (want refused ${LERR.markOffFeed})`);
    if (id === "A1.mark-3x-move2") { // six cranks later the mark has barely moved: still refused (it would be verified at ~3x on v7)
      for (let i = 0; i < 6; i++) { await refresh(SOL); await trySend([crankIx(T)], []); }
      await refresh(SOL); const ae2 = await trySend([actIx(T)], []); const m2 = parseMarket(await acct(T.MKT));
      check("A1b.still-refused-after-6-cranks", (ae2 !== null && errCode(ae2) === LERR.markOffFeed) || (ae !== null && ae2 === null && offBps(m2.markPrice, pythE6(SOL.last!)) <= move),
        `after 6 cranks mark ${m2.markPrice} (${offBps(m2.markPrice, pythE6(SOL.last!))} bps off): Activate ${ae2 ? `refused ${errCode(ae2)}` : `${await verifiedOf(T) ? "verified" : "no-op"}`}`); }
  }
  // V3 (veto check row): order does not matter: an EMPTY market at 3x the feed, Activate before any crank (then a trade would hold the price)
  { const px = await refresh(SOL); const T = await mkLaunch(withPrice(base, px * 3n)); await setupOracle(T); await refresh(SOL);
    const ae = await trySend([actIx(T)], []); const v = await verifiedOf(T);
    check("V3.empty-market-off-feed", ae !== null && errCode(ae) === LERR.markOffFeed && v === 0, `empty market, mark ${parseMarket(await acct(T.MKT)).markPrice} = 3x feed ${px}, no crank: Activate ${ae ? `refused ${errCode(ae)}` : "LANDED (a trade in the same tx would now hold the creator's price on a verified market)"} -> verified ${v}`); }
  // M0 (positive control): the honest flow: launch at ANY price, then [crank, Activate] in one tx: the empty market fast-snaps to the feed
  const M0 = await (async () => { const px = await refresh(SOL); const T = await mkLaunch(withPrice(base, px * 3n)); await setupOracle(T); const px2 = await refresh(SOL);
    const e = await trySend([crankIx(T), actIx(T)], []); const m = parseMarket(await acct(T.MKT)); const v = await verifiedOf(T);
    check("M0.crank-then-activate-ok", e === null && v === 1 && m.markPrice === px2, e ? `refused: ${e}` : `launched at 3x; crank + Activate in one tx: verified ${v}, mark ${m.markPrice} == SOL/USD ${px2}`); return T; })();
  // M1 / M2: the band is exactly one Core clamp step at the mark (maxMoveBps 50): 40 bps off lands, 60 bps off is refused
  for (const [id, offset, want] of [["M1.within-one-step-ok", LIVE ? 25n : 40n, null], ["M2.beyond-one-step-refused", LIVE ? 80n : 60n, LERR.markOffFeed]] as [string, bigint, number | null][]) {
    const px = await refresh(SOL); const T = await mkLaunch(withPrice(base, (px * (10_000n + offset)) / 10_000n)); const te = await selfTrade(T); await setupOracle(T);
    if (want === null) { const e = await trySend([actIx(T)], []); check(id, te === null && e === null && (await verifiedOf(T)) === 1, `mark ${offset} bps above the feed with OI ${te ?? ""}: Activate ${e ?? "ok"}, verified ${await verifiedOf(T)}`); }
    else await expectFail(id, [actIx(T)], [], want, `mark ${offset} bps above the feed with OI (one step = 50 bps) ${te ?? ""}`);
  }

  // W1: the leg's own confidence bound applies at Activate (no crank in the tx): the same SOL account with a 2% confidence (adversarial
  // bytes: conf @81 raised, everything else the real devnet update) is refused although the mark equals its price
  if (LIVE) skip("W1.wide-confidence-refused"); else { const px = await refresh(SOL); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T); await refresh(SOL);
    const b = Buffer.from(SOL.last!); b.writeBigUInt64LE(BigInt(b.readBigInt64LE(73)) / 50n, 81); await setRawAccount(SOL.key, PYTH_RECEIVER, b);
    await expectFail("W1.wide-confidence-refused", [actIx(T)], [], LERR.markOffFeed, `mark ${parseMarket(await acct(T.MKT)).markPrice} == feed, feed confidence 200 bps > maxConfBps 50, Activate alone`);
    await refresh(SOL); }
  // ---------------- E1 (r4 #1): a smoothing adapter seeded by the creator at 3x: the crank snaps the empty market to the EWMA, not the feed
  { const px = await refresh(SOL); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, { ...EW, init: px * 3n });
    await refresh(SOL); const ce = await trySend([crankIx(T)], []); await refresh(SOL);
    await expectFail("E1.creator-seeded-ewma", [actIx(T)], [], LV >= 8 ? LERR.markOffFeed : LERR.oracleTerms, `initEwma 3x feed, crank (${ce ?? "ok"}) -> mark ${parseMarket(await acct(T.MKT)).markPrice} vs feed ${px}`); }
  // E1b (NoEwmaSync): the mark IS on the feed (launched at the feed price, no crank) but the creator seeded the EWMA at 3x: after
  // Activate every crank would pull the mark toward the creator's EWMA, so Activate refuses (the EWMA must be unseeded or within one step)
  { const px = await refresh(SOL); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, { ...EW, init: px * 3n }); await refresh(SOL);
    await expectFail("E1b.creator-ewma-mark-on-feed", [actIx(T)], [], LV >= 8 ? LERR.markOffFeed : LERR.oracleTerms, `mark ${parseMarket(await acct(T.MKT)).markPrice} == feed ${px}, ewmaPrice ${px * 3n} (3x, creator-seeded), Activate alone`); }
  // E2 + RF (r4 #4): an EWMA market verified the honest way, its entry retired, Unverify, RefreshFeed revives it, re-Activate works
  { const px = await refresh(SOL); const T = await mkLaunch(withPrice(base, px)); await setupOracle(T, { ...EW, init: 0n }); await refresh(SOL);
    const e0 = await trySend([crankIx(T), actIx(T)], []);
    check("E2.ewma-honest-verified", e0 === null && (await verifiedOf(T)) === 1, e0 ? `refused: ${e0}` : `EWMA adapter: crank seeds the EWMA from the feed, Activate in the same tx: verified`);
    // C rows on M0 (verified, live) vs this one after retirement (before Unverify)
    const recInfo = async (X: Mk) => conn.getAccountInfo(X.REC, "confirmed");
    const label = async (X: Mk) => { const ri = await recInfo(X); return (CL.isOurMarket as any)({ recordOwner: ri!.owner, recordData: ri!.data as Buffer, market: X.MKT, launcherId: LP, canonicalCfgs: [CFG],
      registryData: await acct(REG), oracleCfgData: await acct(X.adp.publicKey), marketData: await acct(X.MKT), marketOwner: (await conn.getAccountInfo(X.MKT, "confirmed"))?.owner, cfgData: await acct(CFG), curSlot: (await clockNow()).slot, feedData: await feedsOfCfg(X.adp.publicKey), ...(await feedInfoOf(X.adp.publicKey)) }); };
    { // launcher v10: a verified market keeps its label only while its mark is fresh (<= 150 slots), so crank M0 first as its keeper
      // would (on devnet the rows since M0's Activate can take longer than 150 slots)
      const ek = LV === 9 ? (await refresh(SOL), await trySend([crankIx(M0)], [])) : null;
      const l = await label(M0); check("C2.verified-live-is-ours", l.ours === true, `verified market on a live entry (keeper crank ${ek ?? "ok"}): ours ${l.ours} ${l.why ?? ""}`); }
    await send([retireFeed(LP, { cfg: CFG, registry: REG, protocolOwner: protocolOwner.publicKey, idx: 0 })], [protocolOwner]);
    { const l = await label(T); check("C3.retired-leg-not-ours-before-unverify", l.ours === false && (await verifiedOf(T)) === 1, `entry 0 retired, record still verified ${await verifiedOf(T)} (nobody sent Unverify): isOurMarket ours ${l.ours} (want false) ${l.why ?? ""}`); }
    { const e = await trySend([uvIx(T)], []); check("E3.unverify-after-retire", e === null && (await verifiedOf(T)) === 0, e ? `Unverify refused: ${e}` : "a permissionless Unverify (no signer beyond the fee payer) cleared verified"); }
    await expectFail("RF1.refresh-by-stranger", [refreshFeed(LP, { cfg: CFG, registry: REG, protocolOwner: stranger.publicKey, feed: SOL.key, idx: 0, bump: SOL.bump })], [stranger], LERR.notAuthorized, "a stranger re-attests entry 0");
    await expectFail("RF2.refresh-wrong-account", [refreshFeed(LP, { cfg: CFG, registry: REG, protocolOwner: protocolOwner.publicKey, feed: ETH.key, idx: 0, bump: ETH.bump })], [protocolOwner], LERR.badRegistry, "re-attest entry 0 (SOL) with the ETH account");
    await refresh(SOL);
    { const e = await trySend([refreshFeed(LP, { cfg: CFG, registry: REG, protocolOwner: protocolOwner.publicKey, feed: SOL.key, idx: 0, bump: SOL.bump })], [protocolOwner]);
      const g = parseFeedRegistry(await acct(REG));
      check("RF3.refresh-revives-entry", e === null && g.entries[0].status === 1 && g.count === 2, e ? `RefreshFeed refused: ${e}` : `entry 0 re-attested by protocolOwner: status ${g.entries[0].status} (live), registry still ${g.count} entries (slot reused)`); }
    await refresh(SOL);
    // r7 revision (council lean-launcher-r7 #1): a seeded EWMA must EQUAL the raw feed at Activate, so the keeper cranks the smoothing market on a flat
    // feed until its EWMA has settled (every-slot cranks halve the gap, ceiling blend: exact in ~log2 steps), then re-Activates (launcher v10 r7: findings7 E5)
    { const rawOf = async () => { const b = await acct(SOL.key); const price = b.readBigInt64LE(73), expo = b.readInt32LE(89); return expo < 0 ? (price * 1_000_000n) / 10n ** BigInt(-expo) : price * 1_000_000n * 10n ** BigInt(expo); };
      for (let i = 0; i < 60 && (await acct(T.adp.publicKey)).readBigUInt64LE(296) !== (await rawOf()); i++) { await refresh(SOL); await trySend([crankIx(T)], []); await new Promise((r) => setTimeout(r, 450)); } }
    { const e = await trySend([crankIx(T), actIx(T)], []); const l = await label(T);
      check("E4.reactivate-after-refresh", e === null && (await verifiedOf(T)) === 1 && l.ours === true, e ? `re-Activate refused: ${e}` : `EWMA market (EWMA seeded long ago) re-activated after the refresh: verified ${await verifiedOf(T)}, ours ${l.ours}`); }
    // D1 (NoCtlDrift): the leg account changes owner (same bytes, cheatcode): anyone's Unverify withdraws verified (the snapshot no longer matches)
    if (LIVE) skip("D1.owner-drift-unverify"); else { await setRawAccount(SOL.key, stranger.publicKey, Buffer.from(SOL.last!));
      const e = await trySend([uvIx(T)], []); check("D1.owner-drift-unverify", e === null && (await verifiedOf(T)) === 0, e ? `Unverify refused: ${e}` : `SOL push account re-owned by another program (bytes unchanged): permissionless Unverify cleared verified`);
      await refresh(SOL); }
    // C1: a launched but never-verified market (V3's kind) is never ours
    { const px2 = await refresh(SOL); const U = await mkLaunch(withPrice(base, px2)); await setupOracle(U); const l = await label(U);
      check("C1.unverified-never-ours", l.ours === false && l.listable === false, `launched through our canonical cfg, not verified: isOurMarket ours ${l.ours} listable ${l.listable} (want both false) ${l.why ?? ""}`); }
  }

  // ---------------- LS (r4 #5): live-share floor of the LP leg
  const protoTok = await tokFor(protocolOwner.publicKey), creatorTok = await tokFor(creator.publicKey);
  const mkPv = async (marketId: bigint) => {
    const vault = await newProgAcct(PVP, PV_VAULT_SIZE), pfl = await newProgAcct(P, PV_PORTFOLIO_SIZE);
    const [auth] = deriveVaultAuthority(PVP, vault.kp.publicKey); const feeTok = await tokFor(auth);
    await send([vault.ix, pfl.ix, pvInitVault(PVP, { vault: vault.kp.publicKey, payer: funder.publicKey, dex: DEX, vaultPortfolio: pfl.kp.publicKey, vaultFeeTok: feeTok,
      percolatorProgram: P, matcherProgram: OAM, lockupSlots: LP_LOCKUP, depositCap: 0n, minDeposit: 1_000_000n, allowedMarketIds: [marketId], withdrawDelaySlots: 0n })], [vault.kp, pfl.kp]);
    return { vault: vault.kp.publicKey, pfl: pfl.kp.publicKey };
  };
  const pvDep = async (pv: { vault: PublicKey; pfl: PublicKey }, amount: bigint) => {
    const rc = await newProgAcct(PVP, PV_RECEIPT_SIZE);
    await send([rc.ix, pvDeposit(PVP, V, { vault: pv.vault, receipt: rc.kp.publicKey, owner: dave.publicKey, vaultPortfolio: pv.pfl, percolatorProgram: P, sourceToken: daveTok, amount, receiptSigner: true })], [rc.kp, dave]);
    return rc.kp.publicKey; };
  const pvOut = (pv: { vault: PublicKey; pfl: PublicKey }, rc: PublicKey, burnShares: bigint) =>
    pvWithdraw(PVP, V, { vault: pv.vault, receipt: rc, owner: dave.publicKey, vaultPortfolio: pv.pfl, percolatorProgram: P, destToken: daveTok, burnShares });
  const bvIx = (T: Mk, pv: { vault: PublicKey; pfl: PublicKey }, seed: PublicKey) => bindVault(LP, { cfg: CFG, record: T.REC, market: T.MKT, vault: pv.vault, vaultPortfolio: pv.pfl, protocolOwner: protocolOwner.publicKey, seedReceipt: seed });
  const dIx = (T: Mk, bufTok: PublicKey, pv: { vault: PublicKey; pfl: PublicKey }) => distribute(LP, { cfg: CFG, record: T.REC, percolator: P, dex: DEX, market: T.MKT, splitPda: T.split,
    mint: MINT, dexVault: VAULT, protocolTok: protoTok, creatorTok, tokenProgram: TOKEN_PROGRAM_ID, bufTok, lpPortfolio: pv.pfl, lpVault: pv.vault });
  const openClose = (mkt: PublicKey, qty: bigint) => [
    trade(P, { dex: DEX, market: mkt, longPortfolio: pA, longOwner: alice.publicKey, shortPortfolio: pB, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty }),
    trade(P, { dex: DEX, market: mkt, longPortfolio: pA, longOwner: alice.publicKey, shortPortfolio: pB, shortOwner: bob.publicKey, mode: TRADE_MODE.CLOSE, qty })];
  { const px = await refresh(SOL);
    const TL = await mkLaunch(withPrice(base, px)), TB = await mkLaunch(withPrice(base, px)); const bufTokL = await tokFor(TL.split);
    const mL = parseMarket(await acct(TL.MKT)), mB = parseMarket(await acct(TB.MKT));
    const PVL = await mkPv(mL.marketId), PVB = await mkPv(mB.marketId);
    const seedL = await pvDep(PVL, 20_000_000n), seedB = await pvDep(PVB, 1_000_000n);
    const qty = 10n ** 15n / px;
    const be = await trySend([bvIx(TL, PVL, seedL)], [protocolOwner]);
    await send(openClose(TL.MKT, qty), [alice, bob]);
    const rcL = parsePvReceipt(await acct(seedL)), rcB = parsePvReceipt(await acct(seedB));
    await waitSlot((rcL.lastDepositSlot > rcB.lastDepositSlot ? rcL.lastDepositSlot : rcB.lastDepositSlot) + LP_LOCKUP + 2n);
    // LS1: vault B's LP leaves all but 49,000 shares (live < 100,000), then the protocol binds it
    const wB = await trySend([pvOut(PVB, seedB, rcB.shares - 49_000n)], [dave]);
    const vB = parsePvVault(await acct(PVB.vault));
    await expectFail("LS1.bind-below-live-floor", [bvIx(TB, PVB, seedB)], [protocolOwner], LERR.vaultEmpty, `bind a vault with ${vB.totalShares - 1000n} live shares (< 100,000; withdraw ${wB ?? "ok"})`);
    // LS2: bound vault L (20,000,000 seed), its LP leaves all but 1 share: the next drip must not go into the vault (1000/1001 to dead shares)
    const wL = await trySend([pvOut(PVL, seedL, rcL.shares - 1n)], [dave]);
    await send(openClose(TL.MKT, qty), [alice, bob]);
    const b = { cap: parsePortfolio(await acct(PVL.pfl)).capital, rec: parseMarketRecord(await acct(TL.REC)) };
    const de = await trySend([dIx(TL, bufTokL, PVL)], []);
    const a = { cap: parsePortfolio(await acct(PVL.pfl)).capital, rec: parseMarketRecord(await acct(TL.REC)) };
    check("LS2.no-drip-below-live-floor", be === null && wL === null && de === null && a.cap === b.cap && a.rec.heldLp >= b.rec.heldLp,
      `bound vault (${be ?? "ok"}) left with ${parsePvVault(await acct(PVL.vault)).totalShares - 1000n} live share(s) (${wL ?? "ok"}): Distribute (${de ?? "ok"}) donated ${a.cap - b.cap} into it (want 0: 1000/1001 would go to dead shares); heldLp ${b.rec.heldLp} -> ${a.rec.heldLp}`); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ launcherV: LV, feeds: FEED_SRC, launcher: LP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`feed source ${FEED_SRC}: publish_time moved to the simnet clock on ${REBASED.SOL} SOL / ${REBASED.ETH} ETH refreshes (devnet feed older than 30 s)`);
  console.log(`\nLAUNCHER R4 FINDINGS E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER R4 FINDINGS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
