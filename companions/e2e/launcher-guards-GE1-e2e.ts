/**
 * launcher guard rows GE1 (lane checklist-launcher, PROD-052 item 4): the guards and branches of handleActivate (Op 3), Companions/Launcher.lean:2432-2484
 * (the record / market / adapter / buffer-pool checks, the class branch, the stored oracle bump and the stored `verified` value).
 * Every row is SIMULATE-ONLY (nothing lands; rows do not depend on each other).
 *
 * State: one real cfg (InitLauncher, with a FeedRelay program id set), one registered push feed (registry entry 0), one real launched market with a real
 * OracleAdapter cfg and a real IM buffer pool; these are only TEMPLATES. Each scenario writes fresh COPIES of the record, market, adapter (or relay cfg) and
 * buffer pool under new keys (surfnet_setAccount), patched so that the copy passes every Activate check (market mark = feed price, lastOracleSlot = now,
 * oracleAuth = the PDA of the copy's oracle cfg, pool bound to the copy), plus the one defect the row tests. For the FeedRelay class the relay cfg is a
 * raw 352-byte account owned by the cfg's FeedRelay program id (Activate only reads it). The simulation includes the record so the stored
 * `verified` (1 adapter / 2 relay) and `oracleBump` are asserted exactly.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY,
} from "@solana/web3.js";
import { deriveOracleAuth, adapterInit } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { MARKET_SIZE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import {
  LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, LERR, deriveSplitPda, initLauncher, launchMarket, activate, registerFeed,
  LaunchParams, FEED_REGISTRY_SIZE, derivePushFeed, PYTH_PUSH_PROGRAM, PYTH_RECEIVER,
} from "../client/launcher.js";
import { mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const TOLY_BTC_ADP = new PublicKey(mani.markets.BTC.adapterCfg);
const BUF_COOLDOWN = 0n, BUF_DELAY = 300n;
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(size), space: size, programId: owner }) };
}
async function setRawAccount(key: PublicKey, owner: PublicKey, data: Buffer, lamports = 10_000_000) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
const ekind = (err: any): string => err === null || err === undefined ? "ok" : typeof err === "string" ? err
  : err.InstructionError ? (typeof err.InstructionError[1] === "string" ? err.InstructionError[1] : typeof err.InstructionError[1]?.Custom === "number" ? `custom ${err.InstructionError[1].Custom}` : JSON.stringify(err.InstructionError[1])) : JSON.stringify(err);
const putU64 = (b: Buffer, o: number, v: bigint) => b.writeBigUInt64LE(v, o);

// ---- offsets (Companions/Launcher.lean RecOff / CfgOff; Percolator/Layout.lean MktOff; constants.ts for bufferAuth; FeedRelay.CfgOff; IM InsPoolOff)
const RC = { verified: 5, oracleClass: 6, oracleBump: 7, cfg: 8, market: 40, marketId: 104, adapterCfg: 176 };
const MK = { status: 4, marketId: 8, dex: 16, oracleAuth: 48, markPrice: 80, lastOracleSlot: 88, maxStaleness: 112, bufferAuth: 408 };
const AD = { pdaBump: 4, percProg: 8, market: 40 };
const IP = { magic: 0, bump: 4, poolKind: 5, market: 88, marketId: 160 };
const RL = { magic: 0, version: 4, sourceType: 5, mode: 6, percProg: 8, sourceAccount: 72, sourceOwner: 104, sourceFeedId: 136, guardian: 168, maxSourceAge: 200, maxConfBps: 208,
  market: 232, marketId: 264, pdaBump: 272, ewmaAlpha: 280, ewmaMaxDev: 288, multBps: 304, minFundDt: 312, size: 352 };
const PERR_INVALID_MAGIC = 100; // Percolator/Layout.lean PErr.invalidMagic

async function main() {
  console.log(`launcher guards GE1: RPC ${RPC} launcher ${LP.toBase58()}`);
  const protocolOwner = Keypair.generate(), creator = Keypair.generate();
  const MOCK_PUSH = PYTH_PUSH_PROGRAM, RELAY_PROG = Keypair.generate().publicKey;
  const FAKE_STORE = Keypair.generate().publicKey, FAKE_SB = Keypair.generate().publicKey;
  const tb = await acct(TOLY_BTC_ADP);
  const FEED_TYPE = tb[5], FEED_ID = Buffer.from(tb.subarray(160, 192));
  const [PFEED, PBUMP] = derivePushFeed(MOCK_PUSH, 0, FEED_ID);
  const PX = 100_000_000n;
  const refreshFeed = async () => {
    const c = await acct(SYSVAR_CLOCK_PUBKEY); const slot = c.readBigUInt64LE(0), ts = c.readBigInt64LE(32);
    await setRawAccount(PFEED, PYTH_RECEIVER, mockPythBytes({ authority: PFEED, feedId: FEED_ID.toString("hex"), priceE6: PX, confE6: (PX * 4n) / 10_000n, publishTime: ts, postedSlot: slot - 1n }));
    return slot;
  };

  // ---------------- templates: cfg, registered push feed, one launched market + real adapter cfg + real buffer pool
  const c = await newProgAcct(LP, LAUNCHER_CFG_SIZE_V7), g = await newProgAcct(LP, FEED_REGISTRY_SIZE);
  await send([c.ix, g.ix, initLauncher(LP, { cfg: c.kp.publicKey, registry: g.kp.publicKey, pythPushProg: MOCK_PUSH, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey, insuranceModule: IM,
    oracleAdapter: OA, percolatorVault: PVP, protocolBps: 2000n, bufferBps: 1200n, lpBps: 3200n, minTradeFeeBps: 5n, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY,
    feedOwners: [PYTH_RECEIVER, FAKE_STORE, FAKE_SB], authority: funder.publicKey, minLpLockup: 150n, lpDripSlots: 1200n, feedRelay: RELAY_PROG })], [c.kp, g.kp]);
  const CFG = c.kp.publicKey, REG = g.kp.publicKey;
  await refreshFeed();
  await send([registerFeed(LP, { cfg: CFG, registry: REG, protocolOwner: protocolOwner.publicKey, feed: PFEED, feedType: 1, shard: 0, bump: PBUMP })], [protocolOwner]);
  const params: LaunchParams = { initPrice: PX, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 1500n, minMm: 1000n };
  const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
  const [split, sbump] = deriveSplitPda(LP, rec.kp.publicKey);
  const [bufPool0, bufBump0] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
  const [adpAuth0, oracleBump0] = deriveOracleAuth(OA, adp.publicKey);
  await send([rec.ix, mkt.ix, launchMarket(LP, { cfg: CFG, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
    oracleAuth: adpAuth0, splitPda: split, bump: sbump, bufBump: bufBump0, params: { ...params, bufferAuth: bufPool0 }, oracleCfg: adp.publicKey, oracleBump: oracleBump0, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
  await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
    adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: PFEED, feedType: FEED_TYPE, maxFeedAge: 60n, maxConfBps: 50n, fundingBpsPerStep: 0n, feedId: FEED_ID }),
    insInitPool(IM, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: BUF_COOLDOWN, withdrawDelaySlots: BUF_DELAY, poolKind: 1 })], [adp]);
  const recT = Buffer.from(await acct(rec.kp.publicKey)), mktT = Buffer.from(await acct(mkt.kp.publicKey)), adpT = Buffer.from(await acct(adp.publicKey)), poolT = Buffer.from(await acct(bufPool0));
  const cfgInfo = (await conn.getAccountInfo(CFG))!;
  check("GE1.template", mktT.readBigUInt64LE(MK.markPrice) === PX && recT[RC.verified] === 0 && poolT[IP.poolKind] === 1 && adpT.readUInt32LE(0) !== 0 && mktT.length === MARKET_SIZE,
    `template market ${mkt.kp.publicKey.toBase58().slice(0, 8)}… mark ${mktT.readBigUInt64LE(MK.markPrice)} = feed ${PX}, record verified ${recT[RC.verified]}, pool kind ${poolT[IP.poolKind]}`);

  // ---------------- scenario factory
  type SO = { relay?: boolean; recMod?: (b: Buffer) => void; mktMod?: (b: Buffer) => void; adpMod?: (b: Buffer) => void; poolMod?: (b: Buffer) => Buffer | void;
    mktOwner?: PublicKey; poolOwner?: PublicKey; a2?: boolean };
  const goodBump = (mk: (k: PublicKey) => [PublicKey, number], avoid: number[]) => { for (;;) { const k = Keypair.generate().publicKey, [p, b] = mk(k); if (b > 0 && !avoid.includes(b)) return { k, p, b }; } };
  const scn = async (o: SO = {}) => {
    const slot = await refreshFeed();
    const R = Keypair.generate().publicKey, M = Keypair.generate().publicKey;
    const oc = o.relay ? goodBump((k) => PublicKey.findProgramAddressSync([Buffer.from("frly"), k.toBuffer()], RELAY_PROG), [3]) : goodBump((k) => deriveOracleAuth(OA, k), []);
    const oc2 = o.a2 ? goodBump((k) => deriveOracleAuth(OA, k), []) : undefined; // adapter copy whose PDA (not oc's) is the market's oracleAuth
    const [pool, poolBump] = deriveInsPool(IM, M, BUF_COOLDOWN, BUF_DELAY, 1);
    const md = Buffer.from(mktT); md.writeBigUInt64LE(slot, MK.lastOracleSlot); (oc2 ?? oc).p.toBuffer().copy(md, MK.oracleAuth); pool.toBuffer().copy(md, MK.bufferAuth);
    o.mktMod?.(md);
    await setRawAccount(M, o.mktOwner ?? P, md);
    const rd = Buffer.from(recT); CFG.toBuffer().copy(rd, RC.cfg); M.toBuffer().copy(rd, RC.market); oc.k.toBuffer().copy(rd, RC.adapterCfg); rd[RC.oracleBump] = 0; rd[RC.oracleClass] = o.relay ? 1 : 0;
    o.recMod?.(rd);
    await setRawAccount(R, LP, rd, (await conn.getAccountInfo(rec.kp.publicKey))!.lamports);
    let ocKey = oc.k;
    if (o.relay) {
      const d = Buffer.alloc(RL.size); d.writeUInt32LE(0x594c5246, RL.magic); d[RL.version] = 3; d[RL.sourceType] = 1; d[RL.mode] = 1; P.toBuffer().copy(d, RL.percProg);
      PFEED.toBuffer().copy(d, RL.sourceAccount); PYTH_RECEIVER.toBuffer().copy(d, RL.sourceOwner); FEED_ID.copy(d, RL.sourceFeedId); protocolOwner.publicKey.toBuffer().copy(d, RL.guardian);
      putU64(d, RL.maxSourceAge, 60n); putU64(d, RL.maxConfBps, 100n); M.toBuffer().copy(d, RL.market); d.writeBigUInt64LE(md.readBigUInt64LE(MK.marketId), RL.marketId); d[RL.pdaBump] = oc.b;
      putU64(d, RL.multBps, 10_000n); putU64(d, RL.minFundDt, 1n);
      o.adpMod?.(d);
      await setRawAccount(oc.k, RELAY_PROG, d);
    } else {
      const mkAdp = async (k: { k: PublicKey; b: number }) => { const d = Buffer.from(adpT); M.toBuffer().copy(d, AD.market); d[AD.pdaBump] = k.b; o.adpMod?.(d);
        await setRawAccount(k.k, OA, d, (await conn.getAccountInfo(adp.publicKey))!.lamports); };
      await mkAdp(oc); if (oc2) { await mkAdp(oc2); ocKey = oc2.k; }
    }
    let pd: Buffer = Buffer.from(poolT); M.toBuffer().copy(pd, IP.market); pd[IP.bump] = poolBump;
    pd = (o.poolMod?.(pd) as Buffer | undefined) ?? pd;
    await setRawAccount(pool, o.poolOwner ?? IM, pd, (await conn.getAccountInfo(bufPool0))!.lamports);
    return { R, M, oc, ocKey, pool, bump: oc.b };
  };
  type Sc = Awaited<ReturnType<typeof scn>>;
  type Ov = Partial<{ mkt: PublicKey; pool: PublicKey; roRec: boolean }>;
  const run = async (s: Sc, ov: Ov = {}) => {
    const ix = activate(LP, { cfg: CFG, record: s.R, market: ov.mkt ?? s.M, adapterCfg: s.ocKey, bufPool: ov.pool ?? s.pool, registry: REG, legs: [{ feed: PFEED, idx: 0 }] });
    if (ov.roRec) ix.keys[1] = { ...ix.keys[1], isWritable: false };
    const sim = await conn.simulateTransaction(new Transaction().add(ix), [funder], [s.R]);
    const rdat = sim.value.accounts?.[0]?.data ? Buffer.from(sim.value.accounts[0]!.data[0], "base64") : undefined;
    return { kind: ekind(sim.value.err), logs: (sim.value.logs ?? []).slice(-3).join(" | ").slice(0, 240), rec: rdat };
  };
  const want = (id: string, r: { kind: string; logs: string }, w: number | string, why: string) => {
    const ws = typeof w === "number" ? `custom ${w}` : w;
    check(id, r.kind === ws, `${why}: ${r.kind === "ok" ? "WOULD LAND (simulated)" : "refused " + r.kind} (want ${ws}; ${r.logs})`);
  };
  /** a copy of the pool data under another key (owner IM): the same bytes, so only its key differs from market.bufferAuth */
  const poolCopy = async (s: Sc) => { const k = Keypair.generate().publicKey; await setRawAccount(k, IM, Buffer.from(await acct(s.pool)), 10_000_000); return k; };

  // ================= success rows: the class branch, the stored bump and the stored verified value (409 410 418 419 421 422, and n = 7 accounts: 389)
  { const s = await scn(); const r = await run(s);
    check("GE1.ok.adapter", r.kind === "ok" && r.rec?.[RC.verified] === 1 && r.rec?.[RC.oracleBump] === s.bump,
      `OracleAdapter-class market, 7 accounts: ${r.kind}; verified ${r.rec?.[RC.verified]} (want 1), oracleBump ${r.rec?.[RC.oracleBump]} (want the adapter's pdaBump ${s.bump}); ${r.logs}`); }
  { const s = await scn({ relay: true }); const r = await run(s);
    check("GE1.ok.relay", r.kind === "ok" && r.rec?.[RC.verified] === 2 && r.rec?.[RC.oracleBump] === s.bump,
      `FeedRelay-class market: ${r.kind}; verified ${r.rec?.[RC.verified]} (want 2), oracleBump ${r.rec?.[RC.oracleBump]} (want the relay cfg's pdaBump ${s.bump}); ${r.logs}`); }

  // ================= guards, each violated alone (every earlier guard passes)
  { const s = await scn(); want("GE1.rec-readonly", await run(s, { roRec: true }), "InvalidAccountData", "record passed read-only"); }
  { const s = await scn({ recMod: (b) => { b[RC.verified] = 1; } }); want("GE1.already-active", await run(s), LERR.alreadyActive, "record.verified is already 1"); }
  { const s = await scn(); const m2 = Keypair.generate().publicKey; await setRawAccount(m2, P, Buffer.from(await acct(s.M)));
    want("GE1.mkt-key", await run(s, { mkt: m2 }), LERR.mktMismatch, "a byte-identical copy of the market under another key than record.market"); }
  { const s = await scn({ mktOwner: IM }); want("GE1.mkt-owner", await run(s), "IllegalOwner", "market not owned by cfg.percProg"); }
  { const s = await scn({ mktMod: () => {} }); const md = Buffer.concat([Buffer.from(await acct(s.M)), Buffer.alloc(8)]); await setRawAccount(s.M, P, md);
    want("GE1.mkt-size", await run(s), "InvalidAccountData", `market data ${MARKET_SIZE + 8} B instead of ${MARKET_SIZE}`); }
  { const s = await scn({ mktMod: (b) => { b.writeUInt32LE(0x12345678, 0); } }); want("GE1.mkt-magic", await run(s), PERR_INVALID_MAGIC, "market with a wrong magic"); }
  // the record's marketId is also compared at the end (instanceBound, mktMismatch): a second, later violation (buffer pool = a copy under another key, badBufferAuth) shows the early guard fires first
  { const s = await scn({ recMod: (b) => putU64(b, RC.marketId, b.readBigUInt64LE(RC.marketId) + 1n) }); const pc = await poolCopy(s);
    want("GE1.mkt-id", await run(s, { pool: pc }), LERR.mktMismatch, "record.marketId differs from the market's (and, later, the buffer pool key is wrong too)"); }
  { const s = await scn({ mktMod: (b) => { b[MK.status] = 2; } }); want("GE1.mkt-not-active", await run(s), LERR.mktNotActive, "market status 2 (not Active)"); }
  { const s = await scn({ a2: true }); want("GE1.adapter-key", await run(s), LERR.badAdapter, "adapter account is not record.adapterCfg (a full copy whose PDA is the market's oracleAuth)"); }
  { const s = await scn({ mktMod: (b) => putU64(b, MK.maxStaleness, 300n) }); want("GE1.stale-grace", await run(s), LERR.markTerms, "adapter class, market maxStaleness 300 < launch grace 316 (inside the canonical 300..1500 range)"); }

  // ================= buffer pool guards
  { const s = await scn(); const pc = await poolCopy(s); want("GE1.pool-key", await run(s, { pool: pc }), LERR.badBufferAuth, "a valid pool copy under another key than market.bufferAuth"); }
  { const s = await scn({ poolOwner: LP }); want("GE1.pool-owner", await run(s), LERR.badBufferAuth, "pool not owned by cfg.insModuleProg"); }
  { const s = await scn({ poolMod: (b) => Buffer.concat([b, Buffer.alloc(8)]) }); want("GE1.pool-size", await run(s), LERR.badBufferAuth, "pool data 160 B instead of 152"); }
  { const s = await scn({ poolMod: (b) => { b.writeUInt32LE(0x12345678, IP.magic); } }); want("GE1.pool-magic", await run(s), LERR.badBufferAuth, "pool with a wrong magic"); }
  { const s = await scn({ poolMod: (b) => { b[IP.poolKind] = 0; } }); want("GE1.pool-kind", await run(s), LERR.badBufferAuth, "pool kind 0 (insurance) instead of 1 (buffer)"); }
  { const s = await scn({ poolMod: (b) => { Keypair.generate().publicKey.toBuffer().copy(b, IP.market); } }); want("GE1.pool-market", await run(s), LERR.badBufferAuth, "pool.market is not this market"); }
  { const s = await scn({ poolMod: (b) => { b.writeBigUInt64LE(b.readBigUInt64LE(IP.marketId) + 1n, IP.marketId); } }); want("GE1.pool-market-id", await run(s), LERR.badBufferAuth, "pool.marketId differs from the market's"); }

  // ================= instance binding at the end of Activate
  { const s = await scn({ mktMod: (b) => { Keypair.generate().publicKey.toBuffer().copy(b, MK.dex); } }); want("GE1.mkt-dex", await run(s), LERR.mktMismatch, "market.dex is not cfg.dex (the only identity part no earlier guard checks)"); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER GE1 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER GE1 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
